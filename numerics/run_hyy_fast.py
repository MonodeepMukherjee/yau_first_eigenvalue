import time, math
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla
import torch

torch.set_default_dtype(torch.float64)
device = 'cpu'

def build_icosphere_genus_proxy(subdivisions=5):
    t = (1.0 + math.sqrt(5.0)) / 2.0
    verts = torch.tensor([
        [-1, t, 0], [1, t, 0], [-1, -t, 0], [1, -t, 0],
        [0, -1, t], [0, 1, t], [0, -1, -t], [0, 1, -t],
        [t, 0, -1], [t, 0, 1], [-t, 0, -1], [-t, 0, 1]
    ], device=device)
    verts = verts / verts.norm(dim=-1, keepdim=True)
    faces = torch.tensor([
        [0,11,5],[0,5,1],[0,1,7],[0,7,10],[0,10,11],
        [1,5,9],[5,11,4],[11,10,2],[10,7,6],[7,1,8],
        [3,9,4],[3,4,2],[3,2,6],[3,6,8],[3,8,9],
        [4,9,5],[2,4,11],[6,2,10],[8,6,7],[9,8,1]
    ], device=device, dtype=torch.long)
    for _ in range(subdivisions):
        v0, v1, v2 = verts[faces[:,0]], verts[faces[:,1]], verts[faces[:,2]]
        a = (v0 + v1); a = a / a.norm(dim=-1, keepdim=True)
        b = (v1 + v2); b = b / b.norm(dim=-1, keepdim=True)
        c = (v2 + v0); c = c / c.norm(dim=-1, keepdim=True)
        nv = verts.shape[0]
        idx_a = torch.arange(nv, nv + faces.shape[0], device=device)
        idx_b = idx_a + faces.shape[0]
        idx_c = idx_b + faces.shape[0]
        verts = torch.cat([verts, a, b, c], dim=0)
        faces = torch.cat([
            torch.stack([faces[:,0], idx_a, idx_c], dim=1),
            torch.stack([faces[:,1], idx_b, idx_a], dim=1),
            torch.stack([faces[:,2], idx_c, idx_b], dim=1),
            torch.stack([idx_a, idx_b, idx_c], dim=1)
        ], dim=0)
        verts, inv = torch.unique(torch.round(verts * 1e12) / 1e12, dim=0, return_inverse=True)
        faces = inv[faces]
    return verts, faces

def build_cotangent_laplacian_and_base_areas(verts, faces):
    i0, i1, i2 = faces[:,0], faces[:,1], faces[:,2]
    v0, v1, v2 = verts[i0], verts[i1], verts[i2]
    e0, e1, e2 = v2 - v1, v0 - v2, v1 - v0
    dbl_area_0 = torch.cross(e1, e2, dim=-1).norm(dim=-1).clamp_min(1e-15)
   
    cot0 = (e1 * (-e2)).sum(dim=-1) / dbl_area_0
    cot1 = (e2 * (-e0)).sum(dim=-1) / dbl_area_0
    cot2 = (e0 * (-e1)).sum(dim=-1) / dbl_area_0
   
    N = verts.shape[0]
    rows = torch.cat([i1, i2, i2, i0, i0, i1, i0, i1, i2]).numpy()
    cols = torch.cat([i2, i1, i0, i2, i1, i0, i0, i1, i2]).numpy()
    vals = (0.5 * torch.cat([-cot0, -cot0, -cot1, -cot1, -cot2, -cot2, cot1+cot2, cot2+cot0, cot0+cot1])).numpy()
    
    L_csc = sp.coo_matrix((vals, (rows, cols)), shape=(N, N)).tocsc()
    base_face_area = 0.5 * dbl_area_0
    return L_csc, base_face_area

class SparseLowestEigenvalue(torch.autograd.Function):
    @staticmethod
    def forward(ctx, mass, L_shifted_lu, sigma):
        m_np = mass.detach().numpy()
        M_mat = sp.diags(m_np, format='csc')
        
        # Shift-invert LinearOperator for (L - sigma * M)^{-1}
        opinv = spla.LinearOperator(
            shape=M_mat.shape,
            dtype=np.float64,
            matvec=lambda x: L_shifted_lu.solve(x)
        )
        
        # Solve generalized problem L v = lambda M v near sigma = -1e-4
        eigvals, eigvecs = spla.eigsh(
            L_shifted_lu_orig_L, k=3, M=M_mat, sigma=sigma, which='LM', OPinv=opinv, tol=1e-9
        )
        idx = np.argsort(eigvals)
        lam1 = float(eigvals[idx[1]])
        v1 = eigvecs[:, idx[1]]
        
        # Normalize eigenvector with respect to M: v1^T M v1 = 1
        norm_factor = np.sqrt(np.dot(v1, m_np * v1))
        v1 = v1 / norm_factor
        
        ctx.save_for_backward(torch.from_numpy(v1), torch.tensor(lam1, dtype=torch.float64))
        return torch.tensor(lam1, dtype=torch.float64)

    @staticmethod
    def backward(ctx, grad_output):
        v1, lam1 = ctx.saved_tensors
        # Exact Hellmann-Feynman gradient: d(lambda_1)/d(mass_i) = -lambda_1 * v_{1,i}^2
        grad_mass = -grad_output * lam1 * (v1 ** 2)
        return grad_mass, None, None

def mobius_center_of_mass_loss(verts, mass):
    total_area = mass.sum()
    com = (verts * mass.unsqueeze(-1)).sum(dim=0) / total_area
    return (com ** 2).sum()

def run_hyy_sweep(max_genus=16, subdivisions=5, opt_steps=4000):
    global L_shifted_lu_orig_L
    verts, faces = build_icosphere_genus_proxy(subdivisions=subdivisions)
    N = verts.shape[0]
    i0, i1, i2 = faces[:,0], faces[:,1], faces[:,2]
    print(f"Mesh built: N={N} vertices, F={faces.shape[0]} faces", flush=True)

    L_csc, base_face_area = build_cotangent_laplacian_and_base_areas(verts, faces)
    L_shifted_lu_orig_L = L_csc
    
    # Pre-factorize (L + 1e-5 * I) once with SuperLU for ultra-fast shift-invert solves
    sigma = -1e-5
    L_shifted_lu = spla.splu(L_csc - sigma * sp.eye(N, format='csc'))
    print("SuperLU sparse factorization complete.", flush=True)

    for genus in range(0, max_genus + 1):
        t0 = time.time()
        hyy_bound = 8.0 * math.pi * math.floor((genus + 3) / 2)
       
        u = torch.nn.Parameter(0.15 * torch.sin((genus + 1) * verts[:, 0]) * torch.cos((genus + 2) * verts[:, 1]))
        optimizer = torch.optim.Adam([u], lr=2e-3)
       
        for step in range(opt_steps):
            optimizer.zero_grad()
            exp_arg = ((2.0/3.0) * (u[i0] + u[i1] + u[i2])).clamp(-20.0, 20.0)
            face_area = base_face_area * torch.exp(exp_arg)
            
            mass = torch.zeros(N, dtype=torch.float64)
            mass.scatter_add_(0, i0, face_area / 3.0)
            mass.scatter_add_(0, i1, face_area / 3.0)
            mass.scatter_add_(0, i2, face_area / 3.0)
            mass = mass.clamp_min(1e-14)
            
            total_area = mass.sum()
            lambda_1 = SparseLowestEigenvalue.apply(mass, L_shifted_lu, sigma)
            norm_eig = lambda_1 * total_area
            com_penalty = mobius_center_of_mass_loss(verts, mass)
           
            loss = -norm_eig + 500.0 * com_penalty + 10.0 * torch.relu(norm_eig - hyy_bound)**2
            loss.backward()
            optimizer.step()
           
            if step % 500 == 0 or step == opt_steps - 1:
                ratio = (norm_eig / hyy_bound).item()
                print(f'[Genus {genus:02d} | Step {step:04d}] lambda1*Area={norm_eig.item():.8f} | HYY_Bound={hyy_bound:.6f} | Ratio={ratio:.6f} | CoM_Err={com_penalty.item():.2e} | dt={time.time()-t0:.1f}s', flush=True)

if __name__ == '__main__':
    run_hyy_sweep(max_genus=16, subdivisions=5, opt_steps=4000)
