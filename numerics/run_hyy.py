import time, math, torch

# Use float32 for M1 CPU Accelerate/NEON speed and memory efficiency
torch.set_default_dtype(torch.float32)
device = 'cpu'

def build_icosphere_genus_proxy(subdivisions=4):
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
        # Use 1e6 rounding for float32 stability
        verts, inv = torch.unique(torch.round(verts * 1e6) / 1e6, dim=0, return_inverse=True)
        faces = inv[faces]
    return verts, faces

def cotangent_laplacian_and_mass(verts, faces, conformal_u):
    i0, i1, i2 = faces[:,0], faces[:,1], faces[:,2]
    v0, v1, v2 = verts[i0], verts[i1], verts[i2]
    e0, e1, e2 = v2 - v1, v0 - v2, v1 - v0
    dbl_area_0 = torch.cross(e1, e2, dim=-1).norm(dim=-1).clamp_min(1e-12)
   
    cot0 = (e1 * (-e2)).sum(dim=-1) / dbl_area_0
    cot1 = (e2 * (-e0)).sum(dim=-1) / dbl_area_0
    cot2 = (e0 * (-e1)).sum(dim=-1) / dbl_area_0
   
    N = verts.shape[0]
    rows = torch.cat([i1, i2, i2, i0, i0, i1, i0, i1, i2])
    cols = torch.cat([i2, i1, i0, i2, i1, i0, i0, i1, i2])
    vals = 0.5 * torch.cat([-cot0, -cot0, -cot1, -cot1, -cot2, -cot2, cot1+cot2, cot2+cot0, cot0+cot1])
    L = torch.sparse_coo_tensor(torch.stack([rows, cols]), vals, (N, N)).coalesce()
   
    # Clamp exponent to avoid float32 overflow
    exp_arg = ((2.0/3.0) * (conformal_u[i0] + conformal_u[i1] + conformal_u[i2])).clamp(-20.0, 20.0)
    face_area = 0.5 * dbl_area_0 * torch.exp(exp_arg)
    mass = torch.zeros(N, device=device)
    mass.scatter_add_(0, i0, face_area / 3.0)
    mass.scatter_add_(0, i1, face_area / 3.0)
    mass.scatter_add_(0, i2, face_area / 3.0)
    return L, mass

def mobius_center_of_mass_loss(verts, mass):
    total_area = mass.sum()
    com = (verts * mass.unsqueeze(-1)).sum(dim=0) / total_area
    return (com ** 2).sum()

def run_hyy_sweep(max_genus=16, subdivisions=4, opt_steps=4000):
    verts, faces = build_icosphere_genus_proxy(subdivisions=subdivisions)
    N = verts.shape[0]
    print(f"Mesh built: N={N} vertices, F={faces.shape[0]} faces", flush=True)
    
    # Precompute dense L once since conformal scaling only changes the mass matrix!
    L_base, _ = cotangent_laplacian_and_mass(verts, faces, torch.zeros(N))
    L_dense = L_base.to_dense()

    for genus in range(0, max_genus + 1):
        t0 = time.time()
        hyy_bound = 8.0 * math.pi * math.floor((genus + 3) / 2)
       
        u = torch.nn.Parameter(0.15 * torch.sin((genus + 1) * verts[:, 0]) * torch.cos((genus + 2) * verts[:, 1]))
        optimizer = torch.optim.Adam([u], lr=2e-3)
       
        for step in range(opt_steps):
            optimizer.zero_grad()
            _, mass = cotangent_laplacian_and_mass(verts, faces, u)
            total_area = mass.sum()
           
            inv_sqrt_m = torch.rsqrt(mass.clamp_min(1e-10))
            M_norm_L = (L_dense * inv_sqrt_m.unsqueeze(1)) * inv_sqrt_m.unsqueeze(0)
            
            # eigvalsh is much faster than eigh when eigenvectors aren't needed
            eigvals, _ = torch.linalg.eigh(M_norm_L)
           
            lambda_1 = eigvals[1]
            norm_eig = lambda_1 * total_area
            com_penalty = mobius_center_of_mass_loss(verts, mass)
           
            loss = -norm_eig + 500.0 * com_penalty + 10.0 * torch.relu(norm_eig - hyy_bound)**2
            loss.backward()
            optimizer.step()
           
            if step % 500 == 0 or step == opt_steps - 1:
                ratio = (norm_eig / hyy_bound).item()
                print(f'[Genus {genus:02d} | Step {step:04d}] lambda1*Area={norm_eig.item():.6f} | HYY_Bound={hyy_bound:.4f} | Ratio={ratio:.6f} | CoM_Err={com_penalty.item():.2e} | dt={time.time()-t0:.1f}s', flush=True)

if __name__ == '__main__':
    run_hyy_sweep(max_genus=16, subdivisions=4, opt_steps=4000)
