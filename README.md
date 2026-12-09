# YauFirstEigenvalue

**A two-loop AIDE² Lean 4 theorem-proving framework formalizing progress toward Yau's first eigenvalue conjecture.**

[![Lean 4](https://shields.io)](https://lean-lang.org)
[![License](https://shields.io)](LICENSE)

## Overview

**Yau's First Eigenvalue Conjecture** asks whether the first non-zero eigenvalue λ₁ of the Laplace–Beltrami operator on any closed, embedded minimal hypersurface \(M^n \subset \mathbb{S}^{n+1}\) is equal to its dimension n.

This repository implements a **two-loop AIDE² (AI-Driven Exploration & Deduction)** pipeline to automate proof search, lemma decomposition, and formal verification in **Lean 4**.

## Repository Structure

```text
yau_first_eigenvalue/
├── YauFirstEigenvalue/      # Core Lean 4 formalizations, definitions, and proof modules
├── YauFirstEigenvalue.lean  # Root library entry point
├── src/                     # Two-loop AIDE² search orchestration and prover scripts
├── benchmarks/              # Evaluation suites and lemma proving benchmarks
├── plans/                   # Proof strategies, blueprints, and decomposition trees
├── tests/                   # Automated verification and regression tests
├── lakefile.toml            # Lake build configuration and Mathlib dependencies
└── lean-toolchain           # Pinned Lean 4 compiler version
```

## Getting Started

### Prerequisites

* [Elan](https://github.com) (Lean version manager)
* Python 3.10+ (for running the AIDE² orchestration loop in `src/`)

### Installation

1. **Clone the repository:**
   ```bash
   git clone https://github.com
   cd yau_first_eigenvalue
   ```

2. **Build the Lean 4 project and fetch Mathlib cache:**
   ```bash
   lake exe cache get
   lake build
   ```

3. **Run the test suite:**
   ```bash
   lake test
   ```

## Architecture: Two-Loop AIDE²

* **Outer Loop (Strategic Planning):** Decomposes target spectral geometry theorems into intermediate lemmas and maintains dependency graphs under `plans/`.
* **Inner Loop (Tactic Synthesis):** Iteratively generates, type-checks, and refines Lean 4 proof tactics against the compiler until `sorry`-free verification is achieved.

## Contributing & Citation

Contributions, benchmark additions, and proof optimizations are welcome. Please open an issue or submit a pull request with verified Lean builds (`lake build` passing with zero errors).
