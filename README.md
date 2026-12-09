# Heat Kernel, Fermions, and the Sign of Induced Gravity (Version 2)

**Canonical AIRR.SCIENCE Record:** [`ARR-2025-6D5NJKE4WT856RS8`](https://airr.science/papers/ARR-2025-6D5NJKE4WT856RS8/) (Version 2)  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden · `editor@airr.science`)  
**License:** MIT (manuscript, code, Lean 4 proofs, and data)

## Overview

This repository contains the complete, self-contained Version 2 upgrade of `ARR-2025-6D5NJKE4WT856RS8`. It develops a standalone fermionic, spectral, supersymmetric, and UV-finite induced-gravity theorem package complementary to the bosonic/gauge/regulator study in [`ARR-2025-2SZN7M8RMR9D18W8`](https://airr.science/papers/ARR-2025-2SZN7M8RMR9D18W8/):

1. **Twisted Clifford–Lichnerowicz–Bochner, Chiral Weyl, and Mod-8 Euclidean Majorana Classification** (Section 2): Explicit Clifford contraction and $\mathrm{Spin}^c$ invariance of $a_1$, exact chiral $a_1(P_+)=a_1(P_-)$ equality for all even $d \ge 4$ contrasted with the $d=2$ Atiyah–Singer jump $\mathrm{tr}(\gamma_*\gamma^{01})=2i\neq 0$, and mod-8 Bott classification explaining the $d=4$ Osterwalder–Schrader Pfaffian prescription.
2. **Arbitrary-Dimension $S^d$ Dirac Spectral Tower** (Section 3): Closed-form elementary-symmetric factorization of the Camporesi–Higuchi Dirac multiplicity for all $d \ge 2$, universal $(d-2)$ cancellation giving $a_1(S^d)/\mathrm{rk}(S) = -d(d-1)/12$, **Odd-Sphere Termination** ($a_k(S^{2m+1}) = 0$ for all $k \ge m+1$) contrasted with the non-terminating **Even-Sphere Bernoulli Tower**, and the exact universal identity $a_2(S^d)/\mathrm{rk}(S) = d(d-1)(d-3)(5d+2)/1440$.
3. **IR-Regularized Massive Induced Gravity, Ghost Disambiguation, and Feynman–Stueckelberg Proca Spin-1** (Section 4): Resolves Version 1's ghost trace sign notation, proves $A_1^{(\mathrm{eff})}(\mathrm{Proca}) = -1/2$ on arbitrary closed 4-manifolds without Einstein restrictions, and establishes the exact sign inversion between $O(\Lambda^2)$ and $O(m^2\ln(\Lambda^2/m^2))$ (and dimensional-regularization) induced gravity.
4. **Supersymmetric Multiplet Ledger and MSSM Sign Dichotomy** (Section 5): Exact $A_1^{(\mathrm{eff})}$ for $\mathcal{N}=1,2,4$ multiplets (including the massive $\mathcal{N}=1$ vector multiplet $-\xi$), the $\xi \ge 1/4$ SUSY negative-gravity wall, and exact MSSM critical couplings $\xi_{\mathrm{crit}}=37/196$ ($N_C=49$) and $5/26$ ($N_C=52$).
5. **UV-Finite Sakharov–Frolov–Fursaev Induced Gravity** (Section 6): No-Go theorem for minimal scalars with unbroken massless gauge symmetry, Karamata–Jensen strict convexity sign theorem for $\sum A_1 m^2 \ln m^2$, equal-mean collapse and $\delta_S^2 + 3\delta_V^2 = 4\delta_F^2$ Diophantine law for softly broken massive $\mathcal{N}=1$ vector multiplets, and three exact integer-certified all-5-sum-rule witnesses (minimal-scalar positive $2^{28}\cdot 3^{15}\cdot 7^7 > 5^{30}$, minimal-scalar negative $17^{34} < 2^{12}\cdot 3^{90}$, and Frolov–Fursaev skewness-driven positive $11^{44} > 3^9\cdot 5^{20}\cdot 19^{19}$).

## Reproduction

```bash
# 1. Standalone zero-Mathlib Lean 4.36.0 build & axiom audit (46 audited theorems)
cd lean
lean -DwarningAsError=true -o HeatKernelFermions.olean HeatKernelFermions.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean

# 2. AST zero-float audit, exact SymPy verifier (6 suites), and pytest -W error (8 tests)
cd ..
python src/ast_zero_float_audit.py
python src/exact_verify.py
pytest -W error -v
```
