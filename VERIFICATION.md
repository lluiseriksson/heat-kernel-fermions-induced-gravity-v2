# Verification Record — ARR-2025-6D5NJKE4WT856RS8 (Version 2)

## 1. Standalone Lean 4.36.0 Formalization (Zero Mathlib)
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Source:** `lean/HeatKernelFermions.lean` + `lean/AuditAxioms.lean`
- **Compiler flags:** `-DwarningAsError=true`
- **Audited theorems:** `46` (5 exact rational-core lemmas + 41 domain theorems covering explicit 2D/4D $\mathbb{Z}[i]$ Clifford matrices and chiral traces, Lichnerowicz curvature shifts, mod-8 Bott periodicity, inductive Faulhaber/Newton $S^d$ $e_1$ and $e_2$ identities, Gilkey–Vassilevich $a_2(S^d)$ polynomial equality, $d=2,4$ Bernoulli identities, ghost/Proca/SUSY/MSSM exact arithmetic, UV-finite No-Go and Diophantine laws, and exact integer sign proofs for all three all-5-sum-rule witnesses).
- **Hygiene:** `0 sorry`, `0 warnings`, `0 native_decide`, axioms strictly within `[propext, Classical.choice, Quot.sound]`.

## 2. AST Zero-Float Exact Python/SymPy Suite
- **AST Zero-Float Audit:** `python src/ast_zero_float_audit.py` — 3 files (`src/ast_zero_float_audit.py`, `src/exact_verify.py`, `tests/test_exact_suite.py`), `0` floating-point literals, `0` float/complex calls, `0` numerical-float imports.
- **Exact Symbolic/Rational Suite:** `python src/exact_verify.py` — 6 suites passing identically, generating `data/exact_tables.json`.
- **Unit Tests:** `pytest -W error -v` — `8/8` passing with zero warnings.

## 3. Manuscript Presentation & Integrity
- **PDF Stamping & Branding:** Bold vertical Page-1 left-margin `AIRR.SCIENCE` stamp verified by `check_pdf_presentation.py` with `0` errors.
- **Canonical Citations:** All self-citations use canonical `https://airr.science/papers/<ARR_ID>/` URLs; `0` legacy-archive strings in repository or PDF text.
