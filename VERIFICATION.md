# Independent Verification Guide (`ARR-2026-3A3YP2CEH79D4RV0` v2)

All formal theorems and exact algebraic certificates can be reproduced independently with zero external Lean dependencies (zero Mathlib) and zero floating-point arithmetic in the exact verifier.

## 1. Lean 4.36.0 Formalization (40 Kernel-Checked Theorems)

Requires Lean `v4.36.0` (e.g., via `elan` with toolchain `leanprover/lean4:v4.36.0`):

```bash
cd src/lean
lean --version
lean -DwarningAsError=true -o BlockDiffusionCore.olean BlockDiffusionCore.lean
LEAN_PATH=. lean -DwarningAsError=true -o WitnessHDiamond.olean WitnessHDiamond.lean
LEAN_PATH=. lean -DwarningAsError=true -o WitnessHStar.olean WitnessHStar.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
```

`AuditAxioms.lean` prints `#print axioms` for all 40 theorems across `BlockDiffusion`, `WitnessHDiamond`, and `WitnessHStar`. Every theorem depends strictly on standard Lean core axioms (`propext`, `Quot.sound`, `Classical.choice`) with zero `sorryAx`, zero `Lean.ofReduceBool`/`Lean.trustCompiler` (`native_decide`), and zero custom axioms.

## 2. AST-Audited Zero-Float SymPy Verifier and Pytest Suite

Requires Python 3.12+ with `sympy` and `pytest`:

```bash
python3 src/python/verify_noncommuting_v2.py
PYTHONPATH=src/python pytest -W error -v src/python/test_noncommuting_v2.py
```

`test_ast_zero_float_audit` parses `src/python/verify_noncommuting_v2.py` with Python's `ast` module and asserts zero float/complex literals and zero imports of `numpy`, `scipy`, `math`, `cmath`, `mpmath`, `decimal`, `torch`, or `jax`.

## 3. Numerical Benchmarks, Primal--Dual Diamond-Norm SDP, and Figures

Requires `numpy`, `scipy`, and `matplotlib`:

```bash
python3 src/python/generate_figures_and_sdp.py
```

This regenerates `data/numerical_benchmarks.json` and the vector PDF/PNG figures in `figures/`.
