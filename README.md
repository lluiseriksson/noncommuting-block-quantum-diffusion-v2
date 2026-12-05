# Noncommuting Block Measurements Generate Quantum Diffusion (v2)

Companion formalization, AST-audited zero-float symbolic verifier, numerical primal--dual Watrous half-diamond-norm SDP brackets, and LaTeX manuscript source for:

**Lluis Eriksson** (Independent Researcher, Östersund, Sweden · `editor@airr.science`),
*Noncommuting Block Measurements Generate Quantum Diffusion: A Three-Obstruction Convergence Hierarchy, a Noncommutative Connectivity Gap, and Exact Algebraic Architectures*,
**AIRR.SCIENCE Record:** [`ARR-2026-3A3YP2CEH79D4RV0`](https://airr.science/papers/ARR-2026-3A3YP2CEH79D4RV0/) (Version 2, 5 December 2026).

## Main Results Verified in This Repository

1. **Block-Jump GKLS Generator & Exact Frame Structure:** For block pinching $E(X)=\sum_{a=1}^r P_a X P_a$ onto $\mathcal{A}=\bigoplus_{a=1}^r B(\mathcal{H}_a)$ and one-cycle channel $\Phi_\tau = E \circ E_\tau \circ E$, the diffusive limit $\Phi_{\sqrt{t/n}}^n \to e^{-tK_H}E$ is governed by $K_H = E\operatorname{ad}_H(1-E)\operatorname{ad}_H E = C_H^* C_H$ with explicit block-jump Lindblad operators $L_{ba}=\sqrt{2}\,P_b H P_a$ ($b\neq a$), shift invariance $K_H = K_{H-Z}$ ($Z\in\mathcal{A}$), and rigorous diamond-norm bound $\|K_H\|_\diamond \le 4\|E(H_{\mathrm{off}}^2)\| \le 4\|H\|^2$.
2. **Three-Obstruction Convergence Hierarchy & Algebraic Witness $H_\diamond$:** Exact local obstructions $M_H$ ($n^{-1/2}$), $J_H$ ($n^{-1}$), and $P_H$ ($n^{-3/2}$) on $\mathcal{L}(\mathcal{A})$, with attainment of the third branch ($M_{H_\diamond}=J_{H_\diamond}=0$, $(P_{H_\diamond})_{23}=15\sqrt{w}/4\neq 0$) proved symbolically and formally in Lean 4 over the quartic ideal $f(w)=0$.
3. **Noncommutative Connectivity Gap & 8D Irreducible Architecture $H_*$:** The gap $\gamma_H = \sigma_+(C_H)^2$ is the exact asymptotic diamond-norm mixing rate on primitive architectures, reduces to $2\lambda_2(L_H)$ on rank-one blocks, and is certified for the rational 8D four-qubit-block witness $H_*$ with exact $\mathbb{Z}$-factorization of $\chi_{K_*}(x)$ and isolating bracket $\gamma_* \in (909/2000, 4547/10000)$.

## Repository Layout

- `paper.tex`, `references.bib`, `paper.pdf`: Version 2 manuscript source and compiled PDF.
- `src/lean/`: Standalone zero-Mathlib Lean 4.36.0 formalization (40 kernel-checked theorems across `BlockDiffusionCore.lean`, `WitnessHDiamond.lean`, `WitnessHStar.lean`, and `AuditAxioms.lean`).
- `src/python/verify_noncommuting_v2.py`: AST-audited zero-float SymPy certificate generator.
- `src/python/test_noncommuting_v2.py`: Pytest suite checking AST zero-float compliance and all exact certificates.
- `src/python/generate_figures_and_sdp.py`: Numerical convergence benchmarks, primal--dual Watrous diamond-norm SDP certificates, and vector PDF figures.
- `data/`: Machine-readable exact certificates (`exact_certificates.json`, `h_star_lean_data.json`) and numerical benchmarks (`numerical_benchmarks.json`).
- `figures/`: Vector PDF and PNG figures embedded in `paper.pdf`.

## Quick Verification

See [`VERIFICATION.md`](VERIFICATION.md) for exact commands to reproduce the Lean 4.36.0 kernel check, AST-audited zero-float SymPy tests, and SDP benchmarks.

## License

- Code and Lean 4 formalization: [MIT License](LICENSE).
- Manuscript (`paper.tex`, `paper.pdf`): CC-BY-4.0.
- Data artifacts (`data/`): CC0-1.0.
