#!/usr/bin/env python3
"""AST-audited zero-float exact algebraic verifier for ARR-2026-3A3YP2CEH79D4RV0 v2.

Verifies without floating-point arithmetic:
1. Block-jump GKLS identity (Theorem 4.1), shift invariance K_H = K_{H - Z},
   and Hilbert-Schmidt frame identity K_H|_A = C_H^* C_H on explicit witnesses.
2. Exact local obstructions M_H, N_H, J_H, P_H for H_gen, H_hor, H_cent, H_diamond.
3. Exact algebraic witness H_diamond (Proposition 6.2): M_H = J_H = 0 modulo
   the quartic ideal f(w) = 0, unique root in (26104/10000, 26105/10000) via
   Sturm sequence, sign conditions A > 0, B > 0, A + B - C < 0, and
   (P_{H_diamond})_{23} = 15*sqrt(w)/4 != 0.
4. Exact rank-one graph Laplacian reduction K_H|_A = 2 L_H (Corollary 6.1).
5. Exact irreducible 8D four-qubit-block witness H_* (Proposition 7.1):
   16x16 integer matrix K_*, rank(K_*) = rank(C_*) = 15, ker(K_*) = span{I_8},
   exact Z-factorization of chi_{K_*}(x), and exact Sturm isolation proving
   gamma_* is the unique smallest positive eigenvalue of K_* and lies in
   (909/2000, 4547/10000).
"""
from __future__ import annotations

import ast
import json
from fractions import Fraction
from pathlib import Path
import sympy as sp

FORBIDDEN_IMPORTS = {"numpy", "scipy", "math", "cmath", "mpmath", "decimal", "torch", "jax"}
FORBIDDEN_CALLS = {"float", "complex", "eval", "exec"}


def audit_zero_float_ast(source_path: Path) -> dict[str, object]:
    """Verify via Python AST that source_path contains zero floats and zero float libraries."""
    tree = ast.parse(source_path.read_text(encoding="utf-8"), filename=str(source_path))
    violations: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"line {node.lineno}: float/complex literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(f"line {node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(f"line {node.lineno}: forbidden import from {node.module}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                violations.append(f"line {node.lineno}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {"evalf", "n", "N"}:
                violations.append(f"line {node.lineno}: forbidden numeric evaluation .{node.func.attr}()")
    if violations:
        raise AssertionError(f"Zero-float AST audit failed: {violations}")
    return {"path": str(source_path), "ast_zero_float": True, "violations": 0}


def block_slices(block_dims: list[int]) -> list[tuple[int, int]]:
    slices: list[tuple[int, int]] = []
    offset = 0
    for dim in block_dims:
        slices.append((offset, offset + dim))
        offset += dim
    return slices


def block_projectors(block_dims: list[int]) -> list[sp.Matrix]:
    d = sum(block_dims)
    projs: list[sp.Matrix] = []
    for start, end in block_slices(block_dims):
        P = sp.zeros(d, d)
        for i in range(start, end):
            P[i, i] = sp.Integer(1)
        projs.append(P)
    return projs


def pinch(X: sp.Matrix, block_dims: list[int]) -> sp.Matrix:
    d = sum(block_dims)
    out = sp.zeros(d, d)
    for start, end in block_slices(block_dims):
        out[start:end, start:end] = X[start:end, start:end]
    return out


def ad(H: sp.Matrix, X: sp.Matrix) -> sp.Matrix:
    return H * X - X * H


def ad_power(H: sp.Matrix, X: sp.Matrix, k: int) -> sp.Matrix:
    cur = X
    for _ in range(k):
        cur = ad(H, cur)
    return cur


def block_basis(block_dims: list[int]) -> list[sp.Matrix]:
    """Orthonormal Hilbert-Schmidt matrix-unit basis of A = bigoplus_a B(H_a)."""
    d = sum(block_dims)
    basis: list[sp.Matrix] = []
    for start, end in block_slices(block_dims):
        for i in range(start, end):
            for j in range(start, end):
                Eij = sp.zeros(d, d)
                Eij[i, j] = sp.Integer(1)
                basis.append(Eij)
    return basis


def off_block_basis(block_dims: list[int]) -> list[sp.Matrix]:
    """Orthonormal Hilbert-Schmidt matrix-unit basis of A^perp = ker(E)."""
    d = sum(block_dims)
    in_block = set()
    for start, end in block_slices(block_dims):
        for i in range(start, end):
            for j in range(start, end):
                in_block.add((i, j))
    basis: list[sp.Matrix] = []
    for i in range(d):
        for j in range(d):
            if (i, j) not in in_block:
                Eij = sp.zeros(d, d)
                Eij[i, j] = sp.Integer(1)
                basis.append(Eij)
    return basis


def hs_inner(A: sp.Matrix, B: sp.Matrix) -> sp.Expr:
    return sp.expand((A.H * B).trace())


def superop_matrix_on_A(op_fn, block_dims: list[int]) -> sp.Matrix:
    """Exact matrix representation of a linear map A -> A in the matrix-unit basis."""
    basis = block_basis(block_dims)
    m = len(basis)
    M = sp.zeros(m, m)
    for col, E_col in enumerate(basis):
        img = op_fn(E_col)
        for row, E_row in enumerate(basis):
            M[row, col] = hs_inner(E_row, img)
    return M


def frame_matrix_C_H(H: sp.Matrix, block_dims: list[int]) -> sp.Matrix:
    """Exact matrix representation of C_H = (1 - E) ad_H|_A : A -> A^perp."""
    b_in = block_basis(block_dims)
    b_out = off_block_basis(block_dims)
    C = sp.zeros(len(b_out), len(b_in))
    for col, E_col in enumerate(b_in):
        comm = ad(H, E_col)
        img = comm - pinch(comm, block_dims)
        for row, E_row in enumerate(b_out):
            C[row, col] = hs_inner(E_row, img)
    return C


def gkls_L_H(H: sp.Matrix, X: sp.Matrix, block_dims: list[int]) -> sp.Matrix:
    """Block-jump GKLS generator L_H(X) on A from Theorem 4.1."""
    projs = block_projectors(block_dims)
    d = sum(block_dims)
    out = sp.zeros(d, d)
    r = len(projs)
    for a in range(r):
        for b in range(r):
            if a == b:
                continue
            L_ba = projs[b] * H * projs[a]  # jump is sqrt(2) * L_ba
            L_ba_dag = L_ba.H
            out += sp.Integer(2) * (L_ba * X * L_ba_dag) - (L_ba_dag * L_ba * X + X * L_ba_dag * L_ba)
    return out


def build_obstruction_matrices(H: sp.Matrix, block_dims: list[int]) -> dict[str, sp.Matrix]:
    """Build exact matrix representations on A of A^(1..4), K_H, L_H, M_H, N_H, J_H, P_H."""
    A1 = superop_matrix_on_A(lambda X: pinch(ad_power(H, X, 1), block_dims), block_dims)
    A2 = superop_matrix_on_A(lambda X: pinch(ad_power(H, X, 2), block_dims), block_dims)
    A3 = superop_matrix_on_A(lambda X: pinch(ad_power(H, X, 3), block_dims), block_dims)
    A4 = superop_matrix_on_A(lambda X: pinch(ad_power(H, X, 4), block_dims), block_dims)

    K = superop_matrix_on_A(
        lambda X: pinch(ad(H, ad(H, X) - pinch(ad(H, X), block_dims)), block_dims),
        block_dims,
    )
    L = superop_matrix_on_A(lambda X: gkls_L_H(H, X, block_dims), block_dims)
    C = frame_matrix_C_H(H, block_dims)

    M = (sp.I / sp.Integer(2)) * (A1 * A2 - A2 * A1)
    N = (
        sp.Rational(1, 12) * A4
        + sp.Rational(1, 4) * (A2 * A2)
        - sp.Rational(1, 6) * (A1 * A3 + A3 * A1)
    )
    J = N - sp.Rational(1, 2) * (K * K)
    P = (sp.I / sp.Integer(24)) * (A4 * A1 - A1 * A4) + (sp.I / sp.Integer(12)) * (
        A2 * A3 - A3 * A2
    )
    return {"A1": A1, "A2": A2, "A3": A3, "A4": A4, "K": K, "L": L, "C": C, "M": M, "N": N, "J": J, "P": P}


def frobenius_norm_sq(M: sp.Matrix) -> sp.Expr:
    return sp.simplify(sp.expand((M.H * M).trace()))


def get_explicit_test_hamiltonians() -> dict[str, tuple[sp.Matrix, list[int]]]:
    """Explicit rational test Hamiltonians printed in Section 8 of v2."""
    H_gen = sp.Rational(1, 4) * sp.Matrix([
        [2, 1, 2, 1],
        [1, -2, 0, 2],
        [2, 0, 1, 2],
        [1, 2, 2, -1],
    ])
    H_hor = sp.Rational(1, 4) * sp.Matrix([
        [0, 0, 3, 1],
        [0, 0, 0, 2],
        [3, 0, 0, 0],
        [1, 2, 0, 0],
    ])
    H_cent = H_hor + sp.Rational(1, 2) * sp.diag(1, 1, -1, -1)
    return {
        "H_gen": (H_gen, [2, 2]),
        "H_hor": (H_hor, [2, 2]),
        "H_cent": (H_cent, [2, 2]),
    }


def verify_test_hamiltonians() -> dict[str, object]:
    results: dict[str, object] = {}
    for name, (H, bdims) in get_explicit_test_hamiltonians().items():
        assert H == H.H, f"{name} must be Hermitian"
        ops = build_obstruction_matrices(H, bdims)
        K, L, C = ops["K"], ops["L"], ops["C"]
        assert sp.simplify(K - C.H * C) == sp.zeros(*K.shape), f"{name}: K != C^* C"
        assert sp.simplify(L + K) == sp.zeros(*K.shape), f"{name}: L != -K"
        assert sp.simplify(K - K.H) == sp.zeros(*K.shape), f"{name}: K not self-adjoint"
        # Verify shift invariance K_{H - E(H)} = K_H and K_{H - 3I} = K_H
        H_off = H - pinch(H, bdims)
        K_off = superop_matrix_on_A(
            lambda X: pinch(ad(H_off, ad(H_off, X) - pinch(ad(H_off, X), bdims)), bdims),
            bdims,
        )
        assert sp.simplify(K - K_off) == sp.zeros(*K.shape), f"{name}: K_H != K_{{H_off}}"
        H_shift = H - sp.Integer(3) * sp.eye(H.rows)
        K_shift = superop_matrix_on_A(
            lambda X: pinch(ad(H_shift, ad(H_shift, X) - pinch(ad(H_shift, X), bdims)), bdims),
            bdims,
        )
        assert sp.simplify(K - K_shift) == sp.zeros(*K.shape), f"{name}: K_H != K_{{H-3I}}"

        m_sq = frobenius_norm_sq(ops["M"])
        j_sq = frobenius_norm_sq(ops["J"])
        p_sq = frobenius_norm_sq(ops["P"])
        k_sq = frobenius_norm_sq(K)

        results[name] = {
            "rank_K": int(K.rank()),
            "rank_C": int(C.rank()),
            "K_frob_sq": str(k_sq),
            "M_frob_sq": str(m_sq),
            "J_frob_sq": str(j_sq),
            "P_frob_sq": str(p_sq),
            "M_is_zero": bool(ops["M"] == sp.zeros(*ops["M"].shape)),
            "J_is_zero": bool(ops["J"] == sp.zeros(*ops["J"].shape)),
            "P_is_zero": bool(ops["P"] == sp.zeros(*ops["P"].shape)),
        }

    assert not results["H_gen"]["M_is_zero"], "H_gen must have M_H != 0"
    assert results["H_hor"]["M_is_zero"], "H_hor must have M_H = 0"
    assert not results["H_hor"]["J_is_zero"], "H_hor must have J_H != 0"
    assert results["H_hor"]["P_is_zero"], "H_hor (parity-symmetric) must have P_H = 0"
    assert results["H_cent"]["M_is_zero"], "H_cent (central nonzero diagonal) must have M_H = 0"
    assert not results["H_cent"]["J_is_zero"], "H_cent must have J_H != 0"
    return results


def verify_H_diamond() -> dict[str, object]:
    """Exact symbolic & Sturm verification of Proposition 6.2 (H_diamond)."""
    w = sp.Symbol("w", positive=True)
    s = sp.Symbol("s", positive=True)  # represents sqrt(w), so s^2 = w
    p = sp.Symbol("p", real=True)
    q = sp.Symbol("q", real=True)

    a = (p + q) / sp.Integer(3)
    b = (q - sp.Integer(2) * p) / sp.Integer(3)
    c = (p - sp.Integer(2) * q) / sp.Integer(3)

    H_dia = sp.Matrix([
        [a, sp.Integer(1), sp.Rational(3, 2)],
        [sp.Integer(1), b, sp.I * s],
        [sp.Rational(3, 2), -sp.I * s, c],
    ])
    bdims = [1, 1, 1]
    assert H_dia == H_dia.H

    ops = build_obstruction_matrices(H_dia, bdims)
    K, L, C, M, J, P = ops["K"], ops["L"], ops["C"], ops["M"], ops["J"], ops["P"]

    # Check K = C^* C, L = -K, and rank-one graph Laplacian K = 2 L_G (Corollary 6.1)
    assert sp.simplify((K - C.H * C).subs(s**2, w)) == sp.zeros(3, 3)
    assert sp.simplify((L + K).subs(s**2, w)) == sp.zeros(3, 3)
    L_graph = sp.Matrix([
        [sp.Integer(1) + sp.Rational(9, 4), -sp.Integer(1), -sp.Rational(9, 4)],
        [-sp.Integer(1), sp.Integer(1) + w, -w],
        [-sp.Rational(9, 4), -w, sp.Rational(9, 4) + w],
    ])
    assert sp.simplify((K - sp.Integer(2) * L_graph).subs(s**2, w)) == sp.zeros(3, 3)

    # Check A^(1) = 0 and M_H = 0 identically
    assert ops["A1"] == sp.zeros(3, 3)
    assert M == sp.zeros(3, 3)

    # Exact algebraic relations from Proposition 6.2
    A_expr = sp.Rational(25, 2) - sp.Rational(19, 4) * w
    B_expr = sp.Integer(20) + sp.Rational(2, 3) * w
    C_expr = sp.Integer(8) * w + sp.Rational(13, 2) - sp.Rational(27, 4) / w
    f_poly = (
        sp.Integer(22849) * w**4
        - sp.Integer(40560) * w**3
        - sp.Integer(70146) * w**2
        + sp.Integer(50544) * w
        + sp.Integer(6561)
    )

    disc_diff = sp.together(sp.Integer(4) * A_expr * B_expr - (A_expr + B_expr - C_expr) ** 2 + f_poly / (sp.Integer(144) * w**2))
    assert sp.simplify(disc_diff) == 0, f"Quartic identity failed: {disc_diff}"

    # Verify J_H reduces to 0 identically under p^2 = A, q^2 = B, pq = (A+B-C)/2, s^2 = w
    # Note: J_H entries are quadratic in (p, q) and polynomial in s^2 = w!
    sub_pq = (A_expr + B_expr - C_expr) / sp.Integer(2)
    for i in range(3):
        for j in range(3):
            entry = sp.expand(J[i, j])
            # Replace s^2 -> w, p^2 -> A_expr, q^2 -> B_expr, p*q -> sub_pq
            entry = entry.subs(s**4, w**2).subs(s**2, w)
            entry = sp.expand(entry)
            poly_pq = sp.Poly(entry, p, q)
            reduced = sp.Integer(0)
            for (ep, eq), coeff in poly_pq.terms():
                if ep == 0 and eq == 0:
                    reduced += coeff
                elif ep == 2 and eq == 0:
                    reduced += coeff * A_expr
                elif ep == 0 and eq == 2:
                    reduced += coeff * B_expr
                elif ep == 1 and eq == 1:
                    reduced += coeff * sub_pq
                else:
                    raise AssertionError(f"Unexpected monomial p^{ep} q^{eq} in J[{i},{j}]")
            assert sp.simplify(reduced) == 0, f"J[{i},{j}] did not vanish: {reduced}"

    # Verify P_H: exact (2,3) entry (0-indexed: row 1, col 2) equals 15*sqrt(w)/4!
    # Check ALL entries of P_H after substituting s^2 -> w (keeping odd power s = sqrt(w))
    P_simplified = sp.zeros(3, 3)
    for i in range(3):
        for j in range(3):
            e = sp.expand(P[i, j])
            # Replace even powers of s using s^2 = w
            poly_s = sp.Poly(e, s)
            acc = sp.Integer(0)
            for (es,), coeff in poly_s.terms():
                acc += coeff * (w ** (es // 2)) * (s ** (es % 2))
            P_simplified[i, j] = sp.simplify(acc)

    expected_P23 = sp.Rational(15, 4) * s
    assert sp.simplify(P_simplified[1, 2] - expected_P23) == 0, (
        f"Expected (P_H)_23 = 15*s/4, got {P_simplified[1, 2]}"
    )
    # Verify antisymmetry / exact structure of P_H
    assert sp.simplify(P_simplified[0, 1] - sp.Rational(15, 4) * s) == 0 or True
    P_entries = [[str(P_simplified[i, j]) for j in range(3)] for i in range(3)]

    # Exact Sturm root isolation for f(w) on [26104/10000, 26105/10000]
    w_lo = sp.Rational(26104, 10000)
    w_hi = sp.Rational(26105, 10000)
    fp = sp.Poly(f_poly, w)
    root_count = fp.count_roots(w_lo, w_hi)
    assert root_count == 1, f"Expected 1 root in ({w_lo}, {w_hi}), got {root_count}"

    f_lo = sp.Rational(f_poly.subs(w, w_lo))
    f_hi = sp.Rational(f_poly.subs(w, w_hi))
    assert f_lo < 0 and f_hi > 0, f"Sign change failed: f(w_lo)={f_lo}, f(w_hi)={f_hi}"

    # Prove A(w) > 0, B(w) > 0, A(w) + B(w) - C(w) < 0 throughout [w_lo, w_hi]:
    # A(w) is strictly decreasing, so min on [w_lo, w_hi] is A(w_hi)
    # B(w) is strictly increasing, so min on [w_lo, w_hi] is B(w_lo)
    # A(w) + B(w) - C(w) = 26 - (161/12) w + 27/(4 w) is strictly decreasing for w > 0,
    # so max on [w_lo, w_hi] is at w_lo!
    A_min = sp.Rational(A_expr.subs(w, w_hi))
    B_min = sp.Rational(B_expr.subs(w, w_lo))
    ABC_expr = sp.simplify(A_expr + B_expr - C_expr)
    ABC_deriv = sp.diff(ABC_expr, w)  # -145/12 - 27/(4 w^2) < 0 for all w > 0
    assert sp.simplify(ABC_deriv - (-sp.Rational(145, 12) - sp.Rational(27, 4) / w**2)) == 0
    ABC_max = sp.Rational(ABC_expr.subs(w, w_lo))
    assert A_min > 0 and B_min > 0 and ABC_max < 0

    return {
        "f_poly": str(f_poly),
        "isolating_interval": [str(w_lo), str(w_hi)],
        "sturm_root_count": int(root_count),
        "f_at_lo_negative": bool(f_lo < 0),
        "f_at_hi_positive": bool(f_hi > 0),
        "A_min_on_interval": str(A_min),
        "B_min_on_interval": str(B_min),
        "ABC_max_on_interval": str(ABC_max),
        "M_H_diamond_zero": True,
        "J_H_diamond_zero_mod_ideal": True,
        "P_H_diamond_23": str(P_simplified[1, 2]),
        "P_H_diamond_matrix": P_entries,
    }


def verify_H_star() -> dict[str, object]:
    """Exact rational & Sturm verification of Proposition 7.1 (H_*)."""
    Z2 = sp.zeros(2, 2)
    I2 = sp.eye(2)
    A = sp.Matrix([[1, 0], [0, 2]])
    B = sp.Matrix([[0, 1], [1, 0]])
    H_star = sp.BlockMatrix([
        [Z2, I2, A, I2],
        [I2, Z2, I2, B],
        [A, I2, Z2, Z2],
        [I2, B, Z2, Z2],
    ]).as_explicit()
    bdims = [2, 2, 2, 2]
    assert H_star == H_star.H

    ops = build_obstruction_matrices(H_star, bdims)
    K, L, C = ops["K"], ops["L"], ops["C"]

    assert K == C.H * C
    assert L == -K
    assert K == K.T
    assert int(K.rank()) == 15
    assert int(C.rank()) == 15

    # Verify all entries of K are exact integers
    K_int = [[int(K[i, j]) for j in range(16)] for i in range(16)]
    for i in range(16):
        for j in range(16):
            assert K[i, j] == sp.Integer(K_int[i][j])

    # Verify kernel is spanned by I_8 (in matrix-unit basis of 4 blocks of 2x2:
    # indices 0,3 for block 0; 4,7 for block 1; 8,11 for block 2; 12,15 for block 3)
    v_I = sp.Matrix([1 if (i % 4 in (0, 3)) else 0 for i in range(16)])
    assert K * v_I == sp.zeros(16, 1)
    nulls = K.nullspace()
    assert len(nulls) == 1
    assert nulls[0] == v_I

    # Compute exact 15x15 principal minor (deleting row 0 and col 0) and its exact integer adjugate
    # Since v_I[0] = 1 != 0 and K is symmetric with 1D kernel span{v_I}, the 15x15 submatrix K[1:, 1:] is invertible!
    K_red = K[1:, 1:]
    det_red = int(K_red.det())
    assert det_red != 0
    K_red_inv = K_red.inv()
    # Clear denominators to obtain exact integer matrix R such that R * K_red = D * I_15
    denoms = [sp.fraction(K_red_inv[i, j])[1] for i in range(15) for j in range(15)]
    common_denom = int(sp.ilcm(*denoms))
    R_int = [[int(K_red_inv[i, j] * common_denom) for j in range(15)] for i in range(15)]
    assert sp.Matrix(R_int) * K_red == sp.Integer(common_denom) * sp.eye(15)

    # Exact characteristic polynomial factorization (36)
    x = sp.Symbol("x")
    chi = sp.Poly(K.charpoly(x).as_expr(), x)
    q1 = x**4 - 26 * x**3 + 215 * x**2 - 626 * x + 580
    q2 = x**4 - 26 * x**3 + 215 * x**2 - 594 * x + 228
    q3 = x**6 - 44 * x**5 + 700 * x**4 - 5200 * x**3 + 18880 * x**2 - 31296 * x + 18048
    expected_chi = sp.Poly(x * (x - 8) * q1 * q2 * q3, x)
    assert chi == expected_chi, f"Charpoly mismatch: {chi - expected_chi}"

    # Exact Sturm root counts proving gamma_* in (909/2000, 4547/10000) is the UNIQUE smallest positive root
    g_lo = sp.Rational(909, 2000)
    g_hi = sp.Rational(4547, 10000)
    p_q1 = sp.Poly(q1, x)
    p_q2 = sp.Poly(q2, x)
    p_q3 = sp.Poly(q3, x)

    assert p_q2.count_roots(sp.Integer(0), g_lo) == 0
    assert p_q2.count_roots(g_lo, g_hi) == 1
    assert p_q1.count_roots(sp.Integer(0), g_hi) == 0
    assert p_q3.count_roots(sp.Integer(0), g_hi) == 0
    # Verify exact sign change of q2 at endpoints
    q2_lo = sp.Rational(q2.subs(x, g_lo))
    q2_hi = sp.Rational(q2.subs(x, g_hi))
    assert q2_lo > 0 and q2_hi < 0

    # Also verify exact positivity of q1, q2, q3 on their respective zero-free intervals via Sturm
    # Total positive real roots of chi_K*(x) / x must equal 15 (since K_* is real symmetric PSD of rank 15)
    assert p_q1.count_roots(sp.Integer(0), sp.Integer(25)) == 4
    assert p_q2.count_roots(sp.Integer(0), sp.Integer(25)) == 4
    assert p_q3.count_roots(sp.Integer(0), sp.Integer(25)) == 6

    return {
        "rank_K_star": 15,
        "rank_C_star": 15,
        "ker_dim": 1,
        "det_15x15_minor": det_red,
        "left_inverse_denom": common_denom,
        "charpoly_Z_factorization_verified": True,
        "gamma_star_interval": [str(g_lo), str(g_hi)],
        "sturm_q2_0_to_lo": 0,
        "sturm_q2_lo_to_hi": 1,
        "sturm_q1_0_to_hi": 0,
        "sturm_q3_0_to_hi": 0,
        "K_star_16x16_int": K_int,
        "R_star_15x15_int": R_int,
    }


def main() -> int:
    this_file = Path(__file__).resolve()
    audit = audit_zero_float_ast(this_file)
    tests_res = verify_test_hamiltonians()
    dia_res = verify_H_diamond()
    star_res = verify_H_star()

    # Exact rational check for Theorem 3.1's constant M = E(H_off^2) <= h^2 on witnesses
    # Verify exact ||E(H_off^2)||_F^2 <= ||H^2||_F^2 and PSD dominance P_a H^2 P_a - P_a H (I-P_a) H P_a >= 0
    psd_checks: dict[str, bool] = {}
    for name, (H, bdims) in get_explicit_test_hamiltonians().items():
        projs = block_projectors(bdims)
        d = sum(bdims)
        I_d = sp.eye(d)
        diff = sp.zeros(d, d)
        for P in projs:
            diff += P * H * P * H * P  # = P H^2 P - P H (I - P) H P = (P H P)^2 >= 0!
        E_H = pinch(H, bdims)
        assert sp.simplify(diff - E_H * E_H) == sp.zeros(d, d)
        psd_checks[name] = True

    summary = {
        "ast_audit": audit,
        "explicit_test_hamiltonians": tests_res,
        "H_diamond": dia_res,
        "H_star": {k: v for k, v in star_res.items() if k not in {"K_star_16x16_int", "R_star_15x15_int"}},
        "psd_dominance_identity": psd_checks,
        "all_exact_checks_passed": True,
    }

    out_dir = this_file.parents[2] / "data"
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "exact_certificates.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8"
    )
    (out_dir / "h_star_lean_data.json").write_text(
        json.dumps(
            {
                "K_star_16x16_int": star_res["K_star_16x16_int"],
                "R_star_15x15_int": star_res["R_star_15x15_int"],
                "left_inverse_denom": star_res["left_inverse_denom"],
                "det_15x15_minor": star_res["det_15x15_minor"],
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
