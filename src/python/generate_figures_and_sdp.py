#!/usr/bin/env python3
"""Deterministic numerical convergence benchmarks, certified primal-dual Watrous
diamond-norm SDP certificates, and publication-grade vector PDF figures for
ARR-2026-3A3YP2CEH79D4RV0 v2.

All Hamiltonians are explicit matrices printed in the manuscript (Section 6-8).
"""
from __future__ import annotations

import json
from pathlib import Path
import numpy as np
from scipy.linalg import expm, eigh, svdvals
from scipy.optimize import minimize
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch


def block_slices(block_dims: list[int]) -> list[tuple[int, int]]:
    out = []
    off = 0
    for b in block_dims:
        out.append((off, off + b))
        off += b
    return out


def pinch_mat(X: np.ndarray, block_dims: list[int]) -> np.ndarray:
    Y = np.zeros_like(X, dtype=np.complex128)
    for a, b in block_slices(block_dims):
        Y[a:b, a:b] = X[a:b, a:b]
    return Y


def pinch_superop(block_dims: list[int]) -> np.ndarray:
    """Column-major superoperator matrix E on B(H) (vec in Fortran/column-major order)."""
    d = sum(block_dims)
    E = np.zeros((d * d, d * d), dtype=np.complex128)
    for i in range(d):
        for j in range(d):
            X = np.zeros((d, d), dtype=np.complex128)
            X[i, j] = 1.0
            Y = pinch_mat(X, block_dims)
            E[:, i + d * j] = Y.reshape(-1, order="F")
    return E


def ad_superop(H: np.ndarray) -> np.ndarray:
    """Column-major superoperator ad_H(X) = H X - X H: vec(HX - XH) = (I otimes H - H^T otimes I) vec(X)."""
    d = H.shape[0]
    I = np.eye(d, dtype=np.complex128)
    return np.kron(I, H) - np.kron(H.T, I)


def phi_tau_superop(H: np.ndarray, E: np.ndarray, tau: float) -> np.ndarray:
    """Column-major superoperator Phi_tau = E Ad_{e^{-i tau H}} E Ad_{e^{+i tau H}} E."""
    U = expm(-1j * tau * H)
    AdU = np.kron(U.conj(), U)
    AdUdag = np.kron(U.T, U.conj().T)
    return E @ AdU @ E @ AdUdag @ E


def build_superops(H: np.ndarray, block_dims: list[int]) -> dict[str, np.ndarray]:
    E = pinch_superop(block_dims)
    I = np.eye(E.shape[0], dtype=np.complex128)
    D = ad_superop(H)
    A1 = E @ D @ E
    A2 = E @ (D @ D) @ E
    A3 = E @ (D @ D @ D) @ E
    A4 = E @ (D @ D @ D @ D) @ E
    K = E @ D @ (I - E) @ D @ E
    M = 0.5j * (A1 @ A2 - A2 @ A1)
    N = (1.0 / 12.0) * A4 + 0.25 * (A2 @ A2) - (1.0 / 6.0) * (A1 @ A3 + A3 @ A1)
    J = N - 0.5 * (K @ K)
    P = (1j / 24.0) * (A4 @ A1 - A1 @ A4) + (1j / 12.0) * (A2 @ A3 - A3 @ A2)
    return {"E": E, "D": D, "K": K, "M": M, "N": N, "J": J, "P": P}


def integral_transform(K: np.ndarray, T: np.ndarray, E: np.ndarray, t: float, power: float) -> np.ndarray:
    """Exact spectral evaluation of t^power * int_0^1 e^{-(1-s)t K} T e^{-s t K} E ds."""
    # K is Hermitian PSD on B(H)
    evals, evecs = eigh(0.5 * (K + K.conj().T))
    evals = np.maximum(evals, 0.0)
    T_eig = evecs.conj().T @ T @ evecs
    diff = evals[:, None] - evals[None, :]
    # f_ij(t) = int_0^1 exp(-(1-s) t l_i - s t l_j) ds
    #         = exp(-t l_i) * (exp(t (l_i - l_j)) - 1) / (t (l_i - l_j))
    F = np.zeros_like(diff, dtype=np.float64)
    small = np.abs(t * diff) < 1e-8
    # Midpoint Taylor when l_i ~ l_j: exp(-t*(l_i+l_j)/2) * (1 + (t*diff)^2 / 24)
    mid = 0.5 * t * (evals[:, None] + evals[None, :])
    F[small] = np.exp(-mid[small]) * (1.0 + (t * diff[small]) ** 2 / 24.0)
    ns = ~small
    ei = np.broadcast_to(evals[:, None], diff.shape)
    ej = np.broadcast_to(evals[None, :], diff.shape)
    F[ns] = (np.exp(-t * ej[ns]) - np.exp(-t * ei[ns])) / (t * diff[ns])
    res = evecs @ (F * T_eig) @ evecs.conj().T
    return (t**power) * (res @ E)


def op_norm_2to2(M: np.ndarray) -> float:
    return float(svdvals(M)[0])


def choi_from_superop(S: np.ndarray, d: int) -> np.ndarray:
    """Choi matrix J(S) = sum_{i,j} S(|i><j|) otimes |i><j| in B(H_out otimes H_in)."""
    J = np.zeros((d * d, d * d), dtype=np.complex128)
    for i in range(d):
        for j in range(d):
            eij = np.zeros((d, d), dtype=np.complex128)
            eij[i, j] = 1.0
            out = (S @ eij.reshape(-1, order="F")).reshape((d, d), order="F")
            # Place out in block (out, in): J = sum out otimes |i><j|
            J += np.kron(out, eij)
    return 0.5 * (J + J.conj().T)


def partial_trace_out(Z: np.ndarray, d: int) -> np.ndarray:
    """Tr_1(Z) over H_out where Z acts on H_out otimes H_in."""
    Z4 = Z.reshape(d, d, d, d)
    return np.einsum("aiaj->ij", Z4)


def certified_half_diamond_norm(S_diff: np.ndarray, d: int) -> dict[str, float]:
    """Certified two-sided primal-dual Watrous SDP bound for (1/2)||S_diff||_diamond
    where S_diff = Phi_1 - Phi_2 is Hermiticity-preserving and trace-annihilating.
    """
    J = choi_from_superop(S_diff, d)

    def unpack_rho(theta: np.ndarray) -> np.ndarray:
        n = d * d
        A = theta[:n].reshape(d, d) + 1j * theta[n:].reshape(d, d)
        M = A.conj().T @ A
        M = M / np.trace(M).real
        return 0.5 * (M + M.conj().T)

    def primal_val(rho: np.ndarray) -> float:
        w, v = eigh(rho)
        w = np.maximum(w, 0.0)
        sq = v @ np.diag(np.sqrt(w)) @ v.conj().T
        K = np.kron(np.eye(d), sq)
        Y = K @ J @ K
        Y = 0.5 * (Y + Y.conj().T)
        ev = eigh(Y, eigvals_only=True)
        return float(np.sum(np.maximum(ev, 0.0)))

    def dual_val(sigma: np.ndarray) -> float:
        w, v = eigh(sigma)
        w = np.maximum(w, 1e-13)
        sq = v @ np.diag(np.sqrt(w)) @ v.conj().T
        isq = v @ np.diag(1.0 / np.sqrt(w)) @ v.conj().T
        K = np.kron(np.eye(d), sq)
        Ki = np.kron(np.eye(d), isq)
        Y = K @ J @ K
        Y = 0.5 * (Y + Y.conj().T)
        ev, U = eigh(Y)
        Y_pos = U @ np.diag(np.maximum(ev, 0.0)) @ U.conj().T
        Z = Ki @ Y_pos @ Ki
        Z = 0.5 * (Z + Z.conj().T)
        # Verify strict dual feasibility: min eig(Z) >= -1e-13 and min eig(Z - J) >= -1e-13
        # Add exact positive shift eps*I if numerical roundoff makes min eig slightly negative
        min_z = float(eigh(Z, eigvals_only=True)[0])
        min_zj = float(eigh(Z - J, eigvals_only=True)[0])
        shift = max(0.0, -min_z, -min_zj)
        if shift > 0.0:
            Z = Z + (shift + 1e-15) * np.eye(d * d)
        tr1 = partial_trace_out(Z, d)
        tr1 = 0.5 * (tr1 + tr1.conj().T)
        return float(eigh(tr1, eigvals_only=True)[-1])

    # Fixed-point / mirror-style alternating refinement + L-BFGS on dual
    rng = np.random.default_rng(20261205)
    best_primal = 0.0
    best_rho = np.eye(d, dtype=np.complex128) / d

    # Start from maximally mixed state plus deterministic seeds
    starts = [np.eye(d, dtype=np.complex128) / d]
    for _ in range(4):
        A = rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d))
        R = A.conj().T @ A
        starts.append(R / np.trace(R).real)

    for rho0 in starts:
        # Power/fixed-point style ascent: rho_{k+1} proportional to Tr_1( (I otimes sqrt(rho))^+ ... )
        # Actually use L-BFGS-B on primal directly (smooth near optimum) + fixed-point iteration
        w0, v0 = eigh(rho0)
        sq0 = v0 @ np.diag(np.sqrt(np.maximum(w0, 1e-12))) @ v0.conj().T
        th0 = np.concatenate([sq0.real.ravel(), sq0.imag.ravel()])
        res = minimize(lambda th: -primal_val(unpack_rho(th)), th0, method="BFGS", options={"gtol": 1e-11, "maxiter": 400})
        rho_opt = unpack_rho(res.x)
        pv = primal_val(rho_opt)
        if pv > best_primal:
            best_primal = pv
            best_rho = rho_opt

    # Now optimize dual over sigma > 0 starting from best_rho + 1e-6 I
    best_dual = dual_val(best_rho + 1e-7 * np.eye(d))
    for reg in (1e-6, 1e-8, 1e-10):
        best_dual = min(best_dual, dual_val(best_rho + reg * np.eye(d)))

    # Refine sigma via Powell/Nelder-Mead/BFGS on Cholesky factor of sigma
    w_r, v_r = eigh(best_rho + 1e-5 * np.eye(d))
    sq_r = v_r @ np.diag(np.sqrt(w_r)) @ v_r.conj().T
    th_s = np.concatenate([sq_r.real.ravel(), sq_r.imag.ravel()])
    res_d = minimize(
        lambda th: dual_val(unpack_rho(th) + 1e-10 * np.eye(d)),
        th_s,
        method="BFGS",
        options={"gtol": 1e-10, "maxiter": 400},
    )
    sigma_opt = unpack_rho(res_d.x) + 1e-10 * np.eye(d)
    best_dual = min(best_dual, dual_val(sigma_opt))

    # Also test primal at sigma_opt
    pv_s = primal_val(unpack_rho(res_d.x))
    best_primal = max(best_primal, pv_s)

    return {
        "primal_lower": best_primal,
        "dual_upper": best_dual,
        "duality_gap": best_dual - best_primal,
        "midpoint": 0.5 * (best_primal + best_dual),
    }


def fit_loglog_slope(xs: np.ndarray, ys: np.ndarray) -> float:
    return float(np.polyfit(np.log(xs), np.log(ys), 1)[0])


def solve_w_diamond() -> float:
    # Unique root of 22849 w^4 - 40560 w^3 - 70146 w^2 + 50544 w + 6561 = 0 in (2.6104, 2.6105)
    lo, hi = 2.6104, 2.6105
    f = lambda w: 22849 * w**4 - 40560 * w**3 - 70146 * w**2 + 50544 * w + 6561
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if f(mid) < 0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def make_H_diamond() -> np.ndarray:
    w = solve_w_diamond()
    p = np.sqrt(25.0 / 2.0 - 19.0 / 4.0 * w)
    q = -np.sqrt(20.0 + 2.0 / 3.0 * w)
    a = (p + q) / 3.0
    b = (q - 2.0 * p) / 3.0
    c = (p - 2.0 * q) / 3.0
    return np.array(
        [
            [a, 1.0, 1.5],
            [1.0, b, 1j * np.sqrt(w)],
            [1.5, -1j * np.sqrt(w), c],
        ],
        dtype=np.complex128,
    )


def make_H_star() -> np.ndarray:
    Z2 = np.zeros((2, 2))
    I2 = np.eye(2)
    A = np.diag([1.0, 2.0])
    B = np.array([[0.0, 1.0], [1.0, 0.0]])
    return np.block([
        [Z2, I2, A, I2],
        [I2, Z2, I2, B],
        [A, I2, Z2, Z2],
        [I2, B, Z2, Z2],
    ]).astype(np.complex128)


def main() -> int:
    root = Path(__file__).resolve().parents[2]
    fig_dir = root / "figures"
    data_dir = root / "data"
    fig_dir.mkdir(parents=True, exist_ok=True)
    data_dir.mkdir(parents=True, exist_ok=True)

    # Explicit rational test Hamiltonians printed in Section 8
    H_gen = 0.25 * np.array(
        [
            [2, 1, 2, 1],
            [1, -2, 0, 2],
            [2, 0, 1, 2],
            [1, 2, 2, -1],
        ],
        dtype=np.complex128,
    )
    H_hor = 0.25 * np.array(
        [
            [0, 0, 3, 1],
            [0, 0, 0, 2],
            [3, 0, 0, 0],
            [1, 2, 0, 0],
        ],
        dtype=np.complex128,
    )
    H_cent = H_hor + 0.5 * np.diag([1.0, 1.0, -1.0, -1.0])
    H_dia = make_H_diamond()
    H_star = make_H_star()

    ops_gen = build_superops(H_gen, [2, 2])
    ops_hor = build_superops(H_hor, [2, 2])
    ops_cent = build_superops(H_cent, [2, 2])
    ops_dia = build_superops(H_dia, [1, 1, 1])

    # 1. Local Taylor remainder tests
    taus = np.array([2e-3, 4e-3, 8e-3, 1.6e-2, 3.2e-2])
    loc_gen, loc_gen_sub, loc_hor, loc_cent, loc_dia = [], [], [], [], []
    for tau in taus:
        Pg = phi_tau_superop(H_gen, ops_gen["E"], tau)
        Ph = phi_tau_superop(H_hor, ops_hor["E"], tau)
        Pc = phi_tau_superop(H_cent, ops_cent["E"], tau)
        Pd = phi_tau_superop(H_dia, ops_dia["E"], tau)
        loc_gen.append(op_norm_2to2(Pg - (ops_gen["E"] - tau**2 * ops_gen["K"])))
        loc_gen_sub.append(op_norm_2to2(Pg - (ops_gen["E"] - tau**2 * ops_gen["K"] + tau**3 * ops_gen["M"])))
        loc_hor.append(op_norm_2to2(Ph - (ops_hor["E"] - tau**2 * ops_hor["K"])))
        loc_cent.append(op_norm_2to2(Pc - (ops_cent["E"] - tau**2 * ops_cent["K"])))
        loc_dia.append(op_norm_2to2(Pd - (ops_dia["E"] - tau**2 * ops_dia["K"])))
    loc_gen = np.array(loc_gen)
    loc_gen_sub = np.array(loc_gen_sub)
    loc_hor = np.array(loc_hor)
    loc_cent = np.array(loc_cent)
    loc_dia = np.array(loc_dia)

    # 2. Product convergence tests for all three branches
    t_two = 0.4
    ns_two = np.array([64, 128, 256, 512, 1024, 2048])
    lim_gen = expm(-t_two * ops_gen["K"]) @ ops_gen["E"]
    lim_hor = expm(-t_two * ops_hor["K"]) @ ops_hor["E"]
    lim_cent = expm(-t_two * ops_cent["K"]) @ ops_cent["E"]
    Gt_gen = integral_transform(ops_gen["K"], ops_gen["M"], ops_gen["E"], t_two, 1.5)
    Ft_hor = integral_transform(ops_hor["K"], ops_hor["J"], ops_hor["E"], t_two, 2.0)
    Ft_cent = integral_transform(ops_cent["K"], ops_cent["J"], ops_cent["E"], t_two, 2.0)

    prod_gen, res_gen, orient_gen = [], [], []
    prod_hor, res_hor = [], []
    prod_cent, res_cent, orient_cent = [], [], []
    for n in ns_two:
        tau = np.sqrt(t_two / n)
        Pg_p = np.linalg.matrix_power(phi_tau_superop(H_gen, ops_gen["E"], tau), int(n))
        Pg_m = np.linalg.matrix_power(phi_tau_superop(H_gen, ops_gen["E"], -tau), int(n))
        prod_gen.append(op_norm_2to2(Pg_p - lim_gen))
        res_gen.append(op_norm_2to2(np.sqrt(n) * (Pg_p - lim_gen) - Gt_gen))
        orient_gen.append(op_norm_2to2(Pg_p - Pg_m))

        Ph_p = np.linalg.matrix_power(phi_tau_superop(H_hor, ops_hor["E"], tau), int(n))
        prod_hor.append(op_norm_2to2(Ph_p - lim_hor))
        res_hor.append(op_norm_2to2(n * (Ph_p - lim_hor) - Ft_hor))

        Pc_p = np.linalg.matrix_power(phi_tau_superop(H_cent, ops_cent["E"], tau), int(n))
        Pc_m = np.linalg.matrix_power(phi_tau_superop(H_cent, ops_cent["E"], -tau), int(n))
        prod_cent.append(op_norm_2to2(Pc_p - lim_cent))
        res_cent.append(op_norm_2to2(n * (Pc_p - lim_cent) - Ft_cent))
        orient_cent.append(op_norm_2to2(Pc_p - Pc_m))

    prod_gen = np.array(prod_gen)
    res_gen = np.array(res_gen)
    orient_gen = np.array(orient_gen)
    prod_hor = np.array(prod_hor)
    res_hor = np.array(res_hor)
    prod_cent = np.array(prod_cent)
    res_cent = np.array(res_cent)
    orient_cent = np.array(orient_cent)

    # 3. Third branch (H_diamond) at t = 0.1
    t_dia = 0.1
    ns_dia = np.array([256, 512, 1024, 2048, 4096])
    lim_dia = expm(-t_dia * ops_dia["K"]) @ ops_dia["E"]
    Rt_dia = integral_transform(ops_dia["K"], ops_dia["P"], ops_dia["E"], t_dia, 2.5)
    prod_dia, res_dia, orient_dia = [], [], []
    for n in ns_dia:
        tau = np.sqrt(t_dia / n)
        Pd_p = np.linalg.matrix_power(phi_tau_superop(H_dia, ops_dia["E"], tau), int(n))
        Pd_m = np.linalg.matrix_power(phi_tau_superop(H_dia, ops_dia["E"], -tau), int(n))
        prod_dia.append(op_norm_2to2(Pd_p - lim_dia))
        res_dia.append(op_norm_2to2((n**1.5) * (Pd_p - lim_dia) - Rt_dia))
        orient_dia.append(op_norm_2to2(Pd_p - Pd_m))
    prod_dia = np.array(prod_dia)
    res_dia = np.array(res_dia)
    orient_dia = np.array(orient_dia)

    # 4. Certified primal-dual Watrous diamond-norm SDP for H_hor at t = 0.4, n = 8, 32, 128
    h_hor = float(svdvals(H_hor)[0])
    sdp_rows = []
    for n in (8, 32, 128):
        tau = np.sqrt(t_two / n)
        Ph_n = np.linalg.matrix_power(phi_tau_superop(H_hor, ops_hor["E"], tau), n)
        cert = certified_half_diamond_norm(Ph_n - lim_hor, 4)
        assert cert["duality_gap"] < 1e-8, f"SDP gap too large at n={n}: {cert}"
        # Theorem 3.1 (18) bound: (32/3) h^4 t^2 / n + 8 h^4 t^2 / n * exp(4 h^2 t / n), halved for half-diamond
        thm_bound_half = 0.5 * (
            (32.0 / 3.0) * (h_hor**4) * (t_two**2) / n
            + 8.0 * (h_hor**4) * (t_two**2) / n * np.exp(4.0 * (h_hor**2) * t_two / n)
        )
        sdp_rows.append(
            {
                "n": n,
                "half_diamond_primal": cert["primal_lower"],
                "half_diamond_dual": cert["dual_upper"],
                "duality_gap": cert["duality_gap"],
                "theorem_3_1_half_bound": thm_bound_half,
            }
        )

    # Branch 1 (H_gen, d=4, t=0.4) and Branch 3 (H_diamond, d=3, t=0.1) Watrous half-diamond SDP brackets
    sdp_rows_gen = []
    for n in (16, 64, 256):
        tau = np.sqrt(t_two / n)
        Pg_n = np.linalg.matrix_power(phi_tau_superop(H_gen, ops_gen["E"], tau), n)
        cert = certified_half_diamond_norm(Pg_n - lim_gen, 4)
        assert cert["duality_gap"] < 1e-8, f"SDP gap too large for H_gen at n={n}: {cert}"
        sdp_rows_gen.append(
            {
                "n": n,
                "half_diamond_primal": cert["primal_lower"],
                "half_diamond_dual": cert["dual_upper"],
                "duality_gap": cert["duality_gap"],
            }
        )

    sdp_rows_dia = []
    for n in (256, 1024, 4096):
        tau = np.sqrt(t_dia / n)
        Pd_n = np.linalg.matrix_power(phi_tau_superop(H_dia, ops_dia["E"], tau), n)
        cert = certified_half_diamond_norm(Pd_n - lim_dia, 3)
        assert cert["duality_gap"] < 1e-8, f"SDP gap too large for H_diamond at n={n}: {cert}"
        sdp_rows_dia.append(
            {
                "n": n,
                "half_diamond_primal": cert["primal_lower"],
                "half_diamond_dual": cert["dual_upper"],
                "duality_gap": cert["duality_gap"],
            }
        )

    # 5. Exact spectrum of K_{H_*} (16 eigenvalues on A)
    # Build 16x16 matrix on A from exact_certificates / h_star_lean_data.json
    lean_data = json.loads((data_dir / "h_star_lean_data.json").read_text(encoding="utf-8"))
    K_star_16 = np.array(lean_data["K_star_16x16_int"], dtype=np.float64)
    eigs_star = np.sort(eigh(K_star_16, eigvals_only=True))

    benchmarks = {
        "H_gen": {
            "norm_H": float(svdvals(H_gen)[0]),
            "norm_M_2to2": op_norm_2to2(ops_gen["M"]),
            "norm_G_0p4_2to2": op_norm_2to2(Gt_gen),
            "local_slope": fit_loglog_slope(taus, loc_gen),
            "local_slope_after_M": fit_loglog_slope(taus, loc_gen_sub),
            "product_slope": fit_loglog_slope(ns_two, prod_gen),
            "scaled_residual_slope": fit_loglog_slope(ns_two, res_gen),
            "orientation_slope": fit_loglog_slope(ns_two, orient_gen),
            "sdp_half_diamond": sdp_rows_gen,
        },
        "H_hor": {
            "norm_H": h_hor,
            "norm_M_2to2": op_norm_2to2(ops_hor["M"]),
            "norm_J_2to2": op_norm_2to2(ops_hor["J"]),
            "norm_F_0p4_2to2": op_norm_2to2(Ft_hor),
            "local_slope": fit_loglog_slope(taus, loc_hor),
            "product_slope": fit_loglog_slope(ns_two, prod_hor),
            "scaled_residual_slope": fit_loglog_slope(ns_two, res_hor),
            "sdp_half_diamond": sdp_rows,
        },
        "H_cent": {
            "norm_H": float(svdvals(H_cent)[0]),
            "norm_M_2to2": op_norm_2to2(ops_cent["M"]),
            "norm_J_2to2": op_norm_2to2(ops_cent["J"]),
            "norm_P_2to2": op_norm_2to2(ops_cent["P"]),
            "local_slope": fit_loglog_slope(taus, loc_cent),
            "product_slope": fit_loglog_slope(ns_two, prod_cent),
            "scaled_residual_slope": fit_loglog_slope(ns_two, res_cent),
            "orientation_slope": fit_loglog_slope(ns_two, orient_cent),
        },
        "H_diamond": {
            "w_root": solve_w_diamond(),
            "norm_P_2to2": op_norm_2to2(ops_dia["P"]),
            "norm_R_0p1_2to2": op_norm_2to2(Rt_dia),
            "local_slope": fit_loglog_slope(taus, loc_dia),
            "product_slope": fit_loglog_slope(ns_dia[1:], prod_dia[1:]),
            "scaled_residual_slope": fit_loglog_slope(ns_dia[1:], res_dia[1:]),
            "orientation_slope": fit_loglog_slope(ns_dia[1:], orient_dia[1:]),
            "sdp_half_diamond": sdp_rows_dia,
        },
        "H_star_eigs_16": [float(x) for x in eigs_star],
    }
    (data_dir / "numerical_benchmarks.json").write_text(
        json.dumps(benchmarks, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps(benchmarks, indent=2))

    # =========================================================================
    # FIGURE 1: Architecture of H_* (left) and 16-dim spectrum of K_{H_*} (right)
    # =========================================================================
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "legend.fontsize": 8.2,
    })

    fig1, (axL, axR) = plt.subplots(1, 2, figsize=(10.4, 4.1), gridspec_kw={"width_ratios": [1.05, 1.15]})

    # Left panel: crisp non-overlapping square topology of 4 blocks
    axL.set_xlim(-0.35, 3.35)
    axL.set_ylim(-0.55, 2.75)
    axL.axis("off")
    axL.set_title(r"Exact irreducible coupling architecture $H_*$", pad=10, fontweight="bold")

    # Nodes placed as a clean square:
    # Block 1: top-left (0.4, 2.0), Block 2: top-right (2.6, 2.0)
    # Block 3: bottom-left (0.4, 0.45), Block 4: bottom-right (2.6, 0.45)
    coords = {
        1: (0.45, 2.00),
        2: (2.55, 2.00),
        3: (0.45, 0.45),
        4: (2.55, 0.45),
    }
    bw, bh = 0.78, 0.46

    def draw_edge(u: int, v: int, label: str, color: str, lw: float, lpos: tuple[float, float], rad: float = 0.0):
        x1, y1 = coords[u]
        x2, y2 = coords[v]
        arrow = FancyArrowPatch(
            (x1, y1),
            (x2, y2),
            connectionstyle=f"arc3,rad={rad}",
            arrowstyle="-",
            color=color,
            linewidth=lw,
            zorder=1,
        )
        axL.add_patch(arrow)
        axL.text(
            lpos[0],
            lpos[1],
            label,
            ha="center",
            va="center",
            fontsize=9.5,
            fontweight="bold",
            color=color,
            bbox=dict(boxstyle="round,pad=0.22", facecolor="white", edgecolor=color, linewidth=0.8),
            zorder=4,
        )

    # Edges of H_*:
    # (1,2): I  (top horizontal)
    # (1,4): I  (main diagonal, slight upward curve)
    # (2,3): I  (anti-diagonal, slight downward curve)
    # (1,3): A  (left vertical)
    # (2,4): B  (right vertical)
    draw_edge(1, 2, r"$I$", "#2b5c8f", 1.8, (1.50, 2.26), rad=0.0)
    draw_edge(1, 4, r"$I$", "#2b5c8f", 1.8, (1.02, 1.56), rad=0.0)
    draw_edge(2, 3, r"$I$", "#2b5c8f", 1.8, (1.98, 1.56), rad=0.0)
    draw_edge(1, 3, r"$A$", "#b83a2d", 2.2, (0.04, 1.225), rad=0.0)
    draw_edge(2, 4, r"$B$", "#1f7a4c", 2.2, (2.96, 1.225), rad=0.0)

    for idx, (cx, cy) in coords.items():
        box = FancyBboxPatch(
            (cx - bw / 2, cy - bh / 2),
            bw,
            bh,
            boxstyle="round,pad=0.06,rounding_size=0.10",
            facecolor="#f4f7fb",
            edgecolor="#1e293b",
            linewidth=1.4,
            zorder=3,
        )
        axL.add_patch(box)
        axL.text(
            cx,
            cy + 0.065,
            f"Block {idx}",
            ha="center",
            va="center",
            fontsize=9.0,
            fontweight="bold",
            color="#0f172a",
            zorder=5,
        )
        axL.text(
            cx,
            cy - 0.105,
            r"$M_2(\mathbb{C})$",
            ha="center",
            va="center",
            fontsize=8.2,
            color="#475569",
            zorder=5,
        )

    axL.text(
        1.50,
        -0.25,
        r"$A = \mathrm{diag}(1,2)$,   $B = \sigma_x$,   $I$-edges synchronize blocks",
        ha="center",
        va="center",
        fontsize=8.8,
        color="#334155",
        bbox=dict(boxstyle="round,pad=0.30", facecolor="#f8fafc", edgecolor="#cbd5e1", linewidth=0.8),
    )

    # Right panel: 16 certified eigenvalues of K_{H_*}
    idx_e = np.arange(16)
    axR.grid(True, linestyle="--", alpha=0.35, zorder=0)
    axR.vlines(idx_e, 0.0, eigs_star, color="#94a3b8", linewidth=1.2, zorder=2)
    axR.scatter(idx_e[0:1], eigs_star[0:1], color="#64748b", s=42, zorder=4, label=r"Fixed state $\lambda_0 = 0$")
    axR.scatter(idx_e[1:2], eigs_star[1:2], color="#b83a2d", s=58, zorder=5, label=r"Connectivity gap $\gamma_*$")
    axR.scatter(idx_e[2:], eigs_star[2:], color="#2b5c8f", s=34, zorder=4, label=r"Higher modes $\lambda_2,\dots,\lambda_{15}$")
    axR.axhline(eigs_star[1], color="#b83a2d", linestyle=":", linewidth=1.1, alpha=0.75, zorder=1)
    axR.annotate(
        r"$\gamma_* \approx 0.454600$" + "\n" + r"$\in (\frac{909}{2000},\frac{4547}{10000})$",
        xy=(1.0, eigs_star[1]),
        xytext=(1.6, 10.6),
        fontsize=8.6,
        color="#8a2319",
        bbox=dict(boxstyle="round,pad=0.28", facecolor="#fff5f5", edgecolor="#b83a2d", linewidth=0.8),
        arrowprops=dict(arrowstyle="->", color="#b83a2d", lw=1.2, connectionstyle="arc3,rad=0.18"),
        zorder=6,
    )
    axR.set_xlim(-0.8, 15.8)
    axR.set_ylim(-1.0, 21.2)
    axR.set_xticks(range(0, 16, 2))
    axR.set_xlabel("Ordered eigenvalue index")
    axR.set_ylabel(r"Eigenvalue of $K_{H_*}|_{\mathcal{A}}$")
    axR.set_title(r"Certified 16-dimensional spectrum of $K_{H_*}$", pad=10, fontweight="bold")
    axR.legend(loc="upper left", frameon=True, framealpha=0.95, edgecolor="#cbd5e1")

    fig1.tight_layout(w_pad=2.0)
    fig1.savefig(fig_dir / "fig1_architecture_spectrum.pdf", bbox_inches="tight")
    fig1.savefig(fig_dir / "fig1_architecture_spectrum.png", dpi=180, bbox_inches="tight")
    plt.close(fig1)

    # =========================================================================
    # FIGURE 2: 3-panel convergence hierarchy & orientation memory (zero overlap!)
    # =========================================================================
    fig2, axes = plt.subplots(1, 3, figsize=(12.2, 3.85))
    ax1, ax2, ax3 = axes

    # Panel 1: One-cycle Taylor remainder
    ax1.loglog(taus, loc_gen, "o-", color="#b83a2d", lw=1.6, ms=5, label=r"$H_{\mathrm{gen}}$ ($M_H \neq 0$)")
    ax1.loglog(taus, loc_gen_sub, "s--", color="#d97706", lw=1.3, ms=4.5, label=r"$H_{\mathrm{gen}} - \tau^3 M_H$")
    ax1.loglog(taus, loc_hor, "^-", color="#2b5c8f", lw=1.6, ms=5, label=r"$H_{\mathrm{hor}}$ ($M_H = 0$)")
    # Clean reference slopes
    ax1.loglog(taus, 1.8 * (taus / taus[0]) ** 3 * loc_gen[0], ":", color="#7f1d1d", lw=1.0, label=r"$\propto \tau^3$")
    ax1.loglog(taus, 0.55 * (taus / taus[0]) ** 4 * loc_hor[0], ":", color="#1e3a8a", lw=1.0, label=r"$\propto \tau^4$")
    ax1.set_title("One-cycle Taylor remainder", fontweight="bold", pad=8)
    ax1.set_xlabel(r"Rotation step $\tau$")
    ax1.set_ylabel(r"$\|\Phi_\tau - (E - \tau^2 K_H)\|_{2\to 2}$")
    ax1.set_xlim(1.4e-3, 5.0e-2)
    ax1.set_xticks([2e-3, 5e-3, 1e-2, 2e-2, 4e-2])
    ax1.set_xticklabels([r"$2\!\times\!10^{-3}$", r"$5\!\times\!10^{-3}$", r"$10^{-2}$", r"$2\!\times\!10^{-2}$", r"$4\!\times\!10^{-2}$"])
    ax1.xaxis.set_minor_locator(plt.NullLocator())
    ax1.grid(True, which="major", linestyle="--", alpha=0.35)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.95, fontsize=7.6)

    # Panel 2: Diffusive product error (all 3 branches!)
    ax2.loglog(ns_two, prod_gen, "o-", color="#b83a2d", lw=1.6, ms=5, label=r"$H_{\mathrm{gen}}$ ($\Theta(n^{-1/2})$)")
    ax2.loglog(ns_two, prod_hor, "^-", color="#2b5c8f", lw=1.6, ms=5, label=r"$H_{\mathrm{hor}}$ ($\Theta(n^{-1})$)")
    ax2.loglog(ns_dia, prod_dia, "D-", color="#1f7a4c", lw=1.6, ms=5, label=r"$H_\diamond$ ($\Theta(n^{-3/2})$)")
    ax2.loglog(ns_two, 1.6 * prod_gen[0] * (ns_two / ns_two[0]) ** (-0.5), ":", color="#7f1d1d", lw=1.0)
    ax2.loglog(ns_two, 0.55 * prod_hor[0] * (ns_two / ns_two[0]) ** (-1.0), ":", color="#1e3a8a", lw=1.0)
    ax2.loglog(ns_dia, 0.50 * prod_dia[0] * (ns_dia / ns_dia[0]) ** (-1.5), ":", color="#14532d", lw=1.0)
    ax2.set_title("Diffusive channel limit (3 branches)", fontweight="bold", pad=8)
    ax2.set_xlabel(r"Number of cycles $n$")
    ax2.set_ylabel(r"$\|\Phi_{\sqrt{t/n}}^n - e^{-t K_H} E\|_{2\to 2}$")
    ax2.set_xticks([100, 1000, 4000])
    ax2.set_xticklabels([r"$10^2$", r"$10^3$", r"$4\!\times\!10^3$"])
    ax2.xaxis.set_minor_locator(plt.NullLocator())
    ax2.grid(True, which="major", linestyle="--", alpha=0.35)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.95, fontsize=7.6)

    # Panel 3: Prelimit orientation memory (both regimes of Cor 3.3!)
    ax3.loglog(ns_two, orient_gen, "o-", color="#b83a2d", lw=1.6, ms=5, label=r"$H_{\mathrm{gen}}$ ($M_H \neq 0$, $n^{-1/2}$)")
    ax3.loglog(ns_two, orient_cent, "s-", color="#7c3aed", lw=1.6, ms=4.8, label=r"$H_{\mathrm{cent}}$ ($M_H = 0$, $n^{-3/2}$)")
    ax3.loglog(ns_dia, orient_dia, "D-", color="#1f7a4c", lw=1.6, ms=4.8, label=r"$H_\diamond$ ($M_H = J_H = 0$, $n^{-3/2}$)")
    ax3.loglog(ns_two, 1.5 * orient_gen[0] * (ns_two / ns_two[0]) ** (-0.5), ":", color="#7f1d1d", lw=1.0)
    ax3.loglog(ns_two, 0.55 * orient_cent[0] * (ns_two / ns_two[0]) ** (-1.5), ":", color="#4c1d95", lw=1.0)
    ax3.set_title("Prelimit orientation memory", fontweight="bold", pad=8)
    ax3.set_xlabel(r"Number of cycles $n$")
    ax3.set_ylabel(r"$\|\Phi_{+\sqrt{t/n}}^n - \Phi_{-\sqrt{t/n}}^n\|_{2\to 2}$")
    ax3.set_xticks([100, 1000, 4000])
    ax3.set_xticklabels([r"$10^2$", r"$10^3$", r"$4\!\times\!10^3$"])
    ax3.xaxis.set_minor_locator(plt.NullLocator())
    ax3.grid(True, which="major", linestyle="--", alpha=0.35)
    ax3.legend(loc="lower left", frameon=True, framealpha=0.95, fontsize=7.4)

    fig2.tight_layout(w_pad=1.8)
    fig2.savefig(fig_dir / "fig2_convergence_hierarchy.pdf", bbox_inches="tight")
    fig2.savefig(fig_dir / "fig2_convergence_hierarchy.png", dpi=180, bbox_inches="tight")
    plt.close(fig2)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
