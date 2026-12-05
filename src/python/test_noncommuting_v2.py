"""Pytest suite for exact zero-float verification of ARR-2026-3A3YP2CEH79D4RV0 v2."""
from __future__ import annotations

from pathlib import Path
import verify_noncommuting_v2 as v


def test_ast_zero_float_audit() -> None:
    res = v.audit_zero_float_ast(Path(v.__file__).resolve())
    assert res["ast_zero_float"] is True
    assert res["violations"] == 0


def test_explicit_hamiltonians_and_shift_invariance() -> None:
    res = v.verify_test_hamiltonians()
    assert res["H_gen"]["M_is_zero"] is False
    assert res["H_hor"]["M_is_zero"] is True
    assert res["H_hor"]["J_is_zero"] is False
    assert res["H_hor"]["P_is_zero"] is True
    assert res["H_cent"]["M_is_zero"] is True
    assert res["H_cent"]["J_is_zero"] is False


def test_H_diamond_exact_third_branch() -> None:
    res = v.verify_H_diamond()
    assert res["M_H_diamond_zero"] is True
    assert res["J_H_diamond_zero_mod_ideal"] is True
    assert res["sturm_root_count"] == 1
    assert res["P_H_diamond_23"] == "15*s/4"


def test_H_star_exact_irreducibility_and_gap() -> None:
    res = v.verify_H_star()
    assert res["rank_K_star"] == 15
    assert res["rank_C_star"] == 15
    assert res["ker_dim"] == 1
    assert res["charpoly_Z_factorization_verified"] is True
    assert res["sturm_q2_0_to_lo"] == 0
    assert res["sturm_q2_lo_to_hi"] == 1
    assert res["sturm_q1_0_to_hi"] == 0
    assert res["sturm_q3_0_to_hi"] == 0
