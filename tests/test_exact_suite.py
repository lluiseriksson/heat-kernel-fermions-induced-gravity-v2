"""Pytest suite for ARR-2025-6D5NJKE4WT856RS8 v2 (strict -W error, zero-float)."""
from __future__ import annotations

import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_ast_zero_float_audit_passes() -> None:
    errors = ast_zero_float_audit.run_audit()
    assert errors == [], f"AST zero-float audit violations: {errors}"


def test_suite1_clifford_and_chiral() -> None:
    res = exact_verify.verify_pillar1_clifford_and_chiral()
    assert res["d2"]["nonzero_chiral_F_trace_pairs"] == 2
    assert res["d4"]["nonzero_chiral_F_trace_pairs"] == 0
    assert res["d6"]["nonzero_chiral_F_trace_pairs"] == 0
    assert res["bott_mod8_euclidean_spin"]["4"] == "quaternionic"


def test_suite2_sd_dirac_tower_and_odd_termination() -> None:
    res = exact_verify.verify_pillar2_sd_dirac_tower()
    assert res["christensen_duff_d4_dirac"] == "11/90"
    assert res["sd_table"]["3"]["a2"] == "0"
    assert res["sd_table"]["3"]["a3"] == "0"
    assert res["sd_table"]["5"]["a3"] == "0"
    assert res["sd_table"]["4"]["a2"] == "11/60"
    assert res["sd_table"]["4"]["a3"] == "31/1260"
    assert res["sd_table"]["6"]["a4"] == "-289/5040"
    assert res["sd_table"]["10"]["a4"] == "24"


def test_suite3_species_proca_and_massive_cross_term() -> None:
    res = exact_verify.verify_pillar3_species_proca_massive()
    assert res["proca_stueckelberg_A1"] == "-1/2"
    assert res["species_d4"]["dirac_fermion"] == "1/3"
    assert res["species_d4"]["weyl_fermion"] == "1/6"
    assert res["species_d4"]["majorana_fermion"] == "1/6"
    assert res["species_d4"]["gauge_vector_plus_ghosts_feynman"] == "-2/3"


def test_suite4_susy_multiplets_and_mssm() -> None:
    res = exact_verify.verify_pillar4_susy_and_mssm()
    assert res["n1_massive_vector"] == "-xi"
    assert res["n2_vector"] == "-2*xi"
    assert res["n4_sym"] == "1 - 6*xi"
    assert res["mssm_49_xi_crit"] == "37/196"
    assert res["mssm_49_conformal"] == "13/6"
    assert res["mssm_52_xi_crit"] == "5/26"
    assert res["mssm_52_conformal"] == "8/3"


def test_suite5_uv_finite_exact_integer_witnesses() -> None:
    res = exact_verify.verify_pillar5_uv_finite_witnesses()
    assert res["witness1_gt_1"] is True
    assert res["witness2_lt_1"] is True
    assert res["witness3_gt_1"] is True
    assert res["karamata_family_exact_integer_checks"] == 25


def test_suite6_general_dim_ratios_and_conformal_scalar() -> None:
    res = exact_verify.verify_general_dim_dirac_scalar_ratios()
    assert res["2"]["ratio_dirac_to_min_scalar"] == "1"
    assert res["4"]["ratio_dirac_to_min_scalar"] == "2"
    assert res["4"]["A1_conf_scalar"] == "0"
    assert res["6"]["A1_conf_scalar"] == "-1/30"


def test_exact_tables_json_reproducible() -> None:
    payload = exact_verify.run_all()
    saved = json.loads((ROOT / "data" / "exact_tables.json").read_text(encoding="utf-8"))
    assert saved == payload
