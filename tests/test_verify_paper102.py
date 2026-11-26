"""
Adversarial and integrity test suite for Paper 102 (NPT-WALLED-BRAUER-1.0).
Tests all 16 certificates, on-disk manifest SHA-256 integrity, AST zero-float hygiene,
and 32 live adversarial forgery mutations against primal, symbolic-Sylvester, and dual verifiers.
"""

from __future__ import annotations

import copy
import hashlib
import json
from fractions import Fraction
from pathlib import Path
import sys
import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT.joinpath("verification")))
import verify_paper102 as vp  # noqa: E402


@pytest.fixture(scope="module")
def bundle():
    raw = json.loads(ROOT.joinpath("data", "witnesses_exact.json").read_text(encoding="utf-8"))
    poly_blocks = vp.build_poly_blocks_Zd()
    blks = {d: vp.eval_unnorm_exact_int(d) for d in (3, 4, 5, 6, 7, 8)}
    res = vp.generate_all_certificates(ROOT, write_to_disk=False)
    return {"raw": raw, "poly": poly_blocks, "blks": blks, "res": res}


# --- Integrity & certificate tests (24 tests) ---

def test_01_ast_zero_float_audit():
    out = vp.audit_zero_float_ast(ROOT.joinpath("verification", "verify_paper102.py"))
    assert out["status"] == "PASS" and out["violations"] == 0


def test_02_manifest_has_16_certificates(bundle):
    m = bundle["res"]["manifest"]
    assert m["protocol"] == "NPT-WALLED-BRAUER-1.0"
    assert m["certificate_count"] == 16
    assert len(m["certificates"]) == 16


def test_03_on_disk_certificates_match_fresh_generation(bundle):
    cert_dir = ROOT.joinpath("certificates")
    manifest_disk = json.loads(cert_dir.joinpath("MANIFEST.json").read_text(encoding="utf-8"))
    assert manifest_disk == bundle["res"]["manifest"]
    for entry in manifest_disk["certificates"]:
        raw_bytes = cert_dir.joinpath(entry["file"]).read_bytes()
        assert hashlib.sha256(raw_bytes).hexdigest() == entry["sha256"]


@pytest.mark.parametrize("cid", [f"C{i:02d}" for i in range(1, 17)])
def test_04_certificate_status_pass(bundle, cid):
    assert bundle["res"]["certs"][cid]["status"] == "PASS"


def test_20_faisal_d8_exact_AB(bundle):
    c02 = bundle["res"]["certs"]["C02"]
    assert c02["AB"] == [23, 3]
    assert c02["blocks_verified"] == 27


def test_21_sharp_d8_beats_faisal(bundle):
    c03 = bundle["res"]["certs"]["C03"]
    c04 = bundle["res"]["certs"]["C04"]
    assert Fraction(*c03["AB"]) == Fraction(4717, 625)
    assert Fraction(*c03["AB"]) < Fraction(23, 3)
    assert Fraction(*c04["AB"]) == Fraction(7559, 1000)
    assert Fraction(*c04["AB"]) < Fraction(23, 3)


def test_22_all_d_102_sylvester_minors(bundle):
    tot = sum(bundle["res"]["certs"][cid]["total_sylvester_minors_positive"] for cid in ("C05", "C06", "C07", "C08"))
    assert tot == 102


def test_23_dual_impossibility_d3_to_d7(bundle):
    for cid, d in (("C09", 3), ("C10", 4), ("C11", 5), ("C12", 6), ("C13", 7), ("C14", 7)):
        c = bundle["res"]["certs"][cid]
        assert Fraction(*c["min_dual_lb"]) > Fraction(d)


def test_24_sublinear_d100_beats_4x(bundle):
    c16 = bundle["res"]["certs"]["C16"]
    w100 = c16["witnesses"][1]
    assert w100["d"] == 100
    assert Fraction(*w100["AB"]) == Fraction(493, 20)
    assert Fraction(493, 20) * 4 < 100


# --- Adversarial forgery tests (32 tests) ---

def test_adv_01_reject_float_d(bundle):
    with pytest.raises(TypeError):
        vp.verify_primal_witness(8.0, Fraction(5, 3), Fraction(18, 37), [Fraction(x, 40) for x in vp.FAISAL_M_NUM])  # type: ignore


def test_adv_02_reject_bool_d():
    with pytest.raises(TypeError):
        vp.assert_strict_int(True)


def test_adv_03_reject_non_cp_a_lt_1(bundle):
    with pytest.raises(ValueError, match="CP violation"):
        vp.verify_primal_witness(8, Fraction(99, 100), Fraction(1, 2), [Fraction(0)] * 24, blocks_cache=bundle["blks"][8])


def test_adv_04_reject_negative_c(bundle):
    with pytest.raises(ValueError, match="CP violation"):
        vp.verify_primal_witness(8, Fraction(5, 3), Fraction(-1, 100), [Fraction(0)] * 24, blocks_cache=bundle["blks"][8])


def test_adv_05_reject_ppt_state(bundle):
    with pytest.raises(ValueError, match="Not NPT"):
        vp.verify_primal_witness(8, Fraction(2), Fraction(1), [Fraction(0)] * 24, blocks_cache=bundle["blks"][8])


def test_adv_06_reject_broken_hermitian_pair_3_4(bundle):
    m = [Fraction(x, 40) for x in vp.FAISAL_M_NUM]
    m[3] = m[3] + Fraction(1, 100)
    with pytest.raises(ValueError, match="Hermitian"):
        vp.verify_primal_witness(8, Fraction(5, 3), Fraction(18, 37), m, scale_J=Fraction(111), blocks_cache=bundle["blks"][8])


def test_adv_07_reject_broken_hermitian_pair_8_12(bundle):
    m = [Fraction(x, 40) for x in vp.FAISAL_M_NUM]
    m[8] = m[8] + Fraction(1)
    with pytest.raises(ValueError, match="Hermitian"):
        vp.verify_primal_witness(8, Fraction(5, 3), Fraction(18, 37), m, scale_J=Fraction(111), blocks_cache=bundle["blks"][8])


def test_adv_08_reject_broken_kernel_eq_2d(bundle):
    m = [Fraction(x, 40) for x in vp.FAISAL_M_NUM]
    m[0] = m[0] + Fraction(1, 1000)
    with pytest.raises(ValueError, match="Kernel eq"):
        vp.verify_primal_witness(8, Fraction(5, 3), Fraction(18, 37), m, scale_J=Fraction(111), blocks_cache=bundle["blks"][8])


def test_adv_09_reject_faisal_witness_at_d7(bundle):
    m = [Fraction(x, 40) for x in vp.FAISAL_M_NUM]
    with pytest.raises(ValueError):
        vp.verify_primal_witness(7, Fraction(5, 3), Fraction(18, 37), m, scale_J=Fraction(111), blocks_cache=bundle["blks"][7])


def test_adv_10_reject_faisal_m_length_23(bundle):
    m = [Fraction(x, 40) for x in vp.FAISAL_M_NUM[:-1]]
    with pytest.raises(ValueError, match="length 24"):
        vp.verify_primal_witness(8, Fraction(5, 3), Fraction(18, 37), m, scale_J=Fraction(111), blocks_cache=bundle["blks"][8])


def test_adv_11_reject_perturbed_sharp_d8_psd_violation(bundle):
    p0 = bundle["raw"]["primals"][0]
    m = [vp.pair_to_frac(x) for x in p0["m"]]
    # Perturb self-adjoint m[0] and m[6] preserving (2d) eq 0: dm0 = -8*dm6, breaks Q^Gin or J+-Q!
    m[6] = m[6] + Fraction(1, 2)
    m[0] = m[0] - Fraction(4)
    with pytest.raises(ValueError, match="LDL"):
        vp.verify_primal_witness(8, vp.pair_to_frac(p0["a"]), vp.pair_to_frac(p0["c"]), m, blocks_cache=bundle["blks"][8])


def test_adv_12_reject_perturbed_faisal_J_minus_Q(bundle):
    m = [Fraction(x, 40) for x in vp.FAISAL_M_NUM]
    m[6] = m[6] + Fraction(10)
    m[0] = m[0] - Fraction(80)
    with pytest.raises(ValueError, match="LDL"):
        vp.verify_primal_witness(8, Fraction(5, 3), Fraction(18, 37), m, scale_J=Fraction(111), blocks_cache=bundle["blks"][8])


def test_adv_13_reject_all_d_family_at_d7(bundle):
    with pytest.raises(ValueError):
        vp.verify_all_d_poly_blocks(
            bundle["poly"], ["b1", "b3", "b6", "eq_triv4", "diff_sym6", "diff_anti6"],
            vp.ALL_D_C0_NUM, vp.ALL_D_C1_NUM, vp.ALL_D_C2_NUM, vp.ALL_D_DENOM, d_min=7
        )


def test_adv_14_reject_all_d_broken_hermitian_C1(bundle):
    c1 = list(vp.ALL_D_C1_NUM)
    c1[3] += 1
    with pytest.raises(ValueError, match="Hermitian"):
        vp.verify_all_d_poly_blocks(bundle["poly"], ["b1"], vp.ALL_D_C0_NUM, c1, vp.ALL_D_C2_NUM, vp.ALL_D_DENOM)


def test_adv_15_reject_all_d_broken_kernel_d0(bundle):
    c0 = list(vp.ALL_D_C0_NUM)
    c0[0] += 1
    with pytest.raises(ValueError, match="d\\^0 kernel"):
        vp.verify_all_d_poly_blocks(bundle["poly"], ["b1"], c0, vp.ALL_D_C1_NUM, vp.ALL_D_C2_NUM, vp.ALL_D_DENOM)


def test_adv_16_reject_all_d_broken_kernel_dm1(bundle):
    c1 = list(vp.ALL_D_C1_NUM)
    c1[0] += 1
    with pytest.raises(ValueError, match="d\\^-1 kernel"):
        vp.verify_all_d_poly_blocks(bundle["poly"], ["b1"], vp.ALL_D_C0_NUM, c1, vp.ALL_D_C2_NUM, vp.ALL_D_DENOM)


def test_adv_17_reject_all_d_broken_kernel_dm2(bundle):
    c2 = list(vp.ALL_D_C2_NUM)
    c2[0] += 1
    with pytest.raises(ValueError, match="d\\^-2 kernel"):
        vp.verify_all_d_poly_blocks(bundle["poly"], ["b1"], vp.ALL_D_C0_NUM, vp.ALL_D_C1_NUM, c2, vp.ALL_D_DENOM)


def test_adv_18_reject_all_d_bad_denom_zero(bundle):
    with pytest.raises(ValueError, match="denom"):
        vp.verify_all_d_poly_blocks(bundle["poly"], ["b1"], vp.ALL_D_C0_NUM, vp.ALL_D_C1_NUM, vp.ALL_D_C2_NUM, 0)


def test_adv_19_reject_dual_gap_in_cover(bundle):
    certs = copy.deepcopy(bundle["raw"]["duals"]["7"][:6])
    certs[2]["aL"] = [30, 20]  # create gap
    with pytest.raises(ValueError, match="Discontinuous"):
        vp.verify_dual_cover(7, certs, Fraction(1), Fraction(33, 20), bundle["blks"][7])


def test_adv_20_reject_dual_incomplete_right_endpoint(bundle):
    certs = copy.deepcopy(bundle["raw"]["duals"]["7"][:5])
    with pytest.raises(ValueError, match="Cover ended"):
        vp.verify_dual_cover(7, certs, Fraction(1), Fraction(33, 20), bundle["blks"][7])


def test_adv_21_reject_dual_negative_s_multiplier(bundle):
    certs = copy.deepcopy(bundle["raw"]["duals"]["3"])
    certs[0]["s"][0] = [-1, 100]
    with pytest.raises(ValueError, match="Dual multipliers s"):
        vp.verify_dual_cover(3, certs, Fraction(1), Fraction(3), bundle["blks"][3])


def test_adv_22_reject_dual_broken_stationarity_yeq(bundle):
    certs = copy.deepcopy(bundle["raw"]["duals"]["3"])
    certs[0]["yeq"][0][0] += 1
    with pytest.raises(ValueError, match="stationarity"):
        vp.verify_dual_cover(3, certs, Fraction(1), Fraction(3), bundle["blks"][3])


def test_adv_23_reject_dual_non_psd_Yp(bundle):
    certs = copy.deepcopy(bundle["raw"]["duals"]["4"])
    certs[0]["Yp"][0][0][0] = [-1, 10]
    with pytest.raises(ValueError, match="NOT PSD"):
        vp.verify_dual_cover(4, certs, Fraction(1), Fraction(4), bundle["blks"][4])


def test_adv_24_reject_dual_non_psd_Ym(bundle):
    certs = copy.deepcopy(bundle["raw"]["duals"]["4"])
    certs[0]["Ym"][0][0][0] = [-1, 10]
    with pytest.raises(ValueError, match="NOT PSD"):
        vp.verify_dual_cover(4, certs, Fraction(1), Fraction(4), bundle["blks"][4])


def test_adv_25_reject_dual_non_psd_Yg(bundle):
    certs = copy.deepcopy(bundle["raw"]["duals"]["4"])
    certs[0]["Yg"][0][0][0] = [-1, 10]
    with pytest.raises(ValueError, match="NOT PSD"):
        vp.verify_dual_cover(4, certs, Fraction(1), Fraction(4), bundle["blks"][4])


def test_adv_26_reject_dual_asymmetric_Yp(bundle):
    certs = copy.deepcopy(bundle["raw"]["duals"]["4"])
    certs[0]["Yp"][1][0][1][0] += 1
    with pytest.raises(ValueError, match="NOT PSD"):
        vp.verify_dual_cover(4, certs, Fraction(1), Fraction(4), bundle["blks"][4])


def test_adv_27_reject_dual_wrong_d_label(bundle):
    certs = copy.deepcopy(bundle["raw"]["duals"]["4"])
    certs[0]["d"] = 5
    with pytest.raises(ValueError, match="d mismatch"):
        vp.verify_dual_cover(4, certs, Fraction(1), Fraction(4), bundle["blks"][4])


def test_adv_28_reject_dual_empty_cover(bundle):
    with pytest.raises(ValueError, match="empty"):
        vp.verify_dual_cover(4, [], Fraction(1), Fraction(4), bundle["blks"][4])


def test_adv_29_reject_dual_invalid_interval_order(bundle):
    certs = copy.deepcopy(bundle["raw"]["duals"]["3"])
    certs[0]["aU"] = [1, 1]
    with pytest.raises(ValueError, match="Invalid interval"):
        vp.verify_dual_cover(3, certs, Fraction(1), Fraction(3), bundle["blks"][3])


def test_adv_30_reject_exact_ldlt_indefinite_matrix():
    ok, _ = vp.exact_ldlt_psd([[Fraction(1), Fraction(2)], [Fraction(2), Fraction(1)]])
    assert not ok


def test_adv_31_reject_exact_ldlt_zero_diag_nonzero_offdiag():
    ok, _ = vp.exact_ldlt_psd([[Fraction(0), Fraction(1)], [Fraction(1), Fraction(1)]])
    assert not ok


def test_adv_32_reject_ast_float_literal(tmp_path):
    bad = tmp_path.joinpath("bad.py")
    bad.write_text("x = 1.5\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="AST zero-float audit FAILED"):
        vp.audit_zero_float_ast(bad)
