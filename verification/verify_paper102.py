"""
AST-audited zero-float exact rational verification suite for Paper 102:
  "Exact Dimension Threshold, All-d>=8 Rational Witness Family, and Sharp
   Negativity Bounds for Walled-Brauer NPT Bound Entanglement"
Protocol: NPT-WALLED-BRAUER-1.0
Author: Lluis Eriksson (with Google Antigravity)
License: MIT

Strict zero-float discipline:
  - No float/complex literals, calls, or libraries (numpy/scipy/math/decimal/etc.)
  - No '/', '/=', '**', '**=', eval, exec, pow, __import__, getattr, compile
  - No Fraction.from_float / Fraction.from_decimal / string Fraction(...)
  - Uses pathlib.Path.joinpath() and is_strict_int() everywhere.
"""

from __future__ import annotations

import ast
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

PROTOCOL = "NPT-WALLED-BRAUER-1.0"

PERMS = sorted(itertools.permutations([0, 1, 2, 3]))
HERM_PAIRS = [(3, 4), (8, 12), (9, 18), (10, 13), (11, 19), (15, 20), (17, 22)]
SELF_ADJ = [0, 1, 2, 5, 6, 7, 14, 16, 21, 23]
EQS_2D_RAW = [
    (0, 6, 8, 11),
    (1, 7, 9, 10),
    (2, 12, 14, 17),
    (4, 18, 20, 23),
    (3, 13, 15, 16),
    (5, 19, 21, 22),
]

# Faisal (arXiv:2611.34921v1) exact d=8 integer vector (divided by 40 for J = 90 II + 185 IU - 54 SI - 111 SU)
FAISAL_M_NUM = [
    88, 77, 16, 24, 24, 16, 380, 40,
    -288, 128, -525, 760, -288, -525,
    884, -876, 612, -756, 128, 760,
    -876, 2060, -756, -172,
]

# Universal all-d >= 8 witness: m_k(d) = (C0_k + C1_k / d + C2_k / d^2) / 60
# for L(X) = 5 Tr(X) I - 3 X^T, M(X) = Tr(X) I + 2 X (a = 5/3, c = 1/2, A/B = (5d + 7)/6)
ALL_D_DENOM = 60
ALL_D_C0_NUM = [16] + [0] * 23
ALL_D_C1_NUM = [
    -141, 16, -10, 20, 20, -8,
    34, 0, -30, 0, -60, 100,
    -30, -60, 100, -132, 87, -76,
    0, 100, -132, 219, -76, 9,
]
ALL_D_C2_NUM = [
    149, -128, 80, -160, -160, 67,
    71, 44, -14, 103, 25, -135,
    -14, 25, 6, 357, -197, -86,
    103, -135, 357, 19, -86, -197,
]


def is_strict_int(x: object) -> bool:
    return type(x) is int


def assert_strict_int(x: object, label: str = "value") -> int:
    if not is_strict_int(x):
        raise TypeError(f"{label} must be strict int, got {type(x).__name__}")
    return x


def pair_to_frac(pair: list[int], label: str = "fraction") -> Fraction:
    if not isinstance(pair, list) or len(pair) != 2:
        raise ValueError(f"{label} must be [num, den] pair")
    num = assert_strict_int(pair[0], f"{label}.num")
    den = assert_strict_int(pair[1], f"{label}.den")
    if den <= 0:
        raise ValueError(f"{label}.den must be > 0")
    return Fraction(num, den)


def frac_to_pair(f: Fraction) -> list[int]:
    return [int(f.numerator), int(f.denominator)]


def frac_div(a: Fraction, b: Fraction) -> Fraction:
    if b == 0:
        raise ZeroDivisionError("exact rational division by zero")
    return a * Fraction(b.denominator, b.numerator)


def frac_str(f: Fraction, digits: int = 6) -> str:
    """Exact decimal truncation string using pure integer arithmetic (zero floats)."""
    neg = f < 0
    num = -f.numerator if neg else f.numerator
    den = f.denominator
    scale = 1
    for _ in range(digits):
        scale *= 10
    scaled = (num * scale) // den
    whole = scaled // scale
    rem = scaled % scale
    sign = "-" if neg and (whole > 0 or rem > 0) else ""
    return f"{sign}{whole}.{str(rem).zfill(digits)}"


def audit_zero_float_ast(source_path: Path) -> dict:
    """Strict AST audit ensuring zero floats, zero banned ops/calls/imports."""
    tree = ast.parse(source_path.read_text(encoding="utf-8"))
    banned_imports = {
        "math", "cmath", "numpy", "scipy", "decimal", "statistics",
        "random", "cvxpy", "mpmath", "sympy", "builtins", "operator", "struct",
    }
    banned_calls = {"float", "complex", "eval", "exec", "pow", "__import__", "getattr", "compile"}
    banned_attrs = {"from_float", "from_decimal"}
    violations: list[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if isinstance(node.value, (float, complex)):
                violations.append(f"line {node.lineno}: float/complex literal")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in banned_imports:
                    violations.append(f"line {node.lineno}: banned import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in banned_imports:
                    violations.append(f"line {node.lineno}: banned from-import {node.module}")
        elif isinstance(node, (ast.Div, ast.Pow)):
            violations.append(f"banned operator {type(node).__name__}")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, (ast.Div, ast.Pow)):
            violations.append(f"line {node.lineno}: banned aug-operator {type(node.op).__name__}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                if node.func.id in banned_calls:
                    violations.append(f"line {node.lineno}: banned call {node.func.id}")
                if node.func.id == "Fraction" and node.args:
                    first = node.args[0]
                    if isinstance(first, ast.Constant) and isinstance(first.value, str):
                        violations.append(f"line {node.lineno}: string Fraction(...)")
            elif isinstance(node.func, ast.Attribute):
                if node.func.attr in banned_attrs:
                    violations.append(f"line {node.lineno}: banned attr {node.func.attr}")

    if violations:
        raise AssertionError("AST zero-float audit FAILED: " + "; ".join(violations))
    return {"status": "PASS", "violations": 0, "file": source_path.name}


# --- Exact polynomial arithmetic over Q[d] ---

def p_trim(p: list[Fraction]) -> list[Fraction]:
    out = list(p)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def p_add(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i, x in enumerate(a):
        res[i] = res[i] + x
    for i, y in enumerate(b):
        res[i] = res[i] + y
    return p_trim(res)


def p_sub(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i, x in enumerate(a):
        res[i] = res[i] + x
    for i, y in enumerate(b):
        res[i] = res[i] - y
    return p_trim(res)


def p_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            if y != 0:
                res[i + j] = res[i + j] + x * y
    return p_trim(res)


def p_scale(c: Fraction, a: list[Fraction]) -> list[Fraction]:
    return p_trim([c * x for x in a])


def p_eval(a: list[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(a):
        acc = acc * x + c
    return acc


def p_shift(a: list[Fraction], shift: int) -> list[Fraction]:
    res = [Fraction(0)]
    pow_ts = [Fraction(1)]
    ts = [Fraction(shift), Fraction(1)]
    for c in a:
        if c != 0:
            res = p_add(res, p_scale(c, pow_ts))
        pow_ts = p_mul(pow_ts, ts)
    return p_trim(res)


def p_exact_div(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    a = p_trim(a)
    b = p_trim(b)
    if len(a) < len(b):
        if a != [Fraction(0)]:
            raise ValueError("inexact polynomial division")
        return [Fraction(0)]
    q = [Fraction(0)] * (len(a) - len(b) + 1)
    r = list(a)
    lc = b[-1]
    for i in range(len(a) - len(b), -1, -1):
        coeff = frac_div(r[i + len(b) - 1], lc)
        q[i] = coeff
        if coeff != 0:
            for j, bj in enumerate(b):
                r[i + j] = r[i + j] - coeff * bj
    if p_trim(r) != [Fraction(0)]:
        raise ValueError("inexact polynomial division: nonzero remainder")
    return p_trim(q)


def bareiss_leading_minors(M: list[list[list[Fraction]]]) -> list[list[Fraction]]:
    n = len(M)
    A = [[list(M[i][j]) for j in range(n)] for i in range(n)]
    prev = [Fraction(1)]
    minors: list[list[Fraction]] = []
    for k in range(n):
        piv = A[k][k]
        minors.append(piv)
        if piv == [Fraction(0)]:
            raise ValueError(f"zero pivot at step {k} in Bareiss elimination")
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = p_sub(p_mul(piv, A[i][j]), p_mul(A[i][k], A[k][j]))
                A[i][j] = p_exact_div(num, prev)
        prev = piv
    return minors


# --- Exact rational LDL^T PSD checker ---

def exact_ldlt_psd(M: list[list[Fraction]], require_strict: bool = False) -> tuple[bool, list[Fraction]]:
    n = len(M)
    A = [[M[i][j] for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            if A[i][j] != A[j][i]:
                return False, []
    pivs: list[Fraction] = []
    for k in range(n):
        piv = A[k][k]
        if piv < 0 or (require_strict and piv <= 0):
            return False, pivs
        pivs.append(piv)
        if piv == 0:
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    return False, pivs
            continue
        for i in range(k + 1, n):
            lik = frac_div(A[i][k], piv)
            for j in range(i, n):
                A[i][j] = A[i][j] - lik * A[j][k]
                A[j][i] = A[i][j]
    return True, pivs


# --- Exact walled-Brauer algebra & Z[d] isotypic blocks ---

def entry_Bpi(pi: tuple[int, ...], r: tuple[int, ...], c: tuple[int, ...]) -> int:
    rp = (r[0], c[1], r[2], r[3])
    cp_ = (c[0], r[1], c[2], c[3])
    return 1 if (rp[0] == cp_[pi[0]] and rp[1] == cp_[pi[1]] and rp[2] == cp_[pi[2]] and rp[3] == cp_[pi[3]]) else 0


def entry_Bpi_Gin(pi: tuple[int, ...], r: tuple[int, ...], c: tuple[int, ...]) -> int:
    rp = (c[0], r[1], r[2], r[3])
    cp_ = (r[0], c[1], c[2], c[3])
    return 1 if (rp[0] == cp_[pi[0]] and rp[1] == cp_[pi[1]] and rp[2] == cp_[pi[2]] and rp[3] == cp_[pi[3]]) else 0


def eval_unnorm_exact_int(d: int) -> list[tuple[str, list[list[list[int]]], list[list[list[int]]]]]:
    assert_strict_int(d, "d")
    if d < 3:
        raise ValueError("d must be >= 3")

    def mat_proj(vecs: list[dict[tuple[int, int, int, int], int]], pi: tuple[int, ...], swap_in: bool) -> list[list[int]]:
        k = len(vecs)
        M = [[0] * k for _ in range(k)]
        fn = entry_Bpi_Gin if swap_in else entry_Bpi
        for i in range(k):
            for j in range(k):
                s = 0
                for r_t, vr in vecs[i].items():
                    rr = (r_t[1], r_t[0], r_t[2], r_t[3]) if swap_in else r_t
                    for c_t, vc in vecs[j].items():
                        cc = (c_t[1], c_t[0], c_t[2], c_t[3]) if swap_in else c_t
                        val = fn(pi, rr, cc)
                        if val:
                            s += vr * vc * val
                M[i][j] = s
        return M

    blocks_spec: list[tuple[str, list[dict[tuple[int, int, int, int], int]]]] = [
        ("b1", [{(0, 1, 0, 0): 1}]),
        ("b3", [{t: 1} for t in [(0, 2, 0, 1), (0, 2, 1, 0), (1, 2, 0, 0)]]),
    ]
    if d >= 4:
        b6 = [(a, 3, b, c) for (a, b, c) in itertools.permutations([0, 1, 2])]
        blocks_spec.append(("b6", [{t: 1} for t in b6]))
    blocks_spec.append(("eq_triv4", [
        {(0, 0, 0, 0): 1},
        {(j, j, 0, 0): 1 for j in range(1, d)},
        {(0, j, j, 0): 1 for j in range(1, d)},
        {(0, j, 0, j): 1 for j in range(1, d)},
    ]))
    blocks_spec.append(("eq_std3", [
        {(1, 1, 0, 0): 1, (2, 2, 0, 0): -1},
        {(0, 1, 1, 0): 1, (0, 2, 2, 0): -1},
        {(0, 1, 0, 1): 1, (0, 2, 0, 2): -1},
    ]))
    f0, f1, f2, f3, f4, f5 = (0, 0, 0, 1), (0, 0, 1, 0), (1, 0, 0, 0), (1, 1, 1, 0), (1, 1, 0, 1), (0, 1, 1, 1)
    g0 = {(j, j, 0, 1): 1 for j in range(2, d)}
    g1 = {(j, j, 1, 0): 1 for j in range(2, d)}
    g2 = {(0, j, j, 1): 1 for j in range(2, d)}
    g3 = {(1, j, j, 0): 1 for j in range(2, d)}
    g4 = {(0, j, 1, j): 1 for j in range(2, d)}
    g5 = {(1, j, 0, j): 1 for j in range(2, d)}

    def comb(a: dict, b: dict, sgn: int) -> dict:
        out = dict(a)
        for k_, v_ in b.items():
            out[k_] = out.get(k_, 0) + sgn * v_
        return out

    blocks_spec.append(("diff_sym6", [
        {f0: 1, f3: 1}, {f1: 1, f4: 1}, {f2: 1, f5: 1},
        comb(g0, g1, 1), comb(g2, g3, 1), comb(g4, g5, 1),
    ]))
    blocks_spec.append(("diff_anti6", [
        {f0: 1, f3: -1}, {f1: 1, f4: -1}, {f2: 1, f5: -1},
        comb(g0, g1, -1), comb(g2, g3, -1), comb(g4, g5, -1),
    ]))
    if d >= 4:
        blocks_spec.append(("diff_std_sym3", [
            {(2, 2, 0, 1): 1, (3, 3, 0, 1): -1, (2, 2, 1, 0): 1, (3, 3, 1, 0): -1},
            {(0, 2, 2, 1): 1, (0, 3, 3, 1): -1, (1, 2, 2, 0): 1, (1, 3, 3, 0): -1},
            {(0, 2, 1, 2): 1, (0, 3, 1, 3): -1, (1, 2, 0, 2): 1, (1, 3, 0, 3): -1},
        ]))
        blocks_spec.append(("diff_std_anti3", [
            {(2, 2, 0, 1): 1, (3, 3, 0, 1): -1, (2, 2, 1, 0): -1, (3, 3, 1, 0): 1},
            {(0, 2, 2, 1): 1, (0, 3, 3, 1): -1, (1, 2, 2, 0): -1, (1, 3, 3, 0): 1},
            {(0, 2, 1, 2): 1, (0, 3, 1, 3): -1, (1, 2, 0, 2): -1, (1, 3, 0, 3): 1},
        ]))

    out = []
    for name, vecs in blocks_spec:
        bm = [mat_proj(vecs, pi, False) for pi in PERMS]
        gm = [mat_proj(vecs, pi, True) for pi in PERMS]
        out.append((name, bm, gm))
    return out


def build_poly_blocks_Zd() -> dict[str, tuple[list, list]]:
    """Interpolate all 9 blocks as exact quadratic polynomials in Z[d] from d=4,5,6 and verify at d=7,8."""
    e4 = {nm: (bm, gm) for nm, bm, gm in eval_unnorm_exact_int(4)}
    e5 = {nm: (bm, gm) for nm, bm, gm in eval_unnorm_exact_int(5)}
    e6 = {nm: (bm, gm) for nm, bm, gm in eval_unnorm_exact_int(6)}
    e7 = {nm: (bm, gm) for nm, bm, gm in eval_unnorm_exact_int(7)}
    e8 = {nm: (bm, gm) for nm, bm, gm in eval_unnorm_exact_int(8)}

    def interp_quad(y4: int, y5: int, y6: int, y7: int, y8: int) -> list[Fraction]:
        c = Fraction(y6 - 2 * y5 + y4, 2)
        b = Fraction(y5 - y4) - Fraction(9) * c
        a = Fraction(y4) - Fraction(4) * b - Fraction(16) * c
        if a + Fraction(7) * b + Fraction(49) * c != Fraction(y7):
            raise AssertionError("Polynomial interpolation mismatch at d=7")
        if a + Fraction(8) * b + Fraction(64) * c != Fraction(y8):
            raise AssertionError("Polynomial interpolation mismatch at d=8")
        return p_trim([a, b, c])

    poly_blocks = {}
    for nm in e4:
        n = len(e4[nm][0][0])
        bm_p = [
            [[interp_quad(e4[nm][0][k][i][j], e5[nm][0][k][i][j], e6[nm][0][k][i][j],
                          e7[nm][0][k][i][j], e8[nm][0][k][i][j])
              for j in range(n)] for i in range(n)]
            for k in range(24)
        ]
        gm_p = [
            [[interp_quad(e4[nm][1][k][i][j], e5[nm][1][k][i][j], e6[nm][1][k][i][j],
                          e7[nm][1][k][i][j], e8[nm][1][k][i][j])
              for j in range(n)] for i in range(n)]
            for k in range(24)
        ]
        poly_blocks[nm] = (bm_p, gm_p)
    return poly_blocks


# --- Core certificate verifiers (all reject adversarial tampering) ---

def verify_primal_witness(
    d: int,
    a: Fraction,
    c: Fraction,
    m: list[Fraction],
    scale_J: Fraction = Fraction(1),
    blocks_cache: list | None = None,
) -> dict:
    """Strictly verify a primal walled-Brauer witness (2a)-(2d) + NPT in exact Q."""
    assert_strict_int(d, "d")
    if d < 3:
        raise ValueError("d must be >= 3")
    if a < Fraction(1) or c < Fraction(0):
        raise ValueError("CP violation: require a >= 1 and c >= 0")
    if len(m) != 24:
        raise ValueError("m must have length 24")
    for i, j in HERM_PAIRS:
        if m[i] != m[j]:
            raise ValueError(f"Hermitian pairing violation at ({i}, {j})")

    ab = a + (a * Fraction(d) - Fraction(1)) * c
    if ab >= Fraction(d):
        raise ValueError(f"Not NPT: A/B = {frac_str(ab)} >= d = {d}")

    # Check all 6 disjoint 4-term (2d) equations
    rhs_list = [scale_J * a * c, Fraction(0), -scale_J * c, Fraction(0), -scale_J, scale_J * a]
    for idx_eq, ((i0, id_, ia, ib), rhs) in enumerate(zip(EQS_2D_RAW, rhs_list)):
        lhs = m[i0] + Fraction(d) * m[id_] + m[ia] + m[ib]
        if lhs != rhs:
            raise ValueError(f"Kernel eq (2d) #{idx_eq} failed: lhs={lhs} != rhs={rhs}")

    blks = blocks_cache if blocks_cache is not None else eval_unnorm_exact_int(d)
    min_piv: Fraction | None = None
    block_count = 0
    for nm, bm, gm in blks:
        n = len(bm[0])
        for mode in ("J+Q", "J-Q", "QG"):
            Mat = [[Fraction(0)] * n for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    jv = scale_J * (
                        a * c * Fraction(bm[0][i][j])
                        + a * Fraction(bm[5][i][j])
                        - c * Fraction(bm[14][i][j])
                        - Fraction(bm[16][i][j])
                    )
                    src = gm if mode == "QG" else bm
                    qv = Fraction(0)
                    for k in range(24):
                        if src[k][i][j] != 0 and m[k] != 0:
                            qv = qv + m[k] * Fraction(src[k][i][j])
                    if mode == "J+Q":
                        Mat[i][j] = jv + qv
                    elif mode == "J-Q":
                        Mat[i][j] = jv - qv
                    else:
                        Mat[i][j] = qv
            if mode == "J-Q" and nm in ("eq_triv4", "diff_sym6", "diff_anti6"):
                kv = [1, 1, 0, 0] if nm == "eq_triv4" else ([1, 1, 0, 1, 0, 0] if nm == "diff_sym6" else [1, -1, 0, 1, 0, 0])
                for i in range(n):
                    s = Fraction(0)
                    for j in range(n):
                        if kv[j] != 0:
                            s = s + Fraction(kv[j]) * Mat[i][j]
                    if s != 0:
                        raise ValueError(f"Exact kernel vector failed on {nm} row {i}")
                Mat = [[Mat[i][j] for j in range(1, n)] for i in range(1, n)]
            ok, pivs = exact_ldlt_psd(Mat, require_strict=False)
            if not ok:
                raise ValueError(f"Exact LDL^T PSD failed on d={d} block={nm} mode={mode}")
            for pv in pivs:
                if min_piv is None or pv < min_piv:
                    min_piv = pv
            block_count += 1

    return {
        "d": d,
        "a": frac_to_pair(a),
        "c": frac_to_pair(c),
        "AB": frac_to_pair(ab),
        "AB_dec": frac_str(ab, 6),
        "npt_margin_dec": frac_str(Fraction(d) - ab, 6),
        "blocks_verified": block_count,
        "min_ldlt_pivot_dec": frac_str(min_piv if min_piv is not None else Fraction(0), 6),
        "status": "PASS",
    }


def verify_all_d_poly_blocks(
    poly_blocks: dict[str, tuple[list, list]],
    block_names: list[str],
    c0_num: list[int],
    c1_num: list[int],
    c2_num: list[int],
    denom: int,
    d_min: int = 8,
) -> dict:
    """Verify exact Bareiss Sylvester minors have 100% strictly positive coefficients in t = d - d_min."""
    assert_strict_int(denom, "denom")
    assert_strict_int(d_min, "d_min")
    if denom <= 0:
        raise ValueError("denom must be > 0")
    C0 = [Fraction(assert_strict_int(x), denom) for x in c0_num]
    C1 = [Fraction(assert_strict_int(x), denom) for x in c1_num]
    C2 = [Fraction(assert_strict_int(x), denom) for x in c2_num]

    for i, j in HERM_PAIRS:
        if C0[i] != C0[j] or C1[i] != C1[j] or C2[i] != C2[j]:
            raise ValueError(f"Hermitian pairing violation at ({i}, {j})")

    rhs_list = [Fraction(5, 6), Fraction(0), Fraction(-1, 2), Fraction(0), Fraction(-1), Fraction(5, 3)]
    for (i0, id_, ia, ib), rhs in zip(EQS_2D_RAW, rhs_list):
        if C0[i0] + C1[id_] + C0[ia] + C0[ib] != rhs:
            raise ValueError("d^0 kernel polynomial identity failed")
        if C1[i0] + C2[id_] + C1[ia] + C1[ib] != 0:
            raise ValueError("d^-1 kernel polynomial identity failed")
        if C2[i0] + C2[ia] + C2[ib] != 0:
            raise ValueError("d^-2 kernel polynomial identity failed")

    J_coeffs = {0: Fraction(5, 6), 5: Fraction(5, 3), 14: Fraction(-1, 2), 16: Fraction(-1)}
    summary = []
    total_minors = 0
    for nm in block_names:
        bm, gm = poly_blocks[nm]
        n = len(bm[0])
        for mode in ("J+Q", "J-Q", "QG"):
            M = [[[Fraction(0)] for _ in range(n)] for _ in range(n)]
            for k in range(24):
                q_poly = [C2[k], C1[k], C0[k]]
                j_poly = [Fraction(0), Fraction(0), J_coeffs.get(k, Fraction(0))]
                if mode == "J+Q":
                    coeff = p_add(j_poly, q_poly)
                elif mode == "J-Q":
                    coeff = p_sub(j_poly, q_poly)
                else:
                    coeff = q_poly
                if coeff == [Fraction(0)]:
                    continue
                src = gm[k] if mode == "QG" else bm[k]
                for i in range(n):
                    for j in range(n):
                        if src[i][j] != [Fraction(0)]:
                            M[i][j] = p_add(M[i][j], p_mul(coeff, src[i][j]))
            if mode == "J-Q" and nm in ("eq_triv4", "diff_sym6", "diff_anti6"):
                kv = [1, 1, 0, 0] if nm == "eq_triv4" else ([1, 1, 0, 1, 0, 0] if nm == "diff_sym6" else [1, -1, 0, 1, 0, 0])
                for i in range(n):
                    s = [Fraction(0)]
                    for j in range(n):
                        if kv[j] != 0:
                            s = p_add(s, p_scale(Fraction(kv[j]), M[i][j]))
                    if s != [Fraction(0)]:
                        raise ValueError(f"Symbolic kernel check failed on {nm} row {i}")
                M = [[M[i][j] for j in range(1, n)] for i in range(1, n)]

            minors = bareiss_leading_minors(M)
            max_deg = 0
            for idx_m, m_poly in enumerate(minors):
                mt = p_shift(m_poly, d_min)
                if mt[0] <= 0:
                    raise ValueError(f"Non-positive constant term at d={d_min} on {nm} {mode} minor {idx_m + 1}")
                for c_idx, c_val in enumerate(mt):
                    if c_val < 0:
                        raise ValueError(f"Negative shifted coeff at t^{c_idx} on {nm} {mode} minor {idx_m + 1}")
                if len(mt) - 1 > max_deg:
                    max_deg = len(mt) - 1
                total_minors += 1
            summary.append({"block": nm, "mode": mode, "dim": len(M), "minors": len(minors), "max_deg": max_deg})

    return {
        "d_min": d_min,
        "blocks_checked": block_names,
        "total_sylvester_minors_positive": total_minors,
        "details": summary,
        "status": "PASS",
    }


def verify_dual_cover(
    d: int,
    certs: list[dict],
    expected_left: Fraction,
    expected_right: Fraction,
    blocks_cache: list | None = None,
) -> dict:
    """Verify contiguous McCormick dual SDP certificates proving min(a+dx-c) > d on [expected_left, expected_right]."""
    assert_strict_int(d, "d")
    if not certs:
        raise ValueError("empty dual cover")
    blks = blocks_cache if blocks_cache is not None else eval_unnorm_exact_int(d)

    # Precompute 17-var Hermitian basis
    H_cols: list[list[int]] = []
    for k in SELF_ADJ:
        v = [0] * 24
        v[k] = 1
        H_cols.append(v)
    for i, j in HERM_PAIRS:
        v = [0] * 24
        v[i] = 1
        v[j] = 1
        H_cols.append(v)

    B_sym_i = []
    G_sym_i = []
    J_lin_i = []
    for nm, bm, gm in blks:
        n = len(bm[0])
        bs = [
            [[sum(H_cols[p][k] * bm[k][i][j] for k in range(24)) for j in range(n)] for i in range(n)]
            for p in range(17)
        ]
        gs = [
            [[sum(H_cols[p][k] * gm[k][i][j] for k in range(24)) for j in range(n)] for i in range(n)]
            for p in range(17)
        ]
        B_sym_i.append(bs)
        G_sym_i.append(gs)
        J_lin_i.append((bm[0], bm[5], [[-x for x in row] for row in bm[14]], [[-x for x in row] for row in bm[16]]))

    E_int = [
        [H_cols[p][i0] + d * H_cols[p][id_] + H_cols[p][ia] + H_cols[p][ib] for p in range(17)]
        for (i0, id_, ia, ib) in EQS_2D_RAW
    ]

    cur = expected_left
    min_lb: Fraction | None = None
    total_dual_blocks = 0
    interval_summaries = []

    for idx_c, cert in enumerate(certs):
        if assert_strict_int(cert["d"], "cert.d") != d:
            raise ValueError(f"cert #{idx_c} d mismatch")
        aL = pair_to_frac(cert["aL"], "aL")
        aU = pair_to_frac(cert["aU"], "aU")
        if aL != cur:
            raise ValueError(f"Discontinuous cover at cert #{idx_c}: expected aL={cur}, got {aL}")
        if aU <= aL:
            raise ValueError(f"Invalid interval [{aL}, {aU}]")
        cur = aU

        s_q = [pair_to_frac(x, f"s[{i}]") for i, x in enumerate(cert["s"])]
        if len(s_q) != 5 or any(x < 0 for x in s_q):
            raise ValueError("Dual multipliers s must be length 5 and >= 0")
        yeq_q = [pair_to_frac(x, f"yeq[{i}]") for i, x in enumerate(cert["yeq"])]
        if len(yeq_q) != 6:
            raise ValueError("yeq must have length 6")

        def parse_Y(key: str) -> list[list[list[Fraction]]]:
            arr = cert[key]
            if len(arr) != len(blks):
                raise ValueError(f"{key} block count mismatch")
            out_y = []
            for b, M_raw in enumerate(arr):
                n = len(blks[b][1][0])
                if len(M_raw) != n or any(len(row) != n for row in M_raw):
                    raise ValueError(f"{key}[{b}] dimension mismatch")
                M_f = [[pair_to_frac(M_raw[i][j], f"{key}[{b}][{i}][{j}]") for j in range(n)] for i in range(n)]
                ok, _ = exact_ldlt_psd(M_f, require_strict=False)
                if not ok:
                    raise ValueError(f"Dual block {key}[{b}] NOT PSD at d={d} interval #{idx_c}")
                out_y.append(M_f)
            return out_y

        Yp_q = parse_Y("Yp")
        Ym_q = parse_Y("Ym")
        Yg_q = parse_Y("Yg")
        total_dual_blocks += 3 * len(blks)

        def mat_ip(M1: list[list[Fraction]], M2: list[list[int]]) -> Fraction:
            n = len(M1)
            acc = Fraction(0)
            for i in range(n):
                for j in range(n):
                    if M2[i][j] != 0 and M1[i][j] != 0:
                        acc = acc + M1[i][j] * Fraction(M2[i][j])
            return acc

        def mat_add(M1: list[list[Fraction]], M2: list[list[Fraction]]) -> list[list[Fraction]]:
            n = len(M1)
            return [[M1[i][j] + M2[i][j] for j in range(n)] for i in range(n)]

        def mat_sub(M1: list[list[Fraction]], M2: list[list[Fraction]]) -> list[list[Fraction]]:
            n = len(M1)
            return [[M1[i][j] - M2[i][j] for j in range(n)] for i in range(n)]

        Ysum = [mat_add(Yp_q[b], Ym_q[b]) for b in range(len(blks))]
        Ydif = [mat_sub(Yp_q[b], Ym_q[b]) for b in range(len(blks))]

        # Check all 20 exact stationarity equations == 0
        stat_a = Fraction(1) - s_q[0] + s_q[1] + yeq_q[5]
        stat_c = Fraction(-1) - s_q[2] + aL * s_q[3] - aU * s_q[4] - yeq_q[2]
        stat_x = Fraction(d) - s_q[3] + s_q[4] + yeq_q[0]
        for b in range(len(blks)):
            stat_a = stat_a - mat_ip(Ysum[b], J_lin_i[b][1])
            stat_c = stat_c - mat_ip(Ysum[b], J_lin_i[b][2])
            stat_x = stat_x - mat_ip(Ysum[b], J_lin_i[b][0])
        if stat_a != 0 or stat_c != 0 or stat_x != 0:
            raise ValueError(f"Dual (a,c,x) stationarity nonzero at d={d} interval #{idx_c}")

        for p in range(17):
            st_p = Fraction(0)
            for b in range(len(blks)):
                st_p = st_p - mat_ip(Ydif[b], B_sym_i[b][p]) - mat_ip(Yg_q[b], G_sym_i[b][p])
            for r in range(6):
                if E_int[r][p] != 0:
                    st_p = st_p - yeq_q[r] * Fraction(E_int[r][p])
            if st_p != 0:
                raise ValueError(f"Dual theta[{p}] stationarity nonzero at d={d} interval #{idx_c}")

        lb_q = s_q[0] * aL - s_q[1] * aU - yeq_q[4]
        for b in range(len(blks)):
            lb_q = lb_q - mat_ip(Ysum[b], J_lin_i[b][3])
        if lb_q <= Fraction(d):
            raise ValueError(f"Dual lower bound {frac_str(lb_q)} <= d={d} on [{aL}, {aU}]")
        if min_lb is None or lb_q < min_lb:
            min_lb = lb_q
        interval_summaries.append({
            "aL": frac_to_pair(aL),
            "aU": frac_to_pair(aU),
            "dual_lb_dec": frac_str(lb_q, 6),
        })

    if cur != expected_right:
        raise ValueError(f"Cover ended at {cur}, expected {expected_right}")

    return {
        "d": d,
        "intervals_covered": len(certs),
        "range": [frac_to_pair(expected_left), frac_to_pair(expected_right)],
        "dual_psd_blocks_verified": total_dual_blocks,
        "min_dual_lb": frac_to_pair(min_lb if min_lb is not None else Fraction(0)),
        "min_dual_lb_dec": frac_str(min_lb if min_lb is not None else Fraction(0), 6),
        "strictly_gt_d": True,
        "intervals": interval_summaries,
        "status": "PASS",
    }


def generate_all_certificates(repo_root: Path, write_to_disk: bool = True) -> dict:
    """Generate and verify all 16 SHA-256 certificates under NPT-WALLED-BRAUER-1.0."""
    data_path = repo_root.joinpath("data", "witnesses_exact.json")
    raw = json.loads(data_path.read_text(encoding="utf-8"))
    duals = raw["duals"]
    primals = raw["primals"]

    poly_blocks = build_poly_blocks_Zd()
    blks_cache = {d: eval_unnorm_exact_int(d) for d in (3, 4, 5, 6, 7, 8)}

    # C01: Exact Z[d] interpolation & phase-block dimension accounting
    dim_checks = []
    for d in (4, 5, 6, 7, 8, 16, 100):
        lhs = (
            d * (d - 1)
            + 3 * d * (d - 1) * (d - 2)
            + d * (d - 1) * (d - 2) * (d - 3)
            + d * (3 * d - 2)
            + (d * (d - 1) * (6 * d - 6)) // 2
        )
        d4 = d * d * d * d
        if lhs != d4:
            raise AssertionError(f"d^4 dimension check failed at d={d}")
        dim_checks.append({"d": d, "d4": d4, "blk_eq": 3 * d - 2, "blk_diff": 6 * d - 6})
    c01 = {
        "id": "C01",
        "title": "Exact Z[d] walled-Brauer isotypic block interpolation & d^4 accounting",
        "num_isotypic_blocks_d_ge_4": len(poly_blocks),
        "block_dims": {nm: len(bm[0]) for nm, (bm, _) in poly_blocks.items()},
        "hermitian_dim": len(SELF_ADJ) + len(HERM_PAIRS),
        "dimension_checks": dim_checks,
        "status": "PASS",
    }

    # C02: Independent exact LDL^T certification of Faisal's d=8 witness (23/3)
    faisal_m = [Fraction(x, 40) for x in FAISAL_M_NUM]
    c02_core = verify_primal_witness(
        8, Fraction(5, 3), Fraction(18, 37), faisal_m, scale_J=Fraction(111), blocks_cache=blks_cache[8]
    )
    c02 = {"id": "C02", "title": "Independent exact-Q LDL^T certification of Faisal d=8 (23/3)", **c02_core}

    # C03: Sharp d=8 witness #1 (a=8/5, c=63/125 -> A/B = 4717/625 = 7.5472)
    p_d8_1 = primals[0]
    c03_core = verify_primal_witness(
        8, pair_to_frac(p_d8_1["a"]), pair_to_frac(p_d8_1["c"]),
        [pair_to_frac(x) for x in p_d8_1["m"]], blocks_cache=blks_cache[8],
    )
    c03 = {"id": "C03", "title": "Sharp d=8 witness #1 (a=8/5, c=63/125 -> A/B=7.5472, +35.8% NPT margin)", **c03_core}

    # C04: Sharp d=8 witness #2 (a=8/5, c=101/200 -> A/B = 7559/1000 = 7.559)
    p_d8_2 = primals[1]
    c04_core = verify_primal_witness(
        8, pair_to_frac(p_d8_2["a"]), pair_to_frac(p_d8_2["c"]),
        [pair_to_frac(x) for x in p_d8_2["m"]], blocks_cache=blks_cache[8],
    )
    c04 = {"id": "C04", "title": "Sharp d=8 witness #2 (a=8/5, c=101/200 -> A/B=7.559, +32.3% NPT margin)", **c04_core}

    # C05-C08: Universal all-d >= 8 witness Bareiss Sylvester polynomial minors (102/102 positive in t = d-8)
    c05 = {"id": "C05", "title": "All-d>=8 symbolic Sylvester minors: b1, b3, b6",
           **verify_all_d_poly_blocks(poly_blocks, ["b1", "b3", "b6"], ALL_D_C0_NUM, ALL_D_C1_NUM, ALL_D_C2_NUM, ALL_D_DENOM)}
    c06 = {"id": "C06", "title": "All-d>=8 symbolic Sylvester minors: eq_triv4, eq_std3",
           **verify_all_d_poly_blocks(poly_blocks, ["eq_triv4", "eq_std3"], ALL_D_C0_NUM, ALL_D_C1_NUM, ALL_D_C2_NUM, ALL_D_DENOM)}
    c07 = {"id": "C07", "title": "All-d>=8 symbolic Sylvester minors: diff_sym6, diff_anti6",
           **verify_all_d_poly_blocks(poly_blocks, ["diff_sym6", "diff_anti6"], ALL_D_C0_NUM, ALL_D_C1_NUM, ALL_D_C2_NUM, ALL_D_DENOM)}
    c08 = {"id": "C08", "title": "All-d>=8 symbolic Sylvester minors: diff_std_sym3, diff_std_anti3",
           **verify_all_d_poly_blocks(poly_blocks, ["diff_std_sym3", "diff_std_anti3"], ALL_D_C0_NUM, ALL_D_C1_NUM, ALL_D_C2_NUM, ALL_D_DENOM)}

    # C09-C14: Unconditional exact-Q McCormick dual SDP impossibility certificates for d = 3, 4, 5, 6, 7
    c09 = {"id": "C09", "title": "Unconditional exact-Q dual SDP impossibility at d=3",
           **verify_dual_cover(3, duals["3"], Fraction(1), Fraction(3), blks_cache[3])}
    c10 = {"id": "C10", "title": "Unconditional exact-Q dual SDP impossibility at d=4",
           **verify_dual_cover(4, duals["4"], Fraction(1), Fraction(4), blks_cache[4])}
    c11 = {"id": "C11", "title": "Unconditional exact-Q dual SDP impossibility at d=5",
           **verify_dual_cover(5, duals["5"], Fraction(1), Fraction(5), blks_cache[5])}
    c12 = {"id": "C12", "title": "Unconditional exact-Q dual SDP impossibility at d=6",
           **verify_dual_cover(6, duals["6"], Fraction(1), Fraction(6), blks_cache[6])}
    c13 = {"id": "C13", "title": "Unconditional exact-Q dual SDP impossibility at d=7 (left half [1, 33/20])",
           **verify_dual_cover(7, duals["7"][:6], Fraction(1), Fraction(33, 20), blks_cache[7])}
    c14 = {"id": "C14", "title": "Unconditional exact-Q dual SDP impossibility at d=7 (right half [33/20, 7])",
           **verify_dual_cover(7, duals["7"][6:], Fraction(33, 20), Fraction(7), blks_cache[7])}

    def eval_poly_blks(d_val: int) -> list:
        out_b = []
        df = Fraction(d_val)
        for nm, (bm_p, gm_p) in poly_blocks.items():
            n = len(bm_p[0])
            bm = [[[int(p_eval(bm_p[k][i][j], df)) for j in range(n)] for i in range(n)] for k in range(24)]
            gm = [[[int(p_eval(gm_p[k][i][j], df)) for j in range(n)] for i in range(n)] for k in range(24)]
            out_b.append((nm, bm, gm))
        return out_b

    # C15-C16: Sublinear O(sqrt(d)) exact witnesses at d = 16, 25, 36 and d = 64, 100 + AST audit
    c15_items = []
    for p_item in primals[2:5]:
        c15_items.append(verify_primal_witness(
            p_item["d"], pair_to_frac(p_item["a"]), pair_to_frac(p_item["c"]),
            [pair_to_frac(x) for x in p_item["m"]], blocks_cache=eval_poly_blks(p_item["d"]),
        ))
    c15 = {
        "id": "C15",
        "title": "Sublinear O(sqrt(d)) exact-Q NPT witnesses at d=16, 25, 36",
        "witnesses": c15_items,
        "status": "PASS",
    }

    c16_items = []
    for p_item in primals[5:7]:
        c16_items.append(verify_primal_witness(
            p_item["d"], pair_to_frac(p_item["a"]), pair_to_frac(p_item["c"]),
            [pair_to_frac(x) for x in p_item["m"]], blocks_cache=eval_poly_blks(p_item["d"]),
        ))
    ast_res = audit_zero_float_ast(Path(__file__).resolve())
    c16 = {
        "id": "C16",
        "title": "Sublinear O(sqrt(d)) exact-Q NPT witnesses at d=64, 100 & zero-float AST self-audit",
        "witnesses": c16_items,
        "ast_audit": ast_res,
        "status": "PASS",
    }

    certs = [c01, c02, c03, c04, c05, c06, c07, c08, c09, c10, c11, c12, c13, c14, c15, c16]
    cert_dir = repo_root.joinpath("certificates")
    manifest_entries = []
    if write_to_disk:
        cert_dir.mkdir(parents=True, exist_ok=True)
    for cert in certs:
        payload = json.dumps(cert, indent=2, sort_keys=True) + "\n"
        digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
        fname = f"{cert['id']}.json"
        if write_to_disk:
            cert_dir.joinpath(fname).write_text(payload, encoding="utf-8", newline="\n")
        manifest_entries.append({"id": cert["id"], "file": fname, "sha256": digest, "title": cert["title"]})

    manifest = {
        "protocol": PROTOCOL,
        "certificate_count": len(manifest_entries),
        "certificates": manifest_entries,
    }
    manifest_text = json.dumps(manifest, indent=2, sort_keys=True) + "\n"
    manifest_sha = hashlib.sha256(manifest_text.encode("utf-8")).hexdigest()
    if write_to_disk:
        cert_dir.joinpath("MANIFEST.json").write_text(manifest_text, encoding="utf-8", newline="\n")

    return {"manifest": manifest, "manifest_sha256": manifest_sha, "certs": {c["id"]: c for c in certs}}


if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    res = generate_all_certificates(root, write_to_disk=True)
    print(f"[{PROTOCOL}] ALL {res['manifest']['certificate_count']}/16 CERTIFICATES PASS")
    print(f"MANIFEST.json SHA-256: {res['manifest_sha256']}")
    for entry in res["manifest"]["certificates"]:
        print(f"  {entry['id']}  {entry['sha256'][:16]}  {entry['title']}")
