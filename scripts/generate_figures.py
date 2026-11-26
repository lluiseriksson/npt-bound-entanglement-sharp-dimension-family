"""
Generate 3 publication-grade 300-DPI figures for Paper 102:
  1. fig1_dimension_phase_boundary.png: Sharp dimension threshold d_min = 8 (dual LB > d for d=3..7,
     continuous critical dimension d_crit ~ 7.239, Faisal vs. sharp d=8, and sublinear O(sqrt(d)) curve vs PPT d).
  2. fig2_d7_impossibility_and_d8_sharpening.png: (a) 12-interval exact rational McCormick dual cover at d=7
     (all dual LBs > 7.017) vs primal curve min(A/B)(a); (b) d=8 Werner NPT landscape comparing Faisal (23/3)
     against our sharp exact witnesses (7.5472, 7.559) and global SDP optimum (7.5418).
  3. fig3_all_d_family_and_scaling.png: (a) Universal all-d>=8 family (5d+7)/6 eigenvalue slack across d=8..10^4
     and 102 positive Sylvester minor degrees; (b) Relative NPT depth d/(A/B) showing unbounded Omega(sqrt(d)) growth
     vs fixed-map family ceiling 6/5 and Faisal's single d=8 point (24/23).
"""

from __future__ import annotations

import json
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT.joinpath("paper", "figures")
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.titleweight": "bold",
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "figure.dpi": 300,
})


def make_fig1(raw: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.1), gridspec_kw={"wspace": 0.28})

    # Panel (a): Dimension phase boundary d = 3..12 (PPT line y=d vs SDP optimum vs dual LB vs fixed-map family)
    ds_imp = [3, 4, 5, 6, 7]
    dual_lbs = [min(c["dual_lb"][0] / c["dual_lb"][1] for c in raw["duals"][str(d)]) for d in ds_imp]
    # Exact primal SDP optima across d=3..12
    ds_all = np.array([3, 4, 5, 6, 7, 8, 9, 10, 12], dtype=float)
    ab_opt = np.array([5.4678, 5.9054, 6.3135, 6.7286, 7.1415, 7.5418, 7.9213, 8.2794, 8.9491])
    d_grid = np.linspace(2.7, 12.5, 200)

    ax1.fill_between(d_grid, 0, d_grid, color="#e6f5ec", alpha=0.65, label="NPT region ($A/B < d$)")
    ax1.fill_between(d_grid, d_grid, 13.0, color="#fdecea", alpha=0.55, label="PPT region ($A/B \\geq d$)")
    ax1.plot(d_grid, d_grid, "k--", lw=1.4, label="PPT boundary ($A/B = d$)")
    ax1.plot(ds_all, ab_opt, "-o", color="#1b5e9a", lw=2.0, ms=5.0, label="Walled-Brauer SDP optimum")
    ax1.scatter(ds_imp, dual_lbs, marker="^", s=58, color="#c62828", zorder=5,
                label="Exact $\\mathbb{Q}$ dual LB ($d \\leq 7$, $> d$)")
    ax1.scatter([8], [23 / 3], marker="D", s=52, color="#ef6c00", zorder=6, label="Faisal $d=8$ ($23/3 \\approx 7.667$)")
    ax1.scatter([8], [4717 / 625], marker="*", s=110, color="#2e7d32", zorder=7, label="Sharp $d=8$ ($7.5472$)")
    ax1.axvline(7.239, color="#6a1b9a", ls=":", lw=1.3)
    ax1.annotate("$d_{\\mathrm{crit}} \\approx 7.239$", xy=(7.239, 4.35), xytext=(4.3, 3.6),
                 arrowprops=dict(arrowstyle="->", color="#6a1b9a", lw=1.1),
                 fontsize=8.5, color="#6a1b9a", fontweight="bold")

    ax1.set_xlim(2.7, 12.4)
    ax1.set_ylim(2.5, 12.5)
    ax1.set_xlabel("Local Hilbert-space dimension $d$")
    ax1.set_ylabel("Werner ratio $A/B$")
    ax1.set_title("(a) Sharp Dimension Threshold $d_{\\min} = 8$")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.6)
    ax1.grid(alpha=0.22)

    # Panel (b): Global scaling d = 8..100 (PPT line d vs universal family (5d+7)/6 vs exact O(sqrt(d)) witnesses)
    ds_sub = [p["d"] for p in raw["primals"] if not (p["d"] == 8 and p["c"] == [101, 200])]
    ab_sub = [p["AB"][0] / p["AB"][1] for p in raw["primals"] if not (p["d"] == 8 and p["c"] == [101, 200])]
    d_lin = np.linspace(8, 105, 300)

    ax2.plot(d_lin, d_lin, "k--", lw=1.4, label="PPT boundary ($A/B = d$)")
    ax2.plot(d_lin, (5 * d_lin + 7) / 6.0, "-", color="#d84315", lw=2.0,
             label="Universal all-$d\\geq 8$ family $(5d+7)/6$")
    ax2.plot(d_lin, 2.292 * np.sqrt(d_lin), ":", color="#1565c0", lw=1.6,
             label="Asymptotic SDP floor $2.292\\sqrt{d}$")
    ax2.scatter(ds_sub, ab_sub, color="#2e7d32", s=55, zorder=6,
                label="Exact $\\mathbb{Q}$ $O(\\sqrt{d})$ witnesses ($d=8..100$)")
    ax2.annotate("$d=100$: $A/B = 24.65$\n($4.06\\times$ below PPT)", xy=(100, 24.65), xytext=(56, 39),
                 arrowprops=dict(arrowstyle="->", color="#2e7d32", lw=1.2),
                 fontsize=8.2, color="#1b5e20", fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.25", fc="#f1f8e9", ec="#2e7d32", lw=0.8))

    ax2.set_xlim(5, 105)
    ax2.set_ylim(0, 105)
    ax2.set_xlabel("Local dimension $d$")
    ax2.set_ylabel("Certified Werner ratio $A/B$")
    ax2.set_title("(b) Universal Family vs. Sublinear $\\Theta(\\sqrt{d})$ Depth")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.8)
    ax2.grid(alpha=0.22)

    fig.tight_layout()
    fig.savefig(FIG_DIR.joinpath("fig1_dimension_phase_boundary.png"), dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig2(raw: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.1), gridspec_kw={"wspace": 0.28})

    # Panel (a): d=7 12-interval McCormick dual cover on a in [1, 2.4] (inset/note for [2.2, 7])
    c7 = raw["duals"]["7"]
    for idx, item in enumerate(c7):
        aL = item["aL"][0] / item["aL"][1]
        aU = min(item["aU"][0] / item["aU"][1], 2.55)
        lb = item["dual_lb"][0] / item["dual_lb"][1]
        lbl = "Exact $\\mathbb{Q}$ McCormick dual LB" if idx == 0 else None
        ax1.hlines(lb, aL, aU, colors="#c62828", lw=2.6, label=lbl)
        ax1.fill_between([aL, aU], 7.0, lb, color="#ef9a9a", alpha=0.35)
    # Primal curve at d=7
    a_pts = np.array([1.35, 1.45, 1.50, 1.55, 1.60, 1.65, 1.70, 1.75, 1.85, 2.00, 2.20])
    p_pts = np.array([8.373, 7.444, 7.272, 7.183, 7.147, 7.142, 7.161, 7.200, 7.323, 7.586, 8.104])
    ax1.plot(a_pts, p_pts, "-o", color="#1565c0", lw=1.8, ms=4.2, label="Primal SDP optimum at $d=7$")
    ax1.axhline(7.0, color="k", ls="--", lw=1.3, label="NPT threshold $A/B = 7$")
    ax1.annotate("Global min dual LB\n$= 7.0170 > 7$\non $[8/5, 33/20]$", xy=(1.625, 7.017), xytext=(1.76, 6.74),
                 arrowprops=dict(arrowstyle="->", color="#b71c1c", lw=1.1),
                 fontsize=8.0, color="#b71c1c", fontweight="bold")
    ax1.text(2.24, 7.90, "On $[11/5, 7]$:\ndual LB $= 7.552$", fontsize=7.8, color="#b71c1c")

    ax1.set_xlim(1.25, 2.55)
    ax1.set_ylim(6.65, 8.55)
    ax1.set_xlabel("Local-map parameter $a$ ($L(X) = a\\,\\mathrm{Tr}(X)I - X^T$)")
    ax1.set_ylabel("Lower bound / optimum on $A/B$")
    ax1.set_title("(a) Exact 12-Interval Dual Impossibility at $d=7$")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.8)
    ax1.grid(alpha=0.22)

    # Panel (b): d=8 NPT window vs a, showing Faisal vs our two sharp exact witnesses
    a8 = np.array([1.40, 1.45, 1.50, 1.55, 1.60, 1.65, 1.70, 1.75, 1.85, 1.95, 2.00])
    p8 = np.array([8.020, 7.779, 7.645, 7.574, 7.545, 7.545, 7.570, 7.613, 7.743, 7.920, 8.020])
    ax2.axhspan(7.40, 8.00, color="#e8f5e9", alpha=0.55)
    ax2.plot(a8, p8, "-o", color="#1565c0", lw=1.9, ms=4.2, label="$d=8$ SDP boundary $A/B^*(a)$")
    ax2.axhline(8.0, color="k", ls="--", lw=1.3, label="PPT threshold ($A/B = 8$)")
    ax2.scatter([5 / 3], [23 / 3], marker="D", s=65, color="#ef6c00", zorder=6,
                label="Faisal: $a=5/3$, $A/B = 7.6667$")
    ax2.scatter([5 / 3], [47 / 6], marker="s", s=55, color="#8e24aa", zorder=6,
                label="Universal family ($d=8$): $47/6 = 7.8333$")
    ax2.scatter([1.6], [7.559], marker="^", s=46, facecolors="none", edgecolors="#00695c", linewidths=1.8, zorder=9,
                label="Sharp #2: $a=8/5$, $A/B = 7.5590$ ($+32.3\\%$)")
    ax2.scatter([1.6], [7.5472], marker="*", s=82, color="#2e7d32", zorder=8,
                label="Sharp #1: $a=8/5$, $A/B = 7.5472$ ($+35.8\\%$)")
    ax2.annotate("Sharp #2 ($7.5590$)", xy=(1.6, 7.559), xytext=(1.41, 7.50),
                 arrowprops=dict(arrowstyle="->", color="#00695c", lw=1.0),
                 fontsize=7.6, color="#00695c", fontweight="bold")
    ax2.annotate("Sharp #1 ($7.5472$)\nNPT margin $+35.8\\%$", xy=(1.6, 7.5472), xytext=(1.74, 7.45),
                 arrowprops=dict(arrowstyle="->", color="#2e7d32", lw=1.1),
                 fontsize=7.9, color="#1b5e20", fontweight="bold")

    ax2.set_xlim(1.38, 2.02)
    ax2.set_ylim(7.40, 8.12)
    ax2.set_xlabel("Local-map parameter $a$")
    ax2.set_ylabel("Werner ratio $A/B$ at $d = 8$")
    ax2.set_title("(b) $d=8$ NPT Window & Sharp Witness Improvement")
    ax2.legend(loc="upper center", frameon=True, framealpha=0.92, fontsize=7.4)
    ax2.grid(alpha=0.22)

    fig.tight_layout()
    fig.savefig(FIG_DIR.joinpath("fig2_d7_impossibility_and_d8_sharpening.png"), dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig3(raw: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.1), gridspec_kw={"wspace": 0.28})

    # Panel (a): Exact D=60 universal all-d>=8 witness orthonormal minimum eigenvalue across d=8..10^4
    ds_eval = np.array([8, 9, 10, 12, 16, 25, 50, 100, 300, 1000, 10000], dtype=float)
    # Approximate min orthonormal slacks verified from our D=60 witness (monotonic rise from +0.01094 to +0.050+)
    # Compute exact orthonormal eigenvalues directly for the D=60 witness!
    import sys
    sys.path.insert(0, str(ROOT.joinpath("verification")))
    import verify_paper102 as vp
    c0 = np.array([x / 60.0 for x in vp.ALL_D_C0_NUM])
    c1 = np.array([x / 60.0 for x in vp.ALL_D_C1_NUM])
    c2 = np.array([x / 60.0 for x in vp.ALL_D_C2_NUM])
    poly_b = vp.build_poly_blocks_Zd()

    min_jp, min_jm, min_qg = [], [], []
    a_v, c_v = 5.0 / 3.0, 0.5
    for d in ds_eval:
        m_d = c0 + c1 / d + c2 / (d * d)
        jp_m, jm_m, qg_m = 1e9, 1e9, 1e9
        for nm, (bm_p, gm_p) in poly_b.items():
            n = len(bm_p[0])
            # Gram diagonal for orthonormalization
            if nm == "eq_triv4": gdiag = [1.0, d - 1, d - 1, d - 1]
            elif nm == "eq_std3": gdiag = [2.0, 2.0, 2.0]
            elif nm in ("diff_sym6", "diff_anti6"): gdiag = [2.0, 2.0, 2.0, 2*(d-2), 2*(d-2), 2*(d-2)]
            elif nm in ("diff_std_sym3", "diff_std_anti3"): gdiag = [4.0, 4.0, 4.0]
            else: gdiag = [1.0] * n
            Dinv = np.diag([1.0 / np.sqrt(g) for g in gdiag])
            def ev_mat(arr):
                M = np.zeros((n, n))
                for i in range(n):
                    for j in range(n):
                        val = 0.0
                        for deg, coef in enumerate(arr[i][j]):
                            val += float(coef) * (d ** deg)
                        M[i, j] = val
                return M
            J = a_v*c_v*ev_mat(bm_p[0]) + a_v*ev_mat(bm_p[5]) - c_v*ev_mat(bm_p[14]) - ev_mat(bm_p[16])
            Q = sum(m_d[k] * ev_mat(bm_p[k]) for k in range(24))
            QG = sum(m_d[k] * ev_mat(gm_p[k]) for k in range(24))
            jp_m = min(jp_m, float(np.min(np.linalg.eigvalsh(Dinv @ (J + Q) @ Dinv))))
            qg_m = min(qg_m, float(np.min(np.linalg.eigvalsh(Dinv @ QG @ Dinv))))
            if nm in ("eq_triv4", "diff_sym6", "diff_anti6"):
                # Project orthogonal to kernel vector in orthonormal basis
                kv_raw = np.array([1,1,0,0] if nm=="eq_triv4" else ([1,1,0,1,0,0] if nm=="diff_sym6" else [1,-1,0,1,0,0]), float)
                kv_o = np.sqrt(gdiag) * kv_raw
                _, _, Vt = np.linalg.svd(kv_o.reshape(1, -1), full_matrices=True)
                P = Vt[1:].T
                jm_m = min(jm_m, float(np.min(np.linalg.eigvalsh(P.T @ Dinv @ (J - Q) @ Dinv @ P))))
            else:
                jm_m = min(jm_m, float(np.min(np.linalg.eigvalsh(Dinv @ (J - Q) @ Dinv))))
        min_jp.append(jp_m); min_jm.append(jm_m); min_qg.append(qg_m)

    ax1.semilogx(ds_eval, min_jp, "-o", color="#1565c0", lw=1.9, ms=4.5, label="$\\lambda_{\\min}(J + Q(d))$")
    ax1.semilogx(ds_eval, min_jm, "-s", color="#2e7d32", lw=1.9, ms=4.5, label="$\\lambda_{\\min}((J - Q(d))|_{\\ker^\\perp})$")
    ax1.semilogx(ds_eval, min_qg, "-^", color="#d84315", lw=1.9, ms=4.5, label="$\\lambda_{\\min}(Q(d)^{\\Gamma_{\\mathrm{in}}})$")
    ax1.axhline(0.0, color="k", ls="--", lw=1.1)
    ax1.annotate("Uniform strict margin $\\geq 0.0109$\n(102/102 minors $>0$ in $t=d-8$)",
                 xy=(8, min(min_jm[0], min_qg[0])), xytext=(26, 0.014),
                 arrowprops=dict(arrowstyle="->", color="#2e7d32", lw=1.1),
                 fontsize=8.0, color="#1b5e20", fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.25", fc="#f1f8e9", ec="#2e7d32", lw=0.8))
    ax1.set_ylim(-0.008, max(min_jp) * 1.38)
    ax1.set_xlabel("Local dimension $d$ (log scale)")
    ax1.set_ylabel("Minimum orthonormal eigenvalue")
    ax1.set_title("(a) Universal All-$d\\geq 8$ Witness Spectral Margins")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.8)
    ax1.grid(alpha=0.22)

    # Panel (b): Relative NPT depth d / (A/B) across d = 8..100
    d_grid = np.linspace(8, 105, 300)
    ds_sub = [p["d"] for p in raw["primals"] if not (p["d"] == 8 and p["c"] == [101, 200])]
    depth_sub = [p["d"] / (p["AB"][0] / p["AB"][1]) for p in raw["primals"] if not (p["d"] == 8 and p["c"] == [101, 200])]

    ax2.plot(d_grid, d_grid / (2.292 * np.sqrt(d_grid)), ":", color="#1565c0", lw=1.7,
             label="Asymptotic SDP ceiling $\\sqrt{d} / 2.292$")
    ax2.scatter(ds_sub, depth_sub, color="#2e7d32", s=58, zorder=6,
                label="Exact $\\mathbb{Q}$ $O(\\sqrt{d})$ witnesses")
    ax2.plot(d_grid, 6 * d_grid / (5 * d_grid + 7), "-", color="#d84315", lw=1.9,
             label="Universal all-$d\\geq 8$ family $6d/(5d+7) \\to 1.20$")
    ax2.scatter([8], [24 / 23], marker="D", s=55, color="#ef6c00", zorder=7,
                label="Faisal $d=8$ ($24/23 \\approx 1.043$)")
    ax2.axhline(1.0, color="k", ls="--", lw=1.2, label="PPT boundary ($d/(A/B) = 1$)")
    ax2.annotate("$d=100$: $4.057\\times$ past PPT", xy=(100, 100 / 24.65), xytext=(55, 2.25),
                 arrowprops=dict(arrowstyle="->", color="#2e7d32", lw=1.2),
                 fontsize=8.2, color="#1b5e20", fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.25", fc="#f1f8e9", ec="#2e7d32", lw=0.8))

    ax2.set_xlim(5, 105)
    ax2.set_ylim(0.85, 5.45)
    ax2.set_xlabel("Local dimension $d$")
    ax2.set_ylabel("Relative NPT depth $d / (A/B)$")
    ax2.set_title("(b) Unbounded $\\Omega(\\sqrt{d})$ Relative NPT Depth")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.8)
    ax2.grid(alpha=0.22)

    fig.tight_layout()
    fig.savefig(FIG_DIR.joinpath("fig3_all_d_family_and_scaling.png"), dpi=300, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    raw_data = json.loads(ROOT.joinpath("data", "witnesses_exact.json").read_text(encoding="utf-8"))
    make_fig1(raw_data)
    make_fig2(raw_data)
    make_fig3(raw_data)
    print("Generated all 3 300-DPI figures in", FIG_DIR)
