"""Generate publication-grade vector PDF figures for ARR-2025-6D5NJKE4WT856RS8 v2."""
from __future__ import annotations

import json
import math
import pathlib
from fractions import Fraction

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA = json.loads((ROOT / "data" / "exact_tables.json").read_text(encoding="utf-8"))
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "axes.grid": True,
    "grid.alpha": 0.28,
})

# Figure 1: Arbitrary-dimension S^d Dirac Seeley-DeWitt tower (even Bernoulli vs odd termination)
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.1), constrained_layout=True)

dims = list(range(2, 13))
sd_tab = DATA["suite2_sd_dirac_tower"]["sd_table"]
a1_vals = [float(Fraction(sd_tab[str(d)]["a1"])) for d in dims]
a2_vals = [float(Fraction(sd_tab[str(d)]["a2"])) for d in dims]
a3_vals = [float(Fraction(sd_tab[str(d)]["a3"])) for d in dims]

ax1.plot(dims, a1_vals, "o-", color="#1f4e79", lw=1.8, ms=5.5, label=r"$a_1/\mathrm{rk}(S) = -\frac{d(d-1)}{12}$")
ax1.plot(dims, a2_vals, "s-", color="#b03a2e", lw=1.8, ms=5.5, label=r"$a_2/\mathrm{rk}(S) = \frac{d(d-1)(d-3)(5d+2)}{1440}$")
ax1.axhline(0, color="black", lw=0.8, ls="--")
ax1.annotate(r"$S^3$: $a_2 = 0$ (exact termination)", xy=(3, 0), xytext=(3.6, 12),
             arrowprops=dict(arrowstyle="->", color="#b03a2e", lw=1.1), fontsize=8.5, color="#b03a2e")
ax1.set_xlabel(r"Sphere dimension $d$")
ax1.set_ylabel(r"Normalized coefficient $a_k(S^d, -D_E^2)/\mathrm{rk}(S)$")
ax1.set_title(r"(a) Exact $a_1$ and $a_2$ on Unit Round Spheres $S^d$")
ax1.set_xticks(dims)
ax1.legend(loc="upper left", frameon=True)

# Panel (b): Even vs Odd a_3 and a_4 termination contrast
even_d = [d for d in dims if d % 2 == 0]
odd_d = [d for d in dims if d % 2 == 1]
a3_even = [abs(float(Fraction(sd_tab[str(d)]["a3"]))) for d in even_d]
a3_odd = [abs(float(Fraction(sd_tab[str(d)]["a3"]))) for d in odd_d]
a4_even = [abs(float(Fraction(sd_tab[str(d)]["a4"]))) for d in even_d]
a4_odd = [abs(float(Fraction(sd_tab[str(d)]["a4"]))) for d in odd_d]

ax2.semilogy(even_d, [max(v, 1e-6) for v in a3_even], "o-", color="#1f4e79", lw=1.8, ms=6, label=r"Even $S^{2m}$: $|a_3|/\mathrm{rk}(S)$ (Bernoulli tower)")
ax2.semilogy(even_d, [max(v, 1e-6) for v in a4_even], "s--", color="#2e7d32", lw=1.6, ms=5.5, label=r"Even $S^{2m}$: $|a_4|/\mathrm{rk}(S)$ (non-terminating)")
# Mark exact zeros on odd spheres at bottom floor
odd_a3_pos_d = [d for d, v in zip(odd_d, a3_odd) if v > 0]
odd_a3_pos_v = [v for v in a3_odd if v > 0]
odd_a3_zero_d = [d for d, v in zip(odd_d, a3_odd) if v == 0]
ax2.semilogy(odd_a3_pos_d, odd_a3_pos_v, "^-", color="#b03a2e", lw=1.8, ms=6.5, label=r"Odd $S^{2m+1}$: $|a_3|/\mathrm{rk}(S)$ ($d \geq 7$)")
ax2.scatter(odd_a3_zero_d, [2e-4]*len(odd_a3_zero_d), marker="x", s=70, color="#b03a2e", zorder=5,
            label=r"Exact zero $a_3 = 0$ ($S^3, S^5$)")
ax2.annotate(r"Odd $S^3, S^5$: $a_3 = 0$", xy=(5, 2e-4), xytext=(5.5, 5e-4),
             arrowprops=dict(arrowstyle="->", color="#b03a2e", lw=1.0), fontsize=8.5, color="#b03a2e")
ax2.set_xlabel(r"Sphere dimension $d$")
ax2.set_ylabel(r"$|a_k(S^d, -D_E^2)|/\mathrm{rk}(S)$ (log scale)")
ax2.set_title(r"(b) Even Bernoulli Tower vs. Odd-Sphere Termination")
ax2.set_xticks(dims)
ax2.set_ylim(1e-4, 5e2)
ax2.legend(loc="upper left", frameon=True)

fig.savefig(FIG_DIR / "fig1_sd_dirac_tower.pdf")
plt.close(fig)

# Figure 2: (a) N=1 SUSY & MSSM induced-gravity phase diagram; (b) All-5-sum-rule UV-finite sign plane
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.1), constrained_layout=True)

r_grid = np.linspace(0.5, 5.2, 400)
xi_crit = 0.25 * (1.0 - 1.0 / r_grid)
ax1.fill_between(r_grid, -0.05, xi_crit, color="#d6eaf8", alpha=0.75, label=r"$G_{\mathrm{ind}} > 0$ ($A_1^{(\mathrm{eff})} > 0$)")
ax1.fill_between(r_grid, xi_crit, 0.32, color="#fadbd8", alpha=0.65, label=r"$G_{\mathrm{ind}} < 0$ ($A_1^{(\mathrm{eff})} < 0$)")
ax1.plot(r_grid, xi_crit, color="#1b4f72", lw=2.0, label=r"Phase boundary $\xi_{\mathrm{crit}} = \frac{1}{4}(1 - N_V/N_C)$")
ax1.axhline(0.25, color="#7b241c", lw=1.4, ls="--", label=r"SUSY no-go wall $\xi = 1/4$")
ax1.axhline(1.0 / 6.0, color="#196f3d", lw=1.1, ls=":", label=r"4D conformal $\xi = 1/6$")

# Key theory points
pts = [
    (1.0, 0.0, r"$\mathcal{N}=2$ vec ($\xi=0$)", (1.15, 0.025)),
    (3.0, 1.0 / 6.0, r"$\mathcal{N}=4$ SYM ($\xi=1/6$)", (2.4, 0.115)),
    (49.0 / 12.0, 37.0 / 196.0, r"MSSM ($\xi_{\mathrm{crit}}=\frac{37}{196}$)", (3.15, 0.215)),
    (52.0 / 12.0, 5.0 / 26.0, r"MSSM+$3\nu_R$", (4.1, 0.135)),
]
for rx, xy, lbl, tpos in pts:
    ax1.scatter([rx], [xy], color="#111111", s=38, zorder=6)
    ax1.annotate(lbl, xy=(rx, xy), xytext=tpos, fontsize=8.0,
                 arrowprops=dict(arrowstyle="->", lw=0.9, color="#333333"))

ax1.set_xlim(0.5, 5.2)
ax1.set_ylim(-0.04, 0.30)
ax1.set_xlabel(r"Multiplet ratio $N_C / N_V$")
ax1.set_ylabel(r"Scalar curvature coupling $\xi$")
ax1.set_title(r"(a) $\mathcal{N}=1$ SUSY & MSSM Induced-Gravity Phase Diagram")
ax1.legend(loc="lower right", frameon=True, fontsize=7.8)

# Panel (b): All-5-sum-rule UV-finite minimal-scalar (xi=0) sign curve as function of delta_V / delta_F
# Constraint: dS^2 + 3 dV^2 = 4 dF^2 => dS/dF = sqrt(4 - 3 u^2) for u = dV/dF in [0, 2/sqrt(3)]
# Take fixed M0^2 = 10, dF = 4 (Wait: let's plot exact S(u) = Sum A1 m^2 ln m^2 at M0^2 = 10, dF = 4? Better: M0^2 = 10, dF = 7?
# Wait: for M0^2 = 10, dV <= 8 => at dF = 5, dV in [0, 5.77], dS = sqrt(100 - 3 dV^2) <= 10! Wait at dF=4: dS <= 8 < 10, dV <= 4.61 < 10!
# Let's plot u = dV / dF in [0, 2/sqrt(3)] for M0^2 = 10, dF = 4 (so all masses strictly positive: m0 - 2 dF = 2 > 0!)
u_vals = np.linspace(0.0, 2.0 / math.sqrt(3.0) - 1e-4, 300)
m0 = 10.0
dF = 4.0
exact_sign_vals = []
quad_approx_vals = []
for u in u_vals:
    dV = u * dF
    dS = math.sqrt(max(0.0, 4.0 * dF * dF - 3.0 * dV * dV))
    def f_xlx(x):
        return x * math.log(x)
    val = ((1.0 / 6.0) * (f_xlx(m0 - dS) + f_xlx(m0 + dS))
           + (1.0 / 3.0) * (f_xlx(m0 - dF) + f_xlx(m0 + dF))
           - (1.0 / 2.0) * (f_xlx(m0 - dV) + f_xlx(m0 + dV)))
    exact_sign_vals.append(val)
    quad_approx_vals.append((dS * dS - dV * dV) / (4.0 * m0))

ax2.axhline(0, color="black", lw=0.9, ls="--")
ax2.axvline(1.0, color="#7d3c98", lw=1.2, ls=":", label=r"Degenerate crossover $\delta_V = \delta_F = \delta_S$")
ax2.plot(u_vals, exact_sign_vals, color="#1f4e79", lw=2.2, label=r"Exact $\sum_i A_{1,i}^{(\mathrm{eff})} m_i^2 \ln m_i^2$ ($\xi=0$)")
ax2.plot(u_vals, quad_approx_vals, color="#b03a2e", lw=1.4, ls="--", label=r"Quadratic law $(\delta_S^2 - \delta_V^2)/(4 M_0^2)$")
ax2.fill_between(u_vals, 0, exact_sign_vals, where=[v >= 0 for v in exact_sign_vals], color="#d4efdf", alpha=0.7)
ax2.fill_between(u_vals, 0, exact_sign_vals, where=[v < 0 for v in exact_sign_vals], color="#fadbd8", alpha=0.7)
# Annotate u=0 (Witness 1 ratio) and u=8/7 (Witness 2 ratio) cleanly without x-axis overlap
ax2.scatter([0.0], [exact_sign_vals[0]], color="#1e8449", s=45, zorder=6)
ax2.annotate(r"$u=0$ (Witness 1 ratio, $G_{\mathrm{ind}}>0$)", xy=(0.0, exact_sign_vals[0]), xytext=(0.14, 1.80),
             fontsize=7.8, color="#1e8449", arrowprops=dict(arrowstyle="->", lw=0.9, color="#1e8449"))
u_w2 = 8.0 / 7.0
idx_w2 = int(np.argmin(np.abs(u_vals - u_w2)))
ax2.scatter([u_w2], [exact_sign_vals[idx_w2]], color="#922b21", s=45, zorder=6)
ax2.annotate(r"$u=\frac{8}{7}$ (Witness 2 ratio, $G_{\mathrm{ind}}<0$)", xy=(u_w2, exact_sign_vals[idx_w2]),
             xytext=(0.18, -0.52), fontsize=7.8, color="#922b21",
             arrowprops=dict(arrowstyle="->", lw=0.9, color="#922b21"))

ax2.set_ylim(-0.78, 2.35)
ax2.set_xlabel(r"Proca-to-fermion splitting ratio $u = \delta_V / \delta_F$")
ax2.set_ylabel(r"Finite Newton coefficient $\sum_i A_{1,i}^{(\mathrm{eff})} m_i^2 \ln m_i^2$")
ax2.set_title(r"(b) All-5-Sum-Rule UV-Finite Sign Control ($M_0^2=10, \delta_F=4, \xi=0$)")
ax2.legend(loc="upper right", frameon=True, fontsize=7.6)

fig.savefig(FIG_DIR / "fig2_susy_and_uv_finite_phase.pdf")
plt.close(fig)
print("Generated fig1_sd_dirac_tower.pdf and fig2_susy_and_uv_finite_phase.pdf successfully.")
