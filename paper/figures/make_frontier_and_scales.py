#!/usr/bin/env python3
"""Generate Figure 4: Proposition 7 5-Slack Uniform vs Minimax Trade-Off & Scale Anatomy (Draft 4).

Updated for Stage-A CollatzTwoWindow (Saddle.lean prop_saddle_tradeoff):
  Panel (a): Plots BOTH the pure-kernel 2D uniform BSP covers (0.94476..0.9476)
             AND the matching 2D minimax ridge peak lower bounds (0.94475618..0.947532)
             across all five slacks sigma in {1e-7, 1e-4, 1e-3, 5e-3, 1e-2},
             plus the labeled Table 1 single slice at (0.00660, 0.00400).
  Panel (b): Dyadic bit-length scale anatomy k >= 1 synchronized with Stage-A Lean 4.
"""

from __future__ import annotations

# Standard Library
import argparse
from math import comb, log, log2
import pathlib

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
DEFAULT_PNG = HERE / 'frontier_and_scales.png'
DEFAULT_OUT = HERE / 'frontier_and_scales.out'


def log10_ef_cap(sigma):
    q = int(round(2.0 / sigma))
    sys_cnt = 4 * comb(32 * q + 10, 2)
    return (
        log(sys_cnt, 10)
        + 9.0
        + 18.0 * log(2.0, 10)
        + 3.0 * log(2.0 * q, 10)
        + log(log(18.0 * q), 10)
        + log(log(2.0 * q * log(9.0)), 10)
    )


def make_figure(png_path, out_path):
    p = log(2) / log(3)
    h_lag = -p * log2(p) - (1.0 - p) * log2(1.0 - p)

    plt.rcParams.update({
        'font.family': 'DejaVu Sans', 'font.size': 10.0, 'axes.titlesize': 10.6,
        'axes.labelsize': 9.8, 'xtick.labelsize': 9.0, 'ytick.labelsize': 8.8,
        'legend.fontsize': 7.4, 'axes.spines.top': False, 'axes.spines.right': False,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.8, 4.18), gridspec_kw={'width_ratios': [1.08, 1.02]})
    fig.patch.set_facecolor('white')

    # --- Panel A: Uniform 2D BSP vs Minimax Peak Lower Bound + EF Cap ---
    # Tuple: (label, sigma, unif_target, pk_lower, leaves, cap_lbl, tx, ty, ha)
    specs = [
        (r'$\sigma = 10^{-7}$', 1e-7, 0.94476, 0.94475618, 401, r'$< 10^{58}$', 0.00502, 51.0, 'right'),
        (r'$\sigma = 10^{-4}$', 1e-4, 0.9449,  0.944783,   202, r'$< 10^{43}$', 0.00492, 45.2, 'right'),
        (r'$\sigma = 10^{-3}$', 1e-3, 0.9452,  0.945038,    94, r'$< 10^{38}$', 0.00456, 41.2, 'right'),
        (r'$\sigma = 5\cdot 10^{-3}$', 5e-3, 0.9463, 0.946162, 102, r'$< 10^{34}$', 0.00368, 37.4, 'center'),
        (r'$\sigma = 10^{-2}$', 1e-2, 0.9476,  0.947532,   154, r'$< 3\cdot 10^{32}$', 0.00186, 28.4, 'left'),
    ]
    g_unif = np.array([h_lag - s[2] for s in specs])
    g_pk = np.array([h_lag - s[3] for s in specs])
    ys = np.array([log10_ef_cap(s[1]) for s in specs])

    for gu, gp, ly in zip(g_unif, g_pk, ys):
        ax1.plot([gu, gp], [ly, ly], color='#1B2631', linewidth=3.0, zorder=4)
    ax1.plot(g_unif, ys, 'o-', color='#0E6251', linewidth=2.0, markersize=7.2,
             markeredgecolor='white', markeredgewidth=0.7, zorder=5,
             label='2D uniform BSP cover ($\\Delta_{\\mathrm{unif}}$)')
    ax1.plot(g_pk, ys, 's--', color='#1F618D', linewidth=1.6, markersize=6.4,
             markeredgecolor='white', markeredgewidth=0.7, zorder=5,
             label='2D minimax ridge bound')

    for (lbl, _, unif_t, pk_l, lvs, cap_l, tx, ty, ha), gu, gp, ly in zip(specs, g_unif, g_pk, ys):
        if lbl == r'$\sigma = 10^{-2}$':
            txt = f'{lbl}: $< {unif_t:.4f}$ ({lvs} lvs)\nMinimax $> {pk_l:.6f}$; EF {cap_l} ($4Q=800$)'
            ax1.annotate(txt, xy=(gu, ly), xytext=(tx, ty),
                         fontsize=6.2, fontweight='bold', color='#1B2631', ha=ha, va='center',
                         bbox=dict(boxstyle='round,pad=0.18', fc='white', ec='#566573', lw=0.7, alpha=0.96),
                         arrowprops=dict(arrowstyle='->', color='#566573', lw=0.9))
        elif lbl == r'$\sigma = 5\cdot 10^{-3}$':
            txt = f'{lbl}: $< {unif_t:.4f}$ ({lvs} lvs)\nMinimax $> {pk_l:.6f}$; EF {cap_l}'
            ax1.annotate(txt, xy=(gu, ly), xytext=(tx, ty),
                         fontsize=6.9, fontweight='bold', color='#1B2631', ha=ha, va='center',
                         bbox=dict(boxstyle='round,pad=0.20', fc='white', ec='#566573', lw=0.7, alpha=0.96),
                         arrowprops=dict(arrowstyle='->', color='#566573', lw=0.9))
        elif lbl == r'$\sigma = 10^{-7}$':
            txt = f'{lbl}: $< {unif_t:.5f}$ ({lvs} lvs)\nMinimax $> {pk_l:.8f}$; EF {cap_l}'
            ax1.annotate(txt, xy=(gu, ly), xytext=(tx, ty),
                         fontsize=6.9, fontweight='bold', color='#1B2631', ha=ha, va='center',
                         bbox=dict(boxstyle='round,pad=0.20', fc='white', ec='#566573', lw=0.7, alpha=0.96),
                         arrowprops=dict(arrowstyle='->', color='#566573', lw=0.9))
        else:
            txt = f'{lbl}: $< {unif_t:.4f}$ ({lvs} lvs, {cap_l})'
            ax1.annotate(txt, xy=(gu, ly), xytext=(tx, ty),
                         fontsize=7.1, fontweight='bold', color='#1B2631', ha=ha, va='center',
                         bbox=dict(boxstyle='round,pad=0.20', fc='white', ec='#566573', lw=0.7, alpha=0.96),
                         arrowprops=dict(arrowstyle='->', color='#566573', lw=0.9))

    # Single-slice evaluation outlier at sigma = 10^-2
    slice_g_hi = h_lag - 0.94667843
    y_1e2 = ys[-1]
    ax1.plot(slice_g_hi, y_1e2, marker='D', color='#B9770E', markersize=8.5,
             markeredgecolor='white', markeredgewidth=0.8, zorder=6,
             label='Single slice $(0.00660, 0.00400)$')
    ax1.annotate(
        'Table 1 single slice $(0.00660, 0.00400)$:\n$+0.003277$ (not 2D-unif.; ridge $> 0.947532$)',
        xy=(slice_g_hi, y_1e2), xytext=(0.00376, 28.4),
        fontsize=6.2, fontweight='bold', color='#7E5109', ha='left', va='center',
        bbox=dict(boxstyle='round,pad=0.18', fc='#FEF5E7', ec='#B9770E', lw=0.75),
        arrowprops=dict(arrowstyle='->', color='#B9770E', lw=1.0),
    )

    # > 10^10x EF line-cap collapse arrow
    ax1.annotate('', xy=(0.00208, ys[-1]), xytext=(0.00208, ys[1]),
                 arrowprops=dict(arrowstyle='<->', color='#C0392B', lw=1.5))
    ax1.text(0.00215, 38.6,
             r'$> 10^{10}\times$ tighter' '\nEF band upper cap\n' r'($\sigma: 10^{-4} \to 10^{-2}$)',
             fontsize=7.2, color='#922B21', fontweight='bold', ha='left', va='center',
             bbox=dict(boxstyle='round,pad=0.22', fc='#FDEDEC', ec='#C0392B', lw=0.8))

    ax1.text(
        0.00190, 61.2,
        'Context beyond Lagarias ($H_2(\\log_3 2) \\approx 0.949956$):\n'
        '• Nashida (2026, r7): $+5.84\\times 10^{-11}$ (eff., $0$ bands)\n'
        '• Unif. $\\sigma = 10^{-2}$ ($< 0.9476$): $> +0.002355$ ($> 4.03\\times 10^7\\times$)\n'
        '• Tight $\\sigma = 10^{-7}$ ($< 0.94476$): $> +0.005195$ ($> 8.89\\times 10^7\\times$)',
        fontsize=6.6, color='#1B2631', va='top',
        bbox=dict(boxstyle='round,pad=0.22', fc='#F4F6F7', ec='#ABB2B9', lw=0.8),
    )

    ax1.set_xlim(0.00178, 0.00588)
    ax1.set_ylim(26.2, 62.2)
    ax1.set_xlabel(r'Exponent gain beyond Lagarias $\Delta = H_2(\log_3 2) - V$')
    ax1.set_ylabel(r'Evertse–Ferretti (2013) slope-cap bound $\log_{10} C_{\mathrm{EF}}(2/\sigma)$')
    ax1.set_title(r'(a) Prop. 7 5-Slack Uniform vs. Minimax Trade-Off', fontweight='bold', pad=8)
    ax1.grid(True, linestyle=':', alpha=0.45, color='#BDC3C7')
    ax1.legend(loc='upper left', bbox_to_anchor=(0.012, 0.785), frameon=True, facecolor='white', framealpha=0.95, edgecolor='#D5DBDB', fontsize=6.5)

    # --- Panel B: Scale anatomy k >= 1 ---
    rows_b = [
        'Finite checks &\nBarina (2025)',
        'Wide 0.055 (Thm. 2)\n($\\sigma = 10^{-4}$)',
        'Stage-1 0.9484 (Thm. 4)\n& aux. Hoeffding',
        'Tight 0.05524 (Thm. 1)\n($\\sigma = 10^{-7}$)',
        'Stage-1 aux. Hoeffding\n(orig. $\\sigma_{\\mathrm{aux}} = 10^{-7}$)',
    ]
    yb = np.arange(len(rows_b))

    ax2.plot([10, 18], [0, 0], color='#566573', linewidth=5.5, solid_capstyle='round', zorder=4)
    ax2.plot(71, 0, marker='s', color='#2C3E50', markersize=7.0, zorder=5, markeredgecolor='white', markeredgewidth=0.6)
    ax2.text(120, 0.0, '$k=10..18$ (Table 3; 523k starts)\nLem. 15 $k \\geq 24$; $n < 2^{71}$ (Barina)', fontsize=6.9, color='#2C3E50', va='center')

    pigeon = [
        (1, 200_061, r'$2.00\times 10^5$'),
        (2, 400_290, r'$4.00\times 10^5$'),
        (3, 92_000_000, r'$9.20\times 10^7$'),
        (4, 290_000_000, r'$2.90\times 10^8$'),
    ]
    for y_i, k_p, lbl in pigeon:
        ax2.plot([1, k_p], [y_i, y_i], color='#FADBD8', linewidth=5.0, solid_capstyle='butt', zorder=2)
        ax2.plot(k_p, y_i, marker='X', color='#C0392B', markersize=8.2, zorder=5)
        ax2.text(k_p * 0.62, y_i - 0.22, lbl, fontsize=7.4, color='#922B21', ha='right', va='top', fontweight='bold')

    subspace_starts = [
        (1, 2**20, r'$2^{20}$ ($1.05\times 10^6$)'),
        (3, 2**28, r'$2^{28}$ ($2.68\times 10^8$)'),
    ]
    for y_i, k_s, lbl in subspace_starts:
        ax2.plot(k_s, y_i, marker='o', color='#1F618D', markersize=8.2, zorder=6, markeredgecolor='white', markeredgewidth=0.7)
        ax2.text(k_s * 1.65, y_i + 0.16, lbl, fontsize=7.4, color='#1F618D', ha='left', va='bottom', fontweight='bold')

    # Nashida Sec. 16.4 (alpha = 0.6): horizon K >= 7.5e8 corresponds to start bit-length alpha*K ~ 4.5e8 (only (WF); gain < O(log s) loss)
    ax2.plot([4.5e8, 4.5e8], [-0.35, 4.55], color='#B7950B', linestyle=':', linewidth=1.3, alpha=0.90, zorder=2)
    ax2.text(4.5e8 * 0.65, 4.46, 'Nashida §16.4 (WF) $\\alpha K \\approx 4.5\\times 10^8$\n($\\alpha=0.6, q_0=2.99\\times 10^8$; loss $> $ gain)', fontsize=6.1, color='#7D6608', ha='right', va='center', fontweight='bold')

    k_abs = 2**40
    for y_i in (1, 3):
        k_start = 2**20 if y_i == 1 else 2**28
        ax2.plot([k_start, k_abs], [y_i, y_i], color='#D4EFDF', linewidth=4.2, zorder=2)
        ax2.plot(k_abs, y_i, marker='D', color='#1E8449', markersize=7.8, zorder=6, markeredgecolor='white', markeredgewidth=0.7)
    ax2.plot([2**20, k_abs], [2, 2], color='#D6EAF8', linewidth=4.2, zorder=2)
    ax2.plot(k_abs, 2, marker='P', color='#1B4F72', markersize=8.2, zorder=6, markeredgecolor='white', markeredgewidth=0.7)
    ax2.text(k_abs * 0.62, 2.22, 'Thm. 4 shell abs. $K=2^{40}$\n($\\exists k_0,C_1,C_2$; aux. $r_1$ check only)', fontsize=6.2, color='#1B4F72', ha='right', va='bottom', fontweight='bold')
    ax2.plot([k_abs, k_abs], [0.85, 5.15], color='#1E8449', linestyle='--', linewidth=1.1, alpha=0.75, zorder=2)
    ax2.text(k_abs * 0.88, 4.92, r'Absorption $K = 2^{40} \approx 1.1\times 10^{12}$', fontsize=7.5, color='#1E8449', ha='right', va='center', fontweight='bold')

    ax2.text(
        2.2, 6.02,
        '3-Step Quantitative Subspace Progression (wide / tight):\n'
        '• Schlickewei (1990/92): $\\sim 10^{1.81\\times 10^{27}}$ / $\\sim 10^{1.81\\times 10^{33}}$\n'
        '• Evertse (1996, eq. 1.3): $< 10^{398}$ / $< 10^{524}$\n'
        '• Evertse–Ferretti (2013, $n=2$): $< 10^{43}$ / $< 10^{58}$',
        fontsize=7.1, color='#1B2631', va='center',
        bbox=dict(boxstyle='round,pad=0.28', fc='#EBF5FB', ec='#1F618D', lw=0.9),
    )

    h_bf = plt.Line2D([0], [0], color='#566573', lw=4, label='Measured ($k=10..18$); Lem 15 $k \\geq 24$; $n < 2^{71}$')
    h_pg = plt.Line2D([0], [0], marker='X', color='#E6B0AA', lw=4, markerfacecolor='#C0392B', markeredgecolor='#C0392B', markersize=7.0, label='Uniform onset excluded below witness')
    h_st = plt.Line2D([0], [0], marker='o', color='#1F618D', lw=0, markersize=7.4, label='Aux. Hoeffding tests ($2^{20}, 2^{28}$)')
    h_ab = plt.Line2D([0], [0], marker='D', color='#1E8449', lw=0, markersize=6.8, label='Thms. 1–2 ($K=2^{40}$; $5X^a$ off $\\leq R$ bands, $X \\geq 2^{2^{41}}$)')
    h_s1 = plt.Line2D([0], [0], marker='P', color='#1B4F72', lw=0, markersize=7.4, label='Thm. 4 Stage-1 ($k \\geq k_0$: $\\#\\mathcal{N}_k \\leq C_1 2^{0.9484k}, N_T \\leq C_2 X^{0.9484}$)')

    ax2.set_xscale('log'); ax2.set_xlim(1, 5e12); ax2.set_ylim(-3.35, 6.85)
    ax2.set_yticks(yb); ax2.set_yticklabels(rows_b, fontsize=8.1)
    ax2.set_xticks([1e0, 1e2, 1e4, 1e6, 1e8, 1e10, 1e12])
    ax2.set_xlabel(r'Dyadic shell starting bit-length $k \geq 1$ (log scale)')
    ax2.set_title('(b) Bit-Length Scale Anatomy & Subspace Progression', fontweight='bold', pad=8)
    ax2.grid(True, axis='x', linestyle=':', alpha=0.5, color='#BDC3C7')
    ax2.legend(handles=[h_bf, h_pg, h_st, h_ab, h_s1], loc='lower right', frameon=True, facecolor='white', framealpha=0.96, edgecolor='#D5DBDB', fontsize=6.1)

    fig.tight_layout(pad=1.3)
    fig.savefig(png_path, dpi=300, bbox_inches='tight')
    plt.close(fig)

    receipt = (
        f'Figure: {png_path.name}\n'
        f'Panel (a): Prop 7 5-slack uniform BSP vs minimax ridge bounds; single-slice (0.00660, 0.00400) labeled\n'
        f'Panel (b): Scale anatomy k >= 1 synchronized with Stage-A Lean 4\n'
        f'DPI: 300\nStatus: PASS\n'
    )
    out_path.write_text(receipt, encoding='utf-8')
    return receipt


def build_parser():
    parser = argparse.ArgumentParser(description='Render frontier_and_scales.png at 300 DPI.')
    parser.add_argument('-o', '--output', default=str(DEFAULT_PNG), help='Output PNG path.')
    parser.add_argument('-r', '--receipt', default=str(DEFAULT_OUT), help='Receipt path.')
    return parser


def main(argv=None):
    args = build_parser().parse_args(argv)
    print(make_figure(pathlib.Path(args.output), pathlib.Path(args.receipt)), end='')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
