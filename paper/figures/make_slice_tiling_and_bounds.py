#!/usr/bin/env python3
"""Generate Figure 2: Lean 4 401-Leaf Tight BSP Tiling & Saddle Sharpness (Draft 4).

Reads strictly from ../inputs/lean/TightSlackCertData.lean.
"""

from __future__ import annotations

# Standard Library
import argparse
from math import log, log2
import pathlib
import re

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
LEAN_DIR = HERE.parent / 'inputs' / 'lean'
DEFAULT_PNG = HERE / 'slice_tiling_and_bounds.png'
DEFAULT_OUT = HERE / 'slice_tiling_and_bounds.out'


def parse_sexp(tokens, pos):
    tok = tokens[pos]
    if tok == '(':
        head = tokens[pos + 1]
        if head == '.leaf':
            use_coll = tokens[pos + 2] == 'true'
            nums = tuple(int(tokens[pos + 3 + i]) for i in range(7))
            assert tokens[pos + 10] == ')'
            return ('leaf', use_coll, nums), pos + 11
        if head in ('.splitD', '.splitE'):
            left, pos2 = parse_sexp(tokens, pos + 2)
            right, pos3 = parse_sexp(tokens, pos2)
            assert tokens[pos3] == ')'
            return (head[1:], left, right), pos3 + 1
        raise ValueError(f'unexpected head {head}')
    return ('ref', tok), pos + 1


def extract_def_body(text, name):
    pat = re.compile(rf'def {re.escape(name)} : BSPTree :=\n(.*?)(?:\n\n|\nend )', re.DOTALL)
    m = pat.search(text)
    if not m:
        raise ValueError(f'missing def {name}')
    return m.group(1)


def tokenize_sexp(body):
    return re.findall(r'\(|\)|\.leaf|\.splitD|\.splitE|true|false|[A-Za-z0-9_]+', body)


def load_lean_tight_cells(lean_dir):
    text = (lean_dir / 'TightSlackCertData.lean').read_text(encoding='utf-8')
    subs = {}
    for idx in range(3):
        name = f'tightSlackBSP_{idx}'
        toks = tokenize_sexp(extract_def_body(text, name))
        node, end_pos = parse_sexp(toks, 0)
        assert end_pos == len(toks)
        subs[name] = node
    root_toks = tokenize_sexp(extract_def_body(text, 'tightSlackBSP'))
    root, end_pos = parse_sexp(root_toks, 0)
    assert end_pos == len(root_toks)

    d_coord = float(10**10 * 2**16)
    cells = []

    def walk(node, d0, d1, e0, e1):
        if node[0] == 'ref':
            walk(subs[node[1]], d0, d1, e0, e1)
            return
        if node[0] == 'splitD':
            mid = (d0 + d1) // 2
            walk(node[1], d0, mid, e0, e1)
            walk(node[2], mid, d1, e0, e1)
            return
        if node[0] == 'splitE':
            mid = (e0 + e1) // 2
            walk(node[1], d0, d1, e0, mid)
            walk(node[2], d0, d1, mid, e1)
            return
        _, use_coll, _ = node
        cells.append({
            'd0': d0 / d_coord, 'd1': d1 / d_coord,
            'e0': e0 / d_coord, 'e1': e1 / d_coord,
            'mode': 'collision' if use_coll else 'direct',
        })

    walk(root, -(10**3) * 2**16, 12 * 10**7 * 2**16, -(10**3) * 2**16, 10**10 * 2**16)
    assert len(cells) == 401
    return cells


def h2_float(q):
    if q <= 0.0 or q >= 1.0:
        return 0.0
    return -q * log2(q) - (1.0 - q) * log2(1.0 - q)


def exact_slice_curves(delta, dr_grid, slack=1e-7):
    p = log(2) / log(3)
    tau = 0.492
    beta = 1.0 - tau
    e = 1e-7
    rho = tau + delta + 3 * e + slack
    ell = 1.0 - rho
    m_frac = max(0.5, p * (beta - delta - e * (1.0 + beta)) / beta)
    m2_val = beta * h2_float(m_frac)
    u_vals, n_vals, f_vals, v_vals = [], [], [], []
    for dr in dr_grid:
        a_cnt = p * (rho + dr)
        j_cnt = p * (1.0 + delta) - a_cnt
        x = a_cnt / rho
        y = j_cnt / ell
        if not (0.0 < x < 1.0 and 0.0 < y < 1.0):
            u_vals.append(np.nan); n_vals.append(np.nan); f_vals.append(np.nan); v_vals.append(np.nan)
            continue
        u_cur = rho * h2_float(x) + ell * h2_float(y)
        rec = max(0.0, rho + dr - beta) + e
        lo, hi = 1e-12, 2.0 * y * (1.0 - y) - 1e-12
        for _ in range(45):
            xi = 0.5 * (lo + hi)
            n_xi = u_cur + rec + ell * (y * h2_float(xi / (2.0 * y)) + (1.0 - y) * h2_float(xi / (2.0 * (1.0 - y))))
            f_xi = 2.0 * rho * h2_float(x) + ell * (xi + (1.0 - xi) * h2_float((y - 0.5 * xi) / (1.0 - xi)))
            if n_xi < f_xi:
                lo = xi
            else:
                hi = xi
        xi = 0.5 * (lo + hi)
        n_opt = u_cur + rec + ell * (y * h2_float(xi / (2.0 * y)) + (1.0 - y) * h2_float(xi / (2.0 * (1.0 - y))))
        f_opt = 2.0 * rho * h2_float(x) + ell * (xi + (1.0 - xi) * h2_float((y - 0.5 * xi) / (1.0 - xi)))
        nm, fm = 0.5 * (n_opt + m2_val), 0.5 * (f_opt + m2_val)
        u_vals.append(u_cur); n_vals.append(nm); f_vals.append(fm); v_vals.append(min(u_cur, max(nm, fm)))
    return np.array(u_vals), np.array(n_vals), np.array(f_vals), np.array(v_vals)


def make_figure(png_path, out_path):
    tight_cells = load_lean_tight_cells(LEAN_DIR)
    n_dir = sum(1 for c in tight_cells if c['mode'] == 'direct')
    n_col = sum(1 for c in tight_cells if c['mode'] == 'collision')
    assert n_dir == 95 and n_col == 306

    plt.rcParams.update({
        'font.family': 'DejaVu Sans', 'font.size': 10.0, 'axes.titlesize': 10.8,
        'axes.labelsize': 10.0, 'xtick.labelsize': 9.0, 'ytick.labelsize': 9.0,
        'legend.fontsize': 8.0, 'axes.spines.top': False, 'axes.spines.right': False,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.6, 5.3), gridspec_kw={'width_ratios': [1.06, 1.0]})
    fig.patch.set_facecolor('white')

    col_direct, edge_direct = '#D6EAF8', '#1F618D'
    col_coll, edge_coll = '#D1F2EB', '#0E6251'
    y_top = 0.395
    for c in tight_cells:
        if c['e0'] > y_top:
            continue
        e1 = min(c['e1'], y_top)
        fc = col_direct if c['mode'] == 'direct' else col_coll
        ec = edge_direct if c['mode'] == 'direct' else edge_coll
        ax1.add_patch(mpatches.Rectangle(
            (c['d0'], c['e0']), c['d1'] - c['d0'], e1 - c['e0'],
            facecolor=fc, edgecolor=ec, linewidth=0.55,
        ))

    ax1.plot(0.01030, 0.00806, marker='*', color='#C0392B', markersize=9.5, zorder=6, label='Critical ridge (0.01030, 0.00806)')
    p_val = log(2) / log(3)
    ds = np.linspace(0.0, 0.012, 50)
    phys_top = (0.492 + ds + 4e-7) * (1.0 / p_val - 1.0)
    ax1.plot(ds, phys_top, linestyle='--', color='#566573', linewidth=1.4, label=r'Physical ceiling $s_r \leq r$ ($d_r \approx 0.295$)')

    ax1.set_xlim(-0.0003, 0.0123)
    ax1.set_ylim(-0.005, y_top)
    ax1.set_xlabel(r'Total odd-count excess $\delta = s/(pk) - 1$')
    ax1.set_ylabel(r'Prefix odd-count excess $d_r = s_r/(pk) - r/k$')
    ax1.set_title('(a) Lean 4 Tight BSP Cover (401 Leaves; y ≤ 0.395 crop)', fontweight='bold', pad=8)

    p_dir = mpatches.Patch(facecolor=col_direct, edgecolor=edge_direct, label=f'Direct branch $U$ ({n_dir} leaves; 37 wide)')
    p_col = mpatches.Patch(facecolor=col_coll, edgecolor=edge_coll, label=f'Collision branch ({n_col} leaves; 165 wide)')
    ax1.legend(handles=[p_dir, p_col, ax1.lines[0], ax1.lines[1]], loc='upper right', frameon=True, facecolor='white', framealpha=0.96, edgecolor='#D5DBDB', fontsize=7.6)

    ax_in = ax1.inset_axes([0.11, 0.16, 0.52, 0.44])
    ax_in.set_facecolor('white')
    for c in tight_cells:
        if c['d1'] < 0.0084 or c['d0'] > 0.0120 or c['e1'] < 0.0 or c['e0'] > 0.028:
            continue
        fc = col_direct if c['mode'] == 'direct' else col_coll
        ec = edge_direct if c['mode'] == 'direct' else edge_coll
        ax_in.add_patch(mpatches.Rectangle(
            (c['d0'], c['e0']), c['d1'] - c['d0'], c['e1'] - c['e0'],
            facecolor=fc, edgecolor=ec, linewidth=0.45,
        ))
    ax_in.plot(0.01030, 0.00806, marker='*', color='#C0392B', markersize=8.0, zorder=6)
    ax_in.set_xlim(0.0088, 0.0118)
    ax_in.set_ylim(0.000, 0.025)
    ax_in.set_title('Zoom (Lean < 0.944759996; py < 0.944759986)', fontsize=6.4, pad=2, fontweight='bold')
    ax_in.tick_params(labelsize=7.2)
    for sp in ax_in.spines.values():
        sp.set_visible(True); sp.set_edgecolor('#566573'); sp.set_linewidth(0.9)

    dr_grid = np.linspace(0.0, 0.065, 500)
    u_v, n_v, _, v_v = exact_slice_curves(0.0103, dr_grid, slack=1e-7)
    peak_idx = int(np.nanargmax(v_v))
    peak_dr, peak_val = dr_grid[peak_idx], v_v[peak_idx]
    _, crit_coll_arr, _, _ = exact_slice_curves(0.0103, np.array([0.00806]), slack=1e-7)
    crit_coll = float(crit_coll_arr[0])

    ax2.plot(dr_grid, u_v, color='#1F618D', linewidth=1.9, label=r'Direct count $U(\delta, d_r)$')
    ax2.plot(dr_grid, n_v, color='#1E8449', linewidth=1.9, linestyle='-.', label=r'Matched collision $(N+M_2)/2 = (F+M_2)/2$')
    ax2.plot(dr_grid, v_v, color='#1B2631', linewidth=2.4, label=r'Slice bound $V = \min\{U, \max((N+M_2)/2, (F+M_2)/2)\}$')

    h_lag = h2_float(p_val)
    ax2.axhline(h_lag, color='#7F8C8D', linestyle=':', linewidth=1.4, label=rf'Lagarias (1985) $H_2(\log_3 2) < 0.949956$')
    ax2.axhline(0.9484, color='#D68910', linestyle='--', linewidth=1.2, label='Stage-1 fixed-height bound $0.9484$')
    ax2.axhline(0.9450, color='#6C3483', linestyle='--', linewidth=1.2, label='Wide-slack Lean bound $0.9450$ (202 leaves)')
    ax2.axhline(0.94476, color='#C0392B', linestyle='-', linewidth=1.15, alpha=0.88, label='Tight-slack Lean bound $0.94476$ (401 leaves)')

    ax2.plot(0.00806, crit_coll, marker='*', color='#C0392B', markersize=9.2, zorder=7, label='Collision saddle $V_{\\mathrm{coll}}(0.01030, 0.00806)$')
    ax2.plot(peak_dr, peak_val, marker='D', color='#1B2631', markerfacecolor='white', markersize=5.2, zorder=6, label='Coarse 500-pt grid max $\\approx 0.9447553$')
    ax2.annotate(
        'Collision saddle $V_{\\mathrm{coll}}(0.01030,0.00806)$\n'
        '$\\in (0.944756372, 0.944756373)$ (gap $< 3.63\\times 10^{-6}$)\n'
        'Minimax gap $< 3.82\\times 10^{-6}$ at $(0.010300,0.008046)$',
        xy=(0.00806, crit_coll), xytext=(0.0012, 0.9556), fontsize=6.3, va='top',
        bbox=dict(boxstyle='round,pad=0.24', fc='#FDEDEC', ec='#C0392B', lw=0.85),
        arrowprops=dict(arrowstyle='->', color='#C0392B', lw=1.15, connectionstyle='arc3,rad=0.14'),
    )

    # Magnified inset placed cleanly to the right of main y-ticks and below all curves
    ax_in2 = ax2.inset_axes([0.105, 0.04, 0.27, 0.26])
    dr_zoom = np.linspace(0.00798, 0.00816, 200)
    u_z, n_z, _, v_z = exact_slice_curves(0.0103, dr_zoom, slack=1e-7)
    peak_z_idx = int(np.nanargmax(v_z))
    peak_z_dr, peak_z_val = float(dr_zoom[peak_z_idx]), float(v_z[peak_z_idx])
    ax_in2.plot(dr_zoom, u_z, color='#1F618D', linewidth=1.5)
    ax_in2.plot(dr_zoom, n_z, color='#1E8449', linewidth=1.5, linestyle='-.')
    ax_in2.plot(dr_zoom, v_z, color='#1B2631', linewidth=1.9)
    ax_in2.axhline(0.94476, color='#C0392B', linestyle='-', linewidth=1.0, alpha=0.85)
    ax_in2.plot(peak_z_dr, peak_z_val, marker='s', color='#1F618D', markerfacecolor='#D6EAF8', markersize=5.6, zorder=8)
    ax_in2.plot(0.00806, crit_coll, marker='*', color='#C0392B', markersize=9.5, zorder=7)
    ax_in2.plot(peak_dr, peak_val, marker='D', color='#1B2631', markerfacecolor='white', markersize=5.6, zorder=6)
    ax_in2.annotate('$V_{\\mathrm{coll}}$', xy=(0.00806, crit_coll), xytext=(0.008072, 0.9447575),
                    fontsize=6.4, fontweight='bold', color='#922B21', ha='center',
                    arrowprops=dict(arrowstyle='->', color='#C0392B', lw=0.8))
    ax_in2.annotate('Inset peak\n(200-pt)', xy=(peak_z_dr, peak_z_val), xytext=(0.007985, 0.9447541),
                    fontsize=5.8, fontweight='bold', color='#1F618D',
                    arrowprops=dict(arrowstyle='->', color='#1F618D', lw=0.8))
    ax_in2.annotate('500-pt max', xy=(peak_dr, peak_val), xytext=(0.008096, 0.9447551),
                    fontsize=5.5, fontweight='bold', color='#1B2631',
                    arrowprops=dict(arrowstyle='->', color='#1B2631', lw=0.8))
    ax_in2.set_xlim(0.00798, 0.00816)
    ax_in2.set_ylim(0.9447532, 0.9447589)
    ax_in2.set_xticks([0.00800, 0.00808, 0.00816])
    ax_in2.set_yticks([0.944754, 0.944756, 0.944758])
    ax_in2.ticklabel_format(useOffset=False, style='plain')
    ax_in2.set_title('Ridge Zoom ($d_r \\in [0.00798, 0.00816]$)', fontsize=5.8, pad=2, fontweight='bold')
    ax_in2.tick_params(labelsize=5.7)
    ax_in2.grid(True, linestyle=':', alpha=0.4)
    for sp in ax_in2.spines.values():
        sp.set_visible(True); sp.set_edgecolor('#566573'); sp.set_linewidth(0.9)

    ax2.set_xlim(0.0, 0.065)
    ax2.set_ylim(0.935, 0.9570)
    ax2.set_xlabel(r'Prefix odd-count excess $d_r$ (at critical slice $\delta = 0.0103$)')
    ax2.set_ylabel('Normalized shell-count exponent')
    ax2.set_title(r'(b) Direct vs. Collision Saddle Sharpness ($\delta = 0.0103$)', fontweight='bold', pad=8)
    ax2.grid(True, linestyle=':', alpha=0.45, color='#BDC3C7')
    ax2.legend(loc='upper right', frameon=True, facecolor='white', framealpha=0.95, edgecolor='#D5DBDB', fontsize=6.6, ncol=1)

    fig.tight_layout(pad=1.3)
    fig.savefig(png_path, dpi=300, bbox_inches='tight')
    plt.close(fig)

    receipt = (
        f'Figure: {png_path.name}\n'
        f'Panel (a): Lean 4 TightSlackCertData 401 leaves ({n_dir} direct, {n_col} collision), < 0.944759996\n'
        f'Panel (b): Prop 6 saddle (V_coll in (0.944756372, 0.944756373), coarse 500-pt grid max V={peak_val:.7f}, inset 200-pt peak V={peak_z_val:.8f} at dr={peak_z_dr:.6f})\n'
        f'DPI: 300\nStatus: PASS\n'
    )
    out_path.write_text(receipt, encoding='utf-8')
    return receipt


def build_parser():
    parser = argparse.ArgumentParser(description='Render slice_tiling_and_bounds.png at 300 DPI.')
    parser.add_argument('-o', '--output', default=str(DEFAULT_PNG), help='Output PNG path.')
    parser.add_argument('-r', '--receipt', default=str(DEFAULT_OUT), help='Receipt path.')
    return parser


def main(argv=None):
    args = build_parser().parse_args(argv)
    print(make_figure(pathlib.Path(args.output), pathlib.Path(args.receipt)), end='')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
