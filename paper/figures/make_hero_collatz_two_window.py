#!/usr/bin/env python3
"""Generate Page-1 Wide-Banner Hero Graphic (hero_collatz_two_window.png).

Exact 1:1 print scale (6.50in x 1.56in at 300 DPI, aspect 4.17:1)
for width=0.96\\linewidth inside hughes-article.cls.
Three horizontal mathematical panels:
  (A) Skinny box vs. l_infinity ball on authentic congruence lattice Lambda_{7,8}
  (B) Authentic 401-leaf Lean 4 tight BSP cover (inputs/lean/TightSlackCertData.lean)
  (C) Zero-anchored saving gain beyond Lagarias (1985) H_2(log_3 2)
"""

from __future__ import annotations

# Standard Library
import argparse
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
DEFAULT_PNG = HERE / 'hero_collatz_two_window.png'
DEFAULT_OUT = HERE / 'hero_collatz_two_window.out'

NAVY = '#1B4F72'
DARK_NAVY = '#163A54'
TEAL = '#1E6B45'
GOLD = '#B9770E'
RED = '#A62626'
SLATE = '#4A5568'
LIGHT_BLUE = '#D6EAF8'
LIGHT_TEAL = '#D1F2EB'
LIGHT_GOLD = '#FEF5E7'


def parse_sexp(tokens, pos):
    tok = tokens[pos]
    if tok == '(':
        head = tokens[pos + 1]
        if head == '.leaf':
            use_coll = tokens[pos + 2] == 'true'
            nums = tuple(int(tokens[pos + 3 + i]) for i in range(7))
            return ('leaf', use_coll, nums), pos + 11
        if head in ('.splitD', '.splitE'):
            left, pos2 = parse_sexp(tokens, pos + 2)
            right, pos3 = parse_sexp(tokens, pos2)
            return (head[1:], left, right), pos3 + 1
        raise ValueError(f'unexpected head {head}')
    return ('ref', tok), pos + 1


def extract_def_body(text, name):
    pat = re.compile(rf'def {re.escape(name)} : BSPTree :=\n(.*?)(?:\n\n|\nend )', re.DOTALL)
    m = pat.search(text)
    if not m:
        raise ValueError(f'missing def {name}')
    return m.group(1)


def load_lean_tight_cells(lean_dir):
    text = (lean_dir / 'TightSlackCertData.lean').read_text(encoding='utf-8')
    pat = r'\(|\)|\.leaf|\.splitD|\.splitE|true|false|[A-Za-z0-9_]+'
    subs = {}
    for idx in range(3):
        name = f'tightSlackBSP_{idx}'
        toks = re.findall(pat, extract_def_body(text, name))
        node, end_pos = parse_sexp(toks, 0)
        assert end_pos == len(toks)
        subs[name] = node
    root_toks = re.findall(pat, extract_def_body(text, 'tightSlackBSP'))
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
            'd0': d0 / d_coord,
            'd1': d1 / d_coord,
            'e0': e0 / d_coord,
            'e1': e1 / d_coord,
            'mode': 'collision' if use_coll else 'direct',
        })

    walk(root, -(10**3) * 2**16, 12 * 10**7 * 2**16, -(10**3) * 2**16, 10**10 * 2**16)
    assert len(cells) == 401
    return cells


def make_figure(png_path, out_path):
    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'font.size': 8.0,
        'axes.titlesize': 8.4,
        'axes.labelsize': 7.9,
        'xtick.labelsize': 7.5,
        'ytick.labelsize': 7.5,
        'axes.edgecolor': SLATE,
        'axes.linewidth': 0.7,
    })

    fig = plt.figure(figsize=(6.50, 1.56), dpi=300)
    fig.patch.set_facecolor('white')
    ax1 = fig.add_axes([0.078, 0.235, 0.240, 0.610])
    ax2 = fig.add_axes([0.398, 0.235, 0.235, 0.610])
    ax3 = fig.add_axes([0.742, 0.235, 0.242, 0.610])

    # Panel A: Congruence Lattice Lambda_{7,8}
    mod = 256
    mult = pow(3, 7, mod)
    pts_a, pts_b = [], []
    for a in range(-38, 39):
        b = (mult * a) % mod
        if b > mod // 2:
            b -= mod
        if abs(b) <= 32 and not (a == 0 and b == 0):
            pts_a.append(a)
            pts_b.append(b)

    ax1.axhline(0, color=RED, linestyle=':', linewidth=0.75, alpha=0.65, zorder=1)
    ball = mpatches.Rectangle(
        (-9.5, -9.5), 19.0, 19.0,
        facecolor=LIGHT_GOLD, edgecolor=GOLD, linestyle='--', linewidth=1.1, zorder=2,
    )
    ax1.add_patch(ball)
    skinny = mpatches.Rectangle(
        (-33.0, -4.2), 66.0, 8.4,
        facecolor=LIGHT_TEAL, edgecolor=TEAL, linewidth=1.25, alpha=0.88, zorder=3,
    )
    ax1.add_patch(skinny)
    ax1.scatter(pts_a, pts_b, s=11, color='#6B7C93', zorder=4, edgecolors='none')
    ax1.scatter([0], [0], s=24, color=DARK_NAVY, zorder=5)

    ax1.text(
        0.0, 19.5, r'$\ell_\infty$ ball (Bugeaud)',
        color='#8A5A00', fontsize=7.2, fontweight='bold', ha='center', va='center',
        bbox=dict(boxstyle='round,pad=0.14', fc='white', ec='#E6D3B3', lw=0.5, alpha=0.95),
        zorder=6,
    )
    ax1.text(
        0.0, -19.5, r'Skinny box ($S=\{\infty,2,3\}$)',
        color=TEAL, fontsize=7.1, fontweight='bold', ha='center', va='center',
        bbox=dict(boxstyle='round,pad=0.14', fc='white', ec='#A9DFBF', lw=0.5, alpha=0.95),
        zorder=6,
    )
    ax1.set_xlim(-40, 40)
    ax1.set_ylim(-33, 33)
    ax1.set_xticks([-30, 0, 30])
    ax1.set_yticks([-20, 0, 20])
    ax1.set_xlabel(r'Quotient $a$', labelpad=1.5)
    ax1.set_ylabel(r'$b \equiv 3^7 a$', labelpad=1.0)
    ax1.set_title(r'(A) Lattice $\Lambda_{7,8}$ Separation', fontweight='bold', color=NAVY, pad=4.0)
    ax1.spines['top'].set_visible(False)
    ax1.spines['right'].set_visible(False)

    # Panel B: 401-leaf Tight BSP Cover
    cells = load_lean_tight_cells(LEAN_DIR)
    for c in cells:
        if c['e0'] > 0.055:
            continue
        fc = LIGHT_TEAL if c['mode'] == 'collision' else LIGHT_BLUE
        ec = TEAL if c['mode'] == 'collision' else NAVY
        e1_clip = min(c['e1'], 0.055)
        ax2.add_patch(mpatches.Rectangle(
            (c['d0'], c['e0']), c['d1'] - c['d0'], e1_clip - c['e0'],
            facecolor=fc, edgecolor=ec, linewidth=0.35, alpha=0.90,
        ))

    ax2.plot([0.01030], [0.00806], marker='*', markersize=7.2, color=RED, markeredgecolor='white', markeredgewidth=0.4, zorder=6)
    ax2.annotate(
        'Saddle\n0.944756',
        xy=(0.01030, 0.00806), xytext=(0.0044, 0.030),
        fontsize=7.3, fontweight='bold', color=RED, ha='center', va='center',
        bbox=dict(boxstyle='round,pad=0.14', fc='white', ec=RED, lw=0.6, alpha=0.94),
        arrowprops=dict(arrowstyle='->', color=RED, lw=0.9, shrinkA=1, shrinkB=3),
        zorder=7,
    )
    ax2.text(
        0.0005, 0.049, '401 Lean leaves',
        fontsize=7.3, fontweight='bold', color=DARK_NAVY, ha='left', va='top',
        bbox=dict(boxstyle='round,pad=0.12', fc='white', ec='none', alpha=0.85),
    )
    ax2.set_xlim(0.0, 0.012)
    ax2.set_ylim(0.0, 0.052)
    ax2.set_xticks([0.0, 0.006, 0.012])
    ax2.set_xticklabels(['0', '0.006', '0.012'])
    ax2.set_yticks([0.0, 0.025, 0.05])
    ax2.set_yticklabels(['0', '0.025', '0.05'])
    ax2.set_xlabel(r'Total excess $\delta$', labelpad=1.5)
    ax2.set_ylabel(r'Prefix $d_r$', labelpad=1.0)
    ax2.set_title('(B) 401-Leaf Lean BSP Cover', fontweight='bold', color=NAVY, pad=4.0)
    ax2.spines['top'].set_visible(False)
    ax2.spines['right'].set_visible(False)

    # Panel C: Zero-Anchored Gain Over Lagarias
    H_LAG = 0.9499555271
    gains_milli = [
        0.0,
        (H_LAG - 0.948400) * 1e3,
        (H_LAG - 0.945000) * 1e3,
        (H_LAG - 0.944760) * 1e3,
    ]
    saddle_milli = (H_LAG - 0.94475637) * 1e3
    y_pos = np.arange(4)
    colors = ['#7F8C8D', GOLD, NAVY, TEAL]

    ax3.barh(y_pos, gains_milli, left=0.0, height=0.56, color=colors, edgecolor='none', alpha=0.92, zorder=3)
    ax3.axvline(saddle_milli, color=RED, linestyle='--', linewidth=0.85, zorder=4)

    annots = ['0 (0.9500)', '0.9484', '0.9450', '0.94476']
    for yp, gm, txt, col in zip(y_pos, gains_milli, annots, colors):
        if yp == 2:
            # Place Wide label inside the dark navy bar so it never crosses the saddle dashed line
            ax3.text(gm - 0.16, yp, txt, va='center', ha='right', fontsize=7.2, fontweight='bold', color='white', zorder=5)
        elif yp == 3:
            ax3.text(max(gm, saddle_milli) + 0.16, yp, txt, va='center', ha='left', fontsize=7.2, fontweight='bold', color=col, zorder=5)
        else:
            ax3.text(gm + 0.16, yp, txt, va='center', ha='left', fontsize=7.2, fontweight='bold', color=col)

    ax3.set_yticks(y_pos)
    ax3.set_yticklabels(['Lagarias', 'Stage-1', 'Wide', 'Tight'], fontsize=7.6)
    ax3.invert_yaxis()
    ax3.set_xlim(0.0, 7.6)
    ax3.set_xticks([0, 2.5, 5.0])
    ax3.set_xticklabels(['0', '2.5', '5.0'])
    ax3.set_xlabel(r'Gain beyond Lagarias ($\times 10^{-3}$)', labelpad=1.5)
    ax3.set_title('(C) Gain Over Lagarias', fontweight='bold', color=NAVY, pad=4.0)
    ax3.grid(axis='x', linestyle=':', alpha=0.4, zorder=0)
    ax3.spines['top'].set_visible(False)
    ax3.spines['right'].set_visible(False)

    fig.savefig(png_path, dpi=300)
    plt.close(fig)

    receipt = (
        f'Figure: {png_path.name}\n'
        f'Dimensions: 6.50x1.56 in (1950x468 px at 300 DPI, aspect 4.17:1)\n'
        f'Data: Lambda_(7,8); 401 Lean BSP leaves from inputs/lean/TightSlackCertData.lean; '
        f'gains over 0.9499555271: 0, +1.5555e-3 (0.9484), +4.9555e-3 (0.9450), +5.1955e-3 (0.94476)\n'
        f'Status: PASS\n'
    )
    out_path.write_text(receipt, encoding='utf-8')
    return receipt


def build_parser():
    parser = argparse.ArgumentParser(description='Render hero_collatz_two_window.png at 300 DPI.')
    parser.add_argument('-o', '--output', default=str(DEFAULT_PNG), help='Output PNG path.')
    parser.add_argument('-r', '--receipt', default=str(DEFAULT_OUT), help='Receipt path.')
    return parser


def main(argv=None):
    args = build_parser().parse_args(argv)
    print(make_figure(pathlib.Path(args.output), pathlib.Path(args.receipt)), end='')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
