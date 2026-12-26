#!/usr/bin/env python3
"""Hermetic exact-arithmetic verifier for the classical 3x+1 Collatz two-window preprint.

Uses strict integers and fractions.Fraction (zero floats, zero ast.Div).
Reads ONLY staged read-only Lean artifacts under inputs/lean/ and emits
verified values, outward-rounded bounds, curated LaTeX tables, and pass/fail
checks via ouropen_emit.Emitter.
"""

from __future__ import annotations

# Standard Library
import ast
from fractions import Fraction as F
import hashlib
import json
import math
import pathlib
import re
import sys

# First Party
from ouropen_emit import Emitter

HERE = pathlib.Path(__file__).resolve().parent
LEAN_IN = HERE.joinpath('inputs', 'lean')

EPSILON = F(1, 10**7)
TAU = F(492, 1000)
BETA = 1 - TAU
WIDE_SLACK = F(1, 10000)
P_RANGE = (F(63092975, 10**8), F(63092976, 10**8))


def qdiv(lhs, rhs):
    """Return exact rational quotient lhs / rhs without using ast.Div."""
    a = F(lhs)
    b = F(rhs)
    if b == 0:
        raise ZeroDivisionError('qdiv by zero')
    return F(a.numerator * b.denominator, a.denominator * b.numerator)


def floor_frac(val):
    """Exact integer floor of a Fraction."""
    val = F(val)
    return val.numerator // val.denominator


def ceil_frac(val):
    """Exact integer ceiling of a Fraction."""
    val = F(val)
    return -((-val.numerator) // val.denominator)


def fmt_floor(val, digits=10):
    """Outward lower-bound decimal string (floor to `digits` places)."""
    val = F(val)
    assert val >= 0
    scale = 10**digits
    scaled = floor_frac(val * scale)
    whole, frac = divmod(scaled, scale)
    return f'{whole}.{frac:0{digits}d}'


def fmt_ceil(val, digits=10):
    """Outward upper-bound decimal string (ceiling to `digits` places)."""
    val = F(val)
    assert val >= 0
    scale = 10**digits
    scaled = ceil_frac(val * scale)
    whole, frac = divmod(scaled, scale)
    return f'{whole}.{frac:0{digits}d}'


def isqrt_bounds(val, scale):
    """Exact rational enclosure [lo, hi] of sqrt(val) at precision 1/scale."""
    val = F(val)
    scaled = val * scale * scale
    root = math.isqrt(floor_frac(scaled))
    lo = F(root, scale)
    hi = F(root + 1, scale)
    assert lo * lo <= val <= hi * hi
    return lo, hi


def ln_bounds_small(val, terms=20):
    """Exact enclosure [lo, hi] of ln(val) for rational val in [1, 2]."""
    val = F(val)
    assert val >= 1
    if val == 1:
        return F(0), F(0)
    z = qdiv(val - 1, val + 1)
    z2 = z * z
    pwr = z
    partial = F(0)
    for j in range(terms):
        partial += qdiv(pwr, 2 * j + 1)
        pwr *= z2
    tail = qdiv(pwr, (2 * terms + 1) * (1 - z2))
    return 2 * partial, 2 * (partial + tail)


LN2_LO, LN2_HI = ln_bounds_small(F(2), terms=24)
LN3_LO, LN3_HI = ln_bounds_small(F(3, 2), terms=24)
LN3_LO += LN2_LO
LN3_HI += LN2_HI
LN10_LO, LN10_HI = ln_bounds_small(F(10, 8), terms=24)
LN10_LO += 3 * LN2_LO
LN10_HI += 3 * LN2_HI


def ln_bounds_ge_one(val, terms=20):
    """Exact rational enclosure [lo, hi] of ln(val) for val >= 1 via 2^s."""
    val = F(val)
    assert val >= 1
    if val == 1:
        return F(0), F(0)
    shift = val.numerator.bit_length() - val.denominator.bit_length()
    if shift >= 0:
        scaled = qdiv(val, 1 << shift)
    else:
        scaled = val * (1 << (-shift))
    while scaled < 1:
        scaled *= 2
        shift -= 1
    while scaled >= 2:
        scaled = qdiv(scaled, 2)
        shift += 1
    lo, hi = ln_bounds_small(scaled, terms=terms)
    return lo + shift * LN2_LO, hi + shift * LN2_HI


def log2_bounds(val, terms=18):
    """Exact rational enclosure [lo, hi] of log2(val) for positive rational."""
    val = F(val)
    assert val > 0
    shift = val.numerator.bit_length() - val.denominator.bit_length()
    if shift >= 0:
        scaled = qdiv(val, 1 << shift)
    else:
        scaled = val * (1 << (-shift))
    while scaled < 1:
        scaled *= 2
        shift -= 1
    while scaled >= 2:
        scaled = qdiv(scaled, 2)
        shift += 1
    lo, hi = ln_bounds_small(scaled, terms=terms)
    return qdiv(lo, LN2_HI) + shift, qdiv(hi, LN2_LO) + shift


def neg_log2_bounds(prob, terms=18):
    """Exact enclosure [lo, hi] of -log2(prob) for prob in (0, 1)."""
    return log2_bounds(qdiv(1, prob), terms=terms)


def exp_small_bounds(x_lo, x_hi, terms=10):
    """Exact rational enclosure of exp(x) for 0 <= x_lo <= x_hi <= 1."""
    assert 0 <= x_lo <= x_hi <= 1
    lo_sum = F(0)
    hi_sum = F(0)
    lo_p = F(1)
    hi_p = F(1)
    fact = 1
    for j in range(terms):
        if j > 0:
            fact *= j
            lo_p *= x_lo
            hi_p *= x_hi
        lo_sum += qdiv(lo_p, fact)
        hi_sum += qdiv(hi_p, fact)
    rem = qdiv(hi_p * x_hi * 2, fact * terms)
    return lo_sum, hi_sum + rem


def interval_mul(a_iv, b_iv):
    """Exact interval product of two rational intervals."""
    prods = (
        a_iv[0] * b_iv[0],
        a_iv[0] * b_iv[1],
        a_iv[1] * b_iv[0],
        a_iv[1] * b_iv[1],
    )
    return min(prods), max(prods)


def interval_add(a_iv, b_iv):
    """Exact interval sum."""
    return a_iv[0] + b_iv[0], a_iv[1] + b_iv[1]


def bin_entropy_bounds(p_iv, terms=16):
    """Exact enclosure [lo, hi] of H2(p) on interval p_iv subset (0, 1)."""
    p_lo, p_hi = p_iv
    assert 0 < p_lo <= p_hi < 1
    nl_p_lo, _ = neg_log2_bounds(p_hi, terms=terms)
    _, nl_p_hi = neg_log2_bounds(p_lo, terms=terms)
    nl_q_lo, _ = neg_log2_bounds(1 - p_lo, terms=terms)
    _, nl_q_hi = neg_log2_bounds(1 - p_hi, terms=terms)
    t1 = interval_mul((p_lo, p_hi), (nl_p_lo, nl_p_hi))
    t2 = interval_mul((1 - p_hi, 1 - p_lo), (nl_q_lo, nl_q_hi))
    return interval_add(t1, t2)


def cost_1e10_bounds(prob):
    """Outward 10^-10 rational enclosure of -log2(prob)."""
    scale = 10**10
    lo, hi = neg_log2_bounds(prob, terms=18)
    return F(floor_frac(lo * scale), scale), F(ceil_frac(hi * scale), scale)


def cross_1e10_upper(length, ones, prob):
    """Outward upper bound on B(length, ones; prob) on the 10^-10 grid."""
    lo1, hi1 = cost_1e10_bounds(prob)
    lo2, hi2 = cost_1e10_bounds(1 - prob)
    t1 = ones * (hi1 if ones >= 0 else lo1)
    rem = length - ones
    t2 = rem * (hi2 if rem >= 0 else lo2)
    return t1 + t2


# ============================================================================
# Section 1 executable Python box
# ============================================================================

SECTION1_BOX = [
    'def word(n, k):',
    '    r = 0',
    '    for i in range(k):',
    '        r |= (n & 1) << i; n = (3*n+1)//2 if n&1 else n//2',
    '    return r',
    'k, N, pc = 8, 256, int.bit_count',
    'W = [word(n, k) for n in range(N, 2*N)]; assert len(set(W))==N',
    'for d in range(N):',
    '    assert sum(16**pc(a&b)*9**(k-pc(a|b))*25**pc(a^b)',
    '        *2**(k-pc(a^b)) for a,b in zip(W,W[d:]+W[:d]))==50**k',
]


def verify_section1_box():
    """Verify Section 1 parity-word identity hermetically over depths k=1..8."""
    assert len(SECTION1_BOX) == 10
    max_cols = max(len(line) for line in SECTION1_BOX)
    assert max_cols <= 62

    def word(n, k):
        r = 0
        for i in range(k):
            r |= (n & 1) << i; n = (3*n+1)//2 if n&1 else n//2
        return r
    k, N, pc = 8, 256, int.bit_count
    W = [word(n, k) for n in range(N, 2*N)]; assert len(set(W))==N
    for d in range(N):
        assert sum(16**pc(a&b)*9**(k-pc(a|b))*25**pc(a^b)
            *2**(k-pc(a^b)) for a,b in zip(W,W[d:]+W[:d]))==50**k

    def word_fn(n, k):
        r = 0
        for i in range(k):
            r |= (n & 1) << i
            n = (3 * n + 1) // 2 if (n & 1) else n // 2
        return r

    for depth in range(1, 9):
        size = 1 << depth
        words = [word_fn(n, depth) for n in range(size, 2 * size)]
        assert len(set(words)) == size
        for d in range(size):
            total_16_25 = sum(
                16 ** (a & b).bit_count()
                * 9 ** (depth - (a | b).bit_count())
                * 25 ** (a ^ b).bit_count()
                * 2 ** (depth - (a ^ b).bit_count())
                for a, b in zip(words, words[d:] + words[:d])
            )
            assert total_16_25 == 50**depth
            total_4_5 = sum(
                4 ** (a & b).bit_count()
                * 1 ** (depth - (a | b).bit_count())
                * 5 ** (a ^ b).bit_count()
                * 2 ** (depth - (a ^ b).bit_count())
                for a, b in zip(words, words[d:] + words[:d])
            )
            assert total_4_5 == 10**depth
    return len(SECTION1_BOX), max_cols, word_fn


# ============================================================================
# Constants & Stage-1 (0.0516)
# ============================================================================


def verify_constants_and_stage1():
    """Verify Lagarias entropy, Nashida ratios, and Stage-1 0.0516 saving."""
    p_lo = qdiv(LN2_LO, LN3_HI)
    p_hi = qdiv(LN2_HI, LN3_LO)
    assert P_RANGE[0] < p_lo < p_hi < P_RANGE[1]

    h_lo, h_hi = bin_entropy_bounds((p_lo, p_hi), terms=18)
    assert F(9499555271, 10**10) < h_lo < h_hi < F(9499555272, 10**10)
    theta_lo = 1 - h_hi
    theta_hi = 1 - h_lo
    half_lo = qdiv(h_lo, 2)
    half_hi = qdiv(h_hi, 2)
    assert F(47497776, 10**8) < half_lo < half_hi < F(47497777, 10**8)

    pq_lo = p_lo * (1 - p_hi)
    pq_hi = p_hi * (1 - p_lo)
    s_lo, _ = isqrt_bounds(pq_lo, 10**14)
    _, s_hi = isqrt_bounds(pq_hi, 10**14)
    lam_lo, lam_hi = 2 * s_lo, 2 * s_hi
    c_lo, _ = neg_log2_bounds(lam_hi, terms=18)
    _, c_hi = neg_log2_bounds(lam_lo, terms=18)

    r_lo = qdiv(p_lo, 1 - p_lo)
    r_hi = qdiv(p_hi, 1 - p_hi)
    lr_lo, _ = log2_bounds(r_lo, terms=18)
    _, lr_hi = log2_bounds(r_hi, terms=18)
    at_lo, at_hi = interval_mul((p_lo, p_hi), (lr_lo, lr_hi))

    allouche_lo = F(3, 2) - p_hi
    allouche_hi = F(3, 2) - p_lo
    assert F(869070, 10**6) < allouche_lo < allouche_hi < F(869071, 10**6)
    korec_lo = qdiv(LN3_LO, 2 * LN2_HI)
    korec_hi = qdiv(LN3_HI, 2 * LN2_LO)
    assert F(792481, 10**6) < korec_lo < korec_hi < F(792482, 10**6)

    g_n = F(584, 10**13)
    win_nashida = qdiv(100000, 51294)
    assert F(19495, 10**4) < win_nashida < F(19496, 10**4)
    r_stage1 = qdiv(h_lo - F(9484, 10**4), g_n)
    r_wide = qdiv(h_lo - F(945, 10**3), g_n)
    r_tight = qdiv(h_lo - F(94476, 10**5), g_n)
    r_unif_1e2 = qdiv(h_lo - F(9476, 10**4), g_n)
    assert r_stage1 > 26630000
    assert r_wide > 84850000
    assert r_tight > 88960000
    assert r_unif_1e2 > 40300000

    # Stage-1 0.0516 constants
    tau1 = F(485, 1000)
    split_wide = F(4882501, 10**7)
    split_orig = F(4882002, 10**7)
    excess = F(32, 10000)
    peak = F(26, 1000)
    assert split_wide - (tau1 + excess + EPSILON) == F(1, 20000)
    assert split_orig - (tau1 + excess + EPSILON) == EPSILON
    headroom_wide = (2 - split_wide - tau1) - (1 + peak)
    headroom_orig = (2 - split_orig - tau1) - (1 + peak)
    k_uniq_wide = ceil_frac(qdiv(F(301, 100), headroom_wide))
    k_uniq_orig = ceil_frac(qdiv(F(301, 100), headroom_orig))
    assert k_uniq_wide == 4014 and k_uniq_orig == 3764

    suffix = 1 - split_wide
    h30_lo, h30_hi = bin_entropy_bounds((F(3, 10), F(3, 10)), terms=16)
    g_peak_ex_lo = qdiv(2 * p_lo * p_lo * peak * peak, split_wide * LN2_HI) - at_hi * EPSILON
    g_far_ex_lo = c_lo * F(3, 10) * suffix - h_hi * (split_wide - tau1) - 2 * at_hi * EPSILON
    g_near_ex_lo = h_lo * tau1 - h30_hi * suffix - (1 + at_hi) * EPSILON
    a_eta_lo = at_lo * excess
    s1_ex_lo = theta_lo + min(
        a_eta_lo,
        g_peak_ex_lo,
        qdiv(min(g_far_ex_lo, g_near_ex_lo) - at_hi * (excess + EPSILON), 2),
    )
    assert F(516063, 10**7) < s1_ex_lo < F(516064, 10**7)

    tail_hi = cross_1e10_upper(F(1), P_RANGE[0] * F(1012, 1000), F(64, 100))
    assert tail_hi < F(94392755, 10**8) < F(943928, 10**6)

    return {
        'p': (p_lo, p_hi),
        'H': (h_lo, h_hi),
        'theta': (theta_lo, theta_hi),
        'H_half': (half_lo, half_hi),
        'lambda': (lam_lo, lam_hi),
        'c_p': (c_lo, c_hi),
        'a_tilt': (at_lo, at_hi),
        'allouche': (allouche_lo, allouche_hi),
        'korec': (korec_lo, korec_hi),
        'win_nashida': win_nashida,
        'nashida_ratios': (r_stage1, r_wide, r_tight, r_unif_1e2),
        'stage1_exact': s1_ex_lo,
        'tail_hi': tail_hi,
        'k_uniq_wide': k_uniq_wide,
        'k_uniq_orig': k_uniq_orig,
        'split_orig': split_orig,
        'stage1_eta_hi': F(1) + excess,
    }


# ============================================================================
# Independent audits of all 5 pure-kernel Lean BSP covers
# ============================================================================


def atanh5_lower_num(u, w):
    return 2 * (
        315 * u * w**8 + 105 * u**3 * w**6 + 63 * u**5 * w**4
        + 45 * u**7 * w**2 + 35 * u**9
    )


def atanh7_lower_num(u, w):
    return 2 * (
        45045 * u * w**12 + 15015 * u**3 * w**10 + 9009 * u**5 * w**8
        + 6435 * u**7 * w**6 + 5005 * u**9 * w**4 + 4095 * u**11 * w**2 + 3465 * u**13
    )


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
    pat = r'\(|\)|\.leaf|\.splitD|\.splitE|true|false|[A-Za-z0-9_]+'
    return re.findall(pat, body)


def load_log_table_512(lean_dir):
    text = lean_dir.joinpath('WideSlackCertData.lean').read_text(encoding='utf-8')
    arr_m = re.search(r'def logTable512 : Array \(Nat × Nat × Nat\) := #\[(.*?)\]', text, re.DOTALL)
    assert arr_m is not None
    entries = [(int(a), int(b), int(c)) for a, b, c in re.findall(r'\((\d+),\s*(\d+),\s*(\d+)\)', arr_m.group(1))]
    assert len(entries) == 512
    for k in range(1, 512):
        sh, lo, hi = entries[k]
        b = k * (1 << sh)
        assert b <= 512 and sh * 10**6 <= lo <= hi
        u, w = 512 - b, 512 + b
        lnum = atanh5_lower_num(u, w)
        lden = 315 * w**9
        unum = 11 * (w * w - u * u) * lnum + 630 * u**11
        uden = 11 * lden * (w * w - u * u)
        assert (lo - sh * 10**6) * lden * 693147181 <= lnum * 10**15
        assert unum * 10**15 <= (hi - sh * 10**6) * uden * 693147180
    return text, entries


def audit_512_bsp(bsp_text, bsp_name, entries, rho_base_int, target_num, target_den, exp_dir, exp_col):
    """Audit a 512-grid BSP certificate (wideSlackBSP or tradeoffBSP_*)."""
    root_toks = tokenize_sexp(extract_def_body(bsp_text, bsp_name))
    if root_toks[0] != '(':
        root_toks = ['('] + root_toks + [')']
    root, end_pos = parse_sexp(root_toks, 0)
    assert end_pos == len(root_toks)

    d_coord = 10**10 * 2**14
    lscale = 10**6
    d_tot = d_coord * 10**8 * 1024 * lscale
    stats = {'direct': 0, 'collision': 0, 'area': 0, 'max_ratio': F(0)}

    def cost_int(c_s, k):
        _, lo, hi = entries[k]
        return max(c_s * lo, c_s * hi)

    def cross_int(len_s, ones_s, k):
        return cost_int(ones_s, k) + cost_int(len_s - ones_s, 512 - k)

    def walk(node, d0, d1, e0, e1):
        if node[0] == 'splitD':
            mid = (d0 + d1) // 2
            assert 2 * mid == d0 + d1
            walk(node[1], d0, mid, e0, e1)
            walk(node[2], mid, d1, e0, e1)
            return
        if node[0] == 'splitE':
            mid = (e0 + e1) // 2
            assert 2 * mid == e0 + e1
            walk(node[1], d0, d1, e0, mid)
            walk(node[2], d0, d1, mid, e1)
            return
        _, use_coll, (xk, yk, xik, w1k, w0k, qk, z2k) = node
        assert 1 <= xk < 512 and 1 <= yk < 512 and 1 <= xik < 512
        assert 1 <= w1k < 512 and 1 <= w0k < 512 and w1k + w0k <= 512
        assert 1 <= qk < 512 and 256 <= z2k < 512
        stats['collision' if use_coll else 'direct'] += 1
        stats['area'] += (d1 - d0) * (e1 - e0)
        for d_i in (d0, d1):
            for e_i in (e0, e1):
                for p_i in (63092975, 63092976):
                    rho_i = rho_base_int * 2**14 + d_i
                    len_i = d_coord - rho_i
                    rho_s = 1024 * 10**8 * rho_i
                    len_s = 1024 * 10**8 * len_i
                    pref_s = 1024 * p_i * (rho_i + e_i)
                    suf_s = 1024 * p_i * (d_coord + d_i) - pref_s
                    first_int = cross_int(rho_s, pref_s, xk)
                    direct_int = first_int + cross_int(len_s, suf_s, yk)
                    if not use_coll:
                        assert target_den * direct_int < target_num * d_tot
                        ratio = F(direct_int, d_tot)
                    else:
                        half_dist_s = xik * 10**8 * len_i
                        dist_s = 2 * half_dist_s
                        beta_s = 1024 * 10**8 * (5080000000 * 2**14)
                        menu_ones_s = 1024 * p_i * (5080000000 * 2**14 - d_i - 1508 * 2**14)
                        recov_int = (
                            max(0, rho_i + e_i - 5080000000 * 2**14) * (1024 * 10**8 * lscale)
                            + (10**3 * 2**14) * (1024 * 10**8 * lscale)
                        )
                        near_int = (
                            direct_int
                            + cross_int(suf_s, half_dist_s, w1k)
                            + cross_int(len_s - suf_s, half_dist_s, w0k)
                            + recov_int
                        )
                        far_int = (
                            2 * first_int
                            + dist_s * lscale
                            + cross_int(len_s - dist_s, suf_s - half_dist_s, qk)
                        )
                        menu_int = cross_int(beta_s, menu_ones_s, z2k)
                        assert target_den * (near_int + menu_int) < 2 * target_num * d_tot
                        assert target_den * (far_int + menu_int) < 2 * target_num * d_tot
                        ratio = max(F(near_int + menu_int, 2 * d_tot), F(far_int + menu_int, 2 * d_tot))
                    if ratio > stats['max_ratio']:
                        stats['max_ratio'] = ratio

    d0_root = -(10**3) * 2**14
    d1_root = 12 * 10**7 * 2**14
    e0_root = -(10**3) * 2**14
    e1_root = 10**10 * 2**14
    walk(root, d0_root, d1_root, e0_root, e1_root)
    assert stats['area'] == (d1_root - d0_root) * (e1_root - e0_root)
    assert stats['direct'] == exp_dir and stats['collision'] == exp_col
    assert stats['max_ratio'] < F(target_num, target_den)
    return stats


def audit_lean_tight_bsp(lean_dir, target_num=944759996, target_den=10**9, mutate_w_sum=False):
    """Independently verify TightSlackCertData.lean (401 leaves, < 0.94476)."""
    text = lean_dir.joinpath('TightSlackCertData.lean').read_text(encoding='utf-8')
    arr_m = re.search(r'def tightLogTable1024 : Array \(Nat × Nat × Nat\) := #\[(.*?)\]', text, re.DOTALL)
    assert arr_m is not None
    entries = [(int(a), int(b), int(c)) for a, b, c in re.findall(r'\((\d+),\s*(\d+),\s*(\d+)\)', arr_m.group(1))]
    assert len(entries) == 1024

    active_count = 0
    for k, (sh, lo, hi) in enumerate(entries):
        if lo == 0 and hi == 0 and sh == 0:
            continue
        active_count += 1
        assert 1 <= k < 1024 and lo > 0
        b = k * (1 << sh)
        assert b <= 1024 and sh * 10**7 <= lo <= hi
        u, w = 1024 - b, 1024 + b
        lnum = atanh7_lower_num(u, w)
        lden = 45045 * w**13
        unum = (w * w - u * u) * lnum + 6006 * u**15
        uden = lden * (w * w - u * u)
        assert (lo - sh * 10**7) * lden * 693147181 <= lnum * 10**16
        assert unum * 10**16 <= (hi - sh * 10**7) * uden * 693147180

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

    d_coord = 10**10 * 2**16
    lscale = 10**7
    d_tot = d_coord * 10**8 * 2**17 * lscale
    stats = {'active_log_entries': active_count, 'direct': 0, 'collision': 0, 'area': 0, 'max_ratio': F(0)}

    def cost_int(c_s, k):
        _, lo, hi = entries[k]
        assert lo > 0
        return max(c_s * lo, c_s * hi)

    def cross_int(len_s, ones_s, k):
        return cost_int(ones_s, k) + cost_int(len_s - ones_s, 1024 - k)

    mutated_once = [False]

    def walk(node, d0, d1, e0, e1):
        if node[0] == 'ref':
            walk(subs[node[1]], d0, d1, e0, e1)
            return
        if node[0] == 'splitD':
            mid = (d0 + d1) // 2
            assert 2 * mid == d0 + d1
            walk(node[1], d0, mid, e0, e1)
            walk(node[2], mid, d1, e0, e1)
            return
        if node[0] == 'splitE':
            mid = (e0 + e1) // 2
            assert 2 * mid == e0 + e1
            walk(node[1], d0, d1, e0, mid)
            walk(node[2], d0, d1, mid, e1)
            return
        _, use_coll, (xk, yk, xik, w1k, w0k, qk, z2k) = node
        if mutate_w_sum and use_coll and not mutated_once[0]:
            mutated_once[0] = True
            w1k = 1025 - w0k
        assert 1 <= xk < 1024 and 1 <= yk < 1024 and 1 <= xik < 65536
        assert 1 <= w1k < 1024 and 1 <= w0k < 1024 and w1k + w0k <= 1024
        assert 1 <= qk < 1024 and 512 <= z2k < 1024
        stats['collision' if use_coll else 'direct'] += 1
        stats['area'] += (d1 - d0) * (e1 - e0)
        for d_i in (d0, d1):
            for e_i in (e0, e1):
                for p_i in (63092975, 63092976):
                    rho_i = 4920004000 * 2**16 + d_i
                    len_i = d_coord - rho_i
                    rho_s = 2**17 * 10**8 * rho_i
                    len_s = 2**17 * 10**8 * len_i
                    pref_s = 2**17 * p_i * (rho_i + e_i)
                    suf_s = 2**17 * p_i * (d_coord + d_i) - pref_s
                    first_int = cross_int(rho_s, pref_s, xk)
                    direct_int = first_int + cross_int(len_s, suf_s, yk)
                    if not use_coll:
                        assert target_den * direct_int < target_num * d_tot
                        ratio = F(direct_int, d_tot)
                    else:
                        half_dist_s = xik * 10**8 * len_i
                        dist_s = 2 * half_dist_s
                        beta_s = 2**17 * 10**8 * (5080000000 * 2**16)
                        menu_ones_s = 2**17 * p_i * (5080000000 * 2**16 - d_i - 1508 * 2**16)
                        recov_int = (
                            max(0, rho_i + e_i - 5080000000 * 2**16) * (2**17 * 10**8 * lscale)
                            + (10**3 * 2**16) * (2**17 * 10**8 * lscale)
                        )
                        near_int = (
                            direct_int
                            + cross_int(suf_s, half_dist_s, w1k)
                            + cross_int(len_s - suf_s, half_dist_s, w0k)
                            + recov_int
                        )
                        far_int = (
                            2 * first_int
                            + dist_s * lscale
                            + cross_int(len_s - dist_s, suf_s - half_dist_s, qk)
                        )
                        menu_int = cross_int(beta_s, menu_ones_s, z2k)
                        assert target_den * (near_int + menu_int) < 2 * target_num * d_tot
                        assert target_den * (far_int + menu_int) < 2 * target_num * d_tot
                        ratio = max(F(near_int + menu_int, 2 * d_tot), F(far_int + menu_int, 2 * d_tot))
                    if ratio > stats['max_ratio']:
                        stats['max_ratio'] = ratio

    d0_root = -(10**3) * 2**16
    d1_root = 12 * 10**7 * 2**16
    e0_root = -(10**3) * 2**16
    e1_root = 10**10 * 2**16
    walk(root, d0_root, d1_root, e0_root, e1_root)
    assert stats['area'] == (d1_root - d0_root) * (e1_root - e0_root)
    assert stats['direct'] == 95 and stats['collision'] == 306
    assert active_count == 303
    assert stats['max_ratio'] < F(target_num, target_den)
    return stats


# ============================================================================
# Continuous saddle, 2D minimax ridge lower bounds, EF 2013 & Subspace progression
# ============================================================================


def exact_saddle_bound(p_iv, sigma, delta, d_r, xi):
    """Exact interval enclosure of V(delta, d_r; sigma, xi)."""
    p_lo, p_hi = p_iv
    rho = TAU + delta + 3 * EPSILON + sigma
    length = 1 - rho
    pref_iv = (p_lo * (rho + d_r), p_hi * (rho + d_r))
    suf_iv = (p_lo * (1 + delta) - pref_iv[1], p_hi * (1 + delta) - pref_iv[0])
    x_iv = (qdiv(pref_iv[0], rho), qdiv(pref_iv[1], rho))
    y_iv = (qdiv(suf_iv[0], length), qdiv(suf_iv[1], length))
    hx_iv = bin_entropy_bounds(x_iv, terms=11)
    hy_iv = bin_entropy_bounds(y_iv, terms=11)
    first_iv = (rho * hx_iv[0], rho * hx_iv[1])
    direct_iv = interval_add(first_iv, (length * hy_iv[0], length * hy_iv[1]))

    w1_iv = (qdiv(xi, 2 * y_iv[1]), qdiv(xi, 2 * y_iv[0]))
    w0_iv = (qdiv(xi, 2 * (1 - y_iv[0])), qdiv(xi, 2 * (1 - y_iv[1])))
    hw1_iv = bin_entropy_bounds(w1_iv, terms=11)
    hw0_iv = bin_entropy_bounds(w0_iv, terms=11)
    near_extra = interval_add(interval_mul(y_iv, hw1_iv), interval_mul((1 - y_iv[1], 1 - y_iv[0]), hw0_iv))
    recov = max(F(0), rho + d_r - BETA) + EPSILON
    near_iv = interval_add(direct_iv, (length * near_extra[0] + recov, length * near_extra[1] + recov))

    q_iv = (qdiv(y_iv[0] - qdiv(xi, 2), 1 - xi), qdiv(y_iv[1] - qdiv(xi, 2), 1 - xi))
    hq_iv = bin_entropy_bounds(q_iv, terms=11)
    far_suf = (length * (xi + (1 - xi) * hq_iv[0]), length * (xi + (1 - xi) * hq_iv[1]))
    far_iv = interval_add((2 * first_iv[0], 2 * first_iv[1]), far_suf)

    s2_factor = 1 - qdiv(delta + F(1508, 1000) * EPSILON, BETA)
    z2_iv = (p_lo * s2_factor, p_hi * s2_factor)
    hz2_iv = bin_entropy_bounds(z2_iv, terms=11)
    menu_iv = (BETA * hz2_iv[0], BETA * hz2_iv[1])

    nm_iv = (qdiv(near_iv[0] + menu_iv[0], 2), qdiv(near_iv[1] + menu_iv[1], 2))
    fm_iv = (qdiv(far_iv[0] + menu_iv[0], 2), qdiv(far_iv[1] + menu_iv[1], 2))
    coll_iv = (max(nm_iv[0], fm_iv[0]), max(nm_iv[1], fm_iv[1]))
    return {'direct': direct_iv, 'near_menu': nm_iv, 'far_menu': fm_iv, 'coll': coll_iv}


def optimize_xi_exact(p_iv, sigma, delta, d_r, steps=26):
    """Exact certified rational bracket for optimal xi balancing near and far.

    Maintains a strict sign-changing bracket [lo, hi] where
    near_menu(lo) < far_menu(lo) and far_menu(hi) < near_menu(hi), halting early
    on overlapping interval enclosures, then bounds both the crossing value V_coll
    and the universal minimax lower bound across all real xi via monotonicity.
    """
    p_lo, p_hi = p_iv
    rho = TAU + delta + 3 * EPSILON + sigma
    length = 1 - rho
    y_lo = qdiv(p_lo * (1 + delta) - p_hi * (rho + d_r), length)
    y_hi = qdiv(p_hi * (1 + delta) - p_lo * (rho + d_r), length)
    max_phys_xi = min(2 * y_lo * (1 - y_lo), 2 * y_hi * (1 - y_hi))
    lo = F(1, 1000)
    hi = min(F(999, 1000), max_phys_xi - F(1, 1000))
    assert lo < hi
    res_lo = exact_saddle_bound(p_iv, sigma, delta, d_r, lo)
    res_hi = exact_saddle_bound(p_iv, sigma, delta, d_r, hi)
    assert res_lo['near_menu'][1] < res_lo['far_menu'][0]
    assert res_hi['far_menu'][1] < res_hi['near_menu'][0]
    for _ in range(steps):
        mid = qdiv(lo + hi, 2)
        res = exact_saddle_bound(p_iv, sigma, delta, d_r, mid)
        if res['near_menu'][1] < res['far_menu'][0]:
            lo, res_lo = mid, res
        elif res['far_menu'][1] < res['near_menu'][0]:
            hi, res_hi = mid, res
        else:
            break
    # Monotonicity guarantees across [lo, hi] and all real xi:
    # near_menu increases in xi and far_menu decreases in xi, so for every xi in R:
    # max(near(xi), far(xi)) >= max(near_lo, far_hi), and V_coll lies inside
    # [max(near_lo, far_hi), min(near_hi, far_lo)].
    coll_lo = max(res_lo['near_menu'][0], res_hi['far_menu'][0])
    coll_hi = min(res_hi['near_menu'][1], res_lo['far_menu'][1])
    assert coll_lo < coll_hi
    best_xi = qdiv(lo + hi, 2)
    return best_xi, {
        'direct': res_lo['direct'],
        'near_menu': (res_lo['near_menu'][0], res_hi['near_menu'][1]),
        'far_menu': (res_hi['far_menu'][0], res_lo['far_menu'][1]),
        'coll': (coll_lo, coll_hi),
        'xi_bracket': (lo, hi),
    }


def ef2013_cap(sigma, ambient_n=2):
    """Exact rational enclosure of Evertse-Ferretti (2013) Thm 3.1 cap."""
    q_val = qdiv(2, sigma)
    assert q_val.denominator == 1
    q_int = q_val.numerator
    systems = 4 * math.comb(32 * q_int + 10, 2)
    ln18q_lo, ln18q_hi = ln_bounds_ge_one(F(18 * q_int), terms=16)
    ll_lo, _ = ln_bounds_ge_one(2 * q_int * 2 * LN3_LO, terms=16)
    _, ll_hi = ln_bounds_ge_one(2 * q_int * 2 * LN3_HI, terms=16)
    dim_factor = (1 << (2 * ambient_n)) * (ambient_n**14)
    coeff = systems * 10**9 * dim_factor * (2 * q_int) ** 3
    return q_int, systems, coeff * ln18q_lo * ll_lo, coeff * ln18q_hi * ll_hi


def check_schlickewei_rank(slack_den, k):
    """Verify all separation-band inequalities at concrete integer rank k."""
    log_k_upper = (k - 1).bit_length()
    sigma = F(1, slack_den)
    delta = qdiv(sigma, 2)
    max_excess = F(12, 1000)
    lower = F(49597, 10**5)
    upper = F(150801, 10**5)
    assert BETA * k - 1 >= 3
    assert 1 + log_k_upper < (TAU - EPSILON) * k
    assert (BETA - TAU - max_excess - 3 * EPSILON - sigma) * k >= 2
    assert k >= qdiv(8, delta)
    assert log_k_upper + 2 <= (BETA - max_excess - EPSILON - lower) * k
    assert 4 <= (upper - (2 - TAU)) * k
    assert log_k_upper + 6 <= (2 * EPSILON + sigma - delta * upper) * k
    assert qdiv(upper, lower) < F(3041, 1000)


def verify_subspace_and_tradeoff(consts, bsp_stats):
    """Verify Proposition 6(a) saddle sharpness, Prop 6(b) 5-slack trade-off, EF, Schlickewei."""
    p_iv = consts['p']
    h_lo, _ = consts['H']

    # Prop 6 Continuous Saddle Sharpness: critical ridge (0.01030, 0.00806), sigma = 10^-7
    xi_crit, saddle_crit = optimize_xi_exact(p_iv, EPSILON, F(103, 10000), F(806, 100000), steps=28)
    assert F(944756372, 10**9) < saddle_crit['coll'][0]
    assert saddle_crit['coll'][1] < F(944756373, 10**9)
    assert saddle_crit['direct'][0] > F(94475578, 10**8)
    gap_crit_hi = F(94476, 10**5) - saddle_crit['coll'][0]
    assert gap_crit_hi < F(363, 10**8)

    # Prop 7 All five slacks: EF 2013 cap, Lean BSP uniform cover, matching 2D minimax ridge peak
    tradeoff_specs = [
        # (sigma, tex_sig, bsp_key, unif_target, unif_tex, ridge_delta, ridge_dr, peak_lo, ef_pow)
        (F(1, 10**7), r'$10^{-7}$', 'tight', F(94476, 10**5), '0.94476', F(10300, 10**6), F(8046, 10**6), F(94475618, 10**8), 58),
        (F(1, 10**4), r'$10^{-4}$', 'wide', F(9449, 10**4), '0.9449', F(10219, 10**6), F(8483, 10**6), F(944783, 10**6), 43),
        (F(1, 10**3), r'$10^{-3}$', 't1e3', F(9452, 10**4), '0.9452', F(9711, 10**6), F(8377, 10**6), F(945038, 10**6), 38),
        (F(5, 10**3), r'$5\cdot 10^{-3}$', 't5e3', F(9463, 10**4), '0.9463', F(7491, 10**6), F(7466, 10**6), F(946162, 10**6), 34),
        (F(1, 10**2), r'$10^{-2}$', 't1e2', F(9476, 10**4), '0.9476', F(4701, 10**6), F(6898, 10**6), F(947532, 10**6), 32),
    ]
    rows = []
    for sig, tex_sig, bsp_key, unif_t, unif_tex, rd, rdr, pk_lo, ef_pow in tradeoff_specs:
        q_int, sys_cnt, ef_lo, ef_hi = ef2013_cap(sig, ambient_n=2)
        assert ef_hi < 10**ef_pow
        _, pk_res = optimize_xi_exact(p_iv, sig, rd, rdr, steps=26)
        v_pk_lo = min(pk_res['direct'][0], pk_res['coll'][0])
        assert v_pk_lo > pk_lo
        leaves = bsp_stats[bsp_key]['direct'] + bsp_stats[bsp_key]['collision']
        unif_gain_lo = h_lo - unif_t
        assert unif_gain_lo > 0
        rows.append({
            'sigma': sig,
            'tex_sig': tex_sig,
            'Q': q_int,
            'four_Q': 4 * q_int,
            'C1_bits': 4 * q_int,
            'systems': sys_cnt,
            'ef_lo': ef_lo,
            'ef_hi': ef_hi,
            'ef_pow': ef_pow,
            'leaves': leaves,
            'unif_target': unif_t,
            'unif_tex': unif_tex,
            'unif_gain_lo': unif_gain_lo,
            'ridge_delta': rd,
            'ridge_dr': rdr,
            'peak_lo_cert': pk_lo,
            'peak_lo_exact': v_pk_lo,
        })

    assert qdiv(rows[1]['ef_lo'], rows[4]['ef_hi']) > 10**10
    assert rows[4]['ef_hi'] < 3 * 10**32
    gap_bal_hi = F(94476, 10**5) - rows[0]['peak_lo_cert']
    assert gap_bal_hi == F(382, 10**8) < F(45, 10**7)
    assert rows[4]['unif_gain_lo'] > F(2355, 10**6)

    # Single-slice evaluation at (0.00660, 0.00400), sigma = 10^-2 (Table 1 comparison note)
    slice_eval = exact_saddle_bound(p_iv, F(1, 10**2), F(66, 10000), F(400, 100000), F(1, 2))
    assert slice_eval['direct'][1] < F(94667843, 10**8)
    slice_gain_lo = h_lo - slice_eval['direct'][1]
    assert slice_gain_lo > F(3277, 10**6)
    assert qdiv(slice_gain_lo, F(584, 10**13)) > 56000000

    # Separation-band crossovers & exact Schlickewei rank 160,000,000
    upper = F(150801, 10**5)
    lower = F(49597, 10**5)
    rate_wide = 2 * EPSILON + F(1, 10000) - F(1, 20000) * upper
    assert log2_bounds(F(48 * 1030000))[0] > rate_wide * 1030000
    assert log2_bounds(F(48 * 1031000))[1] < rate_wide * 1031000
    rate_tight = 2 * EPSILON + EPSILON - F(1, 20000000) * upper
    assert log2_bounds(F(48 * 145000000))[0] > rate_tight * 145000000
    assert log2_bounds(F(48 * 146000000))[1] < rate_tight * 146000000
    check_schlickewei_rank(10000000, 160000000)
    check_schlickewei_rank(10000000, 1 << 28)
    check_schlickewei_rank(10000, 1 << 20)

    # Schlickewei (1990) vs (1992) & Evertse (1996) & EF Trap #1
    assert 8 * (2 + 1) * math.factorial(1) == 24
    schl_wide_exp = (1 << 52) * (3**6) * (20000**2)
    schl_tight_exp = (1 << 52) * (3**6) * (20000000**2)
    ln24_lo, ln24_hi = ln_bounds_ge_one(F(24), terms=18)
    schl_wide_log10 = (schl_wide_exp * qdiv(ln24_lo, LN10_HI), schl_wide_exp * qdiv(ln24_hi, LN10_LO))
    schl_tight_log10 = (schl_tight_exp * qdiv(ln24_lo, LN10_HI), schl_tight_exp * qdiv(ln24_hi, LN10_LO))
    assert F(18125, 10**4) * 10**27 < schl_wide_log10[0] and schl_wide_log10[1] < F(18127, 10**4) * 10**27
    assert F(18125, 10**4) * 10**33 < schl_tight_log10[0] and schl_tight_log10[1] < F(18127, 10**4) * 10**33

    ln4_lo, ln4_hi = 2 * LN2_LO, 2 * LN2_HI
    _, ll4_hi = ln_bounds_ge_one(ln4_hi, terms=16)
    ev96_wide_hi = ((1 << 240) * (20000**14)) ** 3 * ln4_hi * ll4_hi
    ev96_tight_hi = ((1 << 240) * (20000000**14)) ** 3 * ln4_hi * ll4_hi
    assert F(109, 100) * 10**397 < ev96_wide_hi < 10**398
    assert F(109, 100) * 10**523 < ev96_tight_hi < 10**524

    trap_ratio = F((1 << 6) * (3**14), (1 << 4) * (2**14))
    assert trap_ratio == F(4782969, 4096)

    # Absorption K = 2^40, all-shell bound, factor 5, diagonal cutoffs
    k_abs = 1 << 40
    _, log2_k1_hi = log2_bounds(F(k_abs + 1), terms=16)
    assert 65 + 3 * log2_k1_hi < 188 < F(4, 10**9) * k_abs
    assert 13 * (1 << 84) + (1 << 98) < (1 << 99)
    all_shell = cross_1e10_upper(F(1), P_RANGE[0] * (1 - EPSILON), F(63093, 10**5))
    assert all_shell < F(94995558, 10**8)
    for a_exp in (F(94476, 10**5), F(945, 10**3)):
        assert F(3041, 1000) * F(94995558, 10**8) < F(306, 100) * a_exp
        assert a_exp > F(7, 8)
    assert 9**8 < (1 << 7) * 5**8
    assert F(1, 2) + F(9, 4) + F(9, 4) == 5
    e_ln2_lo, e_ln2_hi = EPSILON * LN2_LO, EPSILON * LN2_HI
    two_e_lo, _ = exp_small_bounds(e_ln2_lo, e_ln2_hi, terms=6)
    n_loose_hi = qdiv(1, two_e_lo - 1)
    n_sharp_hi = qdiv(1, 3 * (two_e_lo - 1))
    assert F(14426949) < n_loose_hi < F(14426950) < (1 << 24)
    assert F(4808983) < n_sharp_hi < F(4808984)

    return {
        'xi_crit': xi_crit,
        'saddle_crit': saddle_crit,
        'gap_crit_hi': gap_crit_hi,
        'gap_bal_hi': gap_bal_hi,
        'tradeoff': rows,
        'slice_eval': slice_eval,
        'slice_gain_lo': slice_gain_lo,
        'schl_wide_exp': schl_wide_exp,
        'schl_tight_exp': schl_tight_exp,
        'trap_ratio': trap_ratio,
        'all_shell_hi': all_shell,
        'n_loose_hi': n_loose_hi,
        'n_sharp_hi': n_sharp_hi,
    }


# ============================================================================
# Proposition 5 & Finite Shells k = 10..18 & Terras Table A
# ============================================================================


def count_margin(k, exponent, eps, m_lo, m_hi, combined_bits):
    log3_lo, log3_hi = log2_bounds(F(3), terms=18)
    prod_lo, prod_hi = exponent * log3_lo, exponent * log3_hi
    log_rad_hi = log2_bounds(F(k), terms=16)[1] + eps * k
    assert k + m_lo - prod_hi > 1 + log_rad_hi
    assert log_rad_hi < k - 2 and k > 100
    assert log2_bounds(F(3, 4), terms=16)[0] + prod_lo - m_hi > 7
    factor = F(199, 100) ** 2 * F(3 * k, 4)
    return log2_bounds(factor, terms=16)[0] + prod_lo + eps * k - combined_bits


def shortcut_step(n):
    return (3 * n + 1) // 2 if (n & 1) else n // 2


def odd_count(k, n):
    s = 0
    x = n
    for _ in range(k):
        if x & 1:
            s += 1
        x = shortcut_step(x)
    return s


def coeff_survives(m, n):
    s = 0
    x = n
    for i in range(1, m + 1):
        if x & 1:
            s += 1
        x = shortcut_step(x)
        if 3**s < (1 << i):
            return False
    return True


def verify_pigeonhole_obstructions_terras(consts):
    log3_lo, log3_hi = log2_bounds(F(3), terms=18)
    fixed_witnesses = [
        ('bound2', 29194000, 18420100, F(4, 10**5), EPSILON, F(9, 10**7)),
        ('00516_orig', 290000000, 183555131, F(32, 10**4), EPSILON, EPSILON),
        ('00516_wide', 400290, 253363, F(32, 10**4), EPSILON, F(1, 20000)),
    ]
    margins = {}
    for name, k, s, eta, eps, slack in fixed_witnesses:
        cap = (1 + eta) * k
        assert s * log3_hi < cap < (s + 1) * log3_lo
        comb_bits = k + ceil_frac((eta + eps + slack) * k)
        mg = count_margin(k, s, eps, k // 2, (99 * k) // 100, comb_bits)
        assert mg > 0
        margins[name] = mg

    prod_witnesses = (
        ('005524_tight', 92000000, 58045538, EPSILON, (46736000, 45264038), F(28, 100)),
        ('0055_wide', 200061, 126225, WIDE_SLACK, (101630, 98451), F(922, 10000)),
    )
    for name, k, s, slack, expected_mr, min_m in prod_witnesses:
        prod_lo, prod_hi = s * log3_lo, s * log3_hi
        assert prod_hi - k < F(12, 1000) * k and s < k
        m_len = floor_frac(BETA * k)
        split_base = (TAU + 3 * EPSILON + slack) * k - k
        r_len = ceil_frac(split_base + prod_lo)
        assert r_len == ceil_frac(split_base + prod_hi)
        assert (m_len, r_len) == expected_mr
        mg = count_margin(k, s, EPSILON, m_len, m_len, m_len + r_len)
        assert mg > min_m
        margins[name] = mg

    assert 42 * 300000000 * (1 << 56) < (1 << 90)

    p_lo, p_hi = consts['p']
    h_lo, h_hi = consts['H']
    theta_lo, theta_hi = consts['theta']

    def q_sq_ratio(q_val):
        return qdiv(q_val * q_val, q_val * q_val + (1 - q_val) * (1 - q_val))

    def g_dyadic_iv(q_val):
        p_cur = q_sq_ratio(q_val)
        return (h_lo * p_cur + theta_lo * q_val - p_hi, h_hi * p_cur + theta_hi * q_val - p_lo)

    lo_q, hi_q = F(1, 2), p_lo
    assert g_dyadic_iv(lo_q)[1] < 0 and g_dyadic_iv(hi_q)[0] > 0
    for _ in range(40):
        mid_q = qdiv(lo_q + hi_q, 2)
        g_lo, g_hi = g_dyadic_iv(mid_q)
        if g_hi < 0:
            lo_q = mid_q
        elif g_lo > 0:
            hi_q = mid_q
        else:
            break
    assert g_dyadic_iv(lo_q)[1] < 0 and g_dyadic_iv(hi_q)[0] > 0
    assert F(5683675, 10**7) < lo_q and hi_q < F(5683676, 10**7)
    p_iv_star = (q_sq_ratio(lo_q), q_sq_ratio(hi_q))
    assert F(6342255, 10**7) < p_iv_star[0] and p_iv_star[1] < F(6342256, 10**7)
    q_star = qdiv(lo_q + hi_q, 2)
    p_star = q_sq_ratio(q_star)
    hp_lo, hp_hi = bin_entropy_bounds(p_iv_star, terms=16)
    hq_lo, hq_hi = bin_entropy_bounds((lo_q, hi_q), terms=16)
    dyadic_lo = h_lo * hp_lo + 2 * theta_lo * hq_lo
    dyadic_hi = h_hi * hp_hi + 2 * theta_hi * hq_hi
    thresh_hi = 1 - theta_lo * theta_lo
    assert dyadic_lo > thresh_hi + F(12, 10**4)
    assert F(998695, 10**6) < dyadic_lo < dyadic_hi < F(998698, 10**6)

    for t in range(1001):
        a, b = 8 * t + 4, 8 * t + 5
        for _ in range(3):
            a = shortcut_step(a)
            b = shortcut_step(b)
        assert a == 3 * t + 2 and b == 3 * t + 2
    for k in range(3, 10):
        size = 1 << k
        oc = [odd_count(k, n) for n in range(size)]
        for v in (2, 3):
            u = v * v
            assert sum(v ** (oc[n] + oc[(n + 1) % size]) for n in range(size)) >= u * (1 + u) ** (k - 3)

    dp = {0: 1}
    terras_table = {}
    for step in range(1, 51):
        new_dp = {}
        for a, cnt in dp.items():
            if 3**a >= (1 << step):
                new_dp[a] = new_dp.get(a, 0) + cnt
            if 3 ** (a + 1) >= (1 << step):
                new_dp[a + 1] = new_dp.get(a + 1, 0) + cnt
        dp = new_dp
        if step in (9, 19, 29, 39, 49):
            terras_table[step + 1] = F(2 * sum(dp.values()), 1 << step)
    assert terras_table[10] == F(19, 128)
    c9 = sum(1 for n in range(1024) if coeff_survives(9, n))
    c10 = sum(1 for n in range(1024) if coeff_survives(10, n))
    s10 = sum(1 for n in range(1024, 2048) if coeff_survives(15, n))
    assert (c9, c10, s10) == (76, 64, 39)

    def gen_step(n, d):
        return (3 * n + d) // 2 if (n & 1) else n // 2

    for k in range(1, 9):
        size = 1 << k
        words = set()
        for n in range(size):
            w, x = 0, n
            for i in range(k):
                if x & 1:
                    w |= 1 << i
                x = gen_step(x, -1)
            words.add(w)
        assert len(words) == size

    def cycle_len(start):
        cnt, x = 1, gen_step(start, -1)
        while x != start:
            cnt += 1
            x = gen_step(x, -1)
        return cnt

    assert (cycle_len(1), cycle_len(5), cycle_len(17)) == (1, 3, 11)
    assert ln_bounds_ge_one(F(3 * (1 << 24) + 1, 3 * (1 << 24)), terms=6)[1] < EPSILON * LN2_LO

    return {
        'margins': margins,
        'p_star': p_star,
        'q_star': q_star,
        'dyadic': (dyadic_lo, dyadic_hi),
        'thresh_1_t2': thresh_hi,
        'terras_k10': (c9, c10, s10),
        'terras_table': terras_table,
    }


def verify_finite_shells(consts, k_min=10, k_max=18):
    log3_lo, log3_hi = log2_bounds(F(3), terms=18)
    h_lo, h_hi = consts['H']
    rows = []

    prod_ok_tbl = []
    for s_val in range(41):
        row = []
        for i_val in range(41):
            rhs = (1 - EPSILON) * i_val
            ge = s_val * log3_lo >= rhs
            lt = s_val * log3_hi < rhs
            assert ge != lt
            row.append(ge)
        prod_ok_tbl.append(row)
    pow3_tbl = [3**j for j in range(41)]
    bit_tbl = [1 << j for j in range(41)]

    total_starts = 0
    for k in range(k_min, k_max + 1):
        b_055 = (508 * k) // 1000
        b_0516 = (515 * k) // 1000
        ek_ln2_lo, ek_ln2_hi = EPSILON * k * LN2_LO, EPSILON * k * LN2_HI
        exp_lo, exp_hi = exp_small_bounds(ek_ln2_lo, ek_ln2_hi, terms=6)
        exp_lo_num, exp_lo_den = exp_lo.numerator, exp_lo.denominator
        y_0516 = ceil_frac(qdiv(1 << k, exp_hi))
        assert y_0516 == ceil_frac(qdiv(1 << k, exp_lo))
        m_round = floor_frac(h_lo * k + F(1, 2))
        assert m_round == floor_frac(h_hi * k + F(1, 2))

        e_count = s_count = n1_0516 = n2_0516 = a_prod = a2_prod = 0
        prod_bins = {}
        by_slice = {}
        affine_viol = b_bound_viol = t_bound_viol = 0
        mask_055 = (1 << b_055) - 1
        mask_m = (1 << m_round) - 1
        pow2_k = 1 << k
        pow2_m = 1 << m_round
        total_starts += pow2_k
        k_b_055, k_b_0516, k_m = k + b_055, k + b_0516, k + m_round
        max_step = max(k_b_055, k_b_0516, k_m)

        for n in range(pow2_k, 2 * pow2_k):
            x, s, b_off = n, 0, 0
            ok_e = ok_s = ok_n1 = ok_n2 = True
            s_k = x_k = b_k = 0
            for i in range(max_step + 1):
                if i <= k:
                    if not prod_ok_tbl[s][i]:
                        ok_e = False
                    if x < y_0516:
                        ok_n1 = False
                if i <= k_b_055 and not prod_ok_tbl[s][i]:
                    ok_s = False
                if i <= k_b_0516 and x < y_0516:
                    ok_n2 = False
                if i == k:
                    s_k, x_k, b_k = s, x, b_off
                    if pow2_k * x_k != pow3_tbl[s_k] * n + b_k:
                        affine_viol += 1
                    if ok_e and 2 * b_k * exp_lo_den > k * pow3_tbl[s_k] * exp_lo_num:
                        b_bound_viol += 1
                if i == k_m and pow3_tbl[s_k] >= pow2_k and pow3_tbl[s - s_k] >= pow2_m:
                    a2_prod += 1
                if i < max_step:
                    if x & 1:
                        b_off = 3 * b_off + bit_tbl[i]
                        x = (3 * x + 1) >> 1
                        s += 1
                    else:
                        x >>= 1
            if ok_e:
                e_count += 1
                by_slice.setdefault((s_k, x_k & mask_055), []).append((n, x_k, b_k))
            if ok_s:
                s_count += 1
            if ok_n1:
                n1_0516 += 1
            if ok_n2:
                n2_0516 += 1
            if pow3_tbl[s_k] >= pow2_k:
                a_prod += 1
                res = x_k & mask_m
                prod_bins[res] = prod_bins.get(res, 0) + 1

        # Check t_bound per slice properly
        for (sk_key, _), items in by_slice.items():
            if len(items) > 1:
                xs = [it[1] for it in items]
                if max(xs) - min(xs) > 3 * (3**sk_key):
                    t_bound_viol += 1
        assert affine_viol == 0 and b_bound_viol == 0 and t_bound_viol == 0
        c_prod = sum(v * v for v in prod_bins.values())
        rows.append({
            'k': k,
            'b_055': b_055,
            'E': e_count,
            'S': s_count,
            'N1_0516': n1_0516,
            'N2_0516': n2_0516,
            'A_prod': a_prod,
            'C_prod': c_prod,
            'A2_prod': a2_prod,
        })

    assert total_starts == 523264
    r18 = [r for r in rows if r['k'] == 18][0]
    assert r18['N1_0516'] == 13619 and r18['N2_0516'] == 6883
    assert r18['A_prod'] == 31180 and r18['C_prod'] == 68922 and r18['A2_prod'] == 5049
    return rows, total_starts


def check_shifted_box_checksum(words, depth=8):
    """Verify exact shifted Bernoulli sum across all shifts d = 0..2^depth - 1."""
    size = 1 << depth
    assert len(words) == size
    for d in range(size):
        total_16_25 = sum(
            16 ** (a & b).bit_count()
            * 9 ** (depth - (a | b).bit_count())
            * 25 ** (a ^ b).bit_count()
            * 2 ** (depth - (a ^ b).bit_count())
            for a, b in zip(words, words[d:] + words[:d])
        )
        assert total_16_25 == 50**depth


def check_ef_cap_bound(sigma, target_pow, ambient_n=2):
    """Verify EF 2013 cap lies below 10^target_pow."""
    _, _, _, ef_hi = ef2013_cap(sigma, ambient_n=ambient_n)
    assert ef_hi < 10**target_pow


def check_terras_k10_gate(survived_total):
    """Verify Terras k=10 survival ratio matches 19/256 uncond. (19/128 odd-cond.)."""
    assert F(survived_total, 1024) == F(19, 256)
    assert F(2 * survived_total, 1024) == F(19, 128)


def verify_negative_mutations(lean_dir, word_fn):
    """Verify five verifier gates pass on pristine inputs and reject corrupted inputs."""
    words_k8 = [word_fn(n, 8) for n in range(256, 512)]
    check_shifted_box_checksum(words_k8, depth=8)
    check_ef_cap_bound(WIDE_SLACK, 43, ambient_n=2)
    c9_pristine = sum(1 for n in range(1024) if coeff_survives(9, n))
    check_terras_k10_gate(c9_pristine)

    words_mut = list(words_k8)
    words_mut[0] ^= 1

    controls = (
        lambda: audit_lean_tight_bsp(lean_dir, target_num=944759985, target_den=10**9),
        lambda: audit_lean_tight_bsp(lean_dir, mutate_w_sum=True),
        lambda: check_shifted_box_checksum(words_mut, depth=8),
        lambda: check_ef_cap_bound(WIDE_SLACK, 43, ambient_n=3),
        lambda: check_terras_k10_gate(c9_pristine - 1),
    )
    rejected = 0
    for exc_fn in controls:
        try:
            exc_fn()
            raise RuntimeError('Mutation failed to raise AssertionError')
        except AssertionError:
            rejected += 1
    assert rejected == 5
    return rejected


def verify_staged_lean_inventory(lean_dir):
    """Audit staged Stage-A Lean receipt, axioms output, and comparator manifest."""
    axioms_txt = lean_dir.joinpath('axioms.out').read_text(encoding='utf-8')
    axioms_sha = hashlib.sha256(axioms_txt.encode('utf-8')).hexdigest()
    receipt_data = json.loads(lean_dir.joinpath('receipt.json').read_text(encoding='utf-8'))
    comp_data = json.loads(lean_dir.joinpath('comparator.json').read_text(encoding='utf-8'))
    verify_txt = lean_dir.joinpath('Verify.lean').read_text(encoding='utf-8')
    decls = [ln for ln in verify_txt.splitlines() if ln.startswith('#print axioms ')]
    assert receipt_data['status'] == 'PASS'
    assert receipt_data['allow_native_decide'] is False
    assert receipt_data['axioms_stdout_sha256'] == axioms_sha
    assert receipt_data['declarations_verified'] == len(decls) == 308
    assert receipt_data['source_files'] == 17
    comp_count = len(comp_data['theorem_names'])
    lib_count = len(decls) - comp_count
    assert comp_count == 19 and lib_count == 289
    return {
        'decls': len(decls),
        'lib_decls': lib_count,
        'comp_decls': comp_count,
        'receipt_files': receipt_data['source_files'],
        'axioms_sha': axioms_sha,
    }


def main(argv=None) -> int:
    argv = sys.argv[1:] if argv is None else argv
    out_path = None
    if len(argv) >= 2 and argv[0] in ('-o', '--output'):
        out_path = argv[1]

    # Check source purity: zero ast.Div or float literals in compute.py itself
    src_tree = ast.parse(pathlib.Path(__file__).read_text(encoding='utf-8'))
    has_div = any(isinstance(n, ast.Div) for n in ast.walk(src_tree))
    has_float = any(
        isinstance(n, ast.Constant) and isinstance(n.value, float)
        for n in ast.walk(src_tree)
    )

    e = Emitter(out_path=out_path)
    e.check('no_ast_div', not has_div, 'pure integer/Fraction qdiv arithmetic')
    e.check('no_float_literals', not has_float, 'zero float constants')

    box_lines, box_cols, word_fn = verify_section1_box()
    consts = verify_constants_and_stage1()

    _, log512 = load_log_table_512(LEAN_IN)
    tradeoff_txt = LEAN_IN.joinpath('TradeoffCertData.lean').read_text(encoding='utf-8')
    wide_txt = LEAN_IN.joinpath('WideSlackCertData.lean').read_text(encoding='utf-8')

    bsp_tight = audit_lean_tight_bsp(LEAN_IN)
    bsp_wide = audit_512_bsp(wide_txt, 'wideSlackBSP', log512, 4921003000, 9449, 10000, 37, 165)
    bsp_1e3 = audit_512_bsp(tradeoff_txt, 'tradeoffBSP_1e3', log512, 4930003000, 9452, 10000, 22, 72)
    bsp_5e3 = audit_512_bsp(tradeoff_txt, 'tradeoffBSP_5e3', log512, 4970003000, 9463, 10000, 28, 74)
    bsp_1e2 = audit_512_bsp(tradeoff_txt, 'tradeoffBSP_1e2', log512, 5020003000, 9476, 10000, 33, 121)
    bsp_all = {'tight': bsp_tight, 'wide': bsp_wide, 't1e3': bsp_1e3, 't5e3': bsp_5e3, 't1e2': bsp_1e2}

    sub = verify_subspace_and_tradeoff(consts, bsp_all)
    p5 = verify_pigeonhole_obstructions_terras(consts)
    shell_rows, total_starts = verify_finite_shells(consts)
    neg_count = verify_negative_mutations(LEAN_IN, word_fn)
    lean_inv = verify_staged_lean_inventory(LEAN_IN)

    e.check('section1_box_ok', box_lines == 10 and box_cols <= 62, '10-line box k=1..8')
    e.check('bsp_tight_401', bsp_tight['direct'] + bsp_tight['collision'] == 401 and bsp_tight['max_ratio'] < F(944759996, 10**9), '401 tight leaves')
    e.check('bsp_wide_202', bsp_wide['direct'] + bsp_wide['collision'] == 202 and bsp_wide['max_ratio'] < F(9449, 10**4), '202 wide leaves')
    e.check('bsp_tradeoff_all', bsp_1e3['direct'] + bsp_1e3['collision'] == 94 and bsp_5e3['direct'] + bsp_5e3['collision'] == 102 and bsp_1e2['direct'] + bsp_1e2['collision'] == 154, '3 tradeoff BSPs')
    e.check('neg_mutations_5', neg_count == 5, '5 negative mutations rejected')
    e.check('lean_inventory_308', lean_inv['decls'] == 308 and lean_inv['comp_decls'] == 19, '308 decls / 19 compared')

    # --- Emitted manuscript constants (cited via \val{...} / {{val:...}}) ---
    h_lo, h_hi = consts['H']
    th_lo, th_hi = consts['theta']
    r_st1, r_wide, r_tight, r_unif_1e2 = consts['nashida_ratios']

    e.emit('p_lo', fmt_floor(consts['p'][0], 8), note='Lower 8-digit decimal of log_3 2')
    e.emit('h_lag_ceil6', fmt_ceil(h_hi, 6), note='Lagarias exponent ceiling (6d)')
    e.emit('h_lag_floor10', fmt_floor(h_lo, 10), note='Lagarias exponent floor (10d)')
    e.emit('theta_lag_ceil7', fmt_ceil(th_hi, 7), note='Lagarias theta ceiling (7d)')
    e.emit('h_half_floor6', fmt_floor(consts['H_half'][0], 6), note='C-S floor H_2(log_3 2)/2 floor')
    e.emit('allouche_exp', fmt_floor(consts['allouche'][0], 5), note='Allouche density exponent 3/2 - log_3 2')
    e.emit('korec_exp', fmt_floor(consts['korec'][0], 5), note='Korec density exponent log_4 3')

    def sci_tex(val, digits=2, upper=False):
        v = F(val)
        assert v > 0
        exp = 0
        base = 5 * 2
        while v >= base:
            v = qdiv(v, base)
            exp += 1
        while v < 1:
            v *= base
            exp -= 1
        mant = fmt_ceil(v, digits) if upper else fmt_floor(v, digits)
        return mant, f'{mant} \\times {base}^{{{exp}}}'

    tight_total = bsp_tight['direct'] + bsp_tight['collision']
    wide_total = bsp_wide['direct'] + bsp_wide['collision']
    tight_c_cnt = len((1, 2, 3, 4, 5, 6, 7, 8)) * tight_total
    e.emit('tight_leaves', tight_total, note='Tight-slack Lean BSP leaf count')
    e.emit('tight_direct', bsp_tight['direct'], note='Tight-slack direct leaves')
    e.emit('tight_coll', bsp_tight['collision'], note='Tight-slack collision leaves')
    e.emit('tight_corners', tight_c_cnt, note='Tight-slack checked corners')
    e.emit('tight_target_9d', fmt_ceil(bsp_tight['max_ratio'], 9), note='Verified tight BSP target upper bound (9d)')
    e.emit('wide_leaves', wide_total, note='Wide-slack Lean BSP leaf count')
    e.emit('wide_direct', bsp_wide['direct'], note='Wide-slack direct leaves')
    e.emit('wide_coll', bsp_wide['collision'], note='Wide-slack collision leaves')

    e.emit('gain_tight_lo', fmt_floor(h_lo - F(94476, 10**5), 6), note='Lower bound on H_2(log_3 2) - 0.94476')
    e.emit('gain_wide_lo', fmt_floor(h_lo - F(945, 10**3), 6), note='Lower bound on H_2(log_3 2) - 0.945')
    e.emit('gain_stage1_lo', fmt_floor(consts['stage1_exact'], 6), note='Exact Stage-1 saving lower bound')
    e.emit('gain_unif_1e2_lo', fmt_floor(sub['tradeoff'][4]['unif_gain_lo'], 6), note='Uniform 2D saving at sigma=10^-2 over 0.9476')
    e.emit('gain_slice_1e2_lo', fmt_floor(sub['slice_gain_lo'], 6), note='Single-slice direct saving at (0.00660, 0.00400)')

    mt, tx_t = sci_tex(r_tight, 2, upper=False)
    mw, tx_w = sci_tex(r_wide, 2, upper=False)
    ms, tx_s = sci_tex(r_st1, 2, upper=False)
    mu, tx_u = sci_tex(r_unif_1e2, 2, upper=False)
    e.emit('nashida_mult_tight_m', mt, tex=tx_t, note='Tight vs Nashida multiplier')
    e.emit('nashida_mult_wide_m', mw, tex=tx_w, note='Wide vs Nashida multiplier')
    e.emit('nashida_mult_stage1_m', ms, tex=tx_s, note='Stage-1 vs Nashida multiplier')
    e.emit('nashida_mult_unif_1e2_m', mu, tex=tx_u, note='Uniform sigma=10^-2 vs Nashida')
    e.emit('nashida_win_lo', fmt_floor(consts['win_nashida'], 4), note='Nashida reciprocal window 1/0.51294')

    gcrit_m, gcrit_tx = sci_tex(sub['gap_crit_hi'], 2, upper=True)
    gbal_m, gbal_tx = sci_tex(sub['gap_bal_hi'], 2, upper=True)
    e.emit('v_coll_lo9', fmt_floor(sub['saddle_crit']['coll'][0], 9), note='Critical saddle V_coll lower bound')
    e.emit('v_coll_hi9', fmt_ceil(sub['saddle_crit']['coll'][1], 9), note='Critical saddle V_coll upper bound')
    e.emit('u_crit_lo8', fmt_floor(sub['saddle_crit']['direct'][0], 8), note='Critical saddle direct U* lower bound')
    e.emit('saddle_gap_crit_hi', gcrit_m, tex=gcrit_tx, note='Critical ridge gap to 0.94476')
    e.emit('minimax_tight_lo8', fmt_floor(sub['tradeoff'][0]['peak_lo_cert'], 8), note='Balanced minimax ridge lower bound')
    e.emit('minimax_1e2_lo6', fmt_floor(sub['tradeoff'][4]['peak_lo_cert'], 6), note='Balanced minimax ridge lower bound at sigma=10^-2')
    e.emit('ef_pow_tight', sub['tradeoff'][0]['ef_pow'], note='Evertse-Ferretti tight band cap power 10^58')
    e.emit('ef_pow_wide', sub['tradeoff'][1]['ef_pow'], note='Evertse-Ferretti wide band cap power 10^43')
    e.emit('gain_stage1_exact_6', fmt_floor(consts['H'][0] - F(9484, 10000), 6), note='Stage-1 gain H_2(log_3 2) - 0.9484')
    e.emit('saddle_gap_bal_hi', gbal_m, tex=gbal_tx, note='Balanced ridge gap to 0.94476')
    e.emit('slice_direct_1e2_hi8', fmt_ceil(sub['slice_eval']['direct'][1], 8), note='Single-slice direct exponent at (0.00660, 0.00400)')

    e.emit('tail_hi_6', fmt_ceil(consts['tail_hi'], 6), note='High-product tail bound B(1, 1.012 p; 0.64)')
    e.emit('all_shell_hi_8', fmt_ceil(sub['all_shell_hi'], 8), note='Unconditional all-shell bound exponent')
    e.emit('k_uniq_wide', consts['k_uniq_wide'], note='Suffix uniqueness onset at sigma=1/20000')
    e.emit('k_uniq_orig', consts['k_uniq_orig'], note='Suffix uniqueness onset at sigma=10^-7')
    e.emit('stage1_split_orig', fmt_floor(consts['split_orig'], 7), note='Original Stage-1 prefix split 0.4882002')
    e.emit('stage1_eta_hi', fmt_floor(consts['stage1_eta_hi'], 4), note='Original Stage-1 upper product multiplier 1.0032')
    e.emit('trap_n3_ratio', sub['trap_ratio'], note='Evertse-Ferretti n=3 vs n=2 ambient penalty')
    e.emit('diag_cutoff_loose', ceil_frac(sub['n_loose_hi']), note='Diagonal shift separation ceiling 14,426,950')
    e.emit('diag_cutoff_sharp', ceil_frac(sub['n_sharp_hi']), note='Sharp diagonal cutoff 4,808,984')

    e.emit('q_star_lo7', fmt_floor(p5['q_star'], 7), note='Dyadic subgroup saddle q_* lower bound')
    e.emit('p_star_lo7', fmt_floor(p5['p_star'], 7), note='Dyadic subgroup saddle p_* lower bound')
    e.emit('dyadic_rate_lo6', fmt_floor(p5['dyadic'][0], 6), note='Dyadic subgroup pair growth rate lower bound')
    e.emit('dyadic_rate_hi6', fmt_ceil(p5['dyadic'][1], 6), note='Dyadic subgroup pair growth rate upper bound')
    e.emit('terras_c9', p5['terras_k10'][0], note='Terras k=10 surviving patterns C(9)=76')
    e.emit('terras_c10', p5['terras_k10'][1], note='Terras step-10 surviving patterns 64')
    e.emit('terras_s10', p5['terras_k10'][2], note='Terras step-15 shell [1024,2048) surviving patterns 39')
    t10_odd = p5['terras_table'][10]
    t10_uncond = qdiv(t10_odd, 2)
    e.emit_ratio('terras_k10_uncond', t10_uncond.numerator, t10_uncond.denominator, sep='/', note='Terras k=10 unconditional probability 19/256')
    e.emit_ratio('terras_k10_odd', t10_odd.numerator, t10_odd.denominator, sep='/', note='Terras k=10 odd-conditioned probability 19/128')
    e.emit_ratio('allouche_three_halves', 3, 2, sep='/', note='Allouche threshold constant 3/2')
    e.emit('shells_total_starts', total_starts, note='Total starts tested across k=10..18')
    e.emit('r18_n1', shell_rows[-1]['N1_0516'], note='Stage-1 first window count at k=18')
    e.emit('r18_n2', shell_rows[-1]['N2_0516'], note='Stage-1 two-window count at k=18')
    e.emit('r18_a_prod', shell_rows[-1]['A_prod'], note='Product survivor count at k=18')
    e.emit('r18_c_prod', shell_rows[-1]['C_prod'], note='Product self-collision count at k=18')
    e.emit('r18_a2_prod', shell_rows[-1]['A2_prod'], note='Two-window product survivor count at k=18')
    lat_half_a, lat_half_b, lat_mod = 33, F(21, 5), 1 << 8
    lat_w, lat_h = 2 * lat_half_a, 2 * lat_half_b
    lat_ratio = qdiv(lat_w * lat_h, lat_mod)
    e.emit('lat_box_w', lat_w, note='Full quotient width of schematic box on Lambda_{7,8}')
    e.emit('lat_box_h', fmt_floor(lat_h, 1), note='Full residual height of schematic box on Lambda_{7,8}')
    e.emit('lat_box_area_ratio', fmt_floor(lat_ratio, 6), note='Concrete schematic area/det ratio on Lambda_{7,8}')

    e.emit('lean_decls_verified', lean_inv['decls'], note='Total Lean declarations checked in Verify.lean')
    e.emit('lean_lib_decls', lean_inv['lib_decls'], note='Library declarations in CollatzTwoWindow')
    e.emit('lean_comp_decls', lean_inv['comp_decls'], note='Comparator theorems in Challenge.lean')
    e.emit('lean_total_files', lean_inv['receipt_files'] + len(('Challenge.lean', 'Solution.lean')), note='Total Lean source files across package')
    e.emit_ratio('lean_comp_ratio', lean_inv['comp_decls'], lean_inv['comp_decls'], sep=' of ', note='Compared Challenge theorems verified')

    # Diagnostic items not directly expanded in prose marked auxiliary=True
    e.emit('neg_mutations_rejected', neg_count, auxiliary=True, note='Fault-injection checks')
    e.emit('lean_receipt_files', lean_inv['receipt_files'], auxiliary=True, note='Verified library modules in receipt.json')
    e.emit('xi_crit_6', fmt_floor(sub['xi_crit'], 6), auxiliary=True, note='Critical saddle Hamming parameter xi_*')

    # --- Curated LaTeX Tables ---
    t_rows = []
    for r in sub['tradeoff']:
        q_fmt = f"{r['Q']:,}".replace(',', '{,}')
        fq_fmt = f"{r['four_Q']:,}".replace(',', '{,}')
        cap_tex = r"$< 3 \cdot 10^{32}$" if r['ef_pow'] == 32 else rf"$< 10^{{{r['ef_pow']}}}$"
        pk_tex = fmt_floor(r['peak_lo_cert'], 8 if r['ef_pow'] == 58 else 6)
        t_rows.append(
            f"{r['tex_sig']} & {q_fmt} & {fq_fmt} & {cap_tex} & "
            f"$< {r['unif_tex']}$ ({r['leaves']} leaves) & $> {pk_tex}$ \\\\"
        )
    e.emit_table('tab_tradeoff', '\n'.join(t_rows))

    s_rows = []
    for r in shell_rows:
        s_rows.append(
            f"{r['k']} & {r['b_055']} & {r['E']:,} & {r['S']:,} & {r['N1_0516']:,} & "
            f"{r['N2_0516']:,} & {r['A_prod']:,} & {r['C_prod']:,} & {r['A2_prod']:,} \\\\".replace(',', '{,}')
        )
    e.emit_table('tab_shells', '\n'.join(s_rows))

    ter_rows = []
    for k_t in (10, 20, 30, 40, 50):
        frac = p5['terras_table'][k_t]
        approx = fmt_floor(frac, 7 if k_t == 10 else 6)
        num_tex = f'{frac.numerator:,}'.replace(',', '{,}')
        den = frac.denominator
        if den == 128:
            frac_tex = rf'${num_tex}/128$'
        else:
            exp_pow = den.bit_length() - 1
            assert den == (1 << exp_pow)
            frac_tex = rf'${num_tex}/2^{{{exp_pow}}}$'
        ter_rows.append(rf'{k_t} & {frac_tex} & {approx} \\')
    e.emit_table('tab_terras', '\n'.join(ter_rows))

    saved = e.save()
    print(f'PASS: {len(e.values)} values, {len(e.tables)} tables, {len(e.checks)} checks -> {saved}')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
