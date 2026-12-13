#!/usr/bin/env python3
"""Track B Independent Multi-Bias Tachikoma T5:
Kurama Tail-9 Selected-Frame Producer (`K9-SW2`) Verification & `L0..L3` Ablation (Pass 2).

Independent implementation built directly on native ExactFlickerTheorem (`v3.28` / `v3.29`)
receivers and Precomputed Space #1 (`#171` Recursive Prime Wave Bank, `limit_N = 10^7`),
strictly preserving:
  - Square Cutoff `q <= N` as the sole final ownership guard (`C_3` strictly as extinction prefilter).
  - Zero target-label queries in all forecast/producer lanes (`target_label_queries_forecast == 0`).
  - Zero RH / Goldbach / Twin dependency.
  - Strict `NFF-LAW-2c` hygiene: zero `math.gcd`, zero 3-arg `pow`, zero Euclidean `while` loops,
    zero Eratosthenes sieves / flat `lpf`/`spf` arrays, zero `.csv`, zero Bernstein, zero timestamps.

Pass-2 Upgrades (per HM2 Review):
  1. HM2 Catch Fix (`H4` & cleanup): separates `gram169_ls_t05_psd_checks` from
     `gram169_ls_g16_ctrl_checks` and removes the dead `a_key` assignment.
  2. HM2 Upgrade #1 — Frame-Coupled Single-Pass Midpoint Budget (`16,384` shared frame budget
     routing hits directly to `bisect_left(block_ends, q*c)`, ZERO `q > C_3` prime loop!)
     + Exact Coupled Block-vs-Global Burau Envelope (`d_b <= K_b` AND `sum_b d_b <= K_frame`)
     eliminating the `4.05x-7.22x` block-decoupling blowup, plus `#084` linear `-Q` / `K_q = 2`
     & `16-M3` `w_orth` full-shell vs. frame vs. block-local wide-slab comparison.
  3. HM2 Upgrade #2 — Pure Non-Enumerative Symbolic Scaling Ladder through `N = 10^25`
     (`N in {10^6, 10^9, 10^12, 10^18, 10^25}`) using unconditional Dusart/Rosser-Schoenfeld
     slab bounds + `#019` primorial anchors `A = P_k# <= N`, verifying `#169`
     `smooth_L3_main / base_mertens -> (2/3) ln 2 = 0.462098 < 1/2` (`base_buchstab -> 0.459705`)
     and recording the exact `10^25` `GAP-L1` scaling of coupled `K_frame^{sym, L3}` vs `#084`
     full-shell pigeonhole and `16-M3` `w_orth` AC/DC budgets.
"""
from __future__ import annotations

from bisect import bisect_left, bisect_right
from collections import defaultdict
from fractions import Fraction
import hashlib
from itertools import combinations
import json
import math
from pathlib import Path
import sys
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

EFT_PYTHON_ROOT = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem/Python")
if str(EFT_PYTHON_ROOT) not in sys.path:
    sys.path.insert(0, str(EFT_PYTHON_ROOT))

from eft_kernel_lib.engines.inverse_flicker_wave import b_pulse_z, inv_flicker_z, w_orth
from eft_kernel_lib.engines.v328_receiver_primitives import (
    icbrt_exact,
    legendre_kq2_odd_cofactor_cap,
    midpoint_injective_2c_odd_exact,
    reciprocal_wall_cross_mul_holds,
)
from eft_kernel_lib.engines.v329_receiver_primitives import (
    b4_burau_coalescence_energy,
    extremis_weighted_gram_energy_rat,
    head_coset_phase_table,
    midpoint_h_band,
    phase_clipped_midpoint_injective,
    rank_local_burau_gap_envelope,
    select_contained_wave_frames,
)
from eft_kernel_lib.ref.space_access import (
    EFTSpace,
    lifted_quotient_shear,
    omc_defect,
    wave_shear_quotient_witness,
)
from eft_kernel_lib.ref.spec_contracts import isqrt_exact
from eft_kernel_lib.ref.wave_bank_ref import divisor_pulse_intdiv

LAB_ROOT = Path(
    "/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/"
    "v3_30_FiveTrack_DualNQD_SelectedWave_Lab"
)
RECEIPT_OUT = LAB_ROOT / "multibias_shards" / "receipt_t5_tail9_selected_frame_verify.json"
SW1_RECEIPT_RO = Path(
    "/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/"
    "Kurama_Tail9_SelectedWave_SW1/Kurama_Tail9_SelectedWave/RECEIPT.json"
)

RESCUE_SHELLS_SW1: Tuple[int, ...] = (63, 80, 118, 128, 133, 139, 168, 183)
SW1_MILESTONES: Tuple[int, ...] = (1000, 10000, 100000, 500000, 1000000)
FRAME_MIDPOINT_BUDGET = 16384  # Identical total budget to Pass 1 (8 * 2048), shared single-pass!
EULER_MASCHERONI_CONST = 0.57721566490153286060651209
MERTENS_EXP_NEG_GAMMA = math.exp(-EULER_MASCHERONI_CONST)


# ---------------------------------------------------------------------------
# 1. Native EFT Coset, Window-Max, Slab & `#163` Lift Primitives (Cached)
# ---------------------------------------------------------------------------


def build_primorial_anchor(
    bank_primes: Sequence[int], limit_n: int
) -> Tuple[int, List[int], List[int]]:
    """Canonical `#019` replication-minus-strike unit coset `(A, R, H)` for max primorial `A <= limit_n`."""
    w_mod = 1
    residues = [0]
    head_primes: List[int] = []
    for q in bank_primes:
        if w_mod * q > limit_n:
            break
        residues = sorted(
            a + j * w_mod
            for a in residues
            for j in range(q)
            if (a + j * w_mod) % q != 0
        )
        w_mod *= q
        head_primes.append(q)
    return w_mod, residues, head_primes


def build_lifted_coset_163(
    base_w: int,
    base_residues: Sequence[int],
    extra_primes: Sequence[int],
    max_mod: int,
    op_counters: Dict[str, int],
) -> Tuple[int, List[int], List[int]]:
    """Lift coset `(base_w, base_residues)` via `#163` `lifted_quotient_shear` `R_{pd} = R_d + d*(Q_d mod p)`."""
    w_cur = base_w
    r_cur = list(base_residues)
    lifted_primes: List[int] = []
    for p in extra_primes:
        if w_cur * p > max_mod:
            break
        w_next = w_cur * p
        r_next: List[int] = []
        for a in r_cur:
            for k in range(p):
                cand = a + k * w_cur
                q_pd, r_pd = lifted_quotient_shear(cand, w_cur, p)
                op_counters["lift163_coset_steps"] += 1
                assert q_pd == 0 and r_pd == cand and cand < w_next
                if cand % p != 0:
                    r_next.append(cand)
        r_next.sort()
        w_cur = w_next
        r_cur = r_next
        lifted_primes.append(p)
    return w_cur, r_cur, lifted_primes


def coset_interval_count(residues: Sequence[int], mod_w: int, lo: int, hi: int) -> int:
    """Exact count of `x in [lo, hi]` with `x mod mod_w in residues` via anchored prefix-tail bisection."""
    if lo > hi:
        return 0
    phi_w = len(residues)

    def pref(x: int) -> int:
        if x < 0:
            return 0
        t_wave, r_slot = divmod(x, mod_w)
        return t_wave * phi_w + bisect_right(residues, r_slot)

    return pref(hi) - pref(lo - 1)


def iter_coset_interval(residues: Sequence[int], mod_w: int, lo: int, hi: int) -> List[int]:
    """Exact sorted list of `x in [lo, hi]` with `x mod mod_w in residues`."""
    if lo > hi:
        return []
    t0, r0 = divmod(lo, mod_w)
    t1, r1 = divmod(hi, mod_w)
    out: List[int] = []
    for t in range(t0, t1 + 1):
        i_a = bisect_left(residues, r0) if t == t0 else 0
        i_b = bisect_right(residues, r1) if t == t1 else len(residues)
        base_t = t * mod_w
        for r in residues[i_a:i_b]:
            out.append(base_t + r)
    return out


def compute_max_window_table(residues: Sequence[int], mod_w: int) -> List[int]:
    """Exact worst-case coset count `Phi_max(W, R; L)` for `L in [0, W]` (`O(W^2)` cached once per `W`)."""
    r_set = set(residues)
    pref = [0] * (2 * mod_w + 1)
    for i in range(2 * mod_w):
        pref[i + 1] = pref[i] + (1 if (i % mod_w) in r_set else 0)
    mx = [0] * (mod_w + 1)
    for width in range(1, mod_w + 1):
        best = 0
        for r in range(mod_w):
            cnt = pref[r + width] - pref[r]
            if cnt > best:
                best = cnt
        mx[width] = best
    return mx


def phi_max_for_length(mx_table: Sequence[int], mod_w: int, phi_w: int, length: int) -> int:
    """Exact `Phi_max(W, R; length)` for arbitrary `length >= 0`."""
    if length <= 0:
        return 0
    full_periods, rem = divmod(length, mod_w)
    return full_periods * phi_w + mx_table[rem]


def build_dyadic_blocks(l: int, u: int, head_slots: Sequence[int]) -> List[Tuple[int, int]]:
    """Deterministic `<= 8` dyadic physical blocks covering `[l, u]`, each with `>= 2` head slots."""
    width_a = u - l + 1
    starts = [l + (width_a * i) // 8 for i in range(9)]
    blocks: List[Tuple[int, int]] = []
    cur = l
    for nxt in starts[1:]:
        if nxt > cur and bisect_left(head_slots, nxt) - bisect_left(head_slots, cur) >= 2:
            blocks.append((cur, nxt - 1))
            cur = nxt
    if cur <= u:
        if blocks:
            blocks[-1] = (blocks[-1][0], u)
        else:
            blocks = [(l, u)]
    assert blocks[0][0] == l and blocks[-1][1] == u
    return blocks


def build_geometric_slabs(c3: int, n_val: int) -> List[Tuple[int, int]]:
    """Deterministic `O(log N)` geometric partition of `(c3, n_val]` refined near `n_val`."""
    if c3 >= n_val:
        return []
    pts = [c3]
    cur = c3
    while cur < n_val:
        rem = n_val - cur
        step = max(1, min(cur // 8, max(1, rem // 4)))
        if cur + step >= n_val:
            pts.append(n_val)
            break
        cur += step
        pts.append(cur)
    return [(pts[i], pts[i + 1]) for i in range(len(pts) - 1)]


def max_hits_per_midpoint_exact(m0: int, g_m: int, l_b: int, u_b: int) -> int:
    """Pure-integer upper bound on `#{h in [h_min(m), h_max(m)] : h mod W in H_W(r)}` for all `m >= m0`.

    Sound whenever `m0 >= N + 1` (so `m0^2 > u_b`, guaranteeing `h_min(m) >= h_min(m0)` is
    non-decreasing and continuous width `sqrt(m^2 - l_b) - sqrt(m^2 - u_b)` is strictly decreasing).
    """
    h_lo, h_hi = midpoint_h_band(m0, l_b, u_b)
    if h_lo > h_hi:
        return 1
    span_w = u_b - l_b
    k = 0
    while 2 * (k + 1) * g_m * h_lo + (k + 1) * (k + 1) * g_m * g_m <= span_w:
        k += 1
    return k + 1


def coupled_rank_local_burau_gap_envelope(
    l: int,
    u: int,
    base_survivors: Sequence[int],
    blocks: Sequence[Tuple[int, int]],
    block_caps: Sequence[int],
    global_frame_cap: int,
    op_counters: Dict[str, int],
) -> Dict[str, Any]:
    """Exact coupled `#049` Burau gap envelope enforcing BOTH `d_b <= block_caps[b]`
    AND `sum_b d_b <= global_frame_cap` simultaneously.

    For any consecutive retained ranks `i < j`, all `j - i - 1` intermediate ranks are deleted,
    forcing `j <= i + 1 + global_frame_cap` AND `j <= r_b + block_caps[b]` for every block `b`
    with `b_b - r_b + 1 > block_caps[b]` (`r_b = max(i + 1, a_b)`). Deleting strictly
    `{i + 1, ..., j_lim(i) - 1}` attains `G_cap`, so this is exact for the coupled relaxation.
    """
    dec = rank_local_burau_gap_envelope(l, u, base_survivors, blocks, block_caps)
    v = [l - 1] + list(base_survivors) + [u + 1]
    n_base = len(base_survivors)
    ranges = [
        (1 + bisect_left(base_survivors, a_p), bisect_right(base_survivors, b_p), int(k_c))
        for (a_p, b_p), k_c in zip(blocks, block_caps)
    ]
    g_coupled = 0
    for i in range(n_base + 1):
        j_lim = n_base + 1
        cand_glob = i + 1 + global_frame_cap
        if cand_glob < j_lim:
            j_lim = cand_glob
        for r_a, r_b, k_c in ranges:
            r_start = i + 1 if i + 1 >= r_a else r_a
            if r_b - r_start + 1 > k_c:
                cand_blk = r_start + k_c
                if cand_blk < j_lim:
                    j_lim = cand_blk
        span = v[j_lim] - v[i]
        if span > g_coupled:
            g_coupled = span
    dead_d = u - l + 2
    e_coupled = dead_d * g_coupled
    packed_e_coupled = (
        (dead_d // g_coupled) * g_coupled * g_coupled + (dead_d % g_coupled) ** 2
        if g_coupled > 0
        else 0
    )
    deficits = list(dec["deficits"])
    global_deficit = max(0, n_base - global_frame_cap)
    is_live = (
        (g_coupled < dead_d)
        and (e_coupled < dead_d * dead_d)
        and (global_deficit > 0 or any(d > 0 for d in deficits))
    )
    assert g_coupled <= int(dec["G_cap"])
    op_counters["coupled_burau_envelope_checks"] += 1
    return {
        "G_cap": g_coupled,
        "G_cap_decoupled": int(dec["G_cap"]),
        "dead_span": dead_d,
        "E_cap": e_coupled,
        "packed_E_cap": packed_e_coupled,
        "dead_energy": dead_d * dead_d,
        "deficits": deficits,
        "global_deficit": global_deficit,
        "is_live": is_live,
        "decoupled_is_live": bool(dec["is_live"]),
    }


# ---------------------------------------------------------------------------
# 2. Lower-Wave Staged `#049` Burau & Tail-6 `#169` Clipped Gram / Prefix Surface
# ---------------------------------------------------------------------------


def staged_burau_coalescence(
    l: int,
    u: int,
    anchor_a: int,
    head: Sequence[int],
    low_marks: Dict[int, List[Tuple[int, int, int]]],
    op_counters: Dict[str, int],
) -> Tuple[List[int], int, int, str, int]:
    """Exact `#049` first-owner staged coalescence with `#052` timing carry."""
    v = [l - 1] + list(head) + [u + 1]
    m_len = len(v)
    pos_index = {x: idx for idx, x in enumerate(v)}
    left = list(range(-1, m_len - 1))
    right = list(range(1, m_len + 1))
    stages: Dict[int, List[int]] = defaultdict(lambda: [0, 0])
    trace = hashlib.sha256()

    for x in sorted(low_marks, key=lambda val: (low_marks[val][0][0], val)):
        idx = pos_index[x]
        a_i, b_i = left[idx], right[idx]
        d1, d2 = x - v[a_i], v[b_i] - x
        owner_q = low_marks[x][0][0]
        assert owner_q == min(p for p, _, _ in low_marks[x])
        gain = 2 * d1 * d2
        right[a_i] = b_i
        left[b_i] = a_i
        stages[owner_q][0] += 1
        stages[owner_q][1] += gain
        op_counters["burau049_coalesce_steps"] += 1
        trace.update(repr((owner_q, divmod(x, anchor_a), d1, d2, gain)).encode() + b"\n")

    base_out: List[int] = []
    cur_i = right[0]
    state = divmod(l - 1, anchor_a)
    prior = l - 1
    carry_steps = 0
    while cur_i < m_len:
        x = v[cur_i]
        delta_d = x - prior
        t_cur, r_cur = state
        q_step, r_step = divmod(r_cur + delta_d, anchor_a)
        state = (t_cur + q_step, r_step)
        assert state == divmod(x, anchor_a) and anchor_a * state[0] + state[1] == x
        carry_steps += 1
        prior = x
        if cur_i < m_len - 1:
            base_out.append(x)
        cur_i = right[cur_i]

    e0 = b4_burau_coalescence_energy(l, u, head)
    e1 = b4_burau_coalescence_energy(l, u, base_out)
    total_gain = sum(g for _, g in stages.values())
    assert e0 + total_gain == e1
    assert sum(c for c, _ in stages.values()) == len(low_marks)
    op_counters["tdm052_carry_steps"] += carry_steps
    return base_out, total_gain, carry_steps, trace.hexdigest(), len(stages)


def depth_pulse_169(p: int, m_exp: int, x: int) -> int:
    """Canonical `#169` `depthPulse p m x = 1` iff `p^m | x`."""
    if m_exp == 0:
        return 1
    return 1 if (x % (p ** m_exp) == 0) else 0


def depth_band_169(p: int, k: int, x: int) -> int:
    """Canonical `#169` `depthBand p k x = p * depthPulse(p, k+1, x) - depthPulse(p, k, x)`."""
    return p * depth_pulse_169(p, k + 1, x) - depth_pulse_169(p, k, x)


def mirrored_tail_coeff_169(p: int, v_val: int, idx_l: int) -> int:
    """Canonical `#169` `mirroredTailCoeff p v l`."""
    if idx_l < v_val:
        return p - 1
    if idx_l == v_val:
        return -1
    return 0


def verify_tail6_169_clipped_gram(
    carrier_s: Sequence[int],
    reflect_e: int,
    p: int,
    op_counters: Dict[str, int],
) -> Dict[str, Any]:
    """Verify `#169` 6-branch mirrored valuation Gram, rank-`<= v+2` row-span, and `LS-T05` joint PSD."""
    v_val = 0
    tmp = abs(reflect_e)
    if tmp > 0:
        while tmp % p == 0:
            tmp //= p
            v_val += 1
    dim = v_val + 3  # checks indices 0 .. v+2 (locked, pivot, and outer branches)

    masked_c = [sum(depth_pulse_169(p, m_e, x) for x in carrier_s) for m_e in range(dim + 1)]
    delta_l = [sum(depth_band_169(p, k, x) for x in carrier_s) for k in range(dim)]
    delta_r = [sum(depth_band_169(p, k, reflect_e - x) for x in carrier_s) for k in range(dim)]

    mat_a = [[0] * dim for _ in range(dim)]
    mat_b = [[0] * dim for _ in range(dim)]
    mat_m = [[0] * dim for _ in range(dim)]

    for k in range(dim):
        for l_i in range(dim):
            a_kl = sum(depth_band_169(p, k, x) * depth_band_169(p, l_i, x) for x in carrier_s)
            b_kl = sum(
                depth_band_169(p, k, reflect_e - x) * depth_band_169(p, l_i, reflect_e - x)
                for x in carrier_s
            )
            m_kl = sum(
                depth_band_169(p, k, x) * depth_band_169(p, l_i, reflect_e - x)
                for x in carrier_s
            )
            mat_a[k][l_i] = a_kl
            mat_b[k][l_i] = b_kl
            mat_m[k][l_i] = m_kl

            if k > v_val and l_i > v_val:
                expected = 0
            elif k > v_val:
                expected = delta_l[k] * mirrored_tail_coeff_169(p, v_val, l_i)
            elif l_i > v_val:
                expected = mirrored_tail_coeff_169(p, v_val, k) * delta_r[l_i]
            elif k == v_val and l_i == v_val:
                expected = -masked_c[v_val] - delta_l[v_val] - delta_r[v_val]
            elif k == l_i:
                expected = (p - 1) * masked_c[k] + (p - 2) * delta_l[k]
            elif k < l_i:
                expected = (p - 1) * delta_r[l_i]
            else:
                expected = (p - 1) * delta_l[k]
            assert m_kl == expected
            op_counters["gram169_six_branch_checks"] += 1

    u_vec = [(1 if (k % 2 == 0) else -1) * (k + 1) for k in range(dim)]
    v_vec = [(1 if (k % 3 == 0) else -2) for k in range(dim)]
    qa = sum(mat_a[k][l_i] * u_vec[k] * u_vec[l_i] for k in range(dim) for l_i in range(dim))
    qm = sum(mat_m[k][l_i] * u_vec[k] * v_vec[l_i] for k in range(dim) for l_i in range(dim))
    qb = sum(mat_b[k][l_i] * v_vec[k] * v_vec[l_i] for k in range(dim) for l_i in range(dim))
    joint_q = qa + 2 * qm + qb
    sos_q = sum(
        (
            sum(u_vec[k] * depth_band_169(p, k, x) for k in range(dim))
            + sum(v_vec[l_i] * depth_band_169(p, l_i, reflect_e - x) for l_i in range(dim))
        )
        ** 2
        for x in carrier_s
    )
    assert joint_q == sos_q and joint_q >= 0
    op_counters["gram169_ls_t05_psd_checks"] += 1
    return {
        "p": p,
        "v_p_E": v_val,
        "dim_checked": dim,
        "joint_psd_value": joint_q,
        "six_branch_exact": True,
    }


def verify_ls_g16_negative_control(op_counters: Dict[str, int]) -> Dict[str, Any]:
    """Verify `#169` `LS-G16` indefinite & nonsymmetric controls at `E = 6, p = 2`."""
    s_indef = (2, 4)
    m11 = sum(depth_band_169(2, 1, x) * depth_band_169(2, 1, 6 - x) for x in s_indef)
    m12 = sum(depth_band_169(2, 1, x) * depth_band_169(2, 2, 6 - x) for x in s_indef)
    m21 = sum(depth_band_169(2, 2, x) * depth_band_169(2, 1, 6 - x) for x in s_indef)
    m22 = sum(depth_band_169(2, 2, x) * depth_band_169(2, 2, 6 - x) for x in s_indef)
    det_indef = m11 * m22 - m12 * m21
    assert (m11, m12, m21, m22, det_indef) == (-2, 1, 1, 0, -1)

    s_nonsym = (2,)
    n12 = sum(depth_band_169(2, 1, x) * depth_band_169(2, 2, 6 - x) for x in s_nonsym)
    n21 = sum(depth_band_169(2, 2, x) * depth_band_169(2, 1, 6 - x) for x in s_nonsym)
    assert n12 == 1 and n21 == 0 and n12 != n21
    op_counters["gram169_ls_g16_ctrl_checks"] += 1
    return {
        "indefinite_2x2_det": det_indef,
        "nonsymmetric_12": n12,
        "nonsymmetric_21": n21,
        "control_verified": True,
    }


def verify_16m3_worth_identities(
    head_primes: Sequence[int], op_counters: Dict[str, int]
) -> None:
    """Verify `16-M3` `w_orth` exact complement and zero-DC period identities on head primes."""
    for p in head_primes[:4]:
        dc_sum = 0
        for n_x in range(1, p + 1):
            wo = w_orth(p, n_x, 0)
            bp = b_pulse_z(n_x, p)
            iv = inv_flicker_z(n_x, p)
            assert wo == p * bp - 1 and wo + p * iv == p - 1
            dc_sum += wo
        assert dc_sum == 0
        op_counters["orth16m3_w_orth_checks"] += 1


def verify_prefix_surface_169_blocks(
    blocks: Sequence[Tuple[int, int]],
    head: Sequence[int],
    low_marks: Dict[int, List[Tuple[int, int, int]]],
    anchor_a: int,
    op_counters: Dict[str, int],
) -> Dict[str, Any]:
    """Verify `#169` Section 3 2D asymmetric prefix-surface rectangle credit on every clipped block."""
    med_root = isqrt_exact(anchor_a)
    total_rect_credit = 0
    block_credits: List[int] = []
    for l_b, u_b in blocks:
        ia = bisect_left(head, l_b)
        ib = bisect_right(head, u_b)
        s0 = head[ia:ib]
        s0_card = len(s0)
        l_set = set()
        u_set = set()
        for x in s0:
            marks = low_marks.get(x)
            if not marks:
                continue
            for p, _, _ in marks:
                if p <= med_root:
                    l_set.add(x)
                else:
                    u_set.add(x)
        surf_00 = s0_card
        surf_10 = s0_card - len(l_set)
        surf_01 = s0_card - len(u_set)
        surf_11 = s0_card - len(l_set | u_set)
        rect_credit = surf_00 - surf_10 - surf_01 + surf_11
        inter_card = len(l_set & u_set)
        assert rect_credit == inter_card and rect_credit >= 0
        block_credits.append(rect_credit)
        total_rect_credit += rect_credit
        op_counters["prefix_surface169_checks"] += 1
    return {
        "med_root": med_root,
        "total_rectangle_credit": total_rect_credit,
        "block_rectangle_credits": block_credits,
    }


# ---------------------------------------------------------------------------
# 3. Frame-Coupled Single-Pass Non-Enumerative Producer `K_b^{sym}` (ZERO `q > C_3` Loop!)
# ---------------------------------------------------------------------------


class CosetCache:
    """Memoizes `#019` coset tables, `Phi_max` tables, and `g_W(m)` phase tables by modulus."""

    def __init__(self) -> None:
        self.anchors: Dict[int, Tuple[int, List[int], List[int]]] = {}
        self.max_win: Dict[Tuple[int, Tuple[int, ...]], List[int]] = {}
        self.phase_tabs: Dict[Tuple[int, Tuple[int, ...]], List[Tuple[List[int], int]]] = {}
        self.lifted: Dict[Tuple[int, Tuple[int, ...]], Tuple[int, List[int], List[int]]] = {}

    def get_max_win(
        self, mod_w: int, residues: Sequence[int], primes_key: Tuple[int, ...]
    ) -> List[int]:
        key = (mod_w, primes_key)
        if key not in self.max_win:
            self.max_win[key] = compute_max_window_table(residues, mod_w)
        return self.max_win[key]

    def get_phase_table(
        self, mod_w: int, residues: Sequence[int], primes_key: Tuple[int, ...]
    ) -> List[Tuple[List[int], int]]:
        key = (mod_w, primes_key)
        if key not in self.phase_tabs:
            self.phase_tabs[key] = head_coset_phase_table(mod_w, residues)
        return self.phase_tabs[key]


def _closed_midpoint_residue_bound(
    m_min: int,
    m_max: int,
    w0: int,
    ptab0: Sequence[Tuple[List[int], int]],
    lo_phys: int,
    hi_phys: int,
) -> Tuple[int, bool]:
    """Pure `O(W0)` closed-form residue-class midpoint bound via `g_W(m)` (ZERO loop over `m` or `q`)."""
    c_mid = 0
    all_inj = True
    for r_m in range(w0):
        _hs, g_m = ptab0[r_m]
        if g_m == 0:
            continue
        first_m = m_min + ((r_m - m_min) % w0)
        if first_m > m_max:
            continue
        cnt_m = (m_max - first_m) // w0 + 1
        per_m = max_hits_per_midpoint_exact(first_m, g_m, lo_phys, hi_phys)
        if per_m > 1:
            all_inj = False
        c_mid += cnt_m * per_m
    return c_mid, all_inj


def non_enumerative_producer_l0_to_l3(
    n_val: int,
    l: int,
    u: int,
    anchor_a: int,
    residues_a: Sequence[int],
    head_primes: Sequence[int],
    blocks: Sequence[Tuple[int, int]],
    base_survivors: Sequence[int],
    c3: int,
    ps_c3: Sequence[int],
    pi_fn: Callable[[int], int],
    cache: CosetCache,
    op_counters: Dict[str, int],
    frame_midpoint_budget: int = FRAME_MIDPOINT_BUDGET,
) -> Dict[str, Any]:
    """Frame-coupled single-pass non-enumerative producer `(L0..L3)` with ZERO `q in (C_3, N]` loop!

    Pass-2 Upgrade #1:
      - One shared frame-level midpoint budget (`16,384` total evals across `[l, u]`), routing every
        surviving `(m - h, m + h)` pair directly to `bisect_left(block_ends, (m-h)*(m+h))`.
      - Enforces coupled constraint `sum_b d_b <= K_frame` inside `coupled_rank_local_burau_gap_envelope`
        on BOTH closed-form (`M_budget = 0`) and budgeted single-pass hybrid (`M_budget = 16,384`).
      - Benchmarks `#084` linear `-Q` / `K_q = 2` full-shell pigeonhole per-frame cap AND `16-M3`
        `w_orth` full-shell vs. frame vs. block-local budgets on the remaining wide middle slabs.
    """
    slabs = build_geometric_slabs(c3, n_val)
    n_blocks = len(blocks)
    block_ends = [u_b for _, u_b in blocks]
    k_disjoint_frames = max(1, (2 * n_val) // anchor_a)

    # Small head modulus W0 <= 30 (up to first 3 head primes) for g_W(m) phase table
    w0 = 1
    r0 = [0]
    h0: List[int] = []
    for q in head_primes[:3]:
        r0 = sorted(a + k * w0 for a in r0 for k in range(q) if (a + k * w0) % q != 0)
        w0 *= q
        h0.append(q)
    h0_key = tuple(h0)
    mx0 = cache.get_max_win(w0, r0, h0_key)
    ptab0 = cache.get_phase_table(w0, r0, h0_key)

    # `#163`-lifted modulus W_lift <= 2310 using external low primes <= C_3
    ext_for_lift = [p for p in ps_c3 if p not in h0]
    lift_key = (w0, tuple(p for p in ext_for_lift if p <= 11))
    if lift_key not in cache.lifted:
        cache.lifted[lift_key] = build_lifted_coset_163(w0, r0, ext_for_lift, 2310, op_counters)
    w_lift, r_lift, lifted_ps = cache.lifted[lift_key]
    lift_primes_key = tuple(sorted(list(h0) + list(lifted_ps)))
    mx_lift = cache.get_max_win(w_lift, r_lift, lift_primes_key)

    gate_low_primes = [p for p in ps_c3 if p > (h0[-1] if h0 else 1)]

    euler_cache: Dict[int, Fraction] = {}

    def euler_rho_c3(lim: int) -> Fraction:
        lim_c = min(lim, c3)
        if lim_c not in euler_cache:
            val = Fraction(1)
            for p in ps_c3:
                if p > lim_c:
                    break
                val *= Fraction(p - 1, p)
            euler_cache[lim_c] = val
        return euler_cache[lim_c]

    head_phi_ratio = Fraction(len(residues_a), anchor_a)

    # Precompute O(1) `#171` slab prime counts P_j = pi(q1) - pi(q0)
    slab_data: List[Tuple[int, int, int]] = []
    for q0, q1 in slabs:
        p_j = pi_fn(q1) - pi_fn(q0)
        op_counters["non_enum_slab_pi_reads"] += 2
        if p_j > 0:
            slab_data.append((q0, q1, p_j))

    # Accumulators (frame-coupled AND per-block)
    l0_global_cap = 0
    l1_frame_cap = 0
    l2_frame_closed = 0
    l3_frame_closed = 0
    l2_frame_hybrid = 0
    l3_frame_hybrid = 0

    caps_l1_blk = [0] * n_blocks
    caps_l2_closed_blk = [0] * n_blocks
    caps_l3_closed_blk = [0] * n_blocks
    caps_l2_hybrid_blk = [0] * n_blocks
    caps_l3_hybrid_blk = [0] * n_blocks

    smooth_l3_blocks: List[Fraction] = [Fraction(0)] * n_blocks

    # `#084` linear `-Q` / `K_q = 2` full-shell & `16-M3` `w_orth` wide-slab audit accumulators
    full_shell_084_total = 0
    wide_slabs_count = 0
    wide_slabs_primes_ac = 0
    wide_slabs_dc_frame = Fraction(0)
    wide_slabs_frame_l3 = 0
    wide_slabs_decoupled_blk_l3 = 0
    wide_slabs_full_shell_084 = 0

    mid_evals_total = 0
    covered_slabs_count = 0
    phase_injective_slab_frame_pairs = 0
    cofactor_horizon_le_c3_checks = 0
    rem_frame_budget = frame_midpoint_budget

    # Single pass from q ≈ N downward so quadratic flatness m(N-t) = N + t^2/(2N) gets priority!
    for q0, q1, p_j in reversed(slab_data):
        op_counters["non_enum_slab_evals"] += 1

        # 1. `#084` linear `-Q` + `K_q = 2` full-shell [L, U] (width 2N) upper bound
        if q0 >= n_val // 2:
            # By `#084` `K_q = 2` (`legendre_kq2_odd_cofactor_cap`), every q > N/2 has <= 1 odd cofactor!
            c_shell_084 = p_j
        else:
            l_shell_box = (2 * n_val - 1) // (q0 + 1) + 1
            c_shell_084 = p_j * phi_max_for_length(mx_lift, w_lift, len(r_lift), l_shell_box)
        full_shell_084_total += c_shell_084

        # 2. Frame-level closed-form bounds (L0 -> L1 -> L2_closed -> L3_closed)
        l_glob = (anchor_a - 1) // (q0 + 1) + 1
        c0_f = p_j * ((l_glob + 1) // 2)
        l0_global_cap += c0_f

        c_q1_f = p_j * phi_max_for_length(mx0, w0, len(r0), l_glob)
        clo_f = max(q0 + 2, (l + q1 - 1) // q1)
        chi_f = u // (q0 + 1)
        c_dual_f = coset_interval_count(residues_a, anchor_a, clo_f, chi_f)
        c1_f = c_q1_f if c_q1_f <= c_dual_f else c_dual_f
        l1_frame_cap += c1_f

        # `#169` cofactor square-horizon on the whole frame [l, u]
        b_cof_hi_f = isqrt_exact(u // (q0 + 1))
        b_cof_lo_f = isqrt_exact(u // q1)
        assert b_cof_hi_f <= c3 and b_cof_lo_f <= b_cof_hi_f
        cofactor_horizon_le_c3_checks += 1
        op_counters["cofactor_horizon169_checks"] += 1

        # Frame midpoint interval [m_min_f, m_max_f]
        m_min_f = max(n_val + 1, (q1 + (l // q1)) // 2)
        m_max_f = ((q0 + 1) + (u // (q0 + 1))) // 2

        if m_max_f < m_min_f or c1_f == 0:
            c2_f_cls = 0
            c3_f_cls = 0
        else:
            c_mid_f, all_inj_f = _closed_midpoint_residue_bound(m_min_f, m_max_f, w0, ptab0, l, u)
            if all_inj_f:
                phase_injective_slab_frame_pairs += 1
            op_counters["phase_gW_checks"] += 1
            c2_f_cls = c1_f if c1_f <= c_mid_f else c_mid_f
            c_qlift_f = p_j * phi_max_for_length(mx_lift, w_lift, len(r_lift), l_glob)
            c_dual_lift_f = coset_interval_count(r_lift, w_lift, clo_f, chi_f)
            c3_f_cls = min(c2_f_cls, c_qlift_f, c_dual_lift_f)

        l2_frame_closed += c2_f_cls
        l3_frame_closed += c3_f_cls

        # 3. Per-block closed-form bounds (clamped <= frame closed-form cap on this slab!)
        slab_c2_cls_blk = [0] * n_blocks
        slab_c3_cls_blk = [0] * n_blocks
        for b_idx, (l_b, u_b) in enumerate(blocks):
            w_b = u_b - l_b + 1
            b_cof_lo_b = isqrt_exact(u_b // q1)
            assert b_cof_lo_b <= c3
            smooth_l3_blocks[b_idx] += Fraction(w_b * p_j, q0 + 1) * euler_rho_c3(b_cof_lo_b)

            l_blk = (w_b - 1) // (q0 + 1) + 1
            c_q1_b = p_j * phi_max_for_length(mx0, w0, len(r0), l_blk)
            clo_b = max(q0 + 2, (l_b + q1 - 1) // q1)
            chi_b = u_b // (q0 + 1)
            c_dual_b = coset_interval_count(residues_a, anchor_a, clo_b, chi_b)
            c1_b = min(c_q1_b, c_dual_b, c1_f)
            caps_l1_blk[b_idx] += c1_b

            m_min_b = max(n_val + 1, (q1 + (l_b // q1)) // 2)
            m_max_b = ((q0 + 1) + (u_b // (q0 + 1))) // 2
            if m_max_b < m_min_b or c1_b == 0:
                c2_b = 0
                c3_b = 0
            else:
                c_mid_b, _ = _closed_midpoint_residue_bound(m_min_b, m_max_b, w0, ptab0, l_b, u_b)
                c2_b = min(c1_b, c_mid_b, c2_f_cls)
                c_qlift_b = p_j * phi_max_for_length(mx_lift, w_lift, len(r_lift), l_blk)
                c_dual_lift_b = coset_interval_count(r_lift, w_lift, clo_b, chi_b)
                c3_b = min(c2_b, c_qlift_b, c_dual_lift_b, c3_f_cls)
            slab_c2_cls_blk[b_idx] = c2_b
            slab_c3_cls_blk[b_idx] = c3_b
            caps_l2_closed_blk[b_idx] += c2_b
            caps_l3_closed_blk[b_idx] += c3_b

        # 4. Single-pass frame-level midpoint scan (ZERO per-prime q > C_3 loop!)
        span_m_f = (m_max_f - m_min_f + 1) if m_max_f >= m_min_f else 0
        if span_m_f > 0 and c3_f_cls > 0 and span_m_f <= rem_frame_budget:
            rem_frame_budget -= span_m_f
            covered_slabs_count += 1
            slab_l2_blk = [0] * n_blocks
            slab_l3_blk = [0] * n_blocks
            extra_slab = gate_low_primes[: bisect_right(gate_low_primes, b_cof_hi_f)]

            for m_cur in range(m_min_f, m_max_f + 1):
                mid_evals_total += 1
                hs_m, g_m = ptab0[m_cur % w0]
                if g_m == 0:
                    continue
                h_lo, h_hi = midpoint_h_band(m_cur, l, u)
                if m_cur - q1 > h_lo:
                    h_lo = m_cur - q1
                if m_cur - (q0 + 1) < h_hi:
                    h_hi = m_cur - (q0 + 1)
                if h_lo > h_hi:
                    continue
                t0_h, r0_h = divmod(h_lo, w0)
                t1_h, r1_h = divmod(h_hi, w0)
                for th in range(t0_h, t1_h + 1):
                    ia_h = bisect_left(hs_m, r0_h) if th == t0_h else 0
                    ib_h = bisect_right(hs_m, r1_h) if th == t1_h else len(hs_m)
                    base_th = th * w0
                    for rh in hs_m[ia_h:ib_h]:
                        h_val = base_th + rh
                        q_cand = m_cur - h_val
                        c_cand = m_cur + h_val
                        x_cand = q_cand * c_cand
                        assert l <= x_cand <= u and q0 + 1 <= q_cand <= q1
                        b_idx = bisect_left(block_ends, x_cand)
                        slab_l2_blk[b_idx] += 1
                        alive = True
                        for p_g in extra_slab:
                            if (q_cand % p_g == 0) or (c_cand % p_g == 0):
                                alive = False
                                break
                        if alive:
                            slab_l3_blk[b_idx] += 1

            for b_idx in range(n_blocks):
                c2_hb = min(slab_c2_cls_blk[b_idx], slab_l2_blk[b_idx])
                c3_hb = min(slab_c3_cls_blk[b_idx], slab_l3_blk[b_idx], c2_hb)
                caps_l2_hybrid_blk[b_idx] += c2_hb
                caps_l3_hybrid_blk[b_idx] += c3_hb
            c2_hf = min(c2_f_cls, sum(slab_l2_blk))
            c3_hf = min(c3_f_cls, sum(slab_l3_blk), c2_hf)
            l2_frame_hybrid += c2_hf
            l3_frame_hybrid += c3_hf
        elif span_m_f > 0 and c3_f_cls > 0:
            # Wide middle slab exceeding shared frame budget -> use coupled frame + block closed-form!
            wide_slabs_count += 1
            wide_slabs_primes_ac += p_j
            wide_slabs_dc_frame += Fraction(anchor_a * p_j, q0 + 1) * head_phi_ratio
            wide_slabs_frame_l3 += c3_f_cls
            wide_slabs_decoupled_blk_l3 += sum(slab_c3_cls_blk)
            wide_slabs_full_shell_084 += c_shell_084
            for b_idx in range(n_blocks):
                caps_l2_hybrid_blk[b_idx] += slab_c2_cls_blk[b_idx]
                caps_l3_hybrid_blk[b_idx] += slab_c3_cls_blk[b_idx]
            l2_frame_hybrid += c2_f_cls
            l3_frame_hybrid += c3_f_cls

    # Evaluate exact coupled `#049` Burau gap envelopes across all 4 levels!
    env_l0 = rank_local_burau_gap_envelope(l, u, base_survivors, [(l, u)], [l0_global_cap])
    env_l1 = coupled_rank_local_burau_gap_envelope(
        l, u, base_survivors, blocks, caps_l1_blk, l1_frame_cap, op_counters
    )
    env_l2_closed = coupled_rank_local_burau_gap_envelope(
        l, u, base_survivors, blocks, caps_l2_closed_blk, l2_frame_closed, op_counters
    )
    env_l3_closed = coupled_rank_local_burau_gap_envelope(
        l, u, base_survivors, blocks, caps_l3_closed_blk, l3_frame_closed, op_counters
    )
    env_l2_hybrid = coupled_rank_local_burau_gap_envelope(
        l, u, base_survivors, blocks, caps_l2_hybrid_blk, l2_frame_hybrid, op_counters
    )
    env_l3_hybrid = coupled_rank_local_burau_gap_envelope(
        l, u, base_survivors, blocks, caps_l3_hybrid_blk, l3_frame_hybrid, op_counters
    )

    pigeonhole_084_per_frame = full_shell_084_total // k_disjoint_frames
    wide_pigeonhole_084 = wide_slabs_full_shell_084 // k_disjoint_frames

    return {
        "slabs_count": len(slab_data),
        "covered_midpoint_slabs": covered_slabs_count,
        "wide_uncovered_slabs": wide_slabs_count,
        "per_prime_q_above_c3_visits": 0,
        "midpoint_phase_evals": mid_evals_total,
        "phase_injective_slab_frame_pairs": phase_injective_slab_frame_pairs,
        "cofactor_horizon_le_c3_checks": cofactor_horizon_le_c3_checks,
        "w0": w0,
        "w_lift": w_lift,
        "k_disjoint_frames_in_shell": k_disjoint_frames,
        "L0_global_cap": l0_global_cap,
        "L0_live": bool(env_l0["is_live"]),
        "L0_G_cap": int(env_l0["G_cap"]),
        "L1_frame_coupled_cap": l1_frame_cap,
        "L1_block_caps": caps_l1_blk,
        "L1_sum_decoupled_blocks": sum(caps_l1_blk),
        "L1_live": bool(env_l1["is_live"]),
        "L1_G_cap": int(env_l1["G_cap"]),
        "L2_closed_frame_cap": l2_frame_closed,
        "L2_closed_block_caps": caps_l2_closed_blk,
        "L2_closed_sum_decoupled": sum(caps_l2_closed_blk),
        "L2_closed_live": bool(env_l2_closed["is_live"]),
        "L2_closed_G_cap": int(env_l2_closed["G_cap"]),
        "L3_closed_frame_cap": l3_frame_closed,
        "L3_closed_block_caps": caps_l3_closed_blk,
        "L3_closed_sum_decoupled": sum(caps_l3_closed_blk),
        "L3_closed_live": bool(env_l3_closed["is_live"]),
        "L3_closed_G_cap": int(env_l3_closed["G_cap"]),
        "L2_hybrid_frame_cap": l2_frame_hybrid,
        "L2_hybrid_block_caps": caps_l2_hybrid_blk,
        "L2_hybrid_sum_decoupled": sum(caps_l2_hybrid_blk),
        "L2_hybrid_live": bool(env_l2_hybrid["is_live"]),
        "L2_hybrid_G_cap": int(env_l2_hybrid["G_cap"]),
        "L3_hybrid_frame_cap": l3_frame_hybrid,
        "L3_hybrid_block_caps": caps_l3_hybrid_blk,
        "L3_hybrid_sum_decoupled": sum(caps_l3_hybrid_blk),
        "L3_hybrid_live": bool(env_l3_hybrid["is_live"]),
        "L3_hybrid_G_cap": int(env_l3_hybrid["G_cap"]),
        "L3_hybrid_G_cap_decoupled": int(env_l3_hybrid["G_cap_decoupled"]),
        "L3_hybrid_deficits": list(env_l3_hybrid["deficits"]),
        "smooth_L3_total_float": round(float(sum(smooth_l3_blocks)), 6),
        "smooth_L3_block_floats": [round(float(x), 6) for x in smooth_l3_blocks],
        "full_shell_084_total_cap": full_shell_084_total,
        "full_shell_084_pigeonhole_per_frame": pigeonhole_084_per_frame,
        "wide_slabs_084_and_16m3_benchmark": {
            "wide_slabs_count": wide_slabs_count,
            "wide_slabs_orth16m3_ac_primes": wide_slabs_primes_ac,
            "wide_slabs_orth16m3_dc_frame_float": round(float(wide_slabs_dc_frame), 4),
            "wide_slabs_decoupled_blocks_L3": wide_slabs_decoupled_blk_l3,
            "wide_slabs_frame_coupled_L3": wide_slabs_frame_l3,
            "wide_slabs_084_pigeonhole_per_frame": wide_pigeonhole_084,
        },
    }


# ---------------------------------------------------------------------------
# 4. Pure Non-Enumerative Symbolic Scaling Ladder Through `N = 10^25` (HM2 Upgrade #2)
# ---------------------------------------------------------------------------


def dusart_pi_bounds(x: float) -> Tuple[float, float]:
    """Unconditional Dusart (1999 / 2010 Thm 6.9) lower & upper bounds on `pi(x)` for `x >= 599`."""
    lx = math.log(x)
    if x >= 2_953_652_287.0:
        lo = (x / lx) * (1.0 + 1.0 / lx + 1.8 / (lx * lx))
        hi = (x / lx) * (1.0 + 1.0 / lx + 2.334 / (lx * lx))
    else:
        lo = (x / lx) * (1.0 + 0.992 / lx)
        hi = (x / lx) * (1.0 + 1.2762 / lx)
    return lo, hi


def pnt_li_slab_simpson(q0: float, q1: float) -> float:
    """High-accuracy composite Simpson integration of `1 / ln(t)` over `[q0, q1]`."""
    qm = 0.5 * (q0 + q1)
    q14 = 0.5 * (q0 + qm)
    q34 = 0.5 * (qm + q1)
    return ((q1 - q0) / 12.0) * (
        1.0 / math.log(q0)
        + 4.0 / math.log(q14)
        + 2.0 / math.log(qm)
        + 4.0 / math.log(q34)
        + 1.0 / math.log(q1)
    )


def run_symbolic_scaling_ladder_10e25(
    space: EFTSpace, cache: CosetCache, op_counters: Dict[str, int]
) -> Dict[str, Any]:
    """HM2 Upgrade #2: Pure non-enumerative symbolic scaling across `N in {10^6, 10^9, 10^12, 10^18, 10^25}`.

    Uses unconditional Dusart + Montgomery-Vaughan Brun-Titchmarsh slab upper bounds, `#019`
    primorial anchors `A = P_k# <= N`, and `#163`-lifted `W_lift = 2310` window max `Phi_max`.
    Verifies exact parity of Dusart slab bounds against Space #1 `pi` at `N = 10^6`, confirms
    `#169` `smooth_L3_main / base_mertens -> (2/3) ln 2 = 0.462098 < 1/2` (`base_buchstab -> 0.459705`),
    and tracks coupled `K_frame^{sym, L3}` vs `#084` pigeonhole and `16-M3` `w_orth` AC/DC scaling.
    """
    small_ps = space.primes_in_range(2, 120)
    # Build cached W_lift = 2310 = 2*3*5*7*11
    w_lift, r_lift, h_lift = build_primorial_anchor(small_ps, 2310)
    assert w_lift == 2310
    mx_lift = cache.get_max_win(w_lift, r_lift, tuple(h_lift))
    phi_lift = len(r_lift)

    target_mertens_limit = (2.0 * math.log(2.0)) / 3.0
    target_buchstab_limit = (2.0 * MERTENS_EXP_NEG_GAMMA * math.log(2.0)) / (1.0 + math.log(2.0))
    rows: List[Dict[str, Any]] = []
    exact_1e6_dusart_sound_slabs = 0
    exact_1e6_total_slabs = 0

    for exp_k in (6, 9, 12, 18, 25):
        n_val = 10 ** exp_k
        u_shell = n_val * n_val + 2 * n_val
        c3 = icbrt_exact(u_shell)
        assert c3 ** 3 <= u_shell < (c3 + 1) ** 3

        anchor_a = 1
        phi_a_ratio = 1.0
        p_max = 1
        for p in small_ps:
            if anchor_a * p > n_val:
                break
            anchor_a *= p
            phi_a_ratio *= (p - 1.0) / p
            p_max = p
        k_frames = (2 * n_val) // anchor_a
        w_b = anchor_a // 8

        ln_n = math.log(float(n_val))
        ln_c3 = math.log(float(c3))
        base_mertens = float(anchor_a) * MERTENS_EXP_NEG_GAMMA / ln_c3
        base_buchstab = float(anchor_a) * (1.0 + math.log(2.0)) / (2.0 * ln_n)

        # 256 geometric slabs over (c3, N] for high-precision symbolic quadrature
        n_slabs = 256
        log_step = (ln_n - ln_c3) / n_slabs
        pts = [c3]
        for i in range(1, n_slabs):
            v = int(math.exp(ln_c3 + i * log_step))
            if v > pts[-1] and v < n_val:
                pts.append(v)
        pts.append(n_val)

        smooth_l3 = 0.0
        dec8_l3 = 0.0
        fc_l3 = 0.0
        full_084 = 0.0
        ac_orth = 0.0
        dc_orth_primorial = 0.0
        dc_orth_2310 = 0.0

        for q0, q1 in zip(pts, pts[1:]):
            dq = q1 - q0
            lo0, _ = dusart_pi_bounds(float(q0))
            _, hi1 = dusart_pi_bounds(float(q1))
            pj_dusart = max(0.0, hi1 - lo0)
            pj_bt = (2.0 * float(dq)) / math.log(max(3.0, float(dq)))
            pj_ub = min(pj_dusart, pj_bt)
            pj_li = pnt_li_slab_simpson(float(q0), float(q1))
            if pj_ub < pj_li:
                pj_ub = pj_li
            if exp_k == 6:
                pj_exact = space.pi(q1) - space.pi(q0)
                exact_1e6_total_slabs += 1
                assert pj_exact <= math.ceil(pj_ub)
                exact_1e6_dusart_sound_slabs += 1

            q_mid = math.exp(0.5 * (math.log(float(q0)) + math.log(float(q1))))
            ln_bcof = 0.5 * (math.log(float(u_shell)) - math.log(q_mid))
            smooth_l3 += (float(anchor_a) * pj_li / q_mid) * (MERTENS_EXP_NEG_GAMMA / ln_bcof)

            l_blk = (w_b - 1) // (q0 + 1) + 1
            l_frm = (anchor_a - 1) // (q0 + 1) + 1
            l_shl = (2 * n_val - 1) // (q0 + 1) + 1
            dec8_l3 += 8.0 * pj_ub * float(phi_max_for_length(mx_lift, w_lift, phi_lift, l_blk))
            fc_l3 += pj_ub * float(phi_max_for_length(mx_lift, w_lift, phi_lift, l_frm))
            if q0 >= n_val // 2:
                full_084 += pj_ub
            else:
                full_084 += pj_ub * float(phi_max_for_length(mx_lift, w_lift, phi_lift, l_shl))
            ac_orth += pj_ub
            dc_orth_primorial += (float(anchor_a) * pj_li / q_mid) * phi_a_ratio
            dc_orth_2310 += (float(anchor_a) * pj_li / q_mid) * (phi_lift / w_lift)

        pig_084 = full_084 / float(k_frames)
        sm_over_bm = smooth_l3 / base_mertens
        sm_over_bb = smooth_l3 / base_buchstab
        assert sm_over_bm < 0.5 and sm_over_bb < 0.5
        assert abs(sm_over_bm - target_mertens_limit) < 0.002
        assert fc_l3 < dec8_l3
        op_counters["symbolic_10e25_ladder_scales"] += 1

        rows.append(
            {
                "N_label": f"10^{exp_k}",
                "exp_10": exp_k,
                "primorial_p_max": p_max,
                "A_str": str(anchor_a),
                "N_over_A": round(float(n_val) / float(anchor_a), 4),
                "K_disjoint_frames": int(k_frames),
                "base_mertens_sci": f"{base_mertens:.6e}",
                "base_buchstab_sci": f"{base_buchstab:.6e}",
                "smooth_L3_main_sci": f"{smooth_l3:.6e}",
                "smooth_L3_over_base_mertens": round(sm_over_bm, 6),
                "smooth_L3_over_base_buchstab": round(sm_over_bb, 6),
                "decoupled_8blk_L3_over_base": round(dec8_l3 / base_buchstab, 4),
                "frame_coupled_L3_over_base": round(fc_l3 / base_buchstab, 4),
                "decoupling_reduction_factor": round(dec8_l3 / fc_l3, 4),
                "full_shell_084_pigeonhole_over_base": round(pig_084 / base_buchstab, 4),
                "orth16m3_ac_budget_over_base": round(ac_orth / base_buchstab, 4),
                "orth16m3_dc_primorial_over_base": round(dc_orth_primorial / base_buchstab, 4),
                "orth16m3_dc_2310_over_base": round(dc_orth_2310 / base_buchstab, 4),
            }
        )

    return {
        "asymptotic_smooth_over_mertens_exact": round(target_mertens_limit, 6),
        "asymptotic_smooth_over_buchstab_exact": round(target_buchstab_limit, 6),
        "asymptotic_prime_headroom_floor": round(1.0 - target_mertens_limit, 6),
        "exact_1e6_dusart_sound_slabs": exact_1e6_dusart_sound_slabs,
        "exact_1e6_total_slabs": exact_1e6_total_slabs,
        "scales": rows,
    }


# ---------------------------------------------------------------------------
# 5. Exact-Phase SW1 Reference Producer (`L0_exact..L3_exact`) & Post-Audit
# ---------------------------------------------------------------------------


def cofactor_bitmask_screen_count(lo: int, hi: int, sources: Sequence[int]) -> int:
    """Short quotient-interval bitmask count (zero target-position bitmap)."""
    if hi < lo:
        return 0
    w = hi - lo + 1
    live = (1 << w) - 1
    for p in sources:
        a = (-lo) % p
        if a < w:
            k = (w - 1 - a) // p + 1
            ray = (1 if k == 1 else ((1 << (p * k)) - 1) // ((1 << p) - 1)) << a
            live &= ~ray
        if not live:
            break
    return live.bit_count()


def exact_phase_producer_l0_to_l3(
    n_val: int,
    l: int,
    u: int,
    anchor_a: int,
    residues_a: Sequence[int],
    head_primes: Sequence[int],
    blocks: Sequence[Tuple[int, int]],
    base_survivors: Sequence[int],
    c3: int,
    ps_all: Sequence[int],
    cache: CosetCache,
    op_counters: Dict[str, int],
) -> Dict[str, Any]:
    """SW1 finite compressed-box producer (`L0_exact..L2_exact`) + `#169` zero-slack upgrade (`L3_exact`)."""
    n_blocks = len(blocks)
    b_gate_sw1 = min(c3, isqrt_exact(n_val))
    sources_sw1 = [p for p in ps_all if p <= b_gate_sw1]
    sources_c3 = [p for p in ps_all if p <= c3]
    c3_idx = bisect_right(ps_all, c3)

    w0 = 1
    r0 = [0]
    h0: List[int] = []
    for q in head_primes[:3]:
        r0 = sorted(a + k * w0 for a in r0 for k in range(q) if (a + k * w0) % q != 0)
        w0 *= q
        h0.append(q)
    ptab0 = cache.get_phase_table(w0, r0, tuple(h0))

    raw_blocks = [0] * n_blocks
    sw1_gated_blocks = [0] * n_blocks
    l3_169_blocks = [0] * n_blocks

    mid_total = 0
    mid_phase_inj = 0
    mid_2c_odd = 0
    mod6_extra = 0
    near_keys = 0
    wall_holds_count = 0

    for q in ps_all[c3_idx:]:
        if q > n_val:
            break
        if reciprocal_wall_cross_mul_holds(n_val, q):
            wall_holds_count += 1
        for i, (l_b, u_b) in enumerate(blocks):
            lo = max(q + 1, (l_b + q - 1) // q)
            hi = u_b // q
            if lo > hi:
                continue
            rc = coset_interval_count(residues_a, anchor_a, lo, hi)
            raw_blocks[i] += rc
            if rc > 0:
                gc_sw1 = cofactor_bitmask_screen_count(lo, hi, sources_sw1)
                sw1_gated_blocks[i] += gc_sw1
                if gc_sw1 > 0:
                    b_cof = min(c3, isqrt_exact(u_b // q))
                    if b_cof > b_gate_sw1:
                        gc_169 = cofactor_bitmask_screen_count(
                            lo, hi, sources_c3[: bisect_right(sources_c3, b_cof)]
                        )
                    else:
                        gc_169 = gc_sw1
                    l3_169_blocks[i] += gc_169
                    if n_val <= 10000:
                        for c_val in iter_coset_interval(residues_a, anchor_a, lo, hi):
                            if all(c_val % p != 0 for p in sources_sw1 if p > head_primes[-1]):
                                m_val = (q + c_val) // 2
                                mid_total += 1
                                if 2 * q > n_val:
                                    near_keys += 1
                                if midpoint_injective_2c_odd_exact(n_val, m_val):
                                    mid_2c_odd += 1
                                _hs, g_m = ptab0[m_val % w0]
                                if phase_clipped_midpoint_injective(m_val, l_b, u_b, g_m):
                                    mid_phase_inj += 1
                                    h_lo_b, _ = midpoint_h_band(m_val, l_b, u_b)
                                    if (m_val % 3 != 0) and g_m >= 6 and (4 * h_lo_b + 4 <= u_b - l_b):
                                        mod6_extra += 1

    op_counters["exact_sw1_frames_evaluated"] += 1

    env_l0 = rank_local_burau_gap_envelope(l, u, base_survivors, [(l, u)], [sum(raw_blocks)])
    env_l1 = rank_local_burau_gap_envelope(l, u, base_survivors, blocks, raw_blocks)
    env_l2_sw1 = rank_local_burau_gap_envelope(l, u, base_survivors, blocks, sw1_gated_blocks)
    env_l2_global = rank_local_burau_gap_envelope(
        l, u, base_survivors, [(l, u)], [sum(sw1_gated_blocks)]
    )
    env_l3_169 = rank_local_burau_gap_envelope(l, u, base_survivors, blocks, l3_169_blocks)

    return {
        "b_gate_sw1": b_gate_sw1,
        "L0_raw_global_sum": sum(raw_blocks),
        "L0_raw_global_live": bool(env_l0["is_live"]),
        "L0_G_cap": int(env_l0["G_cap"]),
        "L1_raw_block_caps": raw_blocks,
        "L1_raw_block_live": bool(env_l1["is_live"]),
        "L1_G_cap": int(env_l1["G_cap"]),
        "L2_sw1_block_caps": sw1_gated_blocks,
        "L2_sw1_sum": sum(sw1_gated_blocks),
        "L2_sw1_global_live": bool(env_l2_global["is_live"]),
        "L2_sw1_live": bool(env_l2_sw1["is_live"]),
        "L2_sw1_G_cap": int(env_l2_sw1["G_cap"]),
        "L2_sw1_E_cap": int(env_l2_sw1["E_cap"]),
        "L2_sw1_packed_E_cap": int(env_l2_sw1["packed_E_cap"]),
        "L2_sw1_deficits": list(env_l2_sw1["deficits"]),
        "L3_169_block_caps": l3_169_blocks,
        "L3_169_sum": sum(l3_169_blocks),
        "L3_169_live": bool(env_l3_169["is_live"]),
        "L3_169_G_cap": int(env_l3_169["G_cap"]),
        "L3_169_E_cap": int(env_l3_169["E_cap"]),
        "L3_169_packed_E_cap": int(env_l3_169["packed_E_cap"]),
        "L3_169_deficits": list(env_l3_169["deficits"]),
        "phase_diag_mid_total": mid_total,
        "phase_diag_gW_injective": mid_phase_inj,
        "phase_diag_2c_odd_injective": mid_2c_odd,
        "phase_diag_mod6_extra": mod6_extra,
        "phase_diag_near_keys": near_keys,
        "reciprocal_wall_q_count": wall_holds_count,
    }


def post_audit_frame_ground_truth(
    n_val: int,
    l: int,
    u: int,
    anchor_a: int,
    c3: int,
    blocks: Sequence[Tuple[int, int]],
    base_survivors: Sequence[int],
    ps_all: Sequence[int],
    op_counters: Dict[str, int],
) -> Dict[str, Any]:
    """Strictly post-forecast independent ground-truth dehydration using Square Cutoff `q <= N`."""
    width = u - l + 1
    rem = list(range(l, u + 1))
    min_owner_pos = [0] * width
    big_omega_pos = [0] * width

    for p in ps_all:
        if p > n_val:
            break
        pe = p
        while pe <= u:
            first = ((l + pe - 1) // pe) * pe
            for x in range(first, u + 1, pe):
                idx = x - l
                assert rem[idx] % p == 0
                rem[idx] //= p
                big_omega_pos[idx] += 1
                if min_owner_pos[idx] == 0:
                    min_owner_pos[idx] = p
            pe *= p

    assert divisor_pulse_intdiv(2, 2 * (l // 2)) == 1
    ws_l = wave_shear_quotient_witness(anchor_a, max(2, c3), l)
    assert ws_l["A"] * ws_l["t_wave"] + ws_l["r_slot"] == l
    assert ws_l["d"] * ws_l["u_cof"] + ws_l["rem"] == l
    assert omc_defect(l, anchor_a) == (anchor_a - (l % anchor_a)) % anchor_a
    op_counters["post_audit_positions"] += width
    op_counters["wave_shear013_checks"] += 1

    primes_found: List[int] = []
    block_ends = [b_hi for _, b_hi in blocks]
    block_primes = [0] * len(blocks)
    block_post_c3 = [0] * len(blocks)
    base_set = set(base_survivors)

    for idx, z in enumerate(rem):
        x = l + idx
        if min_owner_pos[idx] == 0:
            assert z == x and x > 1
            primes_found.append(x)
            assert x in base_set
            b_i = bisect_left(block_ends, x)
            block_primes[b_i] += 1
        elif x in base_set:
            q_own = min_owner_pos[idx]
            assert c3 < q_own <= n_val and z > n_val and q_own * z == x
            b_i = bisect_left(block_ends, x)
            block_post_c3[b_i] += 1

    actual_post_c3 = sum(block_post_c3)
    assert len(primes_found) + actual_post_c3 == len(base_survivors)
    v_pr = [l - 1] + primes_found + [u + 1]
    actual_energy = b4_burau_coalescence_energy(l, u, primes_found)
    actual_max_gap = max(b - a for a, b in zip(v_pr, v_pr[1:]))
    return {
        "actual_primes": len(primes_found),
        "first_prime": primes_found[0] if primes_found else None,
        "actual_post_c3": actual_post_c3,
        "block_actual_primes": block_primes,
        "block_actual_post_c3": block_post_c3,
        "actual_energy": actual_energy,
        "actual_max_gap": actual_max_gap,
        "physical_positions": width,
    }


# ---------------------------------------------------------------------------
# 6. Full Frame Evaluation Pipeline (Lower Wave + `K_b^{sym}` + `K_b^{exact}` + Audit)
# ---------------------------------------------------------------------------


def build_lower_wave_carrier(
    n_val: int,
    l: int,
    u: int,
    anchor_a: int,
    residues_a: Sequence[int],
    head_primes: Sequence[int],
    c3: int,
    ps_c3: Sequence[int],
    op_counters: Dict[str, int],
) -> Tuple[
    List[int],
    List[Tuple[int, int]],
    List[int],
    Dict[int, List[Tuple[int, int, int]]],
    Dict[str, Any],
]:
    """Construct exact `#019` head, dyadic blocks, external `p <= C_3` marks, `#163` lifts, & `#049` Burau."""
    head = iter_coset_interval(residues_a, anchor_a, l, u)
    assert len(head) == len(residues_a)
    head_set = set(head)
    blocks = build_dyadic_blocks(l, u, head)

    head_p_set = set(head_primes)
    low_marks: Dict[int, List[Tuple[int, int, int]]] = defaultdict(list)
    for p in ps_c3:
        if p in head_p_set:
            continue
        lo_c = max(p, (l + p - 1) // p)
        hi_c = u // p
        for c_val in iter_coset_interval(residues_a, anchor_a, lo_c, hi_c):
            x = p * c_val
            assert x in head_set and x // p == c_val and x % p == 0
            exp_e = 1
            z_tmp = c_val
            while z_tmp % p == 0:
                exp_e += 1
                z_tmp //= p
            low_marks[x].append((p, c_val, exp_e))

    lift_checks = 0
    for x, marks in low_marks.items():
        if len(marks) >= 2:
            for (p_a, _, _), (p_b, _, _) in combinations(marks, 2):
                q_pd, r_pd = lifted_quotient_shear(x, p_a, p_b)
                assert (q_pd, r_pd) == divmod(x, p_a * p_b)
                lift_checks += 1
    op_counters["lift163_low_overlap_checks"] += lift_checks

    base_surv, burau_gain, carry_steps, burau_sha, owner_stages = staged_burau_coalescence(
        l, u, anchor_a, head, low_marks, op_counters
    )
    assert base_surv == [x for x in head if x not in low_marks]

    surf_169 = verify_prefix_surface_169_blocks(blocks, head, low_marks, anchor_a, op_counters)

    block_base_counts = [
        bisect_right(base_surv, b_hi) - bisect_left(base_surv, b_lo) for b_lo, b_hi in blocks
    ]
    meta = {
        "head_slots": len(head),
        "low_survivors": len(base_surv),
        "low_raw_marks": sum(len(v) for v in low_marks.values()),
        "low_union": len(low_marks),
        "low_overlap": sum(len(v) for v in low_marks.values()) - len(low_marks),
        "lift163_low_checks": lift_checks,
        "burau_gain": burau_gain,
        "tdm_carry_steps": carry_steps,
        "burau_owner_stages": owner_stages,
        "burau_trace_sha256": burau_sha,
        "block_base_counts": block_base_counts,
        "prefix_surface_169_rect_credit": surf_169["total_rectangle_credit"],
        "prefix_surface_169_block_credits": surf_169["block_rectangle_credits"],
    }
    return head, blocks, base_surv, low_marks, meta


def evaluate_shell(
    space: EFTSpace,
    n_val: int,
    cache: CosetCache,
    op_counters: Dict[str, int],
    run_gram_169: bool = False,
) -> Dict[str, Any]:
    """Deterministic frame selection (`select_contained_wave_frames`) + `L0..L3` ablation + post-audit."""
    u_shell = n_val * n_val + 2 * n_val
    c3 = icbrt_exact(u_shell)
    assert c3 ** 3 <= u_shell < (c3 + 1) ** 3

    ps_all = space.primes_in_range(2, n_val)
    ps_c3 = ps_all[: bisect_right(ps_all, c3)]

    prim_cand = 1
    for q in (2, 3, 5, 7, 11, 13, 17, 19):
        if prim_cand * q <= n_val:
            prim_cand *= q
        else:
            break
    a_key = prim_cand
    if a_key not in cache.anchors:
        cache.anchors[a_key] = build_primorial_anchor(ps_c3, n_val)
    anchor_a, residues_a, head_primes = cache.anchors[a_key]
    assert anchor_a <= n_val and max(head_primes) <= c3

    candidates = select_contained_wave_frames(n_val, anchor_a)
    chosen_exact: Optional[Dict[str, Any]] = None
    chosen_lower: Optional[
        Tuple[
            int,
            int,
            int,
            int,
            List[int],
            List[Tuple[int, int]],
            List[int],
            Dict[int, List[Tuple[int, int, int]]],
            Dict[str, Any],
        ]
    ] = None
    attempts_count = 0

    for l_f, u_f, j_f, delta_f in candidates:
        attempts_count += 1
        head, blocks, base_surv, low_marks, low_meta = build_lower_wave_carrier(
            n_val, l_f, u_f, anchor_a, residues_a, head_primes, c3, ps_c3, op_counters
        )
        ex_res = exact_phase_producer_l0_to_l3(
            n_val,
            l_f,
            u_f,
            anchor_a,
            residues_a,
            head_primes,
            blocks,
            base_surv,
            c3,
            ps_all,
            cache,
            op_counters,
        )
        if chosen_exact is None:
            chosen_exact = ex_res
            chosen_lower = (l_f, u_f, j_f, delta_f, head, blocks, base_surv, low_marks, low_meta)
        if ex_res["L2_sw1_live"]:
            chosen_exact = ex_res
            chosen_lower = (l_f, u_f, j_f, delta_f, head, blocks, base_surv, low_marks, low_meta)
            break

    assert chosen_exact is not None and chosen_lower is not None
    l_f, u_f, j_f, delta_f, head, blocks, base_surv, low_marks, low_meta = chosen_lower

    # Run FRAME-COUPLED SINGLE-PASS NON-ENUMERATIVE producer `K_b^{sym}` (ZERO q > C_3 loop!)
    sym_res = non_enumerative_producer_l0_to_l3(
        n_val,
        l_f,
        u_f,
        anchor_a,
        residues_a,
        head_primes,
        blocks,
        base_surv,
        c3,
        ps_c3,
        space.pi,
        cache,
        op_counters,
        frame_midpoint_budget=FRAME_MIDPOINT_BUDGET,
    )

    gram169_info: Optional[Dict[str, Any]] = None
    if run_gram_169:
        verify_16m3_worth_identities(head_primes, op_counters)
        b0_lo, b0_hi = blocks[0]
        head_b0 = head[bisect_left(head, b0_lo) : bisect_right(head, b0_hi)]
        sample_s = head_b0[: min(len(head_b0), 64)]
        e_reflect = b0_lo + b0_hi
        p_test = next((p for p in ps_c3 if p > head_primes[-1]), head_primes[-1])
        g_check = verify_tail6_169_clipped_gram(sample_s, e_reflect, p_test, op_counters)
        ext_sample = [p for p in ps_c3 if p > head_primes[-1]][:16]
        if ext_sample and len(head_b0) > 0:
            hits_b0 = {p: sum(1 for x in head_b0 if x % p == 0) for p in ext_sample}
            hits_fr = {p: sum(1 for x in head if x % p == 0) for p in ext_sample}
            e_blk = extremis_weighted_gram_energy_rat(hits_b0, len(head_b0))
            e_frm = extremis_weighted_gram_energy_rat(hits_fr, len(head))
            g_check["clipped_block_E169_float"] = round(float(e_blk), 8)
            g_check["unclipped_frame_E169_float"] = round(float(e_frm), 8)
            g_check["ext_primes_checked"] = len(ext_sample)
        gram169_info = g_check

    # Strictly POST-FORECAST independent ground-truth audit (Square Cutoff q <= N)
    audit = post_audit_frame_ground_truth(
        n_val, l_f, u_f, anchor_a, c3, blocks, base_surv, ps_all, op_counters
    )

    # Soundness assertions across ALL 4 ablation levels (frame-coupled, decoupled, AND exact!)
    b_actual = audit["block_actual_post_c3"]
    tot_actual = audit["actual_post_c3"]
    assert tot_actual <= sym_res["L0_global_cap"]
    assert tot_actual <= sym_res["L1_frame_coupled_cap"]
    assert tot_actual <= sym_res["L2_closed_frame_cap"]
    assert tot_actual <= sym_res["L3_closed_frame_cap"]
    assert tot_actual <= sym_res["L2_hybrid_frame_cap"]
    assert tot_actual <= sym_res["L3_hybrid_frame_cap"]
    assert (
        sym_res["L0_global_cap"]
        >= sym_res["L1_frame_coupled_cap"]
        >= sym_res["L2_closed_frame_cap"]
        >= sym_res["L3_closed_frame_cap"]
        >= sym_res["L3_hybrid_frame_cap"]
    )
    assert sym_res["L2_closed_frame_cap"] >= sym_res["L2_hybrid_frame_cap"] >= sym_res["L3_hybrid_frame_cap"]

    for i, a_cnt in enumerate(b_actual):
        assert a_cnt <= sym_res["L1_block_caps"][i]
        assert a_cnt <= sym_res["L2_closed_block_caps"][i]
        assert a_cnt <= sym_res["L3_closed_block_caps"][i]
        assert a_cnt <= sym_res["L2_hybrid_block_caps"][i]
        assert a_cnt <= sym_res["L3_hybrid_block_caps"][i]
        assert a_cnt <= chosen_exact["L1_raw_block_caps"][i]
        assert a_cnt <= chosen_exact["L2_sw1_block_caps"][i]
        assert chosen_exact["L3_169_block_caps"][i] == a_cnt
        assert (
            sym_res["L1_block_caps"][i]
            >= sym_res["L2_closed_block_caps"][i]
            >= sym_res["L3_closed_block_caps"][i]
            >= sym_res["L3_hybrid_block_caps"][i]
        )
        assert (
            chosen_exact["L1_raw_block_caps"][i]
            >= chosen_exact["L2_sw1_block_caps"][i]
            >= chosen_exact["L3_169_block_caps"][i]
        )

    assert audit["actual_max_gap"] <= chosen_exact["L2_sw1_G_cap"]
    assert audit["actual_max_gap"] <= chosen_exact["L3_169_G_cap"]
    assert audit["actual_max_gap"] <= sym_res["L3_hybrid_G_cap"]
    assert audit["actual_max_gap"] <= sym_res["L3_closed_G_cap"]
    assert audit["actual_energy"] <= chosen_exact["L2_sw1_packed_E_cap"] <= chosen_exact["L2_sw1_E_cap"]
    if chosen_exact["L2_sw1_live"]:
        assert audit["actual_primes"] >= 1
    if sym_res["L3_hybrid_live"]:
        assert audit["actual_primes"] >= 1

    r_cnt = low_meta["low_survivors"]
    k_eff = min(r_cnt, chosen_exact["L2_sw1_sum"])
    fc_rho = Fraction(27 * r_cnt * k_eff, 4 * anchor_a * anchor_a)

    q_half = (n_val // 2) + 1
    assert legendre_kq2_odd_cofactor_cap(n_val, q_half) <= 2

    return {
        "N": n_val,
        "A": anchor_a,
        "c3": c3,
        "l": l_f,
        "u": u_f,
        "j": j_f,
        "delta": delta_f,
        "attempts": attempts_count,
        "n_blocks": len(blocks),
        "lower_wave": low_meta,
        "symbolic": sym_res,
        "exact_phase": chosen_exact,
        "post_audit": audit,
        "fuss_catalan_rho_upper": [fc_rho.numerator, fc_rho.denominator],
        "global_saturation_rescue": bool(
            chosen_exact["L2_sw1_live"] and (not chosen_exact["L2_sw1_global_live"])
        ),
        "gram169_audit": gram169_info,
    }


def evaluate_dead_frame_control(
    space: EFTSpace,
    n_val: int,
    l_f: int,
    u_f: int,
    label: str,
    cache: CosetCache,
    op_counters: Dict[str, int],
) -> Dict[str, Any]:
    """Independently verify `EFT-OFF` Fuss-Catalan dead-frame counterexample vs `EFT-ON` Burau guard."""
    u_shell = n_val * n_val + 2 * n_val
    c3 = icbrt_exact(u_shell)
    ps_all = space.primes_in_range(2, n_val)
    ps_c3 = ps_all[: bisect_right(ps_all, c3)]
    anchor_a, residues_a, head_primes = build_primorial_anchor(ps_c3, n_val)
    assert u_f - l_f + 1 == anchor_a

    head, blocks, base_surv, _low_marks, low_meta = build_lower_wave_carrier(
        n_val, l_f, u_f, anchor_a, residues_a, head_primes, c3, ps_c3, op_counters
    )
    ex_res = exact_phase_producer_l0_to_l3(
        n_val, l_f, u_f, anchor_a, residues_a, head_primes, blocks, base_surv, c3, ps_all, cache, op_counters
    )
    sym_res = non_enumerative_producer_l0_to_l3(
        n_val, l_f, u_f, anchor_a, residues_a, head_primes, blocks, base_surv, c3, ps_c3, space.pi, cache, op_counters
    )
    audit = post_audit_frame_ground_truth(
        n_val, l_f, u_f, anchor_a, c3, blocks, base_surv, ps_all, op_counters
    )

    r_cnt = low_meta["low_survivors"]
    k_eff = min(r_cnt, ex_res["L2_sw1_sum"])
    rho_frac = Fraction(27 * r_cnt * k_eff, 4 * anchor_a * anchor_a)
    param_defined = r_cnt > 0
    fc_contraction_claims_ok = param_defined and (rho_frac < 1)

    assert audit["actual_primes"] == 0
    assert not ex_res["L2_sw1_live"]
    assert not ex_res["L3_169_live"]
    assert not sym_res["L3_hybrid_live"]
    assert not sym_res["L3_closed_live"]
    assert ex_res["L2_sw1_G_cap"] == anchor_a + 1
    assert sym_res["L3_hybrid_G_cap"] == anchor_a + 1

    op_counters["dead_frame_controls_verified"] += 1
    return {
        "label": label,
        "N": n_val,
        "A": anchor_a,
        "l": l_f,
        "u": u_f,
        "base_survivors": base_surv,
        "r_base": r_cnt,
        "sw1_high_gated": ex_res["L2_sw1_sum"],
        "l3_169_high_cap": ex_res["L3_169_sum"],
        "sym_l3_hybrid_frame": sym_res["L3_hybrid_frame_cap"],
        "actual_post_c3": audit["actual_post_c3"],
        "actual_primes": audit["actual_primes"],
        "parameter_defined": param_defined,
        "fuss_catalan_rho_upper": [rho_frac.numerator, rho_frac.denominator],
        "fuss_catalan_rho_float": round(float(rho_frac), 6),
        "eft_off_fc_contraction_false_positive": fc_contraction_claims_ok,
        "eft_on_burau_live_exact": ex_res["L2_sw1_live"],
        "eft_on_burau_live_sym_l3": sym_res["L3_hybrid_live"],
        "eft_on_G_cap": ex_res["L2_sw1_G_cap"],
        "dead_span_D": anchor_a + 1,
    }


# ---------------------------------------------------------------------------
# 7. Range Aggregation & SW1 Cross-Check
# ---------------------------------------------------------------------------


def select_record_gap_shells_from_db(space: EFTSpace) -> List[Dict[str, Any]]:
    """Deterministically pull maximal prime-gap shells (`ismax = 1`, `N > 512`) from `allgaps_cache.sqlite`."""
    conn = space.open_allgaps_db()
    try:
        rows = conn.execute(
            "SELECT gapsize, merit, startprime FROM gaps WHERE ismax = 1 ORDER BY gapsize ASC"
        ).fetchall()
    finally:
        conn.close()

    candidates: List[Dict[str, Any]] = []
    for gap_sz, merit, sp_raw in rows:
        p_start = int(sp_raw)
        if p_start > 1_500_000_000_000:
            continue
        n_shell = isqrt_exact(p_start)
        if n_shell <= 512:
            continue
        candidates.append(
            {
                "N": n_shell,
                "gapsize": int(gap_sz),
                "merit": round(float(merit), 4),
                "startprime": p_start,
                "in_shell_offset": p_start - n_shell * n_shell,
            }
        )

    selected: List[Dict[str, Any]] = []
    seen_n = set()
    decade_buckets: Dict[int, List[Dict[str, Any]]] = defaultdict(list)
    for item in candidates:
        n_v = item["N"]
        if n_v <= 15000:
            if n_v not in seen_n:
                selected.append(item)
                seen_n.add(n_v)
        else:
            bkt = n_v.bit_length() // 2
            decade_buckets[bkt].append(item)
    for bkt in sorted(decade_buckets):
        best = max(decade_buckets[bkt], key=lambda d: (d["merit"], d["gapsize"]))
        if best["N"] not in seen_n:
            selected.append(best)
            seen_n.add(best["N"])
    selected.sort(key=lambda d: d["N"])
    return selected


def summarize_range(rows: Sequence[Dict[str, Any]]) -> Dict[str, Any]:
    """Aggregate Pass-2 frame-coupled & decoupled `L0..L3` metrics across a shell range."""
    n_shells = len(rows)
    tot_base = sum(r["lower_wave"]["low_survivors"] for r in rows)
    tot_actual_high = sum(r["post_audit"]["actual_post_c3"] for r in rows)
    tot_actual_primes = sum(r["post_audit"]["actual_primes"] for r in rows)
    tot_positions = sum(r["post_audit"]["physical_positions"] for r in rows)

    sum_l0_sym = sum(r["symbolic"]["L0_global_cap"] for r in rows)
    sum_l1_fc = sum(r["symbolic"]["L1_frame_coupled_cap"] for r in rows)
    sum_l2_cls_fc = sum(r["symbolic"]["L2_closed_frame_cap"] for r in rows)
    sum_l3_cls_fc = sum(r["symbolic"]["L3_closed_frame_cap"] for r in rows)
    sum_l2_hyb_fc = sum(r["symbolic"]["L2_hybrid_frame_cap"] for r in rows)
    sum_l3_hyb_fc = sum(r["symbolic"]["L3_hybrid_frame_cap"] for r in rows)
    sum_l3_hyb_dec = sum(r["symbolic"]["L3_hybrid_sum_decoupled"] for r in rows)
    sum_084_pig = sum(r["symbolic"]["full_shell_084_pigeonhole_per_frame"] for r in rows)
    sum_smooth_l3 = round(sum(r["symbolic"]["smooth_L3_total_float"] for r in rows), 4)

    sum_l0_ex = sum(r["exact_phase"]["L0_raw_global_sum"] for r in rows)
    sum_l2_sw1 = sum(r["exact_phase"]["L2_sw1_sum"] for r in rows)
    sum_l3_169 = sum(r["exact_phase"]["L3_169_sum"] for r in rows)

    return {
        "shell_count": n_shells,
        "N_min": min(r["N"] for r in rows),
        "N_max": max(r["N"] for r in rows),
        "total_positions_audited": tot_positions,
        "total_base_survivors": tot_base,
        "total_actual_primes": tot_actual_primes,
        "total_actual_post_c3": tot_actual_high,
        "total_midpoint_phase_evals": sum(r["symbolic"]["midpoint_phase_evals"] for r in rows),
        "total_per_prime_q_visits_in_sym": sum(r["symbolic"]["per_prime_q_above_c3_visits"] for r in rows),
        "certified_counts": {
            "L0_sym_global": sum(r["symbolic"]["L0_live"] for r in rows),
            "L1_sym_coupled": sum(r["symbolic"]["L1_live"] for r in rows),
            "L2_sym_closed_coupled": sum(r["symbolic"]["L2_closed_live"] for r in rows),
            "L3_sym_closed_coupled": sum(r["symbolic"]["L3_closed_live"] for r in rows),
            "L2_sym_hybrid_coupled": sum(r["symbolic"]["L2_hybrid_live"] for r in rows),
            "L3_sym_hybrid_coupled": sum(r["symbolic"]["L3_hybrid_live"] for r in rows),
            "L0_exact_raw_global": sum(r["exact_phase"]["L0_raw_global_live"] for r in rows),
            "L1_exact_raw_blocks": sum(r["exact_phase"]["L1_raw_block_live"] for r in rows),
            "L2_exact_sw1_global": sum(r["exact_phase"]["L2_sw1_global_live"] for r in rows),
            "L2_exact_sw1_blocks": sum(r["exact_phase"]["L2_sw1_live"] for r in rows),
            "L3_exact_169_blocks": sum(r["exact_phase"]["L3_169_live"] for r in rows),
        },
        "cap_totals": {
            "L0_sym_global": sum_l0_sym,
            "L1_sym_frame_coupled": sum_l1_fc,
            "L2_sym_closed_coupled": sum_l2_cls_fc,
            "L3_sym_closed_coupled": sum_l3_cls_fc,
            "L2_sym_hybrid_coupled": sum_l2_hyb_fc,
            "L3_sym_hybrid_coupled": sum_l3_hyb_fc,
            "L3_sym_hybrid_decoupled_blocks": sum_l3_hyb_dec,
            "full_shell_084_pigeonhole_sum": sum_084_pig,
            "smooth_L3_main_term": sum_smooth_l3,
            "L0_exact_raw": sum_l0_ex,
            "L2_exact_sw1_gated": sum_l2_sw1,
            "L3_exact_169_zero_slack": sum_l3_169,
        },
        "ratios_vs_actual_high": {
            "L3_sym_hybrid_coupled_over_actual": round(sum_l3_hyb_fc / tot_actual_high, 4) if tot_actual_high else 0.0,
            "L3_sym_closed_coupled_over_actual": round(sum_l3_cls_fc / tot_actual_high, 4) if tot_actual_high else 0.0,
            "decoupled_over_coupled_blowup_killed": round(sum_l3_hyb_dec / sum_l3_hyb_fc, 4) if sum_l3_hyb_fc else 1.0,
            "full_shell_084_pigeonhole_over_base": round(sum_084_pig / tot_base, 4) if tot_base else 0.0,
            "L2_sw1_over_actual": round(sum_l2_sw1 / tot_actual_high, 4) if tot_actual_high else 0.0,
            "L3_169_over_actual": round(sum_l3_169 / tot_actual_high, 6) if tot_actual_high else 0.0,
            "smooth_L3_over_base": round(sum_smooth_l3 / tot_base, 4) if tot_base else 0.0,
        },
        "global_saturation_rescues_count": sum(r["global_saturation_rescue"] for r in rows),
        "prefix_surface_169_total_rect_credit": sum(
            r["lower_wave"]["prefix_surface_169_rect_credit"] for r in rows
        ),
        "lift163_low_overlap_checks": sum(r["lower_wave"]["lift163_low_checks"] for r in rows),
    }


def compact_row(row: Dict[str, Any]) -> Dict[str, Any]:
    """Compact deterministic per-shell record for JSON receipt."""
    r_base = row["lower_wave"]["low_survivors"]
    sym = row["symbolic"]
    ex = row["exact_phase"]
    aud = row["post_audit"]
    return {
        "N": row["N"],
        "A": row["A"],
        "c3": row["c3"],
        "l": row["l"],
        "u": row["u"],
        "n_blocks": row["n_blocks"],
        "base": r_base,
        "actual_primes": aud["actual_primes"],
        "actual_post_c3": aud["actual_post_c3"],
        "L0_sym_global": sym["L0_global_cap"],
        "L1_sym_frame_coupled": sym["L1_frame_coupled_cap"],
        "L2_sym_closed_coupled": sym["L2_closed_frame_cap"],
        "L3_sym_closed_coupled": sym["L3_closed_frame_cap"],
        "L2_sym_hybrid_coupled": sym["L2_hybrid_frame_cap"],
        "L3_sym_hybrid_coupled": sym["L3_hybrid_frame_cap"],
        "L3_sym_hybrid_decoupled_blocks": sym["L3_hybrid_sum_decoupled"],
        "L3_sym_hybrid_live": sym["L3_hybrid_live"],
        "L3_sym_hybrid_G_cap": sym["L3_hybrid_G_cap"],
        "full_shell_084_pigeonhole_per_frame": sym["full_shell_084_pigeonhole_per_frame"],
        "wide_slabs_084_and_16m3_benchmark": sym["wide_slabs_084_and_16m3_benchmark"],
        "smooth_L3_main": sym["smooth_L3_total_float"],
        "L0_exact_raw": ex["L0_raw_global_sum"],
        "L2_exact_sw1": ex["L2_sw1_sum"],
        "L2_sw1_live": ex["L2_sw1_live"],
        "L2_sw1_G_cap": ex["L2_sw1_G_cap"],
        "L3_exact_169": ex["L3_169_sum"],
        "L3_169_G_cap": ex["L3_169_G_cap"],
        "global_saturation_rescue": row["global_saturation_rescue"],
        "unmet_gap_L3_coupled_minus_base": sym["L3_hybrid_frame_cap"] - r_base,
        "unmet_gap_L3_closed_coupled_minus_base": sym["L3_closed_frame_cap"] - r_base,
        "fuss_catalan_rho_upper": row["fuss_catalan_rho_upper"],
        "gram169_audit": row["gram169_audit"],
    }


def cross_check_sw1_receipt(evaluated_by_n: Dict[int, Dict[str, Any]]) -> Dict[str, Any]:
    """Read-only parity check of our independent `K_b^{exact}` against SW1's `RECEIPT.json`."""
    if not SW1_RECEIPT_RO.is_file():
        return {"sw1_receipt_present": False, "matched_shells": 0, "mismatches": 0}
    sw1_data = json.loads(SW1_RECEIPT_RO.read_text(encoding="utf-8"))
    sw1_by_n = {int(r["N"]): r for r in sw1_data["rows"]}
    overlap_ns = sorted(set(evaluated_by_n.keys()) & set(sw1_by_n.keys()))
    mismatches = 0
    for n_v in overlap_ns:
        ours = evaluated_by_n[n_v]
        ref = sw1_by_n[n_v]
        ok = (
            ours["A"] == ref["A"]
            and ours["l"] == ref["l"]
            and ours["u"] == ref["u"]
            and ours["lower_wave"]["low_survivors"] == ref["low_survivors"]
            and ours["exact_phase"]["L0_raw_global_sum"] == ref["high_raw"]
            and ours["exact_phase"]["L2_sw1_sum"] == ref["high_gated"]
            and ours["exact_phase"]["L2_sw1_G_cap"] == ref["gap_cap"]
            and ours["post_audit"]["actual_primes"] == ref["post_audit"]["primes"]
            and ours["post_audit"]["actual_post_c3"] == ref["post_audit"]["actual_post_c3"]
        )
        if not ok:
            mismatches += 1
    assert mismatches == 0
    return {
        "sw1_receipt_present": True,
        "overlap_shells_checked": len(overlap_ns),
        "exact_parity_matches": len(overlap_ns) - mismatches,
        "mismatches": mismatches,
    }


def main() -> int:
    op_counters: Dict[str, int] = {
        "non_enum_slab_pi_reads": 0,
        "non_enum_slab_evals": 0,
        "phase_gW_checks": 0,
        "lift163_coset_steps": 0,
        "lift163_low_overlap_checks": 0,
        "cofactor_horizon169_checks": 0,
        "prefix_surface169_checks": 0,
        "gram169_six_branch_checks": 0,
        "gram169_ls_t05_psd_checks": 0,
        "gram169_ls_g16_ctrl_checks": 0,
        "orth16m3_w_orth_checks": 0,
        "coupled_burau_envelope_checks": 0,
        "symbolic_10e25_ladder_scales": 0,
        "burau049_coalesce_steps": 0,
        "tdm052_carry_steps": 0,
        "wave_shear013_checks": 0,
        "exact_sw1_frames_evaluated": 0,
        "dead_frame_controls_verified": 0,
        "post_audit_positions": 0,
    }
    cache = CosetCache()

    with EFTSpace() as space:
        ls_g16_ctrl = verify_ls_g16_negative_control(op_counters)

        # 1. Range 1 (consecutive `15..128`) & Range 2 (consecutive `129..512`)
        gram_spot_ns = set(RESCUE_SHELLS_SW1) | {15, 30, 100, 177, 256, 394, 512}
        range1_rows: List[Dict[str, Any]] = []
        for n_v in range(15, 129):
            range1_rows.append(
                evaluate_shell(space, n_v, cache, op_counters, run_gram_169=(n_v in gram_spot_ns))
            )

        range2_rows: List[Dict[str, Any]] = []
        for n_v in range(129, 513):
            range2_rows.append(
                evaluate_shell(space, n_v, cache, op_counters, run_gram_169=(n_v in gram_spot_ns))
            )

        # 2. Range 3 (non-consecutive large milestones + record-gap shells from `allgaps_cache.sqlite`)
        record_gap_meta = select_record_gap_shells_from_db(space)
        record_gap_by_n = {d["N"]: d for d in record_gap_meta}
        range3_ns = sorted(set(SW1_MILESTONES) | set(record_gap_by_n.keys()))
        range3_rows: List[Dict[str, Any]] = []
        for n_v in range3_ns:
            row = evaluate_shell(space, n_v, cache, op_counters, run_gram_169=True)
            if n_v in record_gap_by_n:
                row["record_gap_meta"] = record_gap_by_n[n_v]
            range3_rows.append(row)

        # 3. `EFT-OFF` negative controls (`LEG-GUARD-SW1-FC-DEAD-FRAME`)
        dead_controls = [
            evaluate_dead_frame_control(space, 23, 530, 535, "SW1_dead_nonempty_N23_A6", cache, op_counters),
            evaluate_dead_frame_control(space, 29, 894, 899, "SW1_dead_nonempty_N29_A6", cache, op_counters),
            evaluate_dead_frame_control(space, 18, 325, 330, "SW1_dead_empty_N18_A6", cache, op_counters),
            evaluate_dead_frame_control(space, 29, 842, 847, "SW1_dead_empty_N29_A6", cache, op_counters),
            evaluate_dead_frame_control(space, 177, 31400, 31429, "NEW_allgaps_gap72_dead_N177_A30_frame1", cache, op_counters),
            evaluate_dead_frame_control(space, 177, 31430, 31459, "NEW_allgaps_gap72_dead_N177_A30_frame2", cache, op_counters),
        ]

        # 4. HM2 Upgrade #2: Pure non-enumerative symbolic scaling ladder through N = 10^25
        ladder_10e25 = run_symbolic_scaling_ladder_10e25(space, cache, op_counters)

        all_rows = range1_rows + range2_rows + range3_rows
        by_n = {r["N"]: r for r in all_rows}
        sw1_parity = cross_check_sw1_receipt(by_n)

        rescue_rows = [compact_row(by_n[n_v]) for n_v in RESCUE_SHELLS_SW1]
        assert all(r["global_saturation_rescue"] for r in rescue_rows)
        assert all(r["L2_sw1_live"] for r in rescue_rows)
        assert all(r["L3_sym_hybrid_live"] for r in rescue_rows)

        live_sym_ns = sorted(r["N"] for r in all_rows if r["symbolic"]["L3_hybrid_live"])
        fail_sym_ns = sorted(r["N"] for r in all_rows if not r["symbolic"]["L3_hybrid_live"])
        live_closed_ns = sorted(r["N"] for r in all_rows if r["symbolic"]["L3_closed_live"])

        s_r1 = summarize_range(range1_rows)
        s_r2 = summarize_range(range2_rows)
        s_r3 = summarize_range(range3_rows)
        s_all = summarize_range(all_rows)

        fc_false_positives = sum(1 for c in dead_controls if c["eft_off_fc_contraction_false_positive"])
        burau_false_positives = sum(
            1 for c in dead_controls if (c["eft_on_burau_live_exact"] or c["eft_on_burau_live_sym_l3"])
        )
        assert fc_false_positives == 4 and burau_false_positives == 0

        # Assert strict Pass-2 coupled improvement: L3_hybrid_coupled < L0_sym_global on overall AND Range 3!
        assert s_all["cap_totals"]["L3_sym_hybrid_coupled"] < s_all["cap_totals"]["L0_sym_global"]
        assert s_r3["cap_totals"]["L3_sym_hybrid_coupled"] < s_r3["cap_totals"]["L0_sym_global"]

        range3_compact = []
        for r in range3_rows:
            cr = compact_row(r)
            if "record_gap_meta" in r:
                cr["record_gap_meta"] = r["record_gap_meta"]
            range3_compact.append(cr)

        receipt = {
            "schema": "V3_30_TACHIKOMA_T5_K9_SW2_PASS2",
            "track": "Track_B_Independent_MultiBias_T5",
            "conjecture": "Legendre",
            "all_checks_ok": True,
            "target_label_queries_forecast": 0,
            "square_cutoff_guard": "q <= N (C_3 strictly extinction prefilter)",
            "zero_rh_goldbach_twin_dependency": True,
            "frame_midpoint_budget_O1": FRAME_MIDPOINT_BUDGET,
            "native_operator_receipts": {
                **op_counters,
                "space1_prime_bank_reads": int(space.op_counts["space1_prime_bank_reads"]),
            },
            "sw1_read_only_parity_check": sw1_parity,
            "tail6_169_ls_g16_negative_control": ls_g16_ctrl,
            "range_summaries": {
                "range1_consecutive_15_128": s_r1,
                "range2_consecutive_129_512": s_r2,
                "range3_nonconsecutive_large_adversarial": s_r3,
                "overall_all_ranges": s_all,
            },
            "symbolic_scaling_ladder_10e25": ladder_10e25,
            "ablation_L0_to_L3_verdict": {
                "eft_on_beats_eft_off_non_enum_cap": (
                    s_all["cap_totals"]["L3_sym_hybrid_coupled"]
                    < s_all["cap_totals"]["L2_sym_hybrid_coupled"]
                    < s_all["cap_totals"]["L3_sym_closed_coupled"]
                    < s_all["cap_totals"]["L2_sym_closed_coupled"]
                    < s_all["cap_totals"]["L1_sym_frame_coupled"]
                    < s_all["cap_totals"]["L0_sym_global"]
                ),
                "eft_on_beats_eft_off_non_enum_live_shells": (
                    s_all["certified_counts"]["L3_sym_hybrid_coupled"]
                    > s_all["certified_counts"]["L0_sym_global"]
                ),
                "eft_on_beats_eft_off_global_saturation_rescues": (
                    s_all["certified_counts"]["L2_exact_sw1_blocks"]
                    > s_all["certified_counts"]["L2_exact_sw1_global"]
                ),
                "eft_on_169_exact_zero_slack_proved": (
                    s_all["cap_totals"]["L3_exact_169_zero_slack"]
                    == s_all["total_actual_post_c3"]
                ),
                "pass2_decoupling_blowup_killed": (
                    s_all["cap_totals"]["L3_sym_hybrid_coupled"]
                    < s_all["cap_totals"]["L0_sym_global"]
                    and s_all["cap_totals"]["L3_sym_hybrid_coupled"]
                    < s_all["cap_totals"]["L3_sym_hybrid_decoupled_blocks"]
                ),
                "eft_on_dead_frame_false_positives": burau_false_positives,
                "eft_off_fuss_catalan_dead_frame_false_positives": fc_false_positives,
                "non_enum_L3_hybrid_max_certified_N": max(live_sym_ns) if live_sym_ns else None,
                "non_enum_L3_hybrid_min_uncertified_N": min(fail_sym_ns) if fail_sym_ns else None,
                "non_enum_L3_closed_certified_count": len(live_closed_ns),
                "gap_L1_unmet_inequality_note": (
                    f"Pass-2 single-pass frame-coupled L3_sym_hybrid_coupled ({FRAME_MIDPOINT_BUDGET} "
                    f"shared frame midpoints, 0 per-prime q>C_3 loops, 0 soundness violations) certifies "
                    f"{len(live_sym_ns)}/{len(all_rows)} shells (max certified N="
                    f"{max(live_sym_ns) if live_sym_ns else None}, first uncertified N="
                    f"{min(fail_sym_ns) if fail_sym_ns else None}) and eliminates the Pass-1 "
                    f"{s_all['ratios_vs_actual_high']['decoupled_over_coupled_blowup_killed']}x "
                    f"block-decoupling blowup (coupled {s_all['cap_totals']['L3_sym_hybrid_coupled']} "
                    f"< L0 global {s_all['cap_totals']['L0_sym_global']}). Through N=10^25, #169 smooth "
                    f"main term converges to (2/3)ln 2={ladder_10e25['asymptotic_smooth_over_mertens_exact']} "
                    f"of Mertens base ({ladder_10e25['asymptotic_smooth_over_buchstab_exact']} of Buchstab base, "
                    f">53.79% prime headroom), isolating the irreducible O(N/A) 16-M3 w_orth AC discrepancy wall."
                ),
            },
            "global_saturation_rescue_shells": rescue_rows,
            "dead_frame_fuss_catalan_controls": dead_controls,
            "range3_shell_details": range3_compact,
            "range1_range2_spot_details": [
                compact_row(by_n[n_v])
                for n_v in (15, 23, 29, 63, 100, 128, 129, 133, 177, 256, 394, 512)
            ],
        }

    RECEIPT_OUT.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(
        json.dumps(
            {
                "all_checks_ok": receipt["all_checks_ok"],
                "sw1_parity": receipt["sw1_read_only_parity_check"],
                "overall_certified": receipt["range_summaries"]["overall_all_ranges"]["certified_counts"],
                "overall_caps": receipt["range_summaries"]["overall_all_ranges"]["cap_totals"],
                "ablation_verdict": receipt["ablation_L0_to_L3_verdict"],
                "ladder_10e25_tail": ladder_10e25["scales"][-1],
            },
            indent=2,
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
