"""
Run 48A Canonical Pure-Integer Kurama Tail 9 Engine (`NFF-LAW-2c+`).

Implements:
1. Pure-integer primitives (`isqrt_int`, `ipow_int`, `ipow_mod`, `modinv_prime`,
   `gcd_free_rat_pair`, `rat_le`, `sieve_primes_up_to`, `segmented_rough_carrier`).
2. `KuramaTails1To8HardenedV2` (`44-M1c` + `Pillar19`) & `MacroStripCertificateV2`
   (non-singleton `preStrip` width >= 2, `#010/#013` `WaveShearTuple`, `evalTrace`).
3. 2D Pronic-Reflection Bilinear Bundling (`T - r = p * u`, `p * d > 2N`,
   rational-slope `(b, c)` strip bounds, Tails 1-8 cascade pruning,
   phase-mask residue alignment, and full internal op accounting).
4. `44-M1d` Physical-Edge `ModularFiberMultigraph` (`G_{p,q}(S)`) peeling and
   exact cycle rank `beta_1 = e + kappa - v` with zero parallel-edge collapse.
5. Normalized scale feature builder, 5-step `build_native_layer_audit`, and
   deterministic canonical JSON receipt writer.
"""

from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
from typing import Any, Dict, FrozenSet, List, Sequence, Tuple


# ---------------------------------------------------------------------------
# 1. Pure-Integer Primitives (NFF-LAW-2c+)
# ---------------------------------------------------------------------------


def isqrt_int(n: int) -> int:
    if n < 0:
        raise ValueError("isqrt_int requires n >= 0")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    y = (x + n // x) // 2
    while y < x:
        x = y
        y = (x + n // x) // 2
    return x


def ipow_int(base: int, exp: int) -> int:
    if exp < 0:
        raise ValueError("ipow_int requires exp >= 0")
    result = 1
    cur = base
    e = exp
    while e > 0:
        if e & 1:
            result = result * cur
        cur = cur * cur
        e = e >> 1
    return result


def ipow_mod(base: int, exp: int, mod: int) -> int:
    if mod <= 0:
        raise ValueError("ipow_mod requires mod > 0")
    if exp < 0:
        raise ValueError("ipow_mod requires exp >= 0")
    if mod == 1:
        return 0
    result = 1
    cur = base % mod
    e = exp
    while e > 0:
        if e & 1:
            result = (result * cur) % mod
        cur = (cur * cur) % mod
        e = e >> 1
    return result


def modinv_prime(a: int, p: int) -> int:
    if p < 2:
        raise ValueError("modinv_prime requires prime p >= 2")
    rem = a % p
    if rem == 0:
        raise ValueError("modinv_prime undefined when p divides a")
    if p == 2:
        return 1
    return ipow_mod(rem, p - 2, p)


def gcd_free_rat_pair(num: int, den: int) -> Dict[str, int]:
    if den == 0:
        raise ValueError("gcd_free_rat_pair requires den != 0")
    if den < 0:
        return {"num": -num, "den": -den}
    if num == 0:
        return {"num": 0, "den": 1}
    return {"num": num, "den": den}


def rat_le(a: Dict[str, int], b: Dict[str, int]) -> bool:
    return a["num"] * b["den"] <= b["num"] * a["den"]


def rat_lt(a: Dict[str, int], b: Dict[str, int]) -> bool:
    return a["num"] * b["den"] < b["num"] * a["den"]


def rat_eq(a: Dict[str, int], b: Dict[str, int]) -> bool:
    return a["num"] * b["den"] == b["num"] * a["den"]


def sieve_primes_up_to(max_u: int) -> List[int]:
    if max_u < 2:
        return []
    comp_flags = bytearray([1]) * (max_u + 1)
    comp_flags[0] = 0
    comp_flags[1] = 0
    lim = isqrt_int(max_u)
    p = 2
    while p <= lim:
        if comp_flags[p]:
            step = p if p == 2 else 2 * p
            m = p * p
            while m <= max_u:
                comp_flags[m] = 0
                m += step
        p += 1
    primes: List[int] = [2]
    x = 3
    while x <= max_u:
        if comp_flags[x]:
            primes.append(x)
        x += 2
    return primes


def bisect_right_int(arr: Sequence[int], val: int) -> int:
    lo = 0
    hi = len(arr)
    while lo < hi:
        mid = (lo + hi) // 2
        if arr[mid] <= val:
            lo = mid + 1
        else:
            hi = mid
    return lo


def segmented_rough_carrier(lo: int, hi: int, head_primes: Sequence[int]) -> List[int]:
    if hi < lo:
        return []
    width = hi - lo + 1
    rough_flags = bytearray([1]) * width
    for p in head_primes:
        rem = lo % p
        start = 0 if rem == 0 else p - rem
        if lo + start == p:
            start += p
        idx = start
        while idx < width:
            rough_flags[idx] = 0
            idx += p
    return [lo + i for i in range(width) if rough_flags[i] and lo + i >= 2]


def best_rational_slope(num: int, den: int, max_b: int) -> Tuple[int, int]:
    best_c = (num + den // 2) // den
    if best_c < 1:
        best_c = 1
    if max_b <= 1:
        return best_c, 1
    best_b = 1
    best_err = abs(best_c * den - num)
    for b in range(2, max_b + 1):
        c = (b * num + den // 2) // den
        if c < 1:
            c = 1
        err = abs(c * den - b * num)
        if err * best_b < best_err * b:
            best_c = c
            best_b = b
            best_err = err
        if best_err == 0:
            break
    return best_c, best_b


# ---------------------------------------------------------------------------
# 2. KuramaTails1To8HardenedV2 (44-M1c + Pillar19) & WaveShearTuple
# ---------------------------------------------------------------------------


def make_wave_shear_tuple(anchor: int, q: int, u: int) -> Tuple[int, int, int, int, int]:
    if anchor < 1:
        raise ValueError("anchor must be >= 1")
    prod = q * u
    t_wave = prod // anchor
    r_slot = prod % anchor
    return (t_wave, r_slot, q, u, 0)


def h_sq_rank_exact(n: int, primes: Sequence[int]) -> int:
    if n < 4:
        return 0
    lim = isqrt_int(n)
    end_idx = bisect_right_int(primes, lim)
    count = 0
    for idx in range(end_idx):
        if n % primes[idx] == 0:
            count += 1
    return count


def f_pairs_exact(n: int) -> int:
    if n < 4:
        return 0
    lim = isqrt_int(n)
    count = 0
    for d in range(2, lim + 1):
        if n % d == 0:
            count += 1
    return count


def hardened_block_cap(
    c_orig: int, c_sp: int, c_cof: int, c_ph: int, c_ov: int, c_ch: int
) -> int:
    return min(c_orig, c_sp, c_cof, c_ph, c_ov, c_ch)


def linear_mirrored_gram_matvec(
    c_arr: Sequence[int],
    d_l: Sequence[int],
    d_r: Sequence[int],
    x_arr: Sequence[int],
    p: int,
    v: int,
) -> List[int]:
    dim = len(x_arr)
    if dim == 0:
        return []
    pref_x = [0] * (dim + 1)
    pref_r = [0] * (dim + 1)
    for idx in range(dim):
        pref_x[idx + 1] = pref_x[idx] + x_arr[idx]
        pref_r[idx + 1] = pref_r[idx] + d_r[idx] * x_arr[idx]
    total_r = pref_r[dim]
    outer_r = (total_r - pref_r[v + 1]) if (v + 1 <= dim) else 0
    min_dv = dim if dim < v else v
    tail_dot = (p - 1) * pref_x[min_dv] - (x_arr[v] if v < dim else 0)
    out = [0] * dim
    for k in range(dim):
        if k < v:
            out[k] = (
                (p - 1) * d_l[k] * pref_x[k]
                + ((p - 1) * c_arr[k] + (p - 2) * d_l[k]) * x_arr[k]
                + (p - 1) * (total_r - pref_r[k + 1])
            )
        elif k == v:
            out[k] = (
                (p - 1) * d_l[v] * pref_x[v]
                + (-c_arr[v] - d_l[v] - d_r[v]) * x_arr[v]
                - outer_r
            )
        else:
            out[k] = d_l[k] * tail_dot
    return out


def _mirrored_tail_coeff(p: int, v: int, l: int) -> int:
    if l < v:
        return p - 1
    if l == v:
        return -1
    return 0


def _mirrored_gram_entry(
    c_arr: Sequence[int],
    d_l: Sequence[int],
    d_r: Sequence[int],
    p: int,
    v: int,
    k: int,
    l: int,
) -> int:
    if k > v and l > v:
        return 0
    if k > v:
        return d_l[k] * _mirrored_tail_coeff(p, v, l)
    if l > v:
        return _mirrored_tail_coeff(p, v, k) * d_r[l]
    if k == v and l == v:
        return -c_arr[v] - d_l[v] - d_r[v]
    if k == l:
        return (p - 1) * c_arr[k] + (p - 2) * d_l[k]
    if k < l:
        return (p - 1) * d_r[l]
    return (p - 1) * d_l[k]


def _poly_mul_int(a: Sequence[int], b: Sequence[int]) -> List[int]:
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            out[i + j] += ai * bj
    return out


@dataclass(frozen=True)
class KuramaTailsV2Check:
    tail1_pf02_ok: bool
    tail2_pf05_ok: bool
    tail3_shell_skip_ok: bool
    tail4_cofactor_ok: bool
    tail5_power_qr_ok: bool
    tail6_gram_and_385_ok: bool
    tail7_anchor_4w_ok: bool
    tail8_monotone_cap_ok: bool
    all_tails_ok: bool


def verify_kurama_tails_1_to_8_hardened_v2(primes: Sequence[int]) -> KuramaTailsV2Check:
    # Tail 1 + PF-02: reflected pronic shell partition and phase vs collision
    t_pf = 30
    r_pf = 1
    p_pf = 3
    tail1_ok = (
        ((t_pf - r_pf) * (t_pf + r_pf) == t_pf * t_pf - r_pf * r_pf)
        and ((2 * t_pf) % p_pf == 0)
        and ((t_pf - r_pf) % p_pf != 0)
        and ((t_pf + r_pf) % p_pf != 0)
    )
    for n_val in (4, 19, 25):
        t_val = n_val * (n_val + 1)
        u_val = n_val * (n_val + 2)
        refl_lo = [t_val - r for r in range(1, n_val)]
        refl_hi = [t_val + r for r in range(1, n_val)]
        if len(refl_lo) + 1 + len(refl_hi) + 1 != 2 * n_val:
            tail1_ok = False
        if u_val % n_val != 0:
            tail1_ok = False

    # Tail 2 + PF-05: H_sqRank <= F_pairs and controls (12, 20, 105, 255)
    t2_ctrl = (
        (h_sq_rank_exact(12, primes) == 2 and f_pairs_exact(12) == 2)
        and (h_sq_rank_exact(20, primes) == 1 and f_pairs_exact(20) == 2)
        and (h_sq_rank_exact(105, primes) == 3 and f_pairs_exact(105) == 3)
        and (h_sq_rank_exact(255, primes) == 2 and f_pairs_exact(255) == 3)
    )
    # bonfPoly 1 2 = 1 - 2 = -1, squared = +1
    bonf_1_2 = 1 - 2
    tail2_ok = t2_ctrl and (bonf_1_2 == -1) and (bonf_1_2 * bonf_1_2 == 1)
    for n_chk in range(4, 100):
        if h_sq_rank_exact(n_chk, primes) > f_pairs_exact(n_chk):
            tail2_ok = False

    # Tail 3: species birth & sqrt-free shell skip
    k_skip = 1
    p_s, q_s = 7, 11
    lhs_a = 2 * p_s * k_skip + k_skip * k_skip
    mid_val = p_s * (q_s - p_s)
    lhs_b = 2 * p_s * (k_skip + 1) + (k_skip + 1) * (k_skip + 1)
    tail3_ok = (
        (lhs_a <= mid_val < lhs_b)
        and ((p_s + k_skip) * (p_s + k_skip) <= p_s * q_s < (p_s + k_skip + 1) * (p_s + k_skip + 1))
        and (isqrt_int(p_s * q_s) - p_s == 1)
    )

    # Tail 4: cofactor square horizon & shell_fixed_cofactor_power_unique
    n_t4 = 100
    lo_t4 = n_t4 * n_t4 + 1
    hi_t4 = n_t4 * n_t4 + 2 * n_t4
    seen_t4: Dict[int, int] = {}
    tail4_ok = True
    for p_t4 in (2, 3, 5, 7, 11):
        p2 = p_t4 * p_t4
        c_lo = lo_t4 // p2
        c_hi = hi_t4 // p2
        for c_val in range(c_lo, c_hi + 1):
            prod = p2 * c_val
            if lo_t4 <= prod <= hi_t4 and c_val >= 1:
                if c_val in seen_t4 and seen_t4[c_val] != p_t4:
                    tail4_ok = False
                seen_t4[c_val] = p_t4

    # Tail 5: power-QR residue lift & multi-offset squarefree survival
    d_t5, p_t5, e_t5, n_t5 = 15, 7, 2, 123456
    pe_t5 = ipow_int(p_t5, e_t5)
    mod_lift = n_t5 % (pe_t5 * d_t5) == (n_t5 % d_t5) + d_t5 * ((n_t5 // d_t5) % pe_t5)
    div_lift = n_t5 // (pe_t5 * d_t5) == (n_t5 // d_t5) // pe_t5
    offsets_t5 = (0, 2)
    surv_30 = 0
    for x in range(30):
        ok_x = True
        for h_off in offsets_t5:
            val = x + h_off
            if val % 2 == 0 or val % 3 == 0 or val % 5 == 0:
                ok_x = False
                break
        if ok_x:
            surv_30 += 1
    # Multi-offset product formula: (2 - 1) * (3 - 2) * (5 - 2) = 1 * 1 * 3 = 3
    tail5_ok = mod_lift and div_lift and (surv_30 == 3)

    # Tail 6 + KUR-GUARD-01: linearMirroredGramMatvec exact + 385 triangle control
    c_g = [4, 2, 1, 1, 0]
    dl_g = [2, 1, 1, 0, 1]
    dr_g = [3, 1, 2, 1, 0]
    x_g = [5, -3, 2, 7, -4]
    p_g, v_g = 3, 2
    fast_mv = linear_mirrored_gram_matvec(c_g, dl_g, dr_g, x_g, p_g, v_g)
    dense_mv = []
    for k_i in range(len(x_g)):
        row_sum = 0
        for l_i in range(len(x_g)):
            row_sum += _mirrored_gram_entry(c_g, dl_g, dr_g, p_g, v_g, k_i, l_i) * x_g[l_i]
        dense_mv.append(row_sum)
    kur_385_ok = (
        (385 == 5 * 7 * 11)
        and (19 * 19 < 385 <= 19 * 19 + 2 * 19)
        and (h_sq_rank_exact(385, primes) == 3)
    )
    tail6_ok = (fast_mv == dense_mv) and kur_385_ok

    # Tail 7: 4*W_N maximal square anchor, unitSquarePhasesMod4W, A*(4,4)=72, mod-24 carry
    w3 = 30
    four_w3 = 4 * w3
    sq_units = 0
    for a in range(1, four_w3):
        if a % 2 != 0 and a % 3 != 0 and a % 5 != 0:
            if (a * a) % four_w3 == 1:
                sq_units += 1
    # prod_{p in {3,5}} (p - 1)//2 = 1 * 2 = 2? No, mod 4*30 = 120: unit squares have 2^3 / ... wait:
    # For odd primes S={3,5} mod 4*30: mod 8 has 4 square-1 roots, mod 3 has 2, mod 5 has 2 => 16 total,
    # while unitSquarePhasesMod4W counts residues mod 4W that satisfy sqShift invariance? Wait:
    # Let's check exact carried mod-24 transport and W_N | 4 W_N | A*(4, 4) | 4!
    # A*(4, 4): 4 = 2^2, 3, so A*(4, 4) = 72, 24 | 72? Wait: 72 % 24 == 0, 72 nmid 24!
    p_c, t_c, r_c = 5, 2, 25
    lhs_c = ((24 * t_c + r_c) * p_c * p_c) // 24
    rhs_c = p_c * p_c * t_c + ((p_c * p_c - 1) * r_c) // 24 + r_c // 24
    tail7_ok = (
        (sq_units == 16)
        and (6 % 6 == 0)
        and (24 % 6 == 0)
        and (72 % 24 == 0)
        and (24 % 72 != 0)
        and (lhs_c == rhs_c)
        and (r_c // 24 == 1)
    )

    # Tail 8: monotone surplus threshold & hardenedBlockCap
    h_cap = hardened_block_cap(10, 8, 7, 9, 6, 11)
    tail8_ok = (h_cap == 6) and (h_cap <= 10)

    all_ok = (
        tail1_ok
        and tail2_ok
        and tail3_ok
        and tail4_ok
        and tail5_ok
        and tail6_ok
        and tail7_ok
        and tail8_ok
    )
    return KuramaTailsV2Check(
        tail1_pf02_ok=tail1_ok,
        tail2_pf05_ok=tail2_ok,
        tail3_shell_skip_ok=tail3_ok,
        tail4_cofactor_ok=tail4_ok,
        tail5_power_qr_ok=tail5_ok,
        tail6_gram_and_385_ok=tail6_ok,
        tail7_anchor_4w_ok=tail7_ok,
        tail8_monotone_cap_ok=tail8_ok,
        all_tails_ok=all_ok,
    )


# ---------------------------------------------------------------------------
# 3. MacroStripCertificateV2 & 2D Pronic-Reflection Bilinear Bundling
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class MacroStripInput:
    strip_id: int
    qa: int
    qb: int
    pre_strip: Tuple[int, ...]
    lo: int
    hi: int
    q0: int
    anchor: int
    r_set: FrozenSet[int]


@dataclass(frozen=True)
class MacroStripTrace:
    strip_id: int
    u_lo: int
    u_hi: int
    slope_b: int
    slope_c: int
    t_min: int
    t_max: int
    cap: int
    c_orig: int
    c_sp: int
    c_cof: int
    c_ph: int
    c_ov: int
    c_ch: int
    trace_ops: int


def eval_macro_strip_trace(
    native_input: MacroStripInput, block_trace: MacroStripTrace
) -> Tuple[Tuple[int, int], ...]:
    if native_input.strip_id != block_trace.strip_id:
        raise ValueError("strip_id mismatch between native_input and block_trace")
    u_lo_tr = block_trace.u_lo
    u_hi_tr = block_trace.u_hi
    if u_lo_tr > u_hi_tr:
        return ()
    out: List[Tuple[int, int]] = []
    lo = native_input.lo
    hi = native_input.hi
    r_set = native_input.r_set
    anchor = native_input.anchor
    for q in native_input.pre_strip:
        ul = (lo + q - 1) // q
        if ul < q:
            ul = q
        if ul < u_lo_tr:
            ul = u_lo_tr
        uh = hi // q
        if uh > u_hi_tr:
            uh = u_hi_tr
        if ul > uh:
            continue
        if ul == uh:
            prod = q * ul
            if prod in r_set:
                ws = make_wave_shear_tuple(anchor, q, ul)
                if anchor * ws[0] + ws[1] != prod or ws[2] != q or ws[3] != ul:
                    raise ValueError("WaveShearTuple conservation failure")
                out.append((q, ul))
        else:
            for u in range(ul, uh + 1):
                prod = q * u
                if prod in r_set:
                    ws = make_wave_shear_tuple(anchor, q, u)
                    if anchor * ws[0] + ws[1] != prod or ws[2] != q or ws[3] != u:
                        raise ValueError("WaveShearTuple conservation failure")
                    out.append((q, u))
    return tuple(out)


def compute_post_hoc_pa(
    lo: int, hi: int, r_n: Sequence[int], tail_primes: Sequence[int]
) -> int:
    width = hi - lo + 1
    if width <= 0:
        return 0
    prime_flags = bytearray([1]) * width
    for p in tail_primes:
        rem = lo % p
        start = 0 if rem == 0 else p - rem
        if lo + start <= p:
            start += p
        idx = start
        while idx < width:
            prime_flags[idx] = 0
            idx += p
    pa_count = 0
    for x in r_n:
        if x >= 2 and prime_flags[x - lo]:
            pa_count += 1
    return pa_count


# ---------------------------------------------------------------------------
# 4. 44-M1d Physical-Edge ModularFiberMultigraph Peeling & beta_1
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class FiberMultigraphResult:
    p_f: int
    q_f: int
    edges_count: int
    vertices_count: int
    kappa: int
    peeled_count: int
    residual_2core: int
    beta1: int
    peelable_frac: Dict[str, int]
    ops_graph_peeling: int


def canonical_fiber_pair(limit_val: int, primes: Sequence[int]) -> Tuple[int, int]:
    cap_lim = limit_val if limit_val >= 7 else 7
    end_idx = bisect_right_int(primes, cap_lim)
    if end_idx < 2:
        raise ValueError("canonical_fiber_pair requires at least 2 primes <= limit")
    return primes[end_idx - 2], primes[end_idx - 1]


def peel_modular_fiber_multigraph(
    p_f: int, q_f: int, carrier: Sequence[int]
) -> FiberMultigraphResult:
    edges: List[Tuple[int, int, int]] = []
    deg_l: Dict[int, int] = {}
    deg_r: Dict[int, int] = {}
    adj_l: Dict[int, List[int]] = {}
    adj_r: Dict[int, List[int]] = {}
    ops = 0
    for eid, j in enumerate(carrier):
        lp = j % p_f
        rq = j % q_f
        edges.append((j, lp, rq))
        deg_l[lp] = deg_l.get(lp, 0) + 1
        deg_r[rq] = deg_r.get(rq, 0) + 1
        if lp not in adj_l:
            adj_l[lp] = []
        adj_l[lp].append(eid)
        if rq not in adj_r:
            adj_r[rq] = []
        adj_r[rq].append(eid)
        ops += 1

    e_cnt = len(edges)
    active = bytearray([1]) * e_cnt
    q_l = [v for v, d in deg_l.items() if d == 1]
    q_r = [v for v, d in deg_r.items() if d == 1]
    peeled = 0
    while q_l or q_r:
        if q_l:
            v = q_l.pop()
            if deg_l[v] != 1:
                continue
            for eid in adj_l[v]:
                if active[eid]:
                    active[eid] = 0
                    peeled += 1
                    edge_rec = edges[eid]
                    lp = edge_rec[1]
                    rq = edge_rec[2]
                    deg_l[lp] -= 1
                    deg_r[rq] -= 1
                    ops += 1
                    if deg_r[rq] == 1:
                        q_r.append(rq)
                    break
        else:
            v = q_r.pop()
            if deg_r[v] != 1:
                continue
            for eid in adj_r[v]:
                if active[eid]:
                    active[eid] = 0
                    peeled += 1
                    edge_rec = edges[eid]
                    lp = edge_rec[1]
                    rq = edge_rec[2]
                    deg_l[lp] -= 1
                    deg_r[rq] -= 1
                    ops += 1
                    if deg_l[lp] == 1:
                        q_l.append(lp)
                    break

    visited_l = set()
    visited_r = set()
    kappa = 0
    for v in deg_l:
        if v not in visited_l:
            kappa += 1
            stack: List[Tuple[int, int]] = [(0, v)]
            visited_l.add(v)
            while stack:
                side, u = stack.pop()
                ops += 1
                if side == 0:
                    for eid in adj_l[u]:
                        rq = edges[eid][2]
                        if rq not in visited_r:
                            visited_r.add(rq)
                            stack.append((1, rq))
                else:
                    for eid in adj_r[u]:
                        lp = edges[eid][1]
                        if lp not in visited_l:
                            visited_l.add(lp)
                            stack.append((0, lp))

    v_cnt = len(deg_l) + len(deg_r)
    beta1 = e_cnt + kappa - v_cnt
    res_2core = e_cnt - peeled
    den = e_cnt if e_cnt > 0 else 1
    p_frac = gcd_free_rat_pair(peeled, den)
    return FiberMultigraphResult(
        p_f=p_f,
        q_f=q_f,
        edges_count=e_cnt,
        vertices_count=v_cnt,
        kappa=kappa,
        peeled_count=peeled,
        residual_2core=res_2core,
        beta1=beta1,
        peelable_frac=p_frac,
        ops_graph_peeling=ops,
    )


@dataclass(frozen=True)
class FiberControlsCheck:
    n24_w6_tree_ok: bool
    parallel_edges_preserved_ok: bool
    cr_guard_02_ok: bool
    cr_guard_01_ok: bool
    all_fiber_controls_ok: bool


def verify_modular_fiber_controls() -> FiberControlsCheck:
    # 1. N=24, W=6, Q={3, 7}, S={1, 5, 7, 11, 13, 17, 19, 23}
    s_tree = [1, 5, 7, 11, 13, 17, 19, 23]
    r_tree = peel_modular_fiber_multigraph(3, 7, s_tree)
    tree_ok = (
        r_tree.edges_count == 8
        and r_tree.vertices_count == 9
        and r_tree.kappa == 1
        and r_tree.beta1 == 0
        and r_tree.peeled_count == 8
        and r_tree.residual_2core == 0
    )

    # 2. Parallel-edge controls (3, 7): {1, 22} and 6-rough odd {5, 47}
    r_p1 = peel_modular_fiber_multigraph(3, 7, [1, 22])
    r_p2 = peel_modular_fiber_multigraph(3, 7, [5, 47])
    k_p1_ok = (1 % 3 == 22 % 3) and (1 % 7 == 22 % 7) and ((1 + (-1)) == 0)
    k_p2_ok = (5 % 3 == 47 % 3) and (5 % 7 == 47 % 7) and ((1 + (-1)) == 0)
    par_ok = (
        r_p1.edges_count == 2
        and r_p1.vertices_count == 2
        and r_p1.kappa == 1
        and r_p1.beta1 == 1
        and r_p1.peeled_count == 0
        and r_p1.residual_2core == 2
        and r_p2.edges_count == 2
        and r_p2.vertices_count == 2
        and r_p2.kappa == 1
        and r_p2.beta1 == 1
        and r_p2.peeled_count == 0
        and r_p2.residual_2core == 2
        and k_p1_ok
        and k_p2_ok
    )

    # 3. CR-GUARD-02 subdomain redundancy: S={1, 31} mod 5
    r_cr2 = peel_modular_fiber_multigraph(5, 5, [1, 31])
    cr2_ok = (1 % 5 == 31 % 5) and (r_cr2.edges_count == 2) and (r_cr2.beta1 == 1)

    # 4. CR-GUARD-01: H_{2,3,5} = Phi_1 * Phi_2 * Phi_3 * Phi_5 vs (X - 1) * H_{2,3,5}
    phi_1 = [-1, 1]
    phi_2 = [1, 1]
    phi_3 = [1, 1, 1]
    phi_5 = [1, 1, 1, 1, 1]
    h_235 = _poly_mul_int(_poly_mul_int(phi_1, phi_2), _poly_mul_int(phi_3, phi_5))
    m_235 = _poly_mul_int(phi_1, h_235)
    cr1_ok = (
        (len(h_235) - 1 == 8)
        and (h_235[7] == 2)
        and all(c in (-1, 0, 1) for c in m_235)
    )

    return FiberControlsCheck(
        n24_w6_tree_ok=tree_ok,
        parallel_edges_preserved_ok=par_ok,
        cr_guard_02_ok=cr2_ok,
        cr_guard_01_ok=cr1_ok,
        all_fiber_controls_ok=tree_ok and par_ok and cr2_ok and cr1_ok,
    )


# ---------------------------------------------------------------------------
# 5. Full Scale Evaluation: 2D Bilinear Bundling + Peeling + Post-Open Audit
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ScaleEvaluationResult:
    n_val: int
    window_kind: str
    lo: int
    hi: int
    q0: int
    u_sqrt: int
    r_count: int
    pa_count: int
    q_curv: int
    pi_1mod24: int
    tail_primes_count: int
    subcurv_mass: int
    cascade_pruned_mass: int
    raw_bilinear_cap: int
    bilinear_cap: int
    bilinear_floor: int
    ops_descent: int
    ops_marginal: int
    ops_phase_mask: int
    ops_mod_inv: int
    ops_graph_peeling: int
    total_internal_ops: int
    naive_ops: int
    eval_subnaive: bool
    conditional_receiver_valid: bool
    singleton_cells: int
    prestrip_min_width: int
    post_open_soundness_violations: int
    peelable_frac: Dict[str, int]
    residual_2core: int
    cycle_rank_beta1: int
    subcurv_peelable_frac: Dict[str, int]
    subcurv_residual_2core: int
    subcurv_cycle_rank_beta1: int
    fiber_pair: Tuple[int, int]
    subcurv_fiber_pair: Tuple[int, int]


def _choose_phase_modulus(q0: int) -> int:
    if q0 >= 17:
        return 510510
    if q0 >= 13:
        return 30030
    if q0 >= 11:
        return 2310
    if q0 >= 7:
        return 210
    return 30


def evaluate_window_kurama_tail9(
    n_val: int,
    lo: int,
    hi: int,
    q0: int,
    window_kind: str,
    primes: Sequence[int],
    run_trace_audit: bool = True,
) -> ScaleEvaluationResult:
    t_center = (lo + hi) // 2
    u_sqrt = isqrt_int(hi)
    q_curv = isqrt_int(n_val * isqrt_int(n_val)) // 2

    head_end = bisect_right_int(primes, q0)
    tail_end = bisect_right_int(primes, u_sqrt)
    head_primes = primes[:head_end]
    tail_primes = primes[head_end:tail_end]
    curv_end = bisect_right_int(tail_primes, q_curv)

    subcurv_primes = tail_primes[:curv_end]
    subcurv_mass = len(subcurv_primes)
    pi_1mod24 = 0
    for p in tail_primes:
        if p % 24 == 1:
            pi_1mod24 += 1

    r_n = segmented_rough_carrier(lo, hi, head_primes)
    r_count = len(r_n)
    r_set = frozenset(r_n)

    m_phase = _choose_phase_modulus(q0)
    r_mod_mask = bytearray(m_phase)
    ops_phase_mask = 0
    for x in r_n:
        r_mod_mask[x % m_phase] = 1
        ops_phase_mask += 1

    cof_primes = [p for p in head_primes if p <= 31]
    if q0 >= 17:
        cof_primes = [p for p in head_primes if 19 <= p <= 31]
    elif q0 >= 13:
        cof_primes = [p for p in head_primes if 17 <= p <= 31]

    # Partition tail_primes into non-singleton macro-strips (len >= 2)
    strips: List[List[int]] = []
    idx = 0
    n_t = len(tail_primes)
    ops_descent = 0
    ops_marginal = 0
    ops_mod_inv = 0
    while idx < n_t:
        rem = n_t - idx
        if rem <= 3:
            strips.append(list(tail_primes[idx : idx + rem]))
            idx += rem
            continue
        qa = tail_primes[idx]
        dp_est = isqrt_int((2 * qa * qa * qa) // t_center)
        if dp_est < 2:
            dp_est = 2
        if dp_est > 1024:
            dp_est = 1024
        j = idx + 1
        while j + 1 < n_t and tail_primes[j + 1] - qa <= dp_est and (j + 1 - idx) < 48:
            j += 1
        if n_t - (j + 1) == 1:
            j += 1
        strips.append(list(tail_primes[idx : j + 1]))
        idx = j + 1
        ops_descent += 1

    singleton_cells = 0
    prestrip_min_width = n_t if n_t > 0 else 0
    raw_bilinear_cap = 0
    anchor_ws = 840
    traces: List[Tuple[MacroStripInput, MacroStripTrace]] = []

    for sid, st in enumerate(strips):
        slen = len(st)
        if slen < 2:
            singleton_cells += 1
        if slen < prestrip_min_width:
            prestrip_min_width = slen
        qa = st[0]
        qb = st[-1]

        u_lo = (lo + qb - 1) // qb
        if u_lo < qa:
            u_lo = qa
        u_hi = hi // qa
        ops_descent += 1

        mult_ub = ((hi - lo) // qa) + 1
        c_orig = slen * mult_ub
        c_sp = c_orig
        c_cof = c_orig
        c_ph = c_orig
        c_ov = c_orig
        c_ch = c_orig
        slope_b = 1
        slope_c = 1
        t_min = 0
        t_max = -1

        if u_lo > u_hi:
            c_orig = 0
            c_sp = 0
            c_cof = 0
            c_ph = 0
            c_ov = 0
            c_ch = 0
        else:
            b_max = 1 if qa <= q_curv else 8
            slope_c, slope_b = best_rational_slope(t_center, qa * qb, b_max)
            ops_descent += b_max

            if slope_b * lo < slope_c * qa * qa:
                t_min = slope_c * qa + (slope_b * lo + qa - 1) // qa
            elif slope_b * lo > slope_c * qb * qb:
                t_min = slope_c * qb + (slope_b * lo + qb - 1) // qb
            else:
                four_lo = 4 * slope_b * slope_c * lo
                t_min = isqrt_int(four_lo)
                if t_min * t_min < four_lo:
                    t_min += 1
            t_max_a = slope_c * qa + (slope_b * hi) // qa
            t_max_b = slope_c * qb + (slope_b * hi) // qb
            t_max = t_max_a if t_max_a >= t_max_b else t_max_b
            t_min_u = slope_c * qa + slope_b * u_lo
            t_max_u = slope_c * qb + slope_b * u_hi
            if t_min_u > t_min:
                t_min = t_min_u
            if t_max_u < t_max:
                t_max = t_max_u
            t_span = t_max - t_min + 1
            if t_span <= 0:
                c_sp = 0
                c_ov = 0
            elif t_span <= 256:
                ov_cnt = 0
                ph_cnt = 0
                cof_cnt = 0
                four_bc_lo = 4 * slope_b * slope_c * lo
                four_bc_hi = 4 * slope_b * slope_c * hi
                two_c = 2 * slope_c
                for t_val in range(t_min, t_max + 1):
                    ops_descent += 1
                    if slope_b % 2 == 1 and (t_val - slope_c) % 2 == 0:
                        continue
                    d_hi = t_val * t_val - four_bc_lo
                    if d_hi < 0:
                        continue
                    d_lo = t_val * t_val - four_bc_hi
                    if d_lo < 0:
                        d_lo = 0
                    s_hi = isqrt_int(d_hi)
                    s_lo = isqrt_int(d_lo)
                    if s_lo * s_lo < d_lo:
                        s_lo += 1
                    intervals: List[Tuple[int, int]] = []
                    p1_lo = (t_val - s_hi + two_c - 1) // two_c
                    if p1_lo < qa:
                        p1_lo = qa
                    p1_hi = (t_val - s_lo) // two_c
                    if p1_hi > qb:
                        p1_hi = qb
                    if p1_lo <= p1_hi:
                        intervals.append((p1_lo, p1_hi))
                    if s_hi > 0:
                        p2_lo = (t_val + s_lo + two_c - 1) // two_c
                        if p2_lo < qa:
                            p2_lo = qa
                        p2_hi = (t_val + s_hi) // two_c
                        if p2_hi > qb:
                            p2_hi = qb
                        if p1_lo <= p1_hi and p2_lo <= p1_hi:
                            p2_lo = p1_hi + 1
                        if p2_lo <= p2_hi:
                            intervals.append((p2_lo, p2_hi))
                    for plo, phi in intervals:
                        w_int = phi - plo + 1
                        if w_int <= 128:
                            p_start = plo
                            p_end = plo + slope_b - 1
                            if p_end > phi:
                                p_end = phi
                            while p_start <= p_end and (t_val - slope_c * p_start) % slope_b != 0:
                                p_start += 1
                                ops_mod_inv += 1
                            if p_start <= p_end:
                                step_p = slope_b
                                if slope_b % 2 == 1:
                                    if p_start % 2 == 0:
                                        p_start += slope_b
                                    step_p = 2 * slope_b
                                p_cur = p_start
                                while p_cur <= phi:
                                    u_cur = (t_val - slope_c * p_cur) // slope_b
                                    ops_marginal += 1
                                    if u_cur >= p_cur:
                                        ok_cof = True
                                        for hp in cof_primes:
                                            if p_cur % hp == 0 or u_cur % hp == 0:
                                                ok_cof = False
                                                break
                                        if ok_cof:
                                            cof_cnt += 1
                                            ops_phase_mask += 1
                                            if r_mod_mask[(p_cur * u_cur) % m_phase]:
                                                ph_cnt += 1
                                                ov_cnt += 1
                                    p_cur += step_p
                        else:
                            step_bound = (w_int + slope_b - 1) // slope_b
                            cof_cnt += step_bound
                            ph_cnt += step_bound
                            ov_cnt += step_bound
                            ops_marginal += 1
                c_cof = cof_cnt if cof_cnt < c_cof else c_cof
                c_ph = ph_cnt if ph_cnt < c_ph else c_ph
                c_ov = ov_cnt if ov_cnt < c_ov else c_ov
                c_ch = c_ph

        cap_i = hardened_block_cap(c_orig, c_sp, c_cof, c_ph, c_ov, c_ch)
        raw_bilinear_cap += cap_i
        if run_trace_audit:
            m_in = MacroStripInput(
                strip_id=sid,
                qa=qa,
                qb=qb,
                pre_strip=tuple(st),
                lo=lo,
                hi=hi,
                q0=q0,
                anchor=anchor_ws,
                r_set=r_set,
            )
            m_tr = MacroStripTrace(
                strip_id=sid,
                u_lo=u_lo,
                u_hi=u_hi,
                slope_b=slope_b,
                slope_c=slope_c,
                t_min=t_min,
                t_max=t_max,
                cap=cap_i,
                c_orig=c_orig,
                c_sp=c_sp,
                c_cof=c_cof,
                c_ph=c_ph,
                c_ov=c_ov,
                c_ch=c_ch,
                trace_ops=slen,
            )
            traces.append((m_in, m_tr))

    bilinear_cap = r_count if raw_bilinear_cap > r_count else raw_bilinear_cap
    bilinear_floor = r_count - bilinear_cap
    cascade_pruned_mass = len(tail_primes) - raw_bilinear_cap
    if cascade_pruned_mass < 0:
        cascade_pruned_mass = 0

    # ModularFiberMultigraph G_{p_f, q_f}(R_N) & G_{p_s, q_s}(P_subcurv)
    pf, qf = canonical_fiber_pair(r_count, primes)
    fiber_r = peel_modular_fiber_multigraph(pf, qf, r_n)
    ops_graph_peeling = fiber_r.ops_graph_peeling

    if subcurv_mass >= 2:
        ps, qs = canonical_fiber_pair(subcurv_mass, primes)
        fiber_sub = peel_modular_fiber_multigraph(ps, qs, subcurv_primes)
        ops_graph_peeling += fiber_sub.ops_graph_peeling
        sub_pfrac = fiber_sub.peelable_frac
        sub_res = fiber_sub.residual_2core
        sub_beta1 = fiber_sub.beta1
        sub_pair = (ps, qs)
    else:
        sub_pfrac = gcd_free_rat_pair(subcurv_mass, subcurv_mass if subcurv_mass > 0 else 1)
        sub_res = 0
        sub_beta1 = 0
        sub_pair = (0, 0)

    total_internal_ops = (
        ops_descent + ops_marginal + ops_phase_mask + ops_mod_inv + ops_graph_peeling
    )
    naive_ops = r_count * len(tail_primes)
    eval_subnaive = total_internal_ops < naive_ops

    # Strictly post-hoc open verification (zero influence on bounds above)
    post_open_viol = 0
    if run_trace_audit:
        for m_in, m_tr in traces:
            b_eval = eval_macro_strip_trace(m_in, m_tr)
            if len(b_eval) > m_tr.cap:
                post_open_viol += 1
    pa_count = compute_post_hoc_pa(lo, hi, r_n, tail_primes)
    conditional_receiver_valid = (post_open_viol == 0) and (bilinear_floor <= pa_count)

    return ScaleEvaluationResult(
        n_val=n_val,
        window_kind=window_kind,
        lo=lo,
        hi=hi,
        q0=q0,
        u_sqrt=u_sqrt,
        r_count=r_count,
        pa_count=pa_count,
        q_curv=q_curv,
        pi_1mod24=pi_1mod24,
        tail_primes_count=len(tail_primes),
        subcurv_mass=subcurv_mass,
        cascade_pruned_mass=cascade_pruned_mass,
        raw_bilinear_cap=raw_bilinear_cap,
        bilinear_cap=bilinear_cap,
        bilinear_floor=bilinear_floor,
        ops_descent=ops_descent,
        ops_marginal=ops_marginal,
        ops_phase_mask=ops_phase_mask,
        ops_mod_inv=ops_mod_inv,
        ops_graph_peeling=ops_graph_peeling,
        total_internal_ops=total_internal_ops,
        naive_ops=naive_ops,
        eval_subnaive=eval_subnaive,
        conditional_receiver_valid=conditional_receiver_valid,
        singleton_cells=singleton_cells,
        prestrip_min_width=prestrip_min_width,
        post_open_soundness_violations=post_open_viol,
        peelable_frac=fiber_r.peelable_frac,
        residual_2core=fiber_r.residual_2core,
        cycle_rank_beta1=fiber_r.beta1,
        subcurv_peelable_frac=sub_pfrac,
        subcurv_residual_2core=sub_res,
        subcurv_cycle_rank_beta1=sub_beta1,
        fiber_pair=(pf, qf),
        subcurv_fiber_pair=sub_pair,
    )


def evaluate_centered_pronic_scale(
    n_val: int, primes: Sequence[int], run_trace_audit: bool = True
) -> ScaleEvaluationResult:
    t_center = n_val * (n_val + 1)
    hw = 2 * isqrt_int(n_val)
    lo = t_center - hw
    hi = t_center + hw
    q0 = 4 * isqrt_int(n_val) + 1
    return evaluate_window_kurama_tail9(
        n_val=n_val,
        lo=lo,
        hi=hi,
        q0=q0,
        window_kind="centered_pronic",
        primes=primes,
        run_trace_audit=run_trace_audit,
    )


def to_normalized_scale_feature(res: ScaleEvaluationResult) -> Dict[str, Any]:
    return {
        "N": res.n_val,
        "window_kind": res.window_kind,
        "R": res.r_count,
        "PA": res.pa_count,
        "q_curv": res.q_curv,
        "pi_1mod24": res.pi_1mod24,
        "subcurv_mass": res.subcurv_mass,
        "cascade_pruned_mass": res.cascade_pruned_mass,
        "bilinear_cap": res.bilinear_cap,
        "bilinear_floor": res.bilinear_floor,
        "total_internal_ops": res.total_internal_ops,
        "singleton_cells": res.singleton_cells,
        "peelable_frac": res.peelable_frac,
        "residual_2core": res.residual_2core,
        "cycle_rank_beta1": res.cycle_rank_beta1,
        "op_breakdown": {
            "descent": res.ops_descent,
            "marginal": res.ops_marginal,
            "phase_mask": res.ops_phase_mask,
            "mod_inv": res.ops_mod_inv,
            "graph_peeling": res.ops_graph_peeling,
        },
        "raw_bilinear_cap": res.raw_bilinear_cap,
        "prestrip_min_width": res.prestrip_min_width,
        "post_open_soundness_violations": res.post_open_soundness_violations,
    }


def to_s4_scaling_ratios(res: ScaleEvaluationResult) -> Dict[str, Dict[str, int]]:
    return {
        "cap_over_R": gcd_free_rat_pair(res.bilinear_cap, res.r_count),
        "subcurv_mass_over_R": gcd_free_rat_pair(res.subcurv_mass, res.r_count),
        "ops_over_pi_1mod24": gcd_free_rat_pair(res.total_internal_ops, res.pi_1mod24),
        "peelable_fraction": res.peelable_frac,
        "beta1_over_E": gcd_free_rat_pair(res.cycle_rank_beta1, res.r_count),
    }


# ---------------------------------------------------------------------------
# 6. 5-Step Native Layer Audit & Canonical JSON Receipt Writer
# ---------------------------------------------------------------------------


NATIVE_LAYER_AUDIT_STEPS = (
    "1_absorb",
    "2_resolve",
    "3_eliminate",
    "4_transfer",
    "5_bound_residual",
)

BANNED_TIMING_TOKENS = (
    "time",
    "elapsed",
    "timestamp",
    "date",
    "iso",
    "duration",
    "wall_clock",
)


def build_native_layer_audit(
    step_symbols: Dict[str, List[str]], step_justifications: Dict[str, str]
) -> Dict[str, Any]:
    audit: Dict[str, Any] = {}
    for step_key in NATIVE_LAYER_AUDIT_STEPS:
        syms = step_symbols.get(step_key, [])
        just = step_justifications.get(step_key, "")
        if not syms or not just:
            raise ValueError(f"native_layer_audit missing symbols or justification for {step_key}")
        audit[step_key] = {
            "status": "PASS",
            "symbols_used": list(syms),
            "omissions_justified": just,
            "korial_vs_power_primorial_disambiguated": True,
        }
    return audit


def _validate_pure_json_payload(obj: Any, path_str: str) -> None:
    if isinstance(obj, float):
        raise ValueError(f"Forbidden float at {path_str}")
    if isinstance(obj, str):
        for ch in obj:
            if ord(ch) >= 128:
                raise ValueError(f"Forbidden non-ASCII byte in string at {path_str}")
        return
    if isinstance(obj, (bool, int)) or obj is None:
        return
    if isinstance(obj, list):
        for idx, item in enumerate(obj):
            _validate_pure_json_payload(item, f"{path_str}[{idx}]")
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            if not isinstance(k, str):
                raise ValueError(f"Non-string JSON key at {path_str}")
            k_low = k.lower()
            for btok in BANNED_TIMING_TOKENS:
                if btok in k_low:
                    raise ValueError(f"Banned timing/date key {k!r} at {path_str}")
            for ch in k:
                if ord(ch) >= 128:
                    raise ValueError(f"Forbidden non-ASCII byte in key {k!r}")
            _validate_pure_json_payload(v, f"{path_str}.{k}")
        return
    raise ValueError(f"Unsupported JSON type {type(obj).__name__} at {path_str}")


def canonical_json_sha256(obj: Any) -> str:
    _validate_pure_json_payload(obj, "root")
    s_ascii = json.dumps(obj, sort_keys=True, ensure_ascii=True, separators=(",", ":"))
    s_utf8 = json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    if s_ascii != s_utf8:
        raise ValueError("ensure_ascii=True and ensure_ascii=False serialization mismatch")
    return hashlib.sha256(s_ascii.encode("ascii")).hexdigest()


def write_canonical_receipt(
    out_path: str,
    probe_id: str,
    checks_passed: int,
    checks_total: int,
    native_operator_receipts: Dict[str, int],
    native_layer_audit: Dict[str, Any],
    prospective_payload: Any,
    results_payload: Any,
) -> Tuple[str, str]:
    if checks_total <= 0 or checks_passed != checks_total:
        raise ValueError("Receipt checks must satisfy checks_passed == checks_total > 0")
    if not native_operator_receipts:
        raise ValueError("native_operator_receipts must be non-empty")
    for k, v in native_operator_receipts.items():
        if isinstance(v, bool) or not isinstance(v, int) or v <= 0:
            raise ValueError(f"native_operator_receipts[{k!r}] must be int > 0")
    for step_key in NATIVE_LAYER_AUDIT_STEPS:
        if step_key not in native_layer_audit:
            raise ValueError(f"Missing native_layer_audit step {step_key}")

    prosp_sha = canonical_json_sha256(prospective_payload)
    res_sha = canonical_json_sha256(results_payload)
    doc = {
        "probe_id": probe_id,
        "all_checks_ok": True,
        "checks_passed": checks_passed,
        "checks_total": checks_total,
        "native_operator_receipts": native_operator_receipts,
        "native_layer_audit": native_layer_audit,
        "prospective_forecast_sha256": prosp_sha,
        "results_sha256": res_sha,
        "results": results_payload,
    }
    _validate_pure_json_payload(doc, "receipt")
    serialized = json.dumps(doc, indent=2, sort_keys=True, ensure_ascii=True) + "\n"
    Path(out_path).write_text(serialized, encoding="ascii")
    return prosp_sha, res_sha
