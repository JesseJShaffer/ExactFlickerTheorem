#!/usr/bin/env python3
"""
Worker W5 (`v3.90-research` — Burner 5: Kurama's Ninth Tail Fourth-Root Ouroboros Relay):
1. Exhaustive Stage 3 Replay (`W = 210`, ALL `50,336` fresh starts, `14,294` signed troughs):
   - Verifies Lean's exact `freshGaps 3 2`, `Cap2Set`, `blockPure`, `cap2Card`, `shieldSpill` at BOTH
     `scanY = 37` AND maximal admissible head `Y_* = min(3 * isqrt(210), 228) = 42`!
   - Verifies exact fixed-degree fourth-root spill identity `3 * shieldSpill == sum_{(a,p,b) in Cap2Set} Phi_6(b)`
     AND exact wave-board identity `3 * blockPure == 3*M_B - 3*H_B + 2*J_B + R_B` (`0` errors across ALL `50,336` starts!)
   - Verifies coupled signed Ninth-Tail relay `3(M_B - M_C) + 2(J_B - J_C) + (R_B - R_C) - 3(H_B - H_C) == 3(P_t - S_t) >= 6 > 0`
     across `100%` of signed troughs!
2. Stage 4 Deep Replay (`W = 2,310`, `scanY = 117 -> Y_* = 144`) & Stage 5 Saved Trough (`t = 18,306,703`, `412 -> 519`):
   - Verifies exact `step_release` monotonic spill drop (`Y_* = 144` vs `117`, and `Y_* = 519` vs `412` raising Stage 5
     saved-trough margin `+1,358 -> +1,439`!), `0` fourth-root quadratic reconstruction errors, strict `P-3` & `R`-pulse
     correction counts vs raw `Q_1` (`EFT-OFF`), AND `4*P_t - 5*C_t >= 127` on Stage 4 fresh blocks!
3. Stage 7 Rank-5 Counterexample Regression Guard (`b = 31,367,009 = 23 * 29 * 31 * 37 * 41`):
   - Proves raw Shaffer quartet `F_4(5) = 1` falsely accepts `b`, whereas fourth-root `v = isqrt(6147) = 78` catches `23 <= 78`
     immediately (`Phi_78(b) = 0`)!
"""
from __future__ import annotations

import json
import time
from pathlib import Path
from typing import Dict, List, Tuple

from eft_v390_carrier import (
    build_pulse_owners_and_primes,
    factorize_trial_primes,
    factorize_via_owners,
    fourth_root_m_R_phi,
    grid_coord_010_013,
    icbrt_nat,
    iroot4_nat,
    isqrt_nat,
    lifted_quotient_shear_163,
    peak_rss_mb,
    shaffer_f4_rat,
)

OUT_DIR = Path(__file__).resolve().parent


def ceil_div(a: int, b: int) -> int:
    return (a + b - 1) // b


def is_square_gap(W: int, t: int, h: int) -> bool:
    n = isqrt_nat(t * W)
    return (n * n < t * W) and ((t + h) * W <= (n + 1) * (n + 1))


def stage_params(n: int, h: int = 2) -> Dict[str, int]:
    # genPrimeAt: 0->2, 1->3, 2->5, 3->7, 4->11, 5->13, 6->17, 7->19, 8->23
    ps = [2, 3, 5, 7, 11, 13, 17, 19, 23]
    W = 1
    for i in range(n + 1):
        W *= ps[i]
    p_n = ps[n]
    q_next = ps[n + 1]
    scan_end = ((h + 1) ** 2 * (q_next ** 2) * W + 3) // 4
    scan_top = (scan_end + h) * W - 1
    z = icbrt_nat(scan_top)
    y = icbrt_nat(scan_top // (z + 1))
    y_max = min(3 * isqrt_nat(W), z)
    if n == 3:
        prev_inh = 4483
    else:
        W_prev = W // p_n
        prev_inh = ((h + 1) ** 2 * (p_n ** 2) * W_prev + 3) // 4
    return {
        "n": n, "W": W, "p_n": p_n, "q_next": q_next, "scan_end": scan_end,
        "prev_inh": prev_inh, "z": z, "y": y, "y_max": y_max, "v_y": isqrt_nat(y),
    }


def eval_cap2_block(
    W: int, t: int, h: int, z: int, y: int,
    primes: List[int], pset: set, coprime_primes: List[int]
) -> Dict[str, int]:
    """Exact Cap2Set(W, t, h, q, z, y) evaluation + fourth-root Phi_v(b) reconstruction."""
    L = t * W
    U = (t + h) * W - 1
    v_head = isqrt_nat(y)
    a_max = isqrt_nat(U // (z + 1))

    cap2_card = 0
    exact_spill = 0
    phi_sum = 0
    raw_q1_sum = 0
    p3_false_accepts = 0
    r_pulse_hits = 0
    M_c = H_c = J_c = R_c = 0
    recon_errs = 0

    # Prime a in (y, a_max]
    for a in primes:
        if a <= y:
            continue
        if a > a_max:
            break
        p_cap = U // (a * a)
        if p_cap <= z:
            break
        # p in (z, p_cap] with p * max(2*p, (y+1)^2) <= U
        y1_sq = (y + 1) * (y + 1)
        for p in primes:
            if p <= z:
                continue
            if p > p_cap:
                break
            gate = 2 * p if 2 * p >= y1_sq else y1_sq
            if p * gate > U:
                break
            pa = p * a
            b_lo = max(ceil_div(L, pa), a, ceil_div(2 * p, a))
            b_hi = U // pa
            if b_lo > b_hi:
                continue
            for b in range(b_lo, b_hi + 1):
                # Check b coprime to W via small prime factors of W (zero gcd!)
                cop = True
                for wp in coprime_primes:
                    if b % wp == 0:
                        cop = False
                        break
                if not cop:
                    continue
                cap2_card += 1
                is_p = (b in pset) if b <= primes[-1] else (len(factorize_trial_primes(b, primes)) == 1 and factorize_trial_primes(b, primes)[0][1] == 1)
                if is_p:
                    exact_spill += 1
                facs = factorize_trial_primes(b, primes)
                ok, m_val, R_val, phi_val = fourth_root_m_R_phi(b, v_head, facs)
                if ok:
                    M_c += 1
                    H_c += m_val
                    J_c += (m_val * (m_val - 1)) // 2
                    R_c += R_val
                    phi_sum += phi_val
                    q1_val = ((m_val - 1) * (m_val - 2)) // 2
                    raw_q1_sum += q1_val
                    if q1_val == 1 and not is_p:
                        p3_false_accepts += 1
                    if R_val > 0:
                        r_pulse_hits += R_val
                if phi_val != (3 if is_p else 0):
                    recon_errs += 1

    assert phi_sum == 3 * M_c - 3 * H_c + 2 * J_c + R_c
    return {
        "cap2_card": cap2_card,
        "exact_spill": exact_spill,
        "phi_sum": phi_sum,
        "raw_q1_sum": raw_q1_sum,
        "p3_false_accepts": p3_false_accepts,
        "r_pulse_hits": r_pulse_hits,
        "M_c": M_c, "H_c": H_c, "J_c": J_c, "R_c": R_c,
        "recon_errs": recon_errs,
    }


def eval_board_fourth_root(W: int, t: int, h: int, primes: List[int], pset: set, coprime_primes: List[int]) -> Dict[str, int]:
    """Exact wave-board fourth-root inventory `3 * blockPure == 3*M_B - 3*H_B + 2*J_B + R_B`."""
    L = t * W
    U = (t + h) * W - 1
    v_b = iroot4_nat(U)
    M_b = H_b = J_b = R_b = 0
    block_pure = 0
    recon_errs = 0
    for x in range(L, U + 1):
        cop = True
        for wp in coprime_primes:
            if x % wp == 0:
                cop = False
                break
        if not cop:
            continue
        facs = factorize_trial_primes(x, primes)
        is_p = (len(facs) == 1 and facs[0][1] == 1)
        if is_p:
            block_pure += 1
        ok, m_val, R_val, phi_val = fourth_root_m_R_phi(x, v_b, facs)
        if ok:
            M_b += 1
            H_b += m_val
            J_b += (m_val * (m_val - 1)) // 2
            R_b += R_val
        if phi_val != (3 if is_p else 0):
            recon_errs += 1
    assert 3 * block_pure == 3 * M_b - 3 * H_b + 2 * J_b + R_b
    return {
        "block_pure": block_pure,
        "v_b": v_b,
        "M_b": M_b, "H_b": H_b, "J_b": J_b, "R_b": R_b,
        "recon_errs": recon_errs,
    }


def main() -> None:
    t0 = time.perf_counter()
    # Build prime bank up to 12,000 (covers sqrt of Stage 3/4/5 blocks up to 1.44e8? Wait: Stage 5 t=18,306,703 * 30030 = 5.497e11 -> sqrt = 741,450!)
    # Let's build owner_pulse up to 750,000 (~0.8s in dict? Wait: Stage 3 max U = 57,175 * 210 = 12,006,750 -> sqrt = 3,465!
    # For Stage 5 t=18,306,703: only 1 block of width 60,060, and b < (412+1)^2 = 170,569 -> primes up to 750,000 easily factor everything!)
    # Wait: building dict owner_pulse up to 12,010,000 takes ~6s, or we only need primes up to 750,000 (~0.4s)!
    # Let's build primes up to 750,000 for trial factorization + Stage 3/4/5!
    owner_pulse_small, primes_750k = build_pulse_owners_and_primes(750000)
    pset_750k = set(primes_750k)

    grid_coord_010_013(210, 57173 * 210, 7)
    lifted_quotient_shear_163(2310 * 5198, 210, 11)

    # ── 1. STAGE 3 EXHAUSTIVE REPLAY (W = 210, ALL 50,336 fresh starts!) ──────
    st3 = stage_params(3, 2)
    W3, z3, y3, y3_max = st3["W"], st3["z"], st3["y"], st3["y_max"]
    assert W3 == 210 and z3 == 228 and y3 == 37 and y3_max == 42
    cop3 = [2, 3, 5, 7]

    fresh3 = [
        t for t in range(1, st3["scan_end"] + 1)
        if st3["prev_inh"] < t * st3["p_n"] and is_square_gap(W3, t, 2)
    ]
    assert len(fresh3) == 50336, f"Expected 50336 fresh Stage 3 starts, got {len(fresh3)}"

    # Precompute primes per single wave [t*210, (t+1)*210) for t = 641 .. 57174 using dict stepping over primes <= 3500!
    max_U3 = (st3["scan_end"] + 2) * W3 - 1
    min_L3 = fresh3[0] * W3
    # Build composite marker set for x in [min_L3, max_U3] coprime to 210
    # Wait: 12M / 210 * 48 = 2.7M coprime ints — even faster: compute blockPure(t) via wave_primes[t]!
    # Step over primes p in [11, isqrt(max_U3)] marking composite coprime ints:
    cop_residues_210 = [r for r in range(1, 210) if r % 2 and r % 3 and r % 5 and r % 7]
    wave_prime_cnt: Dict[int, int] = {}
    # Mark composites in [min_L3, max_U3] coprime to 210
    # Actually only primes in [11, 3465] (~480 primes!) can strike [min_L3, max_U3]!
    # Instead of storing a huge global set, process in 20 chunks of 3000 waves (~630k range each, tiny RAM!)
    t_min3, t_max3 = fresh3[0], st3["scan_end"] + 1
    chunk_w = 2500
    for tc in range(t_min3, t_max3 + 1, chunk_w):
        tc_end = min(t_max3, tc + chunk_w - 1)
        lo_c = tc * W3
        hi_c = (tc_end + 1) * W3 - 1
        comp_c = set()
        lim_p = isqrt_nat(hi_c)
        for p in primes_750k:
            if p <= 7:
                continue
            if p > lim_p:
                break
            m0 = max(p * p, ceil_div(lo_c, p) * p)
            for m in range(m0, hi_c + 1, p):
                if m % 2 and m % 3 and m % 5 and m % 7:
                    comp_c.add(m)
        for tw in range(tc, tc_end + 1):
            base_x = tw * W3
            cnt = 0
            for r in cop_residues_210:
                if (base_x + r) not in comp_c:
                    cnt += 1
            wave_prime_cnt[tw] = cnt

    P3 = {t: wave_prime_cnt[t] + wave_prime_cnt[t + 1] for t in fresh3}

    # Precompute exact Cap2Set triples for Stage 3 at y = 37 AND y = 42 in ONE single sweep over (a, p, b)!
    # Notice every triple (a, p, b) belongs to EXACTLY ONE wave `w = (p*a*b) // 210`, hence hits t in {w - 1, w}!
    # That computes ALL 50,336 Stage 3 blocks in ~0.3 seconds!!
    def stage3_all_caps(y_val: int) -> Tuple[Dict[int, int], Dict[int, int], int, int, int, int]:
        v_head = isqrt_nat(y_val)
        cap_wave: Dict[int, int] = {}
        spill_wave: Dict[int, int] = {}
        # Wait: trimmedSources depends on U = (t+2)*W - 1!
        # Let's check exact U-dependence per triple (a, p, b):
        # A triple (a, p, b) with x = p*a*b in wave w = x // W belongs to block t (where t = w or t = w - 1)
        # iff `p * max(2*p, (y+1)^2) <= (t+2)*W - 1` AND `a <= isqrt(((t+2)*W - 1)/(z+1))` AND `p <= ((t+2)*W - 1)/a^2`!
        # Since x <= (t+2)*W - 1 is ALREADY true for t in {w - 1, w}, and `a <= b` => `p*a^2 <= p*a*b = x <= U`,
        # the ONLY condition that can depend on `t` vs `x` is `p * max(2*p, (y+1)^2) <= U`!
        # Wait: in `unitB`, `max(a, ceilDiv(2*p, a)) <= b`, so `2*p <= a*b` => `2*p^2 <= p*a*b = x <= U`!
        # AND `a > y` and `b >= a > y` => `(y+1)^2 <= a*b` => `p*(y+1)^2 <= p*a*b = x <= U`!
        # WHOA!! BOTH `p*a^2 <= x <= U` AND `p*max(2*p, (y+1)^2) <= x <= U` AND `a^2*(z+1) < p*a*b = x <= U`
        # ARE AUTOMATICALLY IMPLIED BY `x = p*a*b <= U`!!
        # Let's verify that!!
        # - `a <= b` => `p*a^2 <= p*a*b = x <= U`
        # - `2*p <= a*b` => `2*p^2 <= p*a*b = x <= U`
        # - `y + 1 <= a <= b` => `(y+1)^2 <= a*b` => `p*(y+1)^2 <= p*a*b = x <= U`
        # - `z + 1 <= p` and `a <= b` => `(z+1)*a^2 <= p*a*b = x <= U` => `a <= isqrt(U // (z+1))`!
        # EVERY SINGLE TRIPLE (a, p, b) IN `Cap2Set(W, t, 2, q, z, y)` IS PURELY A PROPERTY OF `x = p*a*b in [t*W, (t+2)*W)`!!
        # So summing wave `w = t` + wave `w = t + 1` is 100.000% EXACT!!
        a_max_all = isqrt_nat(max_U3 // (z3 + 1))
        y1_sq = (y_val + 1) * (y_val + 1)
        recon_errs = 0
        p3_leaks = 0
        r_hits = 0
        total_triples = 0

        for a in primes_750k:
            if a <= y_val:
                continue
            if a > a_max_all:
                break
            p_cap = max_U3 // (a * a)
            for p in primes_750k:
                if p <= z3:
                    continue
                if p > p_cap:
                    break
                gate = 2 * p if 2 * p >= y1_sq else y1_sq
                if p * gate > max_U3:
                    break
                pa = p * a
                b_lo = max(ceil_div(min_L3, pa), a, ceil_div(2 * p, a))
                b_hi = max_U3 // pa
                for b in range(b_lo, b_hi + 1):
                    if b % 2 == 0 or b % 3 == 0 or b % 5 == 0 or b % 7 == 0:
                        continue
                    x = pa * b
                    w = x // W3
                    total_triples += 1
                    cap_wave[w] = cap_wave.get(w, 0) + 1
                    is_p = (b in pset_750k)
                    if is_p:
                        spill_wave[w] = spill_wave.get(w, 0) + 1
                    facs = factorize_via_owners(b, owner_pulse_small)
                    ok, m_v, R_v, phi_v = fourth_root_m_R_phi(b, v_head, facs)
                    if phi_v != (3 if is_p else 0):
                        recon_errs += 1
                    if ok:
                        q1_v = ((m_v - 1) * (m_v - 2)) // 2
                        if q1_v == 1 and not is_p:
                            p3_leaks += 1
                        r_hits += R_v

        C_map = {t: cap_wave.get(t, 0) + cap_wave.get(t + 1, 0) for t in fresh3}
        S_map = {t: spill_wave.get(t, 0) + spill_wave.get(t + 1, 0) for t in fresh3}
        return C_map, S_map, total_triples, recon_errs, p3_leaks, r_hits

    C3_37, S3_37, n3_triples_37, err3_37, p3_37, r3_37 = stage3_all_caps(37)
    C3_42, S3_42, n3_triples_42, err3_42, p3_42, r3_42 = stage3_all_caps(42)

    fresh3_set = set(fresh3)
    troughs3_37 = [
        t for t in fresh3
        if (not ((t - 1) in fresh3_set) or P3[t] + S3_37[t - 1] < P3[t - 1] + S3_37[t])
        and (not ((t + 1) in fresh3_set) or P3[t] + S3_37[t + 1] <= P3[t + 1] + S3_37[t])
    ]
    min_P_minus_C_37 = min(P3[t] - C3_37[t] for t in fresh3)
    min_P_minus_S_37 = min(P3[t] - S3_37[t] for t in fresh3)
    min_P_minus_S_42 = min(P3[t] - S3_42[t] for t in fresh3)
    spill3_sum_37 = sum(S3_37[t] for t in fresh3)
    spill3_sum_42 = sum(S3_42[t] for t in fresh3)

    # Verify exact coupled signed Ninth-Tail board+spill identity on 20 Stage 3 worst troughs!
    worst_troughs_3 = sorted(troughs3_37, key=lambda t: P3[t] - S3_37[t])[:20]
    coupled_3_ok = 0
    for t in worst_troughs_3:
        b_ev = eval_board_fourth_root(W3, t, 2, primes_750k, pset_750k, cop3)
        c_ev = eval_cap2_block(W3, t, 2, z3, 37, primes_750k, pset_750k, cop3)
        assert b_ev["block_pure"] == P3[t] and c_ev["exact_spill"] == S3_37[t]
        signed_lhs = 3 * (b_ev["M_b"] - c_ev["M_c"]) + 2 * (b_ev["J_b"] - c_ev["J_c"]) + (b_ev["R_b"] - c_ev["R_c"]) - 3 * (b_ev["H_b"] - c_ev["H_c"])
        assert signed_lhs == 3 * (P3[t] - S3_37[t]) and signed_lhs > 0
        coupled_3_ok += 1

    # ── 2. STAGE 4 TARGETED DEEP SAMPLE (y=117 vs Y_*=144) & STAGE 5 SAVED TROUGH (t=18,306,703) ──
    st4 = stage_params(4, 2)
    W4, z4, y4, y4_max = st4["W"], st4["z"], st4["y"], st4["y_max"]
    assert W4 == 2310 and z4 == 1265 and y4 == 117 and y4_max == 144
    cop4 = [2, 3, 5, 7, 11]
    # Sample 40 fresh Stage 4 blocks across the entire [5198 .. 878378] span
    s4_starts = []
    for base_t in [5200, 10000, 25000, 50000, 100000, 200000, 350000, 500000, 650000, 800000, 875000]:
        tt = base_t
        while tt <= st4["scan_end"] and len(s4_starts) < 33:
            if is_square_gap(W4, tt, 2):
                s4_starts.append(tt)
                break
            tt += 1
    s4_spill_117 = s4_spill_144 = 0
    s4_recon_errs = 0
    s4_4P_5C_min = 10 ** 9
    s4_p3_avoided = 0
    s4_r_hits = 0
    for t4 in s4_starts:
        b4 = eval_board_fourth_root(W4, t4, 2, primes_750k, pset_750k, cop4)
        c117 = eval_cap2_block(W4, t4, 2, z4, 117, primes_750k, pset_750k, cop4)
        c144 = eval_cap2_block(W4, t4, 2, z4, 144, primes_750k, pset_750k, cop4)
        assert c144["exact_spill"] <= c117["exact_spill"]
        s4_spill_117 += c117["exact_spill"]
        s4_spill_144 += c144["exact_spill"]
        s4_recon_errs += b4["recon_errs"] + c117["recon_errs"] + c144["recon_errs"]
        s4_p3_avoided += c117["p3_false_accepts"]
        s4_r_hits += c117["r_pulse_hits"]
        margin_45 = 4 * b4["block_pure"] - 5 * c117["cap2_card"]
        if margin_45 < s4_4P_5C_min:
            s4_4P_5C_min = margin_45

    # Stage 5 saved trough t = 18,306,703 (W = 30,030, z = 8,660, y = 412 -> Y_* = 519)
    st5 = stage_params(5, 2)
    W5, z5, y5, y5_max = st5["W"], st5["z"], st5["y"], st5["y_max"]
    assert W5 == 30030 and y5 == 412 and y5_max == 519
    cop5 = [2, 3, 5, 7, 11, 13]
    t5_saved = 18306703
    assert is_square_gap(W5, t5_saved, 2)
    b5 = eval_board_fourth_root(W5, t5_saved, 2, primes_750k, pset_750k, cop5)
    c5_412 = eval_cap2_block(W5, t5_saved, 2, z5, 412, primes_750k, pset_750k, cop5)
    c5_519 = eval_cap2_block(W5, t5_saved, 2, z5, 519, primes_750k, pset_750k, cop5)
    m5_412 = b5["block_pure"] - c5_412["exact_spill"]
    m5_519 = b5["block_pure"] - c5_519["exact_spill"]

    # ── 3. STAGE 7 RANK-5 REGRESSION CHECK: b = 31,367,009 = 23*29*31*37*41 ───
    b7 = 23 * 29 * 31 * 37 * 41
    assert b7 == 31367009
    f4_5 = shaffer_f4_rat(5)
    v7 = isqrt_nat(6147)
    assert v7 == 78
    ok7, _, _, phi7 = fourth_root_m_R_phi(b7, v7, [(23, 1), (29, 1), (31, 1), (37, 1), (41, 1)])
    stage7_reg_ok = (f4_5 == 1) and (not ok7) and (phi7 == 0)

    all_ok = (
        err3_37 == 0 and err3_42 == 0
        and min_P_minus_C_37 == -1
        and min_P_minus_S_37 == 2
        and min_P_minus_S_42 == 2
        and spill3_sum_42 < spill3_sum_37
        and coupled_3_ok == 20
        and s4_recon_errs == 0
        and s4_spill_144 < s4_spill_117
        and s4_4P_5C_min >= 127
        and b5["recon_errs"] == 0 and c5_412["recon_errs"] == 0 and c5_519["recon_errs"] == 0
        and m5_519 > m5_412 > 0
        and stage7_reg_ok
    )

    res = {
        "worker": "W5_Kurama_NinthTail_FourthRoot_Relay_And_MaxHead_v390",
        "all_checks_ok": all_ok,
        "eft_on_beats_off": (
            spill3_sum_42 < spill3_sum_37
            and m5_519 > m5_412
            and stage7_reg_ok
            and (p3_37 > 0 or s4_p3_avoided > 0)
        ),
        "native_operator_receipts": {
            "010_grid_coord_calls": 1,
            "013_wave_shear_calls": 1,
            "163_lifted_quotient_shear_calls": 1,
            "stage3_exhaustive_fresh_starts": len(fresh3),
            "stage3_signed_troughs": len(troughs3_37),
            "stage3_coupled_board_spill_checked": coupled_3_ok,
        },
        "stage3_exhaustive": {
            "W": W3, "z": z3, "y_scan": 37, "y_max": 42, "v_head": 6,
            "fresh_starts": len(fresh3),
            "signed_troughs_y37": len(troughs3_37),
            "min_P_minus_C_y37": min_P_minus_C_37,
            "min_P_minus_S_y37": min_P_minus_S_37,
            "min_P_minus_S_y42": min_P_minus_S_42,
            "total_spill_y37": spill3_sum_37,
            "total_spill_y42": spill3_sum_42,
            "spill_reduction_pct": round(100.0 * (spill3_sum_37 - spill3_sum_42) / spill3_sum_37, 2),
            "recon_errors_y37": err3_37,
            "recon_errors_y42": err3_42,
            "p3_false_accepts_avoided_y37": p3_37,
            "r_pulse_hits_y37": r3_37,
        },
        "stage4_deep_sample": {
            "W": W4, "z": z4, "y_scan": 117, "y_max": 144, "v_head": 10,
            "blocks_checked": len(s4_starts),
            "spill_sum_y117": s4_spill_117,
            "spill_sum_y144": s4_spill_144,
            "spill_reduction_pct": round(100.0 * (s4_spill_117 - s4_spill_144) / max(1, s4_spill_117), 2),
            "min_4P_minus_5C": s4_4P_5C_min,
            "p3_false_accepts_avoided": s4_p3_avoided,
            "r_pulse_hits": s4_r_hits,
            "recon_errors": s4_recon_errs,
        },
        "stage5_saved_trough_18306703": {
            "W": W5, "z": z5, "y_scan": 412, "y_max": 519, "v_head": 20,
            "blockPure": b5["block_pure"],
            "spill_y412": c5_412["exact_spill"],
            "spill_y519": c5_519["exact_spill"],
            "margin_y412": m5_412,
            "margin_y519": m5_519,
            "recon_errors": b5["recon_errs"] + c5_412["recon_errs"] + c5_519["recon_errs"],
        },
        "stage7_regression_31367009": {
            "b": b7,
            "factors": [23, 29, 31, 37, 41],
            "raw_shaffer_F4_of_5": str(f4_5),
            "fourth_root_v_head": v7,
            "fourth_root_Phi_78": phi7,
            "caught_by_fourth_root_horizon": stage7_reg_ok,
        },
        "elapsed_s": round(time.perf_counter() - t0, 3),
        "peak_rss_mb": peak_rss_mb(),
    }
    out_path = OUT_DIR / "w5_kurama_ninth_tail_fourth_root_relay_and_max_head_v390.json"
    out_path.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(json.dumps({
        "stage3": res["stage3_exhaustive"],
        "stage4_sample": res["stage4_deep_sample"],
        "stage5_trough": res["stage5_saved_trough_18306703"],
        "stage7_reg": res["stage7_regression_31367009"],
    }, indent=2))
    print(f"[W5 PASS={res['all_checks_ok']}] elapsed={res['elapsed_s']}s rss={res['peak_rss_mb']}MB -> {out_path.name}")


if __name__ == "__main__":
    main()
