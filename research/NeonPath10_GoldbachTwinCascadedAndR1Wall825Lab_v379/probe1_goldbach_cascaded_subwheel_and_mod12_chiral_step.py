#!/usr/bin/env python3
"""
Neon Path 10 (v3.79.0) — Probe 1 (Burner 1: Goldbach)
Cascaded Primorial Sub-Wheels + Mod-6 / Mod-12 Chiral Step-Locking on chiralNoSq Mirror Carrier
+ Bilateral E = 2*N^2 Chiral Mirror Join + Paired EFT-ON vs EFT-OFF & Both Zero-Prime Controls.
100% Native EFT #016 integer-division pulses D_{p,1}(n) = n//p - (n-1)//p and #171 wave bank.
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path

OUT_JSON = Path(__file__).with_suffix(".json")


def eft_pulse(n: int, p: int) -> int:
    """#016 exact integer-division flicker pulse D_{p,1}(n)."""
    return (n // p) - ((n - 1) // p)


def build_eft_prime_bank(limit: int) -> list[int]:
    """#171 recursive wave-bank prime construction via #016 pulses (zero flat LPF tables)."""
    primes: list[int] = [2]
    for n in range(3, limit + 1, 2):
        r = math.isqrt(n)
        hit = False
        for p in primes:
            if p > r:
                break
            if eft_pulse(n, p) == 1:
                hit = True
                break
        if not hit:
            primes.append(n)
    return primes


def eft_first_owner_and_profile(n: int, prime_bank: list[int], b_cut: int) -> tuple[bool, int, bool, int]:
    """Using #016 pulses, check b_cut-roughness first, then extract (is_rough, omega, sqf, min_p)."""
    for p in prime_bank:
        if p > b_cut:
            break
        if eft_pulse(n, p) == 1:
            return False, 0, False, p
    x = n
    omega = 0
    sqf = True
    min_p = x
    for p in prime_bank:
        if p * p > x:
            break
        if eft_pulse(x, p) == 1:
            if omega == 0:
                min_p = p
            omega += 1
            cnt = 0
            while eft_pulse(x, p) == 1:
                x //= p
                cnt += 1
            if cnt >= 2:
                sqf = False
    if x > 1:
        if omega == 0:
            min_p = x
        omega += 1
    return True, omega, sqf, min_p


def chiral_no_sq(m: int) -> bool:
    return (m % 3 == 2) or (m % 4 == 3)


def cascaded_ub(chain_wr: list[tuple[int, int]], K: int) -> int:
    if not chain_wr:
        return K
    W, rho = chain_wr[0]
    q, rem = divmod(K, W)
    return q * rho + min(cascaded_ub(chain_wr[1:], rem), rho)


def eval_progression_ub(
    E: int,
    p: int,
    u_lo: int,
    u_hi: int,
    res: int,
    step: int,
    b: int,
    small_primes: list[int],
) -> tuple[int, int, int, int]:
    if u_lo > u_hi:
        return 0, 0, 0, 0
    rem0 = (res - (u_lo % step)) % step
    u0 = u_lo + rem0
    if u0 > u_hi:
        return 0, 0, 0, 0
    K = (u_hi - u0) // step + 1

    avail = [r for r in small_primes if r >= 5 and r <= b and r != p]
    chains_primes: list[list[int]] = []
    for cand in ([5, 7, 11, 13], [5, 7, 11], [5, 7], [5]):
        ps = [r for r in cand if r in avail]
        if ps and (not chains_primes or ps != chains_primes[-1]):
            chains_primes.append(ps)

    chain_wr: list[tuple[int, int]] = []
    for ps in chains_primes:
        W = 1
        rho = 1
        for r in ps:
            W *= r
            rho *= (r - 1) if (eft_pulse(E, r) == 1) else (r - 2)
        chain_wr.append((W, rho))

    ub_casc = cascaded_ub(chain_wr, K)
    ub_single = K
    if chain_wr:
        W0, r0 = chain_wr[0]
        W1, r1 = chain_wr[-1]
        ub_single = (K // W0) * r0 + min(((K % W0) // W1) * r1 + min((K % W0) % W1, r1), r0)

    base_ps = [r for r in (5, 7) if r in avail]
    A_slots: list[int] = []
    for j in range(K):
        u = u0 + step * j
        ok = True
        for r in base_ps:
            if eft_pulse(u, r) == 1 or ((E - p * u) > 0 and eft_pulse(E - p * u, r) == 1):
                ok = False
                break
        if ok:
            A_slots.append(j)
    Q_ext = [r for r in avail if r not in base_ps][:6]
    if Q_ext and A_slots:
        B_sets: list[set[int]] = []
        for r in Q_ext:
            s = {
                j for j in A_slots
                if eft_pulse(u0 + step * j, r) == 1
                or ((E - p * (u0 + step * j)) > 0 and eft_pulse(E - p * (u0 + step * j), r) == 1)
            }
            B_sets.append(s)
        sum1 = sum(len(s) for s in B_sets)
        sum2 = 0
        for i in range(len(B_sets)):
            for k in range(i + 1, len(B_sets)):
                sum2 += len(B_sets[i] & B_sets[k])
        ub_bonf = len(A_slots) + sum2 - sum1
    else:
        ub_bonf = len(A_slots)

    return min(ub_casc, ub_bonf), ub_single, K, K


def analyze_even_target(E: int, primes_all: list[int], prime_set: set[int]) -> dict:
    b_cbrt = int(round(E ** (1.0 / 3.0)))
    while (b_cbrt + 1) ** 3 <= E:
        b_cbrt += 1
    while b_cbrt > 3 and b_cbrt ** 3 > E:
        b_cbrt -= 1
    b_cbrt = max(3, b_cbrt)
    assert (b_cbrt + 1) ** 3 > E

    small_primes = [q for q in primes_all if q <= b_cbrt]
    mid_primes = [q for q in primes_all if b_cbrt < q <= math.isqrt(E)]

    M_ch = 0
    pi_ch = 0
    C1_ch = 0
    qpow_ch = 0
    tri_ch = 0
    slices_actual: dict[int, list[int]] = {p: [] for p in mid_primes}

    ctrl_del_M = 0
    ctrl_del_C1 = 0
    ctrl_dbl_M = 0
    ctrl_dbl_C1 = 0

    for a in primes_all:
        if a <= b_cbrt:
            continue
        if a >= E:
            break
        m = E - a
        if m < 2 or not chiral_no_sq(m):
            continue
        is_rough, omega, sqf, min_p = eft_first_owner_and_profile(m, primes_all, b_cbrt)
        if not is_rough:
            continue
        M_ch += 1
        r_mult = 1 << (omega - 1)
        C1_ch += r_mult
        if omega == 1 and sqf:
            pi_ch += 1
        else:
            if not sqf:
                qpow_ch += 1
            if omega >= 3:
                tri_ch += 1
            slices_actual[min_p].append(m // min_p)
            ctrl_del_M += 1
            ctrl_del_C1 += r_mult
            if omega % 2 == 0:
                ctrl_dbl_M += 1
                ctrl_dbl_C1 += r_mult

    mod_lock_violations = 0
    cofactor_nonprime = 0
    ub_casc_bonf_total = 0
    ub_single_step_total = 0
    ub_unstepped_v377_OFF = 0
    ub_blind_W13_OFF = 0
    underestimates = 0

    E_mod6 = E % 6
    for p in mid_primes:
        us = slices_actual[p]
        u_lo = p + 1
        u_hi = (E - b_cbrt - 1) // p
        actual_cnt = len(us)

        for u in us:
            if u not in prime_set:
                cofactor_nonprime += 1
            if E_mod6 == 4:
                if u % 6 != (5 * p) % 6:
                    mod_lock_violations += 1
            elif E_mod6 == 2:
                if (u % 3 != p % 3) or (u % 4 != (3 * p) % 4):
                    mod_lock_violations += 1
            else:
                in_lane3 = (u % 6 == (5 * p) % 6)
                in_lane4 = (u % 3 == p % 3) and (u % 4 == (3 * p) % 4)
                if not (in_lane3 or in_lane4):
                    mod_lock_violations += 1

        if E_mod6 == 4:
            res6 = (5 * p) % 6
            u_on, u_sng, _, _ = eval_progression_ub(E, p, u_lo, u_hi, res6, 6, b_cbrt, small_primes)
        elif E_mod6 == 2:
            res12 = next(r for r in range(12) if r % 3 == p % 3 and r % 4 == (3 * p) % 4)
            u_on, u_sng, _, _ = eval_progression_ub(E, p, u_lo, u_hi, res12, 12, b_cbrt, small_primes)
        else:
            res6 = (5 * p) % 6
            res12 = next(r for r in range(12) if r % 3 == p % 3 and r % 4 == (3 * p) % 4)
            u_on1, u_sng1, _, _ = eval_progression_ub(E, p, u_lo, u_hi, res6, 6, b_cbrt, small_primes)
            u_on2, u_sng2, _, _ = eval_progression_ub(E, p, u_lo, u_hi, res12, 12, b_cbrt, small_primes)
            u_on = u_on1 + u_on2
            u_sng = u_sng1 + u_sng2

        if u_on < actual_cnt or u_sng < actual_cnt:
            underestimates += 1

        ub_casc_bonf_total += u_on
        ub_single_step_total += u_sng

        raw_len = max(0, u_hi - u_lo + 1)
        ub_unstepped_v377_OFF += raw_len
        if raw_len > 0:
            W13 = 30030
            rho13 = 1
            for r in (2, 3, 5, 7, 11, 13):
                if r <= b_cbrt and r != p:
                    rho13 *= (r - 1) if (eft_pulse(E, r) == 1) else (r - 2)
                else:
                    rho13 *= r
            ub_blind_W13_OFF += (raw_len // W13) * rho13 + min(raw_len % W13, rho13)

    pure_score = 2 * M_ch - C1_ch
    ctrl_del_score = 2 * ctrl_del_M - ctrl_del_C1
    ctrl_dbl_score = 2 * ctrl_dbl_M - ctrl_dbl_C1

    return {
        "E": E,
        "E_mod6": E_mod6,
        "step_lock": 6 if E_mod6 == 4 else (12 if E_mod6 == 2 else "6+12"),
        "b_cbrt": b_cbrt,
        "M_ch": M_ch,
        "pi_ch": pi_ch,
        "C1_ch": C1_ch,
        "pure_2M_minus_C1": pure_score,
        "pure_exact": (pure_score == pi_ch and qpow_ch == 0 and tri_ch == 0),
        "qpow_ch": qpow_ch,
        "tri_ch": tri_ch,
        "actual_comp": M_ch - pi_ch,
        "ub_casc_bonf_ON": ub_casc_bonf_total,
        "ub_single_step": ub_single_step_total,
        "ub_blind_W13_OFF": ub_blind_W13_OFF,
        "ub_unstepped_OFF": ub_unstepped_v377_OFF,
        "certified_floor_ON": M_ch - ub_casc_bonf_total,
        "certified_floor_blind_OFF": M_ch - ub_blind_W13_OFF,
        "gain_vs_blind_W13": round(ub_blind_W13_OFF / max(1, ub_casc_bonf_total), 2),
        "gain_vs_unstepped_OFF": round(ub_unstepped_v377_OFF / max(1, ub_casc_bonf_total), 2),
        "mod_lock_violations": mod_lock_violations,
        "cofactor_nonprime": cofactor_nonprime,
        "underestimates": underestimates,
        "ctrl_del_score": ctrl_del_score,
        "ctrl_dbl_score": ctrl_dbl_score,
        "controls_rejected": (ctrl_del_score <= 0 and ctrl_dbl_score <= 0),
    }


def main() -> None:
    t0 = time.time()
    max_E = 250_000
    primes_all = build_eft_prime_bank(max_E)
    prime_set = set(primes_all)

    targets = [
        50_000,
        50_002,
        50_004,
        100_000,
        100_002,
        100_004,
        250_000,
        250_002,
        250_004,
    ]
    bilateral_N = [100, 120, 150, 200, 250, 300, 350]
    bilateral_targets = [2 * N * N for N in bilateral_N]

    rows = [analyze_even_target(E, primes_all, prime_set) for E in targets]
    bi_rows = []
    for N, E in zip(bilateral_N, bilateral_targets):
        r = analyze_even_target(E, primes_all, prime_set)
        r["bilateral_N"] = N
        r["N_mod3"] = N % 3
        bi_rows.append(r)

    all_rows = rows + bi_rows
    all_pure_exact = all(r["pure_exact"] for r in all_rows)
    all_locks_ok = all(r["mod_lock_violations"] == 0 and r["cofactor_nonprime"] == 0 for r in all_rows)
    all_sound = all(r["underestimates"] == 0 for r in all_rows)
    all_controls_ok = all(r["controls_rejected"] for r in all_rows)
    all_positive_large = all(r["certified_floor_ON"] > 0 for r in rows)
    all_on_beats_off = all(r["ub_casc_bonf_ON"] < r["ub_blind_W13_OFF"] for r in all_rows)

    all_ok = all_pure_exact and all_locks_ok and all_sound and all_controls_ok and all_positive_large and all_on_beats_off
    elapsed = round(time.time() - t0, 3)

    report = {
        "lab": "NeonPath10_GoldbachTwinCascadedAndR1Wall825Lab_v379",
        "probe": "probe1_goldbach_cascaded_subwheel_and_mod12_chiral_step",
        "all_ok": all_ok,
        "all_checks_ok": all_ok,
        "elapsed_sec": elapsed,
        "op_counts": {
            "#Goldbach_ChiralNoSq_Step6_12_Lock": len(all_rows),
            "#Goldbach_Cascaded_Subwheel_Bonf2": len(all_rows),
            "#Goldbach_Bilateral_2N2_Chiral_Join": len(bi_rows),
            "#Goldbach_ZeroPrime_Controls": 2 * len(all_rows),
        },
        "native_operator_receipts": {
            "#Goldbach_ChiralNoSq_Step6_12_Lock": len(all_rows),
            "#Goldbach_Cascaded_Subwheel_Bonf2": len(all_rows),
            "#Goldbach_Bilateral_2N2_Chiral_Join": len(bi_rows),
            "#Goldbach_ZeroPrime_Controls": 2 * len(all_rows),
        },
        "summary": {
            "all_pure_exact": all_pure_exact,
            "all_locks_ok": all_locks_ok,
            "all_sound": all_sound,
            "all_controls_ok": all_controls_ok,
            "all_positive_large_9of9": all_positive_large,
            "all_on_beats_off": all_on_beats_off,
        },
        "main_targets": rows,
        "bilateral_2N2_targets": bi_rows,
    }
    OUT_JSON.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"Probe 1 complete in {elapsed}s | all_ok={all_ok}")
    assert all_ok, "Probe 1 check failed!"


if __name__ == "__main__":
    main()
