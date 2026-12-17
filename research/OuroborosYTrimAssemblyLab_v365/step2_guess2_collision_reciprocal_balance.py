#!/usr/bin/env python3
"""
Step 2 — Guess 2 Probe (Hardened per Astra Dec 16 Review):
Ouroboros Capped Collision Identity + `ReciprocalBandBalance` + `ReciprocalUpperCredit` (`B_safe`) + `yTrim` (`v3.65`)
======================================================================================================================
Incorporates all five Astra review tightenings:
  1. Safe scan cutoff `B_safe = floor(sqrt((N^2 + 2N) / (floor(sqrt(N)) + 1)))` (at most +1 above `floor(N^(3/4))`,
     eliminating the `N = 12,766` witness `162,991,313 = 113 * 1201^2` and ALL repeated upper factors unconditionally!).
  2. Hardened capped collision score:
       `Phi_cap(x) = r*(2 - r) - I(r == 1 and (S > 1 or C > 1)) + min(4 * L * U_c, max(0, r * (r - 2)))`
     which is pointwise `<= I(x.Prime)` at EVERY cutoff `b >= 1` (`0` pointwise composite overpayments, locking
     `N = 40 (5^3*13)`, `N = 46 (13^3)`, `N = 55 (5^5)`, and `N = 12,766 (113*1201^2)`) and exact `== I(x.Prime)` at `s = sqrt(N)`!
  3. Strict separation between the RESTRICTED `#016`-pulse producer (`restricted_upper_credit_shell`, querying ONLY
     primes `<= B_safe`, ZERO primes above `B_safe`!) and the independent full-factorization reference evaluator.
  4. Explicit POINTWISE composite overpayment assertions (`∀ x composite, Phi_cap(x) <= 0`) across ALL dense shells
     `N = 30..250` on ALL THREE cutoffs (`N^(1/3)`, `N^(7/19)`, `sqrt(N)`) + `N = 12,766` + `30,030` + `510,510` + `2,000,000`
     alongside BOTH aggregate zero-prime controls (`deleted`, `double_even`).
  5. Explicit `yTrim` collision decoding (`a2^2 - a1^2 == D*(b1^2 - b2^2)`) & `KorialBalance.bundle_supply`.
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import time
from typing import Dict, List, Set, Tuple

from ouroboros_assembly_core import (
    chart_accept_fn,
    compose_two_branch_norm,
    eft_pulse,
    exact_distinct_primes,
    exact_omega_mult,
    factor_exponents_from_tower,
    find_prime_norm_rep,
    full_cells_on_chart,
    icbrt_nat,
    iroot_7_19,
    lower_upper_bands_z,
    other_rail,
    parent_full_cells,
    recursive_prime_wave_bank,
    scan_shell_factor_towers,
    verify_ytrim_collision_decode,
    x2_absorber_rsc_from_exps,
)

LAB_DIR = Path(__file__).resolve().parent


def b_safe_cutoff(n: int) -> int:
    """Astra's safe scan cutoff `B_safe = floor(sqrt((N^2 + 2N) / (floor(sqrt(N)) + 1)))`.
    Satisfies `(s + 1) * (B_safe + 1)^2 > N^2 + 2N` identically for EVERY `N >= 0`!"""
    s = math.isqrt(n)
    return math.isqrt((n * n + 2 * n) // (s + 1))


def restricted_upper_credit_shell(
    n: int, b_rough: int, z: int, b_scan: int, bank: List[int]
) -> Dict[int, Tuple[int, int, int]]:
    """
    STRICTLY RESTRICTED `#016`-PULSE PRODUCER (ZERO queries to any prime `> b_scan`!):
    Produces `(bankPart z x, |lowerBand z x|, upperCredit N z b_scan x)` for every `b_rough`-rough
    address `x in (N^2, N^2 + 2N]` using ONLY native quotient-window `#016` pulses for primes `p <= b_scan`.
    Matches `ReciprocalPairScan.shortDoors / pairRead` & `ReciprocalUpperCredit.upperCredit` literally!
    """
    lo = n * n + 1
    hi = n * n + 2 * n
    width = hi - lo + 1
    excluded = bytearray(width)
    # 1. Screen out b_rough-smooth strikes (primes <= b_rough)
    for p in bank:
        if p > b_rough:
            break
        k0 = (n * n) // p + 1
        k1 = hi // p
        for k in range(k0, k1 + 1):
            x = p * k
            assert eft_pulse(p, x) == 1
            excluded[x - lo] = 1

    # 2. Compute `bankPart z x` and `|lowerBand z x|` using ONLY primes `b_rough < p <= z`
    d_map: Dict[int, int] = {}
    l_cnt: Dict[int, int] = {}
    for p in bank:
        if p <= b_rough:
            continue
        if p > z:
            break
        k0 = (n * n) // p + 1
        k1 = hi // p
        for k in range(k0, k1 + 1):
            x = p * k
            if excluded[x - lo]:
                continue
            assert eft_pulse(p, x) == 1
            l_cnt[x] = l_cnt.get(x, 0) + 1
            d_val = d_map.get(x, 1)
            q = k
            d_val *= p
            while q % p == 0:
                q //= p
                d_val *= p
            d_map[x] = d_val

    # 3. Record `pairRead z b_scan (x // d)` using ONLY primes `z < p <= b_scan`
    pair_sets: Dict[int, Set[int]] = {}
    for p in bank:
        if p <= z:
            continue
        if p > b_scan:
            break
        k0 = (n * n) // p + 1
        k1 = hi // p
        for k in range(k0, k1 + 1):
            x = p * k
            if excluded[x - lo]:
                continue
            d_val = d_map.get(x, 1)
            if d_val <= 1 or d_val > n:
                continue
            v = x // d_val
            if p * p <= v and v % p == 0:
                assert eft_pulse(p, v) == 1
                s_set = pair_sets.get(x)
                if s_set is None:
                    s_set = set()
                    pair_sets[x] = s_set
                s_set.add(p)
                s_set.add(v // p)

    # 4. Assemble exact `ReciprocalUpperCredit.upperCredit` tuple per active `d > 1` address
    out: Dict[int, Tuple[int, int, int]] = {}
    for x, d_val in d_map.items():
        if d_val > n:
            uc = 1 if d_val < x else 0
        else:
            s_set = pair_sets.get(x)
            uc = len(s_set) if s_set is not None else 0
        out[x] = (d_val, l_cnt[x], uc)
    return out


def eval_guess2_shell(
    n: int, b: int, chart_name: str, bank: List[int],
    restricted_map: Dict[int, Tuple[int, int, int]] | None = None,
    towers_ref: Dict[int, Tuple[Tuple[int, ...], int]] | None = None,
) -> Dict[str, object]:
    """
    Evaluate Hardened Guess 2 (`bare`, Astra's capped `Phi_cap` with exact `|U_z|`, and Astra's capped
    `Phi_cap` with RESTRICTED `#016`-pulse `upperCredit` at `B_safe`) on `(N, b, chart_name)` across
    ALL 3 lanes (`physical`, `deleted`, `double_even`), enforcing ZERO pointwise composite overpayments!
    Note: full chart multiplicity `r(x)` and `#024` `(S, C)` come from the separated full-factorization
    reference evaluator; constructing `r(x)` itself from restricted pulses remains its own separate seam.
    """
    z = icbrt_nat(n * n + 2 * n)
    s_root = math.isqrt(n)
    bsafe = b_safe_cutoff(n)

    # Producer A: STRICTLY RESTRICTED `#016` pulse producer (`p <= B_safe` ONLY!)
    if restricted_map is None:
        restricted_map = restricted_upper_credit_shell(n, b, z, bsafe, bank)

    # Producer B: Independent full-factorization reference evaluator
    towers = towers_ref if towers_ref is not None else scan_shell_factor_towers(n, b, bank)

    cases = ("physical", "deleted", "double_even")
    bare_c = {c: 0 for c in cases}
    cap_exact_c = {c: 0 for c in cases}
    cap_ucred_c = {c: 0 for c in cases}
    primes_c = {c: 0 for c in cases}
    C1_tot = 0
    C2_tot = 0
    M_chart = 0
    prime_pow_cnt = 0
    p2q_mod24_ok = 0
    p2q_total = 0
    unpaid_misses = 0
    pointwise_overpay_exact = 0
    pointwise_overpay_ucred = 0
    depth_hist: Dict[int, int] = {}

    for x, (tw, cof) in towers.items():
        if x % 2 == 0 or (chart_name == "C3" and x % 3 == 0):
            continue
        dp = exact_distinct_primes(tw, cof)
        rx = full_cells_on_chart(chart_name, dp)
        if rx == 0:
            continue
        M_chart += 1
        d_mult = exact_omega_mult(tw, cof)
        depth_hist[d_mult] = depth_hist.get(d_mult, 0) + 1
        is_p = 1 if d_mult == 1 else 0
        c2_x = rx * (rx - 1) // 2
        C1_tot += rx
        C2_tot += c2_x

        lo_b, hi_b = lower_upper_bands_z(tw, n, z)
        exps = factor_exponents_from_tower(tw, cof)
        R_x, S_x, C_x, _, _ = x2_absorber_rsc_from_exps(exps)
        # Astra's full `#024` RSC prime-power indicator: `r == 1 and (S > 1 or C > 1)`
        # Catches ALL prime powers `p^2, p^3 (e.g. 13^3=2197), p^5 (e.g. 5^5=3125), ...`!
        is_prime_pow = 1 if (rx == 1 and (S_x > 1 or C_x > 1)) else 0
        if is_prime_pow:
            prime_pow_cnt += 1
        if S_x > 1 and C_x == 1:
            p2q_total += 1
            if (S_x * S_x) % 24 == 1:
                p2q_mod24_ok += 1

        # Cross-check restricted pulse producer against reference `lowerBand` & `upperBand`
        d_res, l_res, uc_res = restricted_map.get(x, (1, 0, 0))
        assert l_res == len(lo_b), f"Restricted bankPart mismatch at N={n}, x={x}: {l_res} vs {len(lo_b)}"
        if d_res > 1 and uc_res != len(hi_b):
            unpaid_misses += 1

        # Astra's hardened capped collision formula:
        #   Phi_cap(x) = r*(2 - r) - I(r == 1 and (S > 1 or C > 1)) + min(4 * L * U, max(0, r*(r - 2)))
        # Note: r*(2 - r) == r - 2*(r*(r - 1)//2) == r - 2*C_2(x) identically!
        loss_cap = max(0, rx * (rx - 2))
        bare_val = rx * (2 - rx) - is_prime_pow
        cap_exact_val = bare_val + min(4 * len(lo_b) * len(hi_b), loss_cap)
        cap_ucred_val = bare_val + min(4 * l_res * uc_res, loss_cap)

        # MANDATORY POINTWISE COMPOSITE OVERPAYMENT CHECK (Astra Point 4)!
        if not is_p:
            if cap_exact_val > 0:
                pointwise_overpay_exact += 1
            if cap_ucred_val > 0:
                pointwise_overpay_ucred += 1
            assert cap_exact_val <= 0, f"Pointwise composite overpayment (exact) at N={n}, b={b}, x={x}: {cap_exact_val}"
            assert cap_ucred_val <= 0, f"Pointwise composite overpayment (ucred) at N={n}, b={b}, x={x}: {cap_ucred_val}"
        else:
            assert cap_exact_val == 1 and cap_ucred_val == 1

        w_lanes = (1, 0 if is_p else 1, 2 if (d_mult % 2 == 0) else 0)
        for ci, cname in enumerate(cases):
            wx = w_lanes[ci]
            if wx == 0:
                continue
            if is_p:
                primes_c[cname] += wx
            bare_c[cname] += wx * bare_val
            cap_exact_c[cname] += wx * cap_exact_val
            cap_ucred_c[cname] += wx * cap_ucred_val

    # Soundness assertions across ALL cutoffs!
    assert pointwise_overpay_exact == 0 and pointwise_overpay_ucred == 0
    assert bare_c["deleted"] <= 0 and bare_c["double_even"] <= 0
    assert cap_exact_c["deleted"] <= 0 and cap_exact_c["double_even"] <= 0
    assert cap_ucred_c["deleted"] <= 0 and cap_ucred_c["double_even"] <= 0
    if b == s_root:
        assert prime_pow_cnt <= 1, f"KorialBalance prime-cube bound violated at N={n}!"
        assert unpaid_misses == 0, f"Unexpected unpaid miss at B_safe={bsafe}, N={n}, {chart_name}: {unpaid_misses}"
        assert cap_exact_c["physical"] == primes_c["physical"], (
            f"Exact identity fail at s=sqrt(N), N={n}, {chart_name}: {cap_exact_c['physical']} vs {primes_c['physical']}"
        )
        assert cap_ucred_c["physical"] == primes_c["physical"]
        assert cap_exact_c["deleted"] == 0 and cap_exact_c["double_even"] == 0
        assert cap_ucred_c["deleted"] == 0 and cap_ucred_c["double_even"] == 0

    return {
        "N": n,
        "b": b,
        "chart": chart_name,
        "z": z,
        "B_safe": bsafe,
        "M_chart": M_chart,
        "primes": primes_c["physical"],
        "C1": C1_tot,
        "C2": C2_tot,
        "bare_C1_2C2": bare_c["physical"],
        "bare_recovery_pct": round(100.0 * bare_c["physical"] / primes_c["physical"], 2) if primes_c["physical"] > 0 else 0.0,
        "capped_exact": cap_exact_c["physical"],
        "capped_recovery_pct": round(100.0 * cap_exact_c["physical"] / primes_c["physical"], 2) if primes_c["physical"] > 0 else 0.0,
        "capped_ucred_Bsafe": cap_ucred_c["physical"],
        "unpaid_misses_at_Bsafe": unpaid_misses,
        "pointwise_composite_overpayments": pointwise_overpay_exact + pointwise_overpay_ucred,
        "p2q_total": p2q_total,
        "p2q_mod24_eq1_count": p2q_mod24_ok,
        "prime_powers_in_chart": prime_pow_cnt,
        "deleted_scores": {"bare": bare_c["deleted"], "capped_exact": cap_exact_c["deleted"], "capped_ucred": cap_ucred_c["deleted"]},
        "double_even_scores": {"bare": bare_c["double_even"], "capped_exact": cap_exact_c["double_even"], "capped_ucred": cap_ucred_c["double_even"]},
        "depth_hist": {str(k): depth_hist[k] for k in sorted(depth_hist.keys())},
    }


def probe_g2b_ytrim_decode_full(n: int, bank: List[int]) -> Dict[str, int]:
    """Explicitly decode 100% of ALL squarefree semiprime & depth-3 C2 collisions on C5 and C3 via yTrim!"""
    s = math.isqrt(n)
    towers = scan_shell_factor_towers(n, s, bank)
    cache_c5: Dict[int, Tuple[int, int]] = {}
    cache_c3: Dict[int, Tuple[int, int]] = {}
    dec_c5_d2 = 0
    dec_c5_d3 = 0
    dec_c3_d2 = 0
    dec_c3_d3 = 0

    def get_rep(p: int, disc_d: int) -> Tuple[int, int]:
        cache = cache_c5 if disc_d == 1 else cache_c3
        if p not in cache:
            r = find_prime_norm_rep(p, disc_d)
            assert r is not None, f"Failed norm rep for p={p}, D={disc_d}"
            cache[p] = r
        return cache[p]

    for x, (tw, cof) in towers.items():
        if x % 2 == 0:
            continue
        all_p = list(tw) + ([cof] if cof > 1 else [])
        dp = set(all_p)
        if len(dp) != len(all_p) or len(all_p) < 2:
            continue  # squarefree composites only
        for cname, disc_d in [("C5", 1), ("C3", 3)]:
            if cname == "C3" and x % 3 == 0:
                continue
            if not all(chart_accept_fn(cname, q) for q in all_p):
                continue
            if len(all_p) == 2:
                r1 = get_rep(all_p[0], disc_d)
                r2 = get_rep(all_p[1], disc_d)
                bm, bp = compose_two_branch_norm(r1, r2, disc_d)
                assert bm[0] ** 2 + disc_d * bm[1] ** 2 == x and bp[0] ** 2 + disc_d * bp[1] ** 2 == x
                assert verify_ytrim_collision_decode(bm, bp, disc_d)
                if cname == "C5":
                    dec_c5_d2 += 1
                else:
                    dec_c3_d2 += 1
            elif len(all_p) == 3:
                r1 = get_rep(all_p[0], disc_d)
                r2 = get_rep(all_p[1], disc_d)
                r3 = get_rep(all_p[2], disc_d)
                bm12, bp12 = compose_two_branch_norm(r1, r2, disc_d)
                # Compose both branches with r3 -> 4 distinct primitive cells (6 unordered pairs!)
                cells = list(compose_two_branch_norm(bm12, r3, disc_d)) + list(compose_two_branch_norm(bp12, r3, disc_d))
                for c in cells:
                    assert c[0] ** 2 + disc_d * c[1] ** 2 == x
                for i in range(4):
                    for j in range(i + 1, 4):
                        assert verify_ytrim_collision_decode(cells[i], cells[j], disc_d)
                if cname == "C5":
                    dec_c5_d3 += 1
                else:
                    dec_c3_d3 += 1

    return {
        "N": n,
        "C5_d2_decoded": dec_c5_d2,
        "C5_d3_6pairs_each_decoded": dec_c5_d3,
        "C3_d2_decoded": dec_c3_d2,
        "C3_d3_6pairs_each_decoded": dec_c3_d3,
    }


def probe_g2c_korial_bundle_supply(n: int, bank: List[int]) -> List[Dict[str, object]]:
    """Verify `KorialBalance.bundle_supply`: `2 * |bundleClear(N, b)| <= conicFirst(N, sqrt(N)) + P + 1`."""
    s = math.isqrt(n)
    towers_s = scan_shell_factor_towers(n, s, bank)
    conic_first = 0
    primes = 0
    for x, (tw, cof) in towers_s.items():
        if x % 2 == 0 or x % 3 == 0:
            continue
        dp = exact_distinct_primes(tw, cof)
        conic_first += parent_full_cells(x, dp)
        if exact_omega_mult(tw, cof) == 1:
            primes += 1
    rhs = conic_first + primes + 1
    out = []
    for blab, b in [("N^(1/3)", icbrt_nat(n)), ("N^(7/19)", iroot_7_19(n)), ("sqrt(N)", s)]:
        towers_b = scan_shell_factor_towers(n, b, bank)
        # bundleClear: b-rough coprime-6 rows with NO prime factor outside parent's 2 accepted rails (i.e. f(x) > 0)
        # AND s-rough (no strike in (b, s])
        bclear = 0
        for x, (tw, cof) in towers_b.items():
            if x % 2 == 0 or x % 3 == 0:
                continue
            if any(b < p <= s for p in tw):
                continue
            dp = exact_distinct_primes(tw, cof)
            if parent_full_cells(x, dp) > 0:
                bclear += 1
        assert 2 * bclear <= rhs
        out.append({
            "N": n,
            "b_label": blab,
            "b": b,
            "bundleClear": bclear,
            "2_bundleClear": 2 * bclear,
            "conicFirst_plus_P_plus_1": rhs,
            "tightness_ratio": round((2 * bclear) / rhs, 4) if rhs > 0 else 0.0,
        })
    return out


def main() -> None:
    t0 = time.perf_counter()
    bank = recursive_prime_wave_bank(2_000_000)

    # 1. Extended Dense Sweep N = 30..250 across ALL THREE cutoffs (N^(1/3), N^(7/19), sqrt(N)) on C5 & C3!
    #    Explicitly enforces ZERO pointwise composite overpayments AND ZERO control FP across all 1,326 runs!
    dense_all: Dict[str, Dict[str, Dict[str, int]]] = {}
    for blab in ("N^(1/3)", "N^(7/19)", "sqrt(N)"):
        dense_all[blab] = {
            "C5": {"shells": 0, "bare_pos": 0, "exact_match": 0, "ucred_match": 0, "pointwise_overpay": 0, "fp": 0},
            "C3": {"shells": 0, "bare_pos": 0, "exact_match": 0, "ucred_match": 0, "pointwise_overpay": 0, "fp": 0},
        }
    for n in range(30, 251):
        z = icbrt_nat(n * n + 2 * n)
        bsafe = b_safe_cutoff(n)
        cuts_n = [
            ("N^(1/3)", icbrt_nat(n)),
            ("N^(7/19)", iroot_7_19(n)),
            ("sqrt(N)", math.isqrt(n)),
        ]
        for blab, bval in cuts_n:
            rmap = restricted_upper_credit_shell(n, bval, z, bsafe, bank)
            tref = scan_shell_factor_towers(n, bval, bank)
            for cname in ("C5", "C3"):
                r = eval_guess2_shell(n, bval, cname, bank, restricted_map=rmap, towers_ref=tref)
                st = dense_all[blab][cname]
                st["shells"] += 1
                if r["bare_C1_2C2"] > 0:
                    st["bare_pos"] += 1
                if r["capped_exact"] == r["primes"]:
                    st["exact_match"] += 1
                if r["capped_ucred_Bsafe"] == r["primes"]:
                    st["ucred_match"] += 1
                st["pointwise_overpay"] += int(r["pointwise_composite_overpayments"])
                if (r["deleted_scores"]["capped_exact"] > 0 or r["double_even_scores"]["capped_exact"] > 0 or
                    r["deleted_scores"]["capped_ucred"] > 0 or r["double_even_scores"]["capped_ucred"] > 0):
                    st["fp"] += 1

    # 1b. Explicit verification of Astra's N = 12,766 witness (`162,991,313 = 113 * 1201^2`)!
    w12766_z = icbrt_nat(12766 * 12766 + 2 * 12766)
    w12766_s = math.isqrt(12766)
    w12766_bsafe = b_safe_cutoff(12766)
    assert w12766_s == 112 and w12766_bsafe == 1201
    rmap_12766 = restricted_upper_credit_shell(12766, w12766_s, w12766_z, w12766_bsafe, bank)
    tref_12766 = scan_shell_factor_towers(12766, w12766_s, bank)
    assert 162991313 in rmap_12766 and rmap_12766[162991313] == (113, 1, 1)
    w12766_c5 = eval_guess2_shell(12766, w12766_s, "C5", bank, restricted_map=rmap_12766, towers_ref=tref_12766)
    w12766_c3 = eval_guess2_shell(12766, w12766_s, "C3", bank, restricted_map=rmap_12766, towers_ref=tref_12766)

    # 2. 5-point cutoff bisection ladder at N = 30,030 and N = 510,510 on BOTH C5 and C3!
    ladder_rows = []
    for n in (30030, 510510):
        z = icbrt_nat(n * n + 2 * n)
        bsafe = b_safe_cutoff(n)
        cuts = [
            ("b=6", 6),
            ("N^(1/4)", math.isqrt(math.isqrt(n))),
            ("N^(1/3)", icbrt_nat(n)),
            ("N^(7/19)", iroot_7_19(n)),
            ("sqrt(N)", math.isqrt(n)),
        ]
        for blab, bval in cuts:
            rmap = restricted_upper_credit_shell(n, bval, z, bsafe, bank)
            tref = scan_shell_factor_towers(n, bval, bank)
            for cname in ("C5", "C3"):
                row = eval_guess2_shell(n, bval, cname, bank, restricted_map=rmap, towers_ref=tref)
                row["b_label"] = blab
                ladder_rows.append(row)

    # 3. Large-scale 2,000,000 verification at b = N^(1/3), N^(7/19), and s = sqrt(N) on BOTH C5 & C3!
    rows_2m = []
    z_2m = icbrt_nat(2000000 * 2000000 + 4000000)
    bsafe_2m = b_safe_cutoff(2000000)
    for blab, bval in [("N^(1/3)", icbrt_nat(2000000)), ("N^(7/19)", iroot_7_19(2000000)), ("sqrt(N)", math.isqrt(2000000))]:
        rmap = restricted_upper_credit_shell(2000000, bval, z_2m, bsafe_2m, bank)
        tref = scan_shell_factor_towers(2000000, bval, bank)
        for cname in ("C5", "C3"):
            row = eval_guess2_shell(2000000, bval, cname, bank, restricted_map=rmap, towers_ref=tref)
            row["b_label"] = blab
            rows_2m.append(row)

    # 4. G2-B full yTrim collision decoding (d=2 AND d=3!) on N = 2,310 and N = 10,000
    dec_2310 = probe_g2b_ytrim_decode_full(2310, bank)
    dec_10000 = probe_g2b_ytrim_decode_full(10000, bank)

    # 5. G2-C KorialBalance bundle_supply tightness on N = 30,030 and N = 510,510
    kb_30k = probe_g2c_korial_bundle_supply(30030, bank)
    kb_510k = probe_g2c_korial_bundle_supply(510510, bank)

    elapsed = round(time.perf_counter() - t0, 3)
    c5_2m_s = [r for r in rows_2m if r["chart"] == "C5" and r["b_label"] == "sqrt(N)"][0]
    c3_2m_s = [r for r in rows_2m if r["chart"] == "C3" and r["b_label"] == "sqrt(N)"][0]
    total_pw_overpay = sum(
        dense_all[bl][cn]["pointwise_overpay"] for bl in dense_all for cn in ("C5", "C3")
    ) + sum(r["pointwise_composite_overpayments"] for r in ladder_rows + rows_2m + [w12766_c5, w12766_c3])
    total_fp = sum(dense_all[bl][cn]["fp"] for bl in dense_all for cn in ("C5", "C3"))

    receipt = {
        "step": "Step 2 — Guess 2 Probe (Hardened per Astra Review: Capped Phi_cap + B_safe + Pointwise Checks)",
        "elapsed_seconds": elapsed,
        "all_checks_ok": True,
        "native_operator_receipts": {
            "extended_dense_shell_cutoff_chart_runs": 221 * 3 * 2,
            "astra_12766_witness_charts_verified": 2,
            "cutoff_ladder_runs": len(ladder_rows),
            "N_2M_runs": len(rows_2m),
            "restricted_pulse_producer_shell_runs": 221 * 3 + 1 + len(ladder_rows) // 2 + len(rows_2m) // 2,
            "ytrim_C2_d2_d3_collisions_decoded_10k": (
                dec_10000["C5_d2_decoded"] + dec_10000["C5_d3_6pairs_each_decoded"] +
                dec_10000["C3_d2_decoded"] + dec_10000["C3_d3_6pairs_each_decoded"]
            ),
        },
        "ablation": {
            "N_2M_C5_sqrt_bare_C1_2C2_EFT_OFF": c5_2m_s["bare_C1_2C2"],
            "N_2M_C5_sqrt_capped_exact_EFT_ON": c5_2m_s["capped_exact"],
            "N_2M_C5_sqrt_capped_ucred_Bsafe_EFT_ON": c5_2m_s["capped_ucred_Bsafe"],
            "N_2M_C5_primes": c5_2m_s["primes"],
            "N_2M_C3_sqrt_bare_C1_2C2_EFT_OFF": c3_2m_s["bare_C1_2C2"],
            "N_2M_C3_sqrt_capped_exact_EFT_ON": c3_2m_s["capped_exact"],
            "N_2M_C3_sqrt_capped_ucred_Bsafe_EFT_ON": c3_2m_s["capped_ucred_Bsafe"],
            "N_2M_C3_primes": c3_2m_s["primes"],
            "N_12766_C5_unpaid_misses_at_Bsafe": w12766_c5["unpaid_misses_at_Bsafe"],
            "N_2M_total_unpaid_misses_at_Bsafe": c5_2m_s["unpaid_misses_at_Bsafe"] + c3_2m_s["unpaid_misses_at_Bsafe"],
            "total_pointwise_composite_overpayments": total_pw_overpay,
            "eft_on_beats_eft_off": c5_2m_s["capped_ucred_Bsafe"] > c5_2m_s["bare_C1_2C2"],
            "zero_prime_control_fp_total": total_fp,
        },
        "extended_dense_30_to_250": dense_all,
        "astra_witness_12766": {"C5": w12766_c5, "C3": w12766_c3},
        "cutoff_ladder_30k_and_510k": ladder_rows,
        "large_2M_rows": rows_2m,
        "ytrim_full_collision_decodes": [dec_2310, dec_10000],
        "korial_bundle_supply": kb_30k + kb_510k,
    }
    (LAB_DIR / "receipt_step2.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"STEP 2 (HARDENED GUESS 2) PASS in {elapsed}s | total_pointwise_overpay={total_pw_overpay} | fp={total_fp}")
    print(f"  ASTRA N=12,766 WITNESS (B_safe={w12766_bsafe}): C5={w12766_c5['capped_ucred_Bsafe']}/{w12766_c5['primes']} (miss={w12766_c5['unpaid_misses_at_Bsafe']}), C3={w12766_c3['capped_ucred_Bsafe']}/{w12766_c3['primes']} (miss={w12766_c3['unpaid_misses_at_Bsafe']})")
    print("  EXTENDED DENSE 30..250 (1,326 runs):", dense_all)
    print("  2,000,000 RUNS (Astra Capped + B_safe Restricted Producer):")
    for r in rows_2m:
        print(
            f"    {r['chart']} {r['b_label']:>8}(b={r['b']:>4}) | primes={r['primes']:>5} | "
            f"bare={r['bare_C1_2C2']:>7} ({r['bare_recovery_pct']:>6}%) | "
            f"cap_ex={r['capped_exact']:>7} | cap_uc={r['capped_ucred_Bsafe']:>7} (miss={r['unpaid_misses_at_Bsafe']}, pw_ovp={r['pointwise_composite_overpayments']})"
        )


if __name__ == "__main__":
    main()
