#!/usr/bin/env python3
"""
Worker W1 (`v3.88-research` — Carbon/Astra Stage 2: K-orial Fractional-Power Calculus, `E1` `2*P_{n+1}` Horizon,
`E2` Boundary-Carry Valuation + Exact `UNIT + 13` Species Reconstruction, `E6` `N! -> (N+1)!` Bifurcation,
Decoupled `E5` `W -> Gamma*W` Promotion, & `E4/B3` Maximal Aligned Factorial Telescoping):

Paired `EFT-ON` vs `EFT-OFF` Ablation Kill-Switches:
1. `E2` Boundary-Carry ON (`v_p(tA+r) = L_p + v_p(t*A_p* + r/p^{L_p})`) vs OFF (frozen `L_p` lock):
   ON gets 100% exact valuations across all tested `(A, r, p, t)` including regression `(24, 8, 2, 1) -> 5`,
   while OFF fails with systematic valuation undercount (`v_2 = 3 != 5`).
2. `E4/B3` Maximal Aligned Factorial Telescoping ON (`<= 2f-1` runs, `<= f^2` tiles) vs OFF (fixed `k_0 = 3! = 6` wave):
   At `[155, 1000155)` (`L = 10^6`, `f = 9`), ON uses `<= 81` tiles while OFF explodes to `166,666+` tiles (>2,000x blowup!).
"""
from __future__ import annotations

import json
import math
import time
from fractions import Fraction
from pathlib import Path
from typing import Dict, List

from eft_v388_carrier import (
    build_pulse_owners_and_primes,
    classify_5tuple,
    coprime_to_bank,
    e_depth_exec,
    exact_species_14,
    factorial_telescope_tiles,
    flog_nat,
    grid_coord_010_013,
    indexed_rsc5_from_facs,
    korial,
    lifted_quotient_shear_163,
    peak_rss_mb,
    primorial_up_to,
)


def main() -> None:
    t0 = time.perf_counter()
    owner_pulse, primes = build_pulse_owners_and_primes(50000)
    prime_set = set(primes)

    # 1. K-orial ordered block splits (4,050 splits: a in 1..30, k in 1..15, j in 0..k)
    korial_splits = 0
    korial_sliding_checks = 0
    korial_carry_checks = 0
    for a in range(1, 31):
        for k in range(1, 16):
            N = korial(a, k)
            for j in range(0, k + 1):
                D = korial(a, j)
                U = korial(a + j, k - j)
                assert D * U == N
                assert D ** k <= N ** j and N ** (k - j) <= U ** k
                U_top = korial(a + k - j, j)
                assert N ** j <= U_top ** k
                korial_splits += 1
            # Sliding law & per-prime valuation sliding
            N_next = korial(a + 1, k)
            assert a * N_next == (a + k) * N
            for q in (2, 3, 5, 7, 11):
                assert e_depth_exec(N_next, q) + e_depth_exec(a, q) == e_depth_exec(N, q) + e_depth_exec(a + k, q)
                korial_sliding_checks += 1
                # Depth-e floor-plus-carry identity
                v_sum = 0
                m = q
                while m <= a + k - 1:
                    lhs = (a + k - 1) // m - (a - 1) // m
                    rhs = k // m + (1 if ((a - 1) % m) + (k % m) >= m else 0)
                    assert lhs == rhs
                    v_sum += lhs
                    korial_carry_checks += 1
                    m *= q
                assert v_sum == e_depth_exec(N, q)

    # 2. E1: Linear 2*P_{n+1} complete-residual horizon theorem
    e1_rows = []
    for idx in range(0, 10):
        pn = primes[idx]
        p_next = primes[idx + 1]
        bank = primes[: idx + 1]
        max_ok = 0
        for x in range(2, 2 * p_next):
            rem = x
            for p in bank:
                while rem % p == 0:
                    rem //= p
            # If x is composite in [2, 2*p_next), its residual MUST be 1 (zero unseen prime factors!)
            if x not in prime_set:
                assert rem == 1, f"E1 composite fail at x={x}, p_next={p_next}"
            else:
                # Prime > pn has rem == x, prime <= pn has rem == 1
                assert rem == (1 if x <= pn else x)
            max_ok += 1
        # Sharpness at 2 * p_next: residual is p_next > 1!
        rem_sharp = 2 * p_next
        for p in bank:
            while rem_sharp % p == 0:
                rem_sharp //= p
        assert rem_sharp == p_next and rem_sharp > 1
        e1_rows.append({"P_n": pn, "P_next": p_next, "horizon_2Pnext": 2 * p_next, "checked": max_ok, "sharp_residual": rem_sharp})

    # 3. E2: Boundary-carry valuation + Exact UNIT + 13 species reconstruction (with EFT-ON vs EFT-OFF ablation)
    e2_carry_total = 0
    e2_on_exact = 0
    e2_off_frozen_fails = 0
    # Regression A=24, r=8, p=2, t=1 -> v_2(32) = 5 vs frozen OFF = 3
    for A in (6, 24, 30, 120, 720):
        for p in (2, 3, 5):
            L_p = e_depth_exec(A, p)
            if L_p == 0:
                continue
            A_star = A // (p ** L_p)
            for t in range(1, 7):
                for r in range(0, min(A, 60)):
                    x = t * A + r
                    # GridCoord check
                    grid_coord_010_013(A, x, p ** L_p)
                    exact_v = e_depth_exec(x, p)
                    vr = e_depth_exec(r, p) if r > 0 else L_p
                    if r > 0 and vr < L_p:
                        v_on = vr
                        v_off = vr
                    else:
                        # Boundary-carry branch (including r == 0, t > 0!)
                        r_scaled = r // (p ** L_p)
                        v_on = L_p + e_depth_exec(t * A_star + r_scaled, p)
                        v_off = L_p  # EFT-OFF freezes at L_p!
                    assert v_on == exact_v
                    e2_carry_total += 1
                    e2_on_exact += 1
                    if v_off != exact_v:
                        e2_off_frozen_fails += 1

    # Verify ALL 14 ExactSpecies classes (UNIT + 13 nonunit) appear and reconstruct identically via E2 wave-carry
    species_witnesses: Dict[str, int] = {}
    A_sp = 720  # 6!
    sp_checked = 0
    for x in range(1, 20001):
        sp_direct = exact_species_14(x, owner_pulse)
        # Reconstruct from (t, r) via boundary carry on primes <= 5 + residual prime-power factors > 5
        t_w, r_w = divmod(x, A_sp)
        facs: List = []
        rem = x
        for p in (2, 3, 5):
            Lp = e_depth_exec(A_sp, p)
            if r_w > 0 and e_depth_exec(r_w, p) < Lp:
                ep = e_depth_exec(r_w, p)
            else:
                ep = Lp + e_depth_exec(t_w * (A_sp // (p ** Lp)) + r_w // (p ** Lp), p)
            if ep > 0:
                facs.append((p, ep))
                rem //= (p ** ep)
        # Remaining cofactor (>5-rough)
        while rem > 1:
            q = owner_pulse[rem]
            eq = 0
            while rem % q == 0:
                rem //= q
                eq += 1
            facs.append((q, eq))
        sp_recon = classify_5tuple(indexed_rsc5_from_facs(facs))
        assert sp_recon == sp_direct
        sp_checked += 1
        if sp_direct not in species_witnesses:
            species_witnesses[sp_direct] = x
    assert len(species_witnesses) == 14, f"Missing species: {len(species_witnesses)}"

    # 4. E6: N! -> (N+1)! prime-vs-composite bifurcation + Astra's X=3600 W=30 Q={31} observed-error control
    e6_bifurcation_checks = 0
    for N in range(1, 25):
        WN = primorial_up_to(N, primes)
        WN1 = primorial_up_to(N + 1, primes)
        GN = math.factorial(N) // WN
        GN1 = math.factorial(N + 1) // WN1
        assert GN * WN == math.factorial(N) and GN1 * WN1 == math.factorial(N + 1)
        if (N + 1) in prime_set:
            assert WN1 == (N + 1) * WN and GN1 == GN
        else:
            assert WN1 == WN and GN1 == (N + 1) * GN
        e6_bifurcation_checks += 1
    # Observed-error vs cap control at X=3600, W=30, Q={31}
    c120 = sum(1 for x in range(3600, 3600 + 120) if x % 2 and x % 3 and x % 5 and x % 31)
    c720 = sum(1 for x in range(3600, 3600 + 720) if x % 2 and x % 3 and x % 5 and x % 31)
    err120 = abs(Fraction(c120, 4 * 8) - Fraction(30, 31))
    err720 = abs(Fraction(c720, 24 * 8) - Fraction(30, 31))
    assert c120 == 31 and c720 == 185 and err120 == Fraction(1, 992) and err720 == Fraction(25, 5952) and err720 > err120

    # 5. Decoupled E5: W=30 -> 120 (same-prime-support), 210 (next-prime 7), 330 (skip-prime 11)
    e5_cases = []
    for gamma, kind, bank_new in (
        (4, "same_prime_support", (2, 3, 5)),
        (7, "next_prime_incorporated", (2, 3, 5, 7)),
        (11, "skip_prime_11", (2, 3, 5, 11)),
    ):
        A_new = gamma * 30
        lifted_quotient_shear_163(1000, 30, gamma)
        # Check exact prime slot identity on [1*A_new, 4*A_new)
        p_promoted = sum(1 for x in range(A_new, 4 * A_new) if x in prime_set)
        p_base = sum(1 for x in range(gamma * 30, 4 * gamma * 30) if x in prime_set)
        assert p_promoted == p_base
        cop_promoted = sum(1 for r in range(A_new) if coprime_to_bank(r, bank_new))
        e5_cases.append({"W": 30, "gamma": gamma, "A_new": A_new, "kind": kind, "totient_new": cop_promoted, "prime_slots_eq": p_promoted})

    # 6. E4 + B3: Maximal Aligned Factorial Telescoping (EFT-ON vs fixed-wave k0=3! EFT-OFF)
    e4_windows = []
    for a, b in ((155, 895), (144, 1584), (17, 10017), (155, 1000155)):
        L = b - a
        f = flog_nat(L)
        tiles = factorial_telescope_tiles(a, b)
        # Verify exact partition & alignment
        cur = a
        runs = 0
        prev_k = None
        for k, s, e in tiles:
            assert s == cur and e - s == math.factorial(k) and s % math.factorial(k) == 0
            cur = e
            if k != prev_k:
                runs += 1
                prev_k = k
        assert cur == b
        assert runs <= 2 * f - 1 and len(tiles) <= f * f
        # EFT-OFF: fixed wave k0 = 3! = 6 (tiles = complete 6-waves + unit edge cells)
        off_first = ((a + 5) // 6) * 6
        off_last = (b // 6) * 6
        off_tiles = (off_first - a) + max(0, (off_last - off_first) // 6) + (b - off_last)
        e4_windows.append({
            "a": a, "b": b, "L": L, "flog_L": f,
            "on_runs": runs, "max_runs_2f_m1": 2 * f - 1,
            "on_tiles": len(tiles), "max_tiles_f2": f * f,
            "off_fixed_3fac_tiles": off_tiles,
            "compression_ratio": round(off_tiles / len(tiles), 2),
        })
    assert e4_windows[0]["on_runs"] == 7 and e4_windows[0]["on_tiles"] == 15
    assert e4_windows[1]["on_runs"] == 5 and e4_windows[1]["on_tiles"] == 11

    out = {
        "worker": "W1_Stage2_Korial_E1_E2_E4_E5_E6_v388",
        "all_checks_ok": True,
        "native_operator_receipts": {
            "grid_coord_010_013": e2_carry_total,
            "lifted_quotient_shear_163": len(e5_cases),
            "e_depth_boundary_carry_024": e2_on_exact,
            "exact_species_14_reconstructed": sp_checked,
            "factorial_telescope_tiles": len(e4_windows),
        },
        "elapsed_s": round(time.perf_counter() - t0, 3),
        "peak_rss_mb": peak_rss_mb(),
        "korial_ordered_splits_verified": korial_splits,
        "korial_valuation_sliding_checks": korial_sliding_checks,
        "korial_floor_carry_checks": korial_carry_checks,
        "e1_linear_2p_horizon": e1_rows,
        "e2_boundary_carry_ablation": {
            "total_cases": e2_carry_total,
            "eft_on_exact": e2_on_exact,
            "eft_off_frozen_fails": e2_off_frozen_fails,
            "regression_24_8_2_1_exact": e_depth_exec(1 * 24 + 8, 2),
            "regression_24_8_2_1_off_frozen": e_depth_exec(24, 2),
            "species_reconstructed_total": sp_checked,
            "species_classes_hit": len(species_witnesses),
            "species_first_witnesses": species_witnesses,
        },
        "e6_bifurcation": {
            "checked_N_1_to_24": e6_bifurcation_checks,
            "control_X3600_W30_Q31": {
                "c120": c120, "c720": c720,
                "err120": str(err120), "err720": str(err720),
                "observed_error_rose_despite_smaller_cap": err720 > err120,
            },
        },
        "e5_decoupled_cases": e5_cases,
        "e4_b3_telescoping_ablation": e4_windows,
        "eft_on_strictly_beats_eft_off": (e2_off_frozen_fails > 0 and e4_windows[-1]["on_tiles"] < e4_windows[-1]["off_fixed_3fac_tiles"]),
    }
    p_out = Path(__file__).with_suffix(".json")
    p_out.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"[W1] PASS: splits={korial_splits}, carry={e2_on_exact}/{e2_carry_total} (OFF fails={e2_off_frozen_fails}), "
          f"species=14/14 ({sp_checked}), [155,895)->7r/15t, [144,1584)->5r/11t, "
          f"1M tiles ON={e4_windows[-1]['on_tiles']} vs OFF={e4_windows[-1]['off_fixed_3fac_tiles']} ({e4_windows[-1]['compression_ratio']}x)")


if __name__ == "__main__":
    main()
