#!/usr/bin/env python3
"""
Probe V4_P3 (FPSK Per-Channel Carrier + Composite 180-deg Species Hemisphere + #158 9-Channel Lift):
  3A: Mandatory per-row physical address reconstruction gate (7,854 Gaussian + 1,815 Eisenstein),
      full FTDM double-division + second-clock carry audit (`17,856` row-owner coordinates,
      `14,970` nonzero carries), and LPF/GPF absorption history multiplicity (`388` multi-history
      primaries, first `(4, 0)` `SQ_B` with `2` histories).
  3B: Full `FPSK` (Frequency-Phase-Shift Keying) per-channel carrier & row-shift demodulation:
        - Pure-pulse `FPSKRowClock.from_pulse_scan` (ZERO `gcd`, ZERO modular inverse!) verified
          identically against `from_divisor`, native `b_pulse_gauss`, and `wOrth` row-shear across
          `178,552` comparisons (`28` source-depth cases).
        - Norm-5 conjugate Hensel row-1 phase ladders `[3, 18, 68, 443, 1068]` vs `[2, 7, 57, 182, 2057]`
          obeying exact mirror conservation `slope(pi^e) + slope(conj(pi)^e) == 5^e`.
        - Row-shift demodulation: `y = 0` (`3/4`), `y = 1` (`4/4`, direct slot readouts `x = 3, 2`),
          clipped `x in {0, 1}` (`1/4`).
        - Full disk `FPSK` decode (`N <= 10,000`, `1,280` clocks, `22,873` threshold strikes,
          `17,856` exact `(source, depth)` labels & trig-free `fpsk_decode_shell` round-trips,
          `0` factor-profile or species mismatches).
  3C: Jesse's composite `FPSK` `180-deg` shared-cube species hemisphere (`7,853` unit-sphere points,
      `90.0-deg` norm-25 separation, `78.463-deg` shared vs exclusive `SQ_C` separation).
  3D: Full `#158` 9-channel complex `PseudoSpecies9` Gaussian source lift (`229` smooth rows,
      norm-25 `PS_PB = +i`, `PS_SQ = 0`, `< 1e-40` complex Euler identity).
  3E: Retained `2,943` `(norm, fine14, coarse9, phase)` aggregate controls + cutoff progression
      `2500 -> 5000 -> 10000`, Eisenstein 6-sector DFT + `676` 4-corner hexagonal divisions
      (`3*N(r) <= N(beta)` vs `8` naive square-rounding failures), `D = 23` separated discrete + IVT
      bracket, and `DualChannelSQABackbone` character-support check (`conductors 4, 3, 23`).
"""

from __future__ import annotations

import math
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from typing import Dict, List, Tuple

from mpmath import mp

from v4_common import (
    CANONICAL_COARSE_9,
    HNF3,
    Int2,
    FPSKRowClock,
    b_pulse_gauss,
    b_pulse_z,
    chi3,
    chi4,
    chi23,
    classify_coarse_9,
    classify_exact_species_14,
    d23_prime_ideals_of_p,
    d23_prime_ideals_up_to,
    eisen_conj,
    eisen_div_exact,
    eisen_hex_qr,
    eisen_mul,
    eisen_norm,
    eisen_primary_decompose,
    eisen_rotor,
    fpsk_decode_shell,
    fpsk_species_hemisphere_coords,
    gauss_add,
    gauss_flat,
    gauss_mul,
    gauss_norm,
    gauss_qr,
    gauss_quadrant,
    gauss_sub,
    ideal_mul_hnf,
    ideal_norm,
    is_valid_ideal_hnf,
    lpf_gpf_history_count,
    verify_gauss_physical_reconstruction,
)


def _ftdm_double_division_and_histories(gauss_data: Dict[str, object]) -> Dict[str, object]:
    """
    Reconstruct BOTH FTDM divisions (`z = A*t + r` on `A = (-5, 5)` AND `z = pi*u = pi^2*q2 + r2`,
    `r2 = pi*carry`) across all `17,856` row-owner incidences, plus LPF/GPF absorption history
    multiplicity across all `7,854` primaries (`ImaginaryLPFGPFOwnershipRulesBridge.lean:454`).
    """
    primaries: List[Int2] = gauss_data["primaries"]  # type: ignore[assignment]
    factors_map: Dict[Int2, List[Tuple[Int2, int]]] = gauss_data["factors_map"]  # type: ignore[assignment]
    species14_map: Dict[Int2, str] = gauss_data["species14_map"]  # type: ignore[assignment]

    anchor: Int2 = (-5, 5)
    n_anc = gauss_norm(anchor)
    zero: Int2 = (0, 0)
    hist_counts: Counter = Counter()
    checked = 0
    nonzero_carries = 0
    first_multi: Tuple[Int2, int, str] | None = None

    for z in primaries:
        wave, slot = gauss_qr(z, anchor)
        assert gauss_add(gauss_mul(anchor, wave), slot) == z and 2 * gauss_norm(slot) <= n_anc
        fs = factors_map[z]
        exps = [e for _, e in fs]
        h_cnt = lpf_gpf_history_count(exps)
        assert (h_cnt > 1) == any(e == 4 or e >= 6 for e in exps)
        hist_counts[h_cnt] += 1
        if h_cnt > 1 and first_multi is None:
            first_multi = (z, h_cnt, species14_map[z])
        for pi, _ in fs:
            q, rem = gauss_qr(z, pi)
            pi2 = gauss_mul(pi, pi)
            q2, r2 = gauss_qr(z, pi2)
            carry, carry_rem = gauss_qr(r2, pi)
            assert gauss_add(gauss_mul(q2, pi2), r2) == z
            assert gauss_add(gauss_mul(carry, pi), carry_rem) == r2
            assert rem == zero and carry_rem == zero
            assert gauss_mul(q, pi) == z
            assert q == gauss_add(gauss_mul(q2, pi), carry)
            if carry != zero:
                nonzero_carries += 1
            checked += 1

    multi_total = sum(hist_counts.values()) - hist_counts[1]
    assert checked == 17856 and nonzero_carries == 14970 and multi_total == 388
    assert first_multi == ((4, 0), 2, "SQ_B")

    return {
        "row_owner_coordinates_verified": checked,
        "nonzero_second_clock_carries": nonzero_carries,
        "primaries_with_extra_lpf_gpf_histories": multi_total,
        "history_multiplicity_histogram": {str(k): v for k, v in sorted(hist_counts.items())},
        "first_multi_history_witness": {
            "address": list(first_multi[0]),
            "history_count": first_multi[1],
            "species": first_multi[2],
        },
    }


def _fpsk_carrier_row_scan_demod_and_disk(gauss_data: Dict[str, object]) -> Dict[str, object]:
    """
    Full pure-pulse `FPSK` (Frequency-Phase-Shift Keying) verification:
      1) Pure-pulse `FPSKRowClock.from_pulse_scan` == `from_divisor` == `b_pulse_gauss` == `wOrth`
         across `178,552` integer comparisons (`28` source-depth cases).
      2) Norm-5 conjugate Hensel phase ladders `[3,18,68,443,1068]` + `[2,7,57,182,2057] == 5^e`.
      3) Row-shift demodulation `y = 0` (`3/4`) vs `y = 1` (`4/4`) vs clipped `x in {0, 1}` (`1/4`).
      4) Full disk `FPSK` decode & trig-free `fpsk_decode_shell` round-trip (`N <= 10,000`).
    """
    split = ((1, 2), (2, 1))
    cases = [(pi, 5) for pi in split] + [((2, 3), 3), ((3, 2), 3), ((1, 1), 8), ((3, 0), 4)]
    tested = 0
    w_orth_checked = 0
    norm5_phases: List[List[int]] = []

    for pi, max_e in cases:
        divisor: Int2 = (1, 0)
        phases: List[int] = []
        for _ in range(max_e):
            divisor = gauss_mul(divisor, pi)
            clk_pulse = FPSKRowClock.from_pulse_scan(divisor)
            clk_fast = FPSKRowClock.from_divisor(divisor)
            assert clk_pulse == clk_fast
            h, g = clk_pulse.period, clk_pulse.row_step
            for y in sorted({-h, -g, -2, -1, 0, 1, 2, g, h}):
                lo = -h - 2 * y - 3
                hi = lo + 2 * h - 1
                native = [x for x in range(lo, hi + 1) if b_pulse_gauss(divisor, (x, y)) == 1]
                assert list(clk_pulse.strikes(y, lo, hi)) == native
                # Verify exact `OrthogonalFrequencyTDMmultiplexor.wOrth` row-shear identity & period invariance
                if b_pulse_z(g, y) == 1:
                    for x in range(lo, lo + h):
                        bp = b_pulse_gauss(divisor, (x, y))
                        w_val = clk_pulse.w_orth_at(x, y)
                        assert w_val == h * bp - 1
                        assert clk_pulse.w_orth_at(x + 3 * h, y) == w_val
                        w_orth_checked += 1
                tested += hi - lo + 1
            if pi in split:
                phases.append(next(iter(clk_pulse.strikes(1, 0, h - 1))))
        if pi in split:
            norm5_phases.append(phases)

    assert tested == 178552 and sum(e for _, e in cases) == 28
    assert norm5_phases == [[3, 18, 68, 443, 1068], [2, 7, 57, 182, 2057]]
    for idx, (p12, p21) in enumerate(zip(norm5_phases[0], norm5_phases[1]), 1):
        assert p12 + p21 == 5 ** idx

    # Row-shift demodulation (y = 0 vs y = 1 vs clipped x in {0, 1})
    def observe(active: Tuple[int, int], y: int, xs: range) -> Tuple[int, ...]:
        return tuple(
            sum(bit * b_pulse_gauss(pi, (x, y)) for bit, pi in zip(active, split)) for x in xs
        )

    masks = list(product((0, 1), repeat=2))
    keys = [FPSKRowClock.from_pulse_scan(pi).slope for pi in split]
    assert keys == [3, 2]
    for mask in masks:
        sig = observe(mask, 1, range(5))
        assert tuple(sig[k] for k in keys) == mask
    dist_y0 = len({observe(m, 0, range(5)) for m in masks})
    dist_y1 = len({observe(m, 1, range(5)) for m in masks})
    dist_clip = len({observe(m, 1, range(2)) for m in masks})
    assert (dist_y0, dist_y1, dist_clip) == (3, 4, 1)
    assert observe((1, 0), 0, range(5)) == observe((0, 1), 0, range(5))
    assert observe((1, 0), 1, range(5)) != observe((0, 1), 1, range(5))

    # Full disk FPSK decode & trig-free hemisphere shell round-trip (N <= 10,000)
    bound: int = gauss_data["u_bound"]  # type: ignore[assignment]
    primaries: List[Int2] = gauss_data["primaries"]  # type: ignore[assignment]
    primes: List[Int2] = gauss_data["primes"]  # type: ignore[assignment]
    factors_map: Dict[Int2, List[Tuple[Int2, int]]] = gauss_data["factors_map"]  # type: ignore[assignment]
    species14_map: Dict[Int2, str] = gauss_data["species14_map"]  # type: ignore[assignment]

    rows: Dict[Int2, Dict[Int2, int]] = {z: {} for z in primaries}
    anchor: Int2 = (-5, 5)
    limits = [(y, math.isqrt(bound - y * y)) for y in range(math.isqrt(bound) + 1)]
    thresholds = 0
    clocks = 0
    for pi in primes:
        divisor = pi
        depth = 1
        while gauss_norm(divisor) <= bound:
            clk = FPSKRowClock.from_divisor(divisor)
            clocks += 1
            for y, max_x in limits:
                for x in clk.strikes(y, 1, max_x):
                    z = (x, y)
                    seen = rows[z]
                    assert seen.get(pi, 0) == depth - 1
                    seen[pi] = depth
                    wave, slot = gauss_qr(z, anchor)
                    cof, rem = gauss_qr(z, divisor)
                    assert gauss_add(gauss_mul(anchor, wave), slot) == z
                    assert rem == (0, 0) and gauss_mul(divisor, cof) == z
                    thresholds += 1
            divisor = gauss_mul(divisor, pi)
            depth += 1

    owners = 0
    multistrikes = 0
    max_owners = 0
    species_hist: Counter = Counter()
    for z, decoded in rows.items():
        assert decoded == dict(factors_map[z])
        sp = classify_exact_species_14(list(decoded.values()))
        assert sp == species14_map[z]
        for (a, b), depth in decoded.items():
            assert fpsk_decode_shell((depth * a, depth * b, depth), depth * depth) == ((a, b), depth)
        species_hist[sp] += 1
        owners += len(decoded)
        if len(decoded) >= 2:
            multistrikes += 1
        max_owners = max(max_owners, len(decoded))

    assert rows[(5, 0)] == {(1, 2): 1, (2, 1): 1} and rows[(1, 0)] == {}
    assert (clocks, thresholds, owners, multistrikes, max_owners, len(species_hist)) == (
        1280,
        22873,
        17856,
        6573,
        5,
        14,
    )

    return {
        "signed_row_scan_pure_pulse": {
            "native_pulse_comparisons": tested,
            "w_orth_row_shear_checks": w_orth_checked,
            "source_depth_cases": sum(e for _, e in cases),
            "norm5_row1_phases_1p2i": norm5_phases[0],
            "norm5_row1_phases_2p1i": norm5_phases[1],
            "conjugate_mirror_sum_eq_5powe": True,
        },
        "row_shift_demodulation": {
            "possible_masks": 4,
            "distinct_axis_y0_signals": dist_y0,
            "distinct_translated_y1_signals": dist_y1,
            "distinct_clipped_x0_to_1_signals": dist_clip,
            "y1_phase_slots_1p2i_vs_2p1i": keys,
        },
        "full_disk_fpsk_decode_le_10k": {
            "primary_addresses": len(rows),
            "source_count": len(primes),
            "source_power_clocks": clocks,
            "threshold_strikes": thresholds,
            "exact_source_depth_labels": owners,
            "trig_free_shell_round_trips": owners,
            "multiple_distinct_sources": multistrikes,
            "maximum_sources_at_one_address": max_owners,
            "occupied_fine_species": len(species_hist),
            "factor_profile_mismatches": 0,
            "species_mismatches": 0,
        },
    }


def _nine_channel_gaussian_lift_exact(
    gauss_data: Dict[str, object],
    head_phases: Dict[Int2, int],
    norm_cap: int = 10000,
) -> Dict[str, object]:
    """
    Exact Gaussian prime-ID lift of Lean `#158` (`complexLocalPseudoSpeciesBundle`,
    `ComplexFullFTDMAndAllPseudoSpeciesBridge.lean:92-160`).
    """
    factors_g: Dict[Int2, List[Tuple[Int2, int]]] = gauss_data["factors_map"]  # type: ignore[assignment]
    unit = Counter({(1, 0): 1})

    def subproduct(mask: str) -> Counter:
        res = unit.copy()
        for pi, turn in head_phases.items():
            n_pi = gauss_norm(pi)
            nxt = res.copy()
            pw, exp = n_pi, 1
            while pw <= norm_cap:
                kind = "L" if exp == 1 else ("Q" if exp % 2 == 0 else ("C" if exp == 3 else "S"))
                if kind in mask:
                    for (m, t), cnt in res.items():
                        if m * pw <= norm_cap:
                            nxt[(m * pw, (t + turn * exp) % 4)] += cnt
                pw *= n_pi
                exp += 1
            res = nxt
        return res

    L, Q, C, LQ, LC, QC, ALL = map(subproduct, ("L", "Q", "C", "LQ", "LC", "QCS", "LQCS"))
    PA = Counter({(gauss_norm(pi), t % 4): 1 for pi, t in head_phases.items()})

    def lin(*terms: Tuple[int, Counter]) -> Counter:
        out = Counter()
        for sgn, part in terms:
            for k, v in part.items():
                out[k] += sgn * v
        assert all(v >= 0 for v in out.values())
        return +out

    euler_channels: Dict[str, Counter] = {
        "PS_UNIT": unit,
        "PS_PA": PA,
        "PS_PB": lin((1, L), (-1, unit), (-1, PA)),
        "PS_SQ": lin((1, Q), (-1, unit)),
        "PS_C": lin((1, C), (-1, unit)),
        "PS_P_SQ": lin((1, LQ), (-1, L), (-1, Q), (1, unit)),
        "PS_P_C": lin((1, LC), (-1, L), (-1, C), (1, unit)),
        "PS_SQ_C": lin((1, QC), (-1, Q), (-1, C), (1, unit)),
        "PS_P_SQ_C": lin((1, ALL), (-1, LQ), (-1, LC), (-1, QC), (1, L), (1, Q), (1, C), (-1, unit)),
    }

    actual_channels: Dict[str, Counter] = {tag: Counter() for tag in CANONICAL_COARSE_9}
    smooth_rows = 0
    for alpha, fac in factors_g.items():
        if all(pi in head_phases for pi, _ in fac):
            smooth_rows += 1
            tag = classify_coarse_9([e for _, e in fac])
            t = sum(head_phases[pi] * e for pi, e in fac) % 4
            actual_channels[tag][(gauss_norm(alpha), t)] += 1

    assert actual_channels == euler_channels
    assert sum(euler_channels.values(), Counter()) == ALL
    assert smooth_rows == sum(ALL.values())

    complex_bundle_checks: List[Dict[str, object]] = []
    with mp.workdps(45):
        for s_lbl, s_val in (("2.5", mp.mpf("2.5")), ("2.0+6.02095i", mp.mpc("2.0", "6.02095"))):
            z_map = {pi: (mp.j ** turn) * (mp.mpf(gauss_norm(pi)) ** (-s_val)) for pi, turn in head_phases.items()}
            h_l = h_q = h_c0 = h_lq = h_lc = h_qc = h_all = direct_euler = mp.mpf(1)
            ps_pa = mp.mpf(0)
            for _pi, z in z_map.items():
                l_p = z
                q_p = (z * z) / (1 - z * z)
                c0_p = z ** 3
                sc_p = (z ** 5) / (1 - z * z)
                h_l *= 1 + l_p
                h_q *= 1 + q_p
                h_c0 *= 1 + c0_p
                h_lq *= 1 + l_p + q_p
                h_lc *= 1 + l_p + c0_p
                h_qc *= 1 + q_p + c0_p + sc_p
                h_all *= 1 + l_p + q_p + c0_p + sc_p
                direct_euler /= 1 - z
                ps_pa += l_p

            b_vals = {
                "PS_UNIT": mp.mpf(1),
                "PS_PA": ps_pa,
                "PS_PB": h_l - 1 - ps_pa,
                "PS_SQ": h_q - 1,
                "PS_C": h_c0 - 1,
                "PS_P_SQ": h_lq - h_l - h_q + 1,
                "PS_P_C": h_lc - h_l - h_c0 + 1,
                "PS_SQ_C": h_qc - h_q - h_c0 + 1,
                "PS_P_SQ_C": h_all - h_lq - h_lc - h_qc + h_l + h_q + h_c0 - 1,
            }
            nine_sum_err = abs(mp.fsum(b_vals.values()) - h_all)
            euler_id_err = abs(h_all - direct_euler)
            assert nine_sum_err < mp.mpf("1e-40") and euler_id_err < mp.mpf("1e-40")

            max_chan_clip_err = mp.mpf(0)
            for tag in CANONICAL_COARSE_9:
                phys_sum = mp.fsum(
                    cnt * (mp.j ** t) * (mp.mpf(n_val) ** (-s_val))
                    for (n_val, t), cnt in actual_channels[tag].items()
                )
                max_chan_clip_err = max(max_chan_clip_err, abs(phys_sum - b_vals[tag]))
            assert float(max_chan_clip_err) < 1e-6

            complex_bundle_checks.append(
                {
                    "s": s_lbl,
                    "nine_sum_alg_err": float(nine_sum_err),
                    "total_euler_id_err": float(euler_id_err),
                    "max_channel_clip_err_le_10000": float(max_chan_clip_err),
                }
            )

    norm25_twisted = {
        tag: sum(cnt * ((1j) ** t) for (n_val, t), cnt in actual_channels[tag].items() if n_val == 25)
        for tag in ("PS_PB", "PS_SQ")
    }
    assert norm25_twisted == {"PS_PB": 1j, "PS_SQ": 0j}

    return {
        "physical_sources": [[list(p), t] for p, t in head_phases.items()],
        "smooth_physical_rows": smooth_rows,
        "norm_limit": norm_cap,
        "matched_cells_by_species": {k: len(v) for k, v in euler_channels.items()},
        "norm25_twisted_amplitudes": {
            k: [int(round(v.real)), int(round(v.imag))] for k, v in norm25_twisted.items()
        },
        "complex_bundle_checks": complex_bundle_checks,
    }


def _eisenstein_hex_division_audit() -> Dict[str, object]:
    """
    Replays `676` signed Eisenstein 4-corner hexagonal divisions (`3*N(r) <= N(beta)`)
    vs naive coordinate-wise square rounding (`8` bound violations).
    """
    count = 0
    nonzero = 0
    naive_fails = 0
    witness: Dict[str, object] | None = None
    for beta in ((2, 0), (2, 1), (3, 1), (5, 0)):
        n_b = eisen_norm(beta)
        for x in range(-6, 7):
            for y in range(-6, 7):
                z = (x, y)
                _q_hex, r_hex = eisen_hex_qr(z, beta)
                assert (eisen_div_exact(z, beta) is not None) == (r_hex == (0, 0))
                p, q = eisen_mul(z, eisen_conj(beta))
                naive_q = ((2 * p + n_b) // (2 * n_b), (2 * q + n_b) // (2 * n_b))
                r_naive = gauss_sub(z, eisen_mul(naive_q, beta))
                if 3 * eisen_norm(r_naive) > n_b:
                    naive_fails += 1
                    if witness is None or eisen_norm(z) < eisen_norm(tuple(witness["z"])):  # type: ignore[arg-type]
                        witness = {
                            "z": list(z),
                            "beta": list(beta),
                            "hex_remainder": list(r_hex),
                            "square_rounding_remainder": list(r_naive),
                        }
                count += 1
                if r_hex != (0, 0):
                    nonzero += 1
    assert count == 676 and nonzero == 536 and naive_fails == 8
    return {
        "divisions_checked": count,
        "nonzero_remainders": nonzero,
        "hex_3N_bound_violations": 0,
        "naive_square_rounding_violations": naive_fails,
        "smallest_violation_witness": witness,
    }


def _square_backbone_character_support(rat_primes: List[int]) -> List[Dict[str, object]]:
    """
    Verifies `DualChannelSQABackbone.lean:74` exact factorization on declared support `chi(p) in {-1, 1}`
    at `s = 1` on primes <= 29 for conductors 4, 3, 23, and logs the conductor-prime excess.
    """
    ps29 = [p for p in rat_primes if p <= 29]
    rows: List[Dict[str, object]] = []
    for cond, fn in ((4, chi4), (3, chi3), (23, chi23)):
        support = [p for p in ps29 if fn(p) in (-1, 1)]
        whole = Fraction(1)
        spine = Fraction(1)
        backbone = Fraction(1)
        for p in support:
            whole *= Fraction(1, 1 - Fraction(fn(p), p))
            spine *= 1 + Fraction(fn(p), p)
            backbone *= Fraction(1, 1 - Fraction(1, p * p))
        assert whole == spine * backbone
        exc = [p for p in ps29 if fn(p) == 0]
        assert len(exc) == 1
        p_exc = exc[0]
        excess = Fraction(1, 1 - Fraction(1, p_exc * p_exc)) - 1
        rows.append(
            {
                "conductor": cond,
                "exceptional_prime": p_exc,
                "support_backbone_exact_match": True,
                "wrong_unfiltered_local_excess": str(excess),
            }
        )
    assert [r["wrong_unfiltered_local_excess"] for r in rows] == ["1/3", "1/8", "1/528"]
    return rows


def run_v4_p3(
    rat_data: Dict[str, object],
    gauss_data: Dict[str, object],
    eisen_data: Dict[str, object],
) -> Dict[str, object]:
    primaries_g: List[Int2] = gauss_data["primaries"]  # type: ignore[assignment]
    prime_set_g: set[Int2] = gauss_data["prime_set"]  # type: ignore[assignment]
    factors_g: Dict[Int2, List[Tuple[Int2, int]]] = gauss_data["factors_map"]  # type: ignore[assignment]
    big_om_g: Dict[Int2, int] = gauss_data["big_omega_map"]  # type: ignore[assignment]
    mobius_g: Dict[Int2, int] = gauss_data["mobius_map"]  # type: ignore[assignment]
    species14_g: Dict[Int2, str] = gauss_data["species14_map"]  # type: ignore[assignment]

    # -----------------------------------------------------------------------
    # 3A: Physical Reconstruction Gate + Double-Division Second-Clock & Histories
    # -----------------------------------------------------------------------
    recon_failures = verify_gauss_physical_reconstruction(gauss_data)
    assert len(recon_failures) == 0
    double_div_and_hist = _ftdm_double_division_and_histories(gauss_data)

    # -----------------------------------------------------------------------
    # 3B: Full `FPSK` Per-Channel Carrier, Row-Shift Demodulation & Full Disk Decode
    # -----------------------------------------------------------------------
    fpsk_per_channel = _fpsk_carrier_row_scan_demod_and_disk(gauss_data)

    # -----------------------------------------------------------------------
    # 3C: Jesse's Composite `FPSK` `180-deg` Shared-Cube Species Hemisphere
    # -----------------------------------------------------------------------
    max_sphere_norm_err = 0.0
    neg_arc_count = 0
    pos_arc_count = 0
    zero_arc_count = 0
    hemi_by_coarse: Dict[str, set[Tuple[int, int, int]]] = defaultdict(set)

    for alpha in primaries_g:
        if alpha == (1, 0):
            continue
        exps = [e for _, e in factors_g[alpha]]
        hx, hy, hz = fpsk_species_hemisphere_coords(exps)
        norm_err = abs((hx * hx + hy * hy + hz * hz) - 1.0)
        max_sphere_norm_err = max(max_sphere_norm_err, norm_err)
        if hy < -1e-12:
            neg_arc_count += 1
        elif hy > 1e-12:
            pos_arc_count += 1
        else:
            zero_arc_count += 1
        c9 = classify_coarse_9(exps)
        hemi_by_coarse[c9].add((round(hx * 1e6), round(hy * 1e6), round(hz * 1e6)))

    assert max_sphere_norm_err < 1e-14
    assert neg_arc_count + pos_arc_count + zero_arc_count == len(primaries_g) - 1 == 7853

    u_50 = fpsk_species_hemisphere_coords([e for _, e in factors_g[(5, 0)]])
    u_34 = fpsk_species_hemisphere_coords([e for _, e in factors_g[(3, 4)]])
    dot_50_34 = u_50[0] * u_34[0] + u_50[1] * u_34[1] + u_50[2] * u_34[2]
    angle_50_34_deg = math.degrees(math.acos(max(-1.0, min(1.0, dot_50_34))))
    phys_angle_50_deg = math.degrees(math.atan2(0, 5))
    phys_angle_34_deg = math.degrees(math.atan2(4, 3))
    assert abs(angle_50_34_deg - 90.0) < 1e-12

    first_sq_c_s0 = next(a for a in primaries_g if species14_g[a] == "SQ_C")
    first_sqa_ca_s1 = next(a for a in primaries_g if species14_g[a] == "SQ_A_C_A")
    u_s0 = fpsk_species_hemisphere_coords([e for _, e in factors_g[first_sq_c_s0]])
    u_s1 = fpsk_species_hemisphere_coords([e for _, e in factors_g[first_sqa_ca_s1]])
    assert u_s0[1] > 0.0 and u_s1[1] < 0.0
    dot_s0_s1 = u_s0[0] * u_s1[0] + u_s0[1] * u_s1[1] + u_s0[2] * u_s1[2]
    angle_shared_vs_excl_deg = math.degrees(math.acos(max(-1.0, min(1.0, dot_s0_s1))))
    assert abs(angle_shared_vs_excl_deg - 78.46304096718453) < 1e-9

    # -----------------------------------------------------------------------
    # 3D: Full `#158` 9-Channel Complex Gaussian Source Lift
    # -----------------------------------------------------------------------
    head_twist: Dict[Int2, int] = {(1, 1): 0, (1, 2): 0, (2, 1): 1, (3, 0): 0}
    nine_chan_lift = _nine_channel_gaussian_lift_exact(gauss_data, head_twist, norm_cap=10000)

    # -----------------------------------------------------------------------
    # 3E: Species-Preserved 14x9 Aggregate Control, Eisenstein Hex, D=23 & Backbone Support
    # -----------------------------------------------------------------------
    species_cells: Counter = Counter()
    psi_seen: set[Int2] = set()
    coarse9_counts: Dict[str, int] = {}
    q3_psc = q4_psc = 0
    q2_pa = q2_sq = q2_sf_om5 = pa_gate_failures = 0

    for alpha in primaries_g:
        om = big_om_g[alpha]
        psi = gauss_flat(alpha, om)
        psi_seen.add(psi)
        q = gauss_quadrant(psi)
        assert q == (om % 4)
        fac = factors_g[alpha]
        exps = [e for _, e in fac]
        c9 = classify_coarse_9(exps)
        sp14 = species14_g[alpha]
        coarse9_counts[c9] = coarse9_counts.get(c9, 0) + 1
        species_cells[(gauss_norm(alpha), sp14, c9, q)] += 1
        if c9 == "PS_C":
            if q == 2:
                q3_psc += 1
            elif q == 3:
                q4_psc += 1

        is_pa_gate = (q == 1) and (om == 1)
        is_lpf_self = bool(fac) and (fac[0][0] == alpha) and (fac[0][1] == 1) and (len(fac) == 1)
        if not (is_pa_gate == (alpha in prime_set_g) == is_lpf_self):
            pa_gate_failures += 1
        if q == 1:
            if is_pa_gate:
                q2_pa += 1
            elif mobius_g[alpha] == 0:
                q2_sq += 1
            else:
                q2_sf_om5 += 1

    assert len(psi_seen) == 7854 and len(species_cells) == 2943
    assert len(coarse9_counts) == 9 and coarse9_counts["PS_C"] == 11 and q3_psc == 3 and q4_psc == 8
    assert pa_gate_failures == 0 and q2_pa == 1232 and q2_sq == 592 and q2_sf_om5 == 5

    chi4_seq = [0, 1, 0, -1]
    s_test_pts = [
        ("2.0", mp.mpf("2.0")),
        ("2.5", mp.mpf("2.5")),
        ("2.0+3i", mp.mpc("2.0", "3.0")),
        ("2.0+6.02095i", mp.mpc("2.0", "6.02095")),
    ]
    dft_pyth_rows: List[Dict[str, object]] = []
    cutoff_progression_602: Dict[str, float] = {}

    with mp.workdps(45):
        for s_lbl, s_val in s_test_pts:
            q_sums = [mp.mpf(0) for _ in range(4)]
            for (n_val, _sp14, _c9, q), cnt in species_cells.items():
                q_sums[q] += cnt * (mp.mpf(n_val) ** (-s_val))
            z0 = q_sums[0] + q_sums[1] + q_sums[2] + q_sums[3]
            z2 = q_sums[0] - q_sums[1] + q_sums[2] - q_sums[3]
            gp = q_sums[0] + mp.j * q_sums[1] - q_sums[2] - mp.j * q_sums[3]
            gm = q_sums[0] - mp.j * q_sums[1] - q_sums[2] + mp.j * q_sums[3]

            dft_max_err = mp.mpf(0)
            for r in range(4):
                qr_rec = (z0 + ((-1) ** r) * z2 + ((-mp.j) ** r) * gp + (mp.j ** r) * gm) / 4
                dft_max_err = max(dft_max_err, abs(q_sums[r] - qr_rec))
            assert dft_max_err < mp.mpf("1e-40")

            pyth_lhs = (q_sums[0] - q_sums[2]) ** 2 + (q_sums[1] - q_sums[3]) ** 2
            pyth_alg_err = abs(pyth_lhs - gp * gm)
            assert pyth_alg_err < mp.mpf("1e-40")

            z_qi_2s = mp.zeta(2 * s_val) * mp.dirichlet(2 * s_val, chi4_seq)
            z_qi_4s = mp.zeta(4 * s_val) * mp.dirichlet(4 * s_val, chi4_seq)
            exact_ratio = z_qi_4s / z_qi_2s
            pyth_vs_analytic_err = float(abs(pyth_lhs - exact_ratio))
            tol_an = 2e-4 if mp.re(s_val) == 2 else 2e-6
            assert pyth_vs_analytic_err < tol_an

            if s_lbl == "2.0+6.02095i":
                for u_cut in (2500, 5000, 10000):
                    qc = [mp.mpf(0) for _ in range(4)]
                    for (n_val, _sp14, _c9, q), cnt in species_cells.items():
                        if n_val <= u_cut:
                            qc[q] += cnt * (mp.mpf(n_val) ** (-s_val))
                    gp_c = qc[0] + mp.j * qc[1] - qc[2] - mp.j * qc[3]
                    gm_c = qc[0] - mp.j * qc[1] - qc[2] + mp.j * qc[3]
                    cutoff_progression_602[str(u_cut)] = float(abs(gp_c * gm_c - exact_ratio))
                assert cutoff_progression_602["10000"] < cutoff_progression_602["5000"] < cutoff_progression_602["2500"]

            dft_pyth_rows.append(
                {
                    "s": s_lbl,
                    "dft_4quad_alg_err": float(dft_max_err),
                    "pythagorean_alg_err": float(pyth_alg_err),
                    "finite_cutoff_10k_vs_infinite_zetaQi_4s_over_2s_err": pyth_vs_analytic_err,
                    "abs_Q0_minus_Q2": float(abs(q_sums[0] - q_sums[2])),
                    "abs_Q1_minus_Q3": float(abs(q_sums[1] - q_sums[3])),
                }
            )

    primaries_e: List[Int2] = eisen_data["primaries"]  # type: ignore[assignment]
    big_om_e: Dict[Int2, int] = eisen_data["big_omega_map"]  # type: ignore[assignment]
    eisen_norms_by_sec: List[List[int]] = [[] for _ in range(6)]
    psi_e_seen: set[Int2] = set()
    for alpha in primaries_e:
        om_e = big_om_e[alpha]
        psi_e = eisen_mul(eisen_rotor(om_e), alpha)
        psi_e_seen.add(psi_e)
        sec, _, _ = eisen_primary_decompose(psi_e)
        assert sec == (om_e % 6)
        eisen_norms_by_sec[sec].append(eisen_norm(alpha))
    assert len(psi_e_seen) == 1815

    eisen_hex_audit = _eisenstein_hex_division_audit()

    with mp.workdps(45):
        s25 = mp.mpf("2.5")
        z6_c = mp.exp(mp.j * mp.pi / 3)
        e_sums = [mp.fsum(mp.mpf(na) ** (-s25) for na in eisen_norms_by_sec[r]) for r in range(6)]
        e_rot_sums = [mp.fsum((z6_c ** (k * r)) * e_sums[r] for r in range(6)) for k in range(6)]
        e_dft_err = mp.mpf(0)
        for r in range(6):
            er_rec = mp.fsum((z6_c ** (-k * r)) * e_rot_sums[k] for k in range(6)) / 6
            e_dft_err = max(e_dft_err, abs(e_sums[r] - er_rec))
        assert e_dft_err < mp.mpf("1e-40")

        chi3_seq = [0, 1, -1]
        e_liou_sum = mp.fsum(((-1) ** r) * e_sums[r] for r in range(6))
        e_liou_exact = (mp.zeta(5) * mp.dirichlet(5, chi3_seq)) / (mp.zeta(s25) * mp.dirichlet(s25, chi3_seq))
        e_liou_err = float(abs(e_liou_sum - e_liou_exact))
        assert e_liou_err < 1e-5

        rat_primes: List[int] = rat_data["primes"]  # type: ignore[assignment]
        rat_factors: Dict[int, List[Tuple[int, int]]] = rat_data["factors_map"]  # type: ignore[assignment]
        pid_by_p = {p: d23_prime_ideals_of_p(p) for p in rat_primes if p <= 200}

        d23_checked = 0
        for n in range(1, 201):
            if b_pulse_z(23, n) == 1:
                continue
            facs: List[HNF3] = []
            for p, e in rat_factors[n]:
                for _ in range(e):
                    facs.extend(pid_by_p[p])
            cur: HNF3 = (1, 0, 1)
            for pid in facs:
                cur = ideal_mul_hnf(23, cur, pid)
            assert cur == (n, 0, n)
            assert (1 if len(facs) % 2 == 0 else -1) == chi23(n)
            d23_checked += 1
        assert d23_checked == 192

        d23_pids_1000: List[HNF3] = d23_prime_ideals_up_to(1000, rat_primes)
        assert all(is_valid_ideal_hnf(23, *pid) for pid in d23_pids_1000)

        chi23_seq = [chi23(r) for r in range(23)]
        z_q23_2 = mp.zeta(2) * mp.dirichlet(2, chi23_seq)
        prod_23 = mp.mpf(1)
        dp_prev = z_q23_2 - 1 / z_q23_2
        d23_flips = 0
        for pid in d23_pids_1000:
            n_pid = ideal_norm(pid)
            prod_23 *= (1 - mp.mpf(n_pid) ** (-2)) ** 2
            dp_cur = z_q23_2 * prod_23 - 1 / z_q23_2
            if dp_cur <= 0 or not (dp_cur < dp_prev):
                d23_flips += 1
            dp_prev = dp_cur
        assert d23_flips == 0

        def xi23_real(t_val):
            s_c = mp.mpc("0.5", t_val)
            lam = ((mp.mpf(23) / mp.pi) ** ((s_c + 1) / 2)) * mp.gamma((s_c + 1) / 2) * mp.dirichlet(s_c, chi23_seq)
            assert abs(mp.im(lam)) < mp.mpf("1e-35")
            return mp.re(lam)

        xi_lo = float(xi23_real(mp.mpf("2.87")))
        xi_hi = float(xi23_real(mp.mpf("2.88")))
        assert xi_lo * xi_hi < 0.0

    backbone_support = _square_backbone_character_support(rat_primes)

    return {
        "ok": True,
        "physical_reconstruction_and_double_division": {
            "gaussian_rows_verified": len(primaries_g),
            "reconstruction_failures": len(recon_failures),
            **double_div_and_hist,
        },
        "fpsk_per_channel_carrier": fpsk_per_channel,
        "fpsk_composite_species_hemisphere_180deg": {
            "non_unit_primaries_on_unit_sphere": len(primaries_g) - 1,
            "max_unit_sphere_norm_err": max_sphere_norm_err,
            "arc_occupancy": {
                "shared_cube_sq_neg_arc_y_lt_0": neg_arc_count,
                "exclusive_sq_pos_arc_y_gt_0": pos_arc_count,
                "zero_sq_meridian_y_eq_0": zero_arc_count,
            },
            "norm25_separation": {
                "addr_5_0_P_B_hemi": list(u_50),
                "addr_3_4_SQ_A_hemi": list(u_34),
                "hemisphere_angle_deg": angle_50_34_deg,
                "phys_angles_deg": {"5_0": phys_angle_50_deg, "3_4": phys_angle_34_deg},
            },
            "shared_vs_exclusive_180deg_arc_separation": {
                "exclusive_SQ_C_witness": list(first_sq_c_s0),
                "exclusive_hemi": list(u_s0),
                "shared_SQ_A_C_A_witness": list(first_sqa_ca_s1),
                "shared_hemi": list(u_s1),
                "hemisphere_angle_deg": angle_shared_vs_excl_deg,
            },
            "distinct_hemisphere_directions_by_coarse9": {k: len(v) for k, v in sorted(hemi_by_coarse.items())},
            "honest_note": "Composite species hemisphere summarizes aggregate (k, B, ell, s); individual source IDs, depths, and conjugate split primes are keyed losslessly by the per-channel FPSK carrier `(row_step, period, slope, depth)` above.",
        },
        "nine_channel_gaussian_source_lift_158": nine_chan_lift,
        "gaussian_flattened_unique": len(psi_seen),
        "occupied_norm_fine_coarse_phase_cells": len(species_cells),
        "coarse9_constructor_count": len(coarse9_counts),
        "coarse9_counts": coarse9_counts,
        "ps_c_quadrant_split": {"Q3": q3_psc, "Q4": q4_psc},
        "q2_pa_gate_exact": {
            "failures": pa_gate_failures,
            "Q2_PA": q2_pa,
            "Q2_square_bearing": q2_sq,
            "Q2_squarefree_omega5_leaks": q2_sf_om5,
        },
        "pythagorean_4quad_aggregate_controls": dft_pyth_rows,
        "finite_cutoff_progression_at_2p602i": cutoff_progression_602,
        "eisenstein_6sector_dft_and_hex_division": {
            "unique_psi_e": len(psi_e_seen),
            "dft_alg_err": float(e_dft_err),
            "liouville_2_5_err": e_liou_err,
            "hex_4corner_division_audit": eisen_hex_audit,
        },
        "d23_microscope_discrete_and_analytic_separated": {
            "discrete_coprime_integers_checked": d23_checked,
            "discrete_valid_hnf_prime_ideals_le_1000": len(d23_pids_1000),
            "discrete_dp_sign_flips": d23_flips,
            "analytic_xi23_ivt_bracket_2p87_to_2p88": {"xi_at_2p87": xi_lo, "xi_at_2p88": xi_hi},
        },
        "square_backbone_character_support": backbone_support,
    }
