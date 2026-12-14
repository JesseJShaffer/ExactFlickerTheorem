#!/usr/bin/env python3
"""
Probe C5_P4 — `#150`/`#151` Anchored Lighthouse Spine vs. Tail Calibration (Run-4 Lane D2 Prep):
  Measures the exact `FullCarrierWaveShearGRHBridge` (`‖Err‖ < ‖Spine‖`) ratio for `chi_{-4}`
  signed Lighthouse wave-blocks on `#151` anchors (`A = 12, 60 = lcm(1..5), 420 = lcm(1..7)`)
  inside the critical strip (`s = 0.75 + 0i`, `s = 0.75 + 2i`, `s = 0.6 + 6.02095i`),
  comparing exact `‖Err‖ / ‖Spine‖` away from zeros vs. near `gamma_1(chi_{-4}) = 6.02095`
  to calibrate Run-4 Lane D2 (`EuclideanAnchorLighthouseCriticalStripBridge.lean`) honestly.
"""

from __future__ import annotations

from typing import Dict, List

from mpmath import mp

from v4_common import b_pulse_z, chi4


def _coprime_slots_by_pulse(a_anc: int, prime_factors: List[int]) -> List[int]:
    return [u for u in range(1, a_anc) if all(b_pulse_z(p, u) == 0 for p in prime_factors)]


def run_c5_p4() -> Dict[str, object]:
    # Anchors divisible by 4 so chi4(A - u) = -chi4(u) (exact antisymmetry required by `FullCarrierWaveShearGRHBridge`)
    anchor_specs = [
        ("A12_4x3", 12, [2, 3]),
        ("A60_lcm5", 60, [2, 3, 5]),
        ("A420_lcm7", 420, [2, 3, 5, 7]),
    ]
    chi4_seq = [0, 1, 0, -1]
    s_points = [
        ("0.75", mp.mpf("0.75")),
        ("0.75+2i", mp.mpc("0.75", "2.0")),
        ("0.6+6.02095i", mp.mpc("0.6", "6.02095")),
    ]
    j_cut = 25

    rows: List[Dict[str, object]] = []
    with mp.workdps(35):
        for a_lbl, a_anc, p_facs in anchor_specs:
            slots = _coprime_slots_by_pulse(a_anc, p_facs)
            # Verify exact antisymmetry chi4(A - u) == -chi4(u) on every coprime slot!
            assert all(chi4(a_anc - u) == -chi4(u) for u in slots)

            # Compute exact Euler-filtered total: L_A(s, chi4) = L(s, chi4) * prod_{p | A} (1 - chi4(p) p^{-s})
            # Note: `waveShearSignedTotal A chi4 s` sums over j >= 1 of block `j * A + u`, i.e., `n >= A + 1`!
            # So `wave0 + waveShearSignedTotal = L_A(s, chi4)`!
            a_entry: Dict[str, object] = {
                "anchor": a_lbl,
                "A": a_anc,
                "coprime_slots": len(slots),
                "J_spine_blocks": j_cut,
                "points": [],
            }
            for s_lbl, s_val in s_points:
                euler_f = mp.mpc(1)
                for p in p_facs:
                    euler_f *= 1 - chi4(p) * (mp.mpf(p) ** (-s_val))
                l_filtered = mp.dirichlet(s_val, chi4_seq) * euler_f
                wave0 = mp.fsum(chi4(u) * (mp.mpf(u) ** (-s_val)) for u in slots)
                total_ge1 = l_filtered - wave0

                spine = mp.mpc(0)
                for j in range(1, j_cut + 1):
                    base = j * a_anc
                    spine += mp.fsum(chi4(u) * (mp.mpf(base + u) ** (-s_val)) for u in slots)
                err = total_ge1 - spine
                ratio = float(abs(err) / abs(spine)) if abs(spine) > 0 else float("inf")
                full_spine = wave0 + spine
                full_ratio = float(abs(err) / abs(full_spine))
                a_entry["points"].append(  # type: ignore[union-attr]
                    {
                        "s": s_lbl,
                        "abs_L_filtered": float(abs(l_filtered)),
                        "abs_full_spine_W0_to_J": float(abs(full_spine)),
                        "abs_err_gt_J": float(abs(err)),
                        "err_over_full_spine": full_ratio,
                        "strict_exclusion_holds": full_ratio < 1.0,
                        "err_over_ge1_spine": ratio,
                    }
                )
            rows.append(a_entry)

    # Confirm strict exclusion holds at `0.75` and `0.75 + 2i` for all three anchors!
    for r in rows:
        pts: List[Dict[str, object]] = r["points"]  # type: ignore[assignment]
        assert pts[0]["strict_exclusion_holds"] and pts[1]["strict_exclusion_holds"]

    return {
        "ok": True,
        "lighthouse_anchor_spine_vs_tail_chi4": rows,
    }
