#!/usr/bin/env python3
"""ExactFlicker wave/primorial stage replay with full source-depth profiles.

The quantified stage copy and PA flux statements are Lean theorems. This
producer checks finite physical first-expiration controls, retaining the
factorial quotient and remainder. No sieve or destination prime table is used.
"""

import json
from collections import Counter
from math import factorial, isqrt, gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
STAGES = ((6, 5, 12000), (30, 7, 150000), (210, 11, 200000))


def pulse(p, x):
    return x // p - (x - 1) // p


def first_incidence_bank(limit):
    bank = []
    for x in range(2, limit + 1):
        if all(not pulse(p, x) for p in bank if p * p <= x):
            bank.append(x)
    return bank


def profile(x, bank):
    rem = x
    hits = []
    for p in bank:
        if p * p > rem:
            break
        if pulse(p, rem):
            depth = 0
            while pulse(p, rem):
                rem //= p
                depth += 1
            hits.append((p, depth))
    if rem > 1:
        hits.append((rem, 1))
    assert x == product_factorization(hits)
    return hits


def product_factorization(hits):
    z = 1
    for p, depth in hits:
        for _ in range(depth):
            z *= p
    return z


def exact_species(hits):
    # ExactSpecies_canonicalDefinitions.classify5Tuple applied to
    # PrimeExDefinitions' local linExp/sqExp/cbExp registers.
    k = j = ell = s = B = 0
    for _, e in hits:
        cb = min(e % 2, e // 2)
        lin = e % 2 - cb
        sq = e // 2 - cb
        ind = min(1, sq)
        k += lin
        j += ind
        ell += cb
        s += ind * cb
        B += sq
    j0 = j - s
    if k == 0 and j == 0 and ell == 0:
        return "UNIT"
    if j == 0 and ell == 0:
        return "P_A" if k == 1 else "P_B"
    if k == 0 and ell == 0:
        return ("SQ_A" if B == 1 else "SQ_B") if j == 1 else "SQ_SQ"
    if k == 0 and j0 == 0:
        if ell == 1:
            return "C_A" if s == 0 else ("SQ_A_C_A" if B == 1 else "SQ_B_C_A")
        return "C_C"
    if ell == 0:
        return "P_SQ"
    if j0 == 0:
        return "P_C"
    if k == 0:
        return "SQ_C"
    return "P_SQ_C"


def independently_prime(x):
    return x >= 2 and all(x % d for d in range(2, isqrt(x) + 1))


def q_copy_check(W, q):
    old = [r for r in range(W) if gcd(r, W) == 1]
    represented = []
    struck = []
    for r in old:
        hits = [j for j in range(q) if pulse(q, r + j * W)]
        assert len(hits) == 1
        struck.append([r, hits[0], r + hits[0] * W])
        represented.extend(r + j * W for j in range(q) if j != hits[0])
    assert sorted(represented) == [r for r in range(q * W) if gcd(r, q * W) == 1]
    assert len(represented) == (q - 1) * len(old)
    return {"old_lanes": len(old), "new_lanes": len(represented),
            "struck_copies": len(struck), "example": struck[0]}


def wave(W, t, bank):
    rows = []
    for r in range(W):
        if gcd(r, W) != 1:
            continue
        x = W * t + r
        hits = profile(x, bank)
        species = exact_species(hits)
        assert (species == "P_A") == independently_prime(x)
        rows.append((r, x, species, hits))
    return rows


def stage(W, q, cap, bank):
    assert cap >= W * 3
    wave_count = (cap - W) // W
    counts = []
    first_dead = None
    first_q_run = None
    first_aligned_q_run = None
    prior = wave(W, 1, bank)
    prior_pa = {r for r, _, sp, _ in prior if sp == "P_A"}
    for t in range(2, wave_count + 1):
        rows = wave(W, t, bank)
        pa = {r for r, _, sp, _ in rows if sp == "P_A"}
        counts.append(len(pa))
        if not pa and first_dead is None:
            A = factorial({6: 3, 30: 5, 210: 7}[W])
            birth = pa - prior_pa
            death = prior_pa - pa
            assert len(pa) + len(death) == len(prior_pa) + len(birth)
            first_dead = {
                "t_wave": t, "physical_start": W * t,
                "factorial_anchor": A, "factorial_wave": (W * t) // A,
                "factorial_r_slot": (W * t) % A, "gamma": A // W,
                "prior_pa": len(prior_pa), "pa_births": len(birth),
                "pa_deaths": len(death), "next_pa": len(pa),
                "species_histogram": dict(sorted(Counter(sp for _, _, sp, _ in rows).items())),
                "former_pa_full_profiles": [
                    {"r_slot": r, "physical": W * t + r,
                     "source_depth": [[p, e] for p, e in row[3]],
                     "species": row[2]}
                    for r in sorted(death)
                    for row in rows if row[0] == r],
            }
        if first_q_run is None and t >= q + 1 and len(counts) >= q and all(c == 0 for c in counts[-q:]):
            first_q_run = t - q + 1
        if (first_aligned_q_run is None and t >= q + 1 and len(counts) >= q
                and (t - q + 1) % q == 0 and all(c == 0 for c in counts[-q:])):
            first_aligned_q_run = t - q + 1
        prior_pa = pa
    return {"W": W, "q": q, "cap": cap, "waves_checked": wave_count,
            "first_dead": first_dead, "first_q_consecutive_dead_start": first_q_run,
            "first_aligned_q_run_start": first_aligned_q_run,
            "q_copy": q_copy_check(W, q)}


def native_shadow_example(W, t, r, bank):
    out = []
    for j in (0, 1):
        x = W * (t + j) + r
        hits = profile(x, bank)
        proper = [p for p, _ in hits if p * p <= x]
        inverse = 1 if not proper else 0
        assert inverse == int(independently_prime(x))
        out.append({"t_wave": t + j, "r_slot": r, "physical": x,
                    "species": exact_species(hits), "all_source_depth": hits,
                    "proper_shadow_sources": proper, "raw_shadow_multiplicity": len(proper),
                    "collision_excess": max(len(proper) - 1, 0),
                    "saturated_shadow": int(bool(proper)), "inverse_flicker": inverse})
    assert out[0]["saturated_shadow"] == out[1]["saturated_shadow"] == 1
    assert set(p for p, _ in out[0]["all_source_depth"]).isdisjoint(
        p for p, _ in out[1]["all_source_depth"])
    return out


def causal_square_bank_examples():
    out = []
    for W, q, t, r in ((6, 5, 1, 1), (30, 7, 1, 1), (30, 7, 20, 1),
                       (30, 7, 21, 1), (210, 11, 1, 1)):
        assert 1 <= t and t + q <= W and gcd(r, W) == 1
        horizon = W * (t + q - 1) + r
        owners = [p for p in first_incidence_bank(W - 1)
                  if q <= p < W and p * p <= horizon]
        out.append({"W": W, "q": q, "t_wave": t, "r_slot": r,
                    "horizon": horizon, "eligible_wave0_lpf_sources": owners,
                    "owner_deficit": len(owners) < q})
        for w in range((q + 1) // 2, q):
            assert 2 * w >= q
            for x in (W * w, W * (w + 1) - 1):
                assert (2 * x) // W >= q
                assert (q * x) // W >= q
    return out


def main():
    bank = first_incidence_bank(isqrt(max(x[2] for x in STAGES) + 210) + 1)
    results = [stage(W, q, cap, bank) for W, q, cap in STAGES]
    assert results[0]["first_dead"]["t_wave"] == 15
    assert results[1]["first_dead"]["t_wave"] == 360
    out = {"lean_sources": [
        "FlickerWaveform.ExactFlicker.waveSpeciesTurnover_marginals_and_sum",
        "ExactSpecies.PrimeEX.DehydratingPrimeEx.lpfExactSignature",
        "ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of",
        "FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime",
        "Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge.invFlickerZ",
        "Goldbach.Research.PairedContinuation.BilateralOMCRatchetAndSecondCompositeBridge.shadowMMinus",
        "Goldbach.Research.PairedContinuation.Rewire2PlacedShadowAndC3HyperbolaBridge.PlacedShadowWitness",
        "LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves.multiplicative_cone_waveIndex0",
        "PrimePulseGenerator.PrimeWavePulseGeneratorSource.struckCopyQuotientPerm_bijOn_and_copy_erasure",
        "PrimePulseGenerator.RecursivePrimeWaveBankPromotion.generatedStage_invariant",
        "CleanRoom.EFTNativeWaveClosure.native_pa_wave_flux",
        "CleanRoom.EFTNativeWaveClosure.native_stage_struck_copy_wave_polynomial",
        "CleanRoom.EFTNativeWaveClosure.native_shadow_multiplicity_eq_full_profile",
        "CleanRoom.EFTNativeWaveClosure.native_full_row_has_placed_shadow",
        "CleanRoom.EFTNativeWaveClosure.native_inverse_flicker_eq_zero_shadow",
        "CleanRoom.EFTNativeWaveClosure.native_shadow_persistence_with_disjoint_owners",
        "CleanRoom.EFTNativeWaveClosure.native_early_dead_q_run_requires_square_owners",
    ], "carrier": "full physical W-waves with factorial quotient and residue",
        "pulse": "floor(x/p)-floor((x-1)/p); full prime-depth RSC profile",
        "quantified_lean_scope": "all generated stages and physical waves; full signatures, exact flux, inverse-shadow identity, causal cones, and q-copy owner requirements",
        "finite_scope": "first expirations and q-run observations only within each cap",
        "stages": results, "shadow_persistence_owner_turnover": [
            native_shadow_example(6, 19, 1, bank), native_shadow_example(6, 19, 5, bank)],
        "causal_square_bank_examples": causal_square_bank_examples(), "all_checks_ok": True}
    (HERE / "native_wave_turnover_receipt.json").write_text(
        json.dumps(out, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"all_checks_ok": True,
                      "first_dead": [r["first_dead"]["t_wave"] if r["first_dead"] else None for r in results],
                      "first_q_run": [r["first_q_consecutive_dead_start"] for r in results],
                      "first_aligned_q_run": [r["first_aligned_q_run_start"] for r in results]},
                     sort_keys=True))


if __name__ == "__main__":
    main()
