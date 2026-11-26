#!/usr/bin/env python3
"""Evaluate short-window credit arithmetic on four frozen owner ledgers.

No large sieve is rerun and no reflected-address primality query is made.
Raw counts, individual veto counts, and pair ceilings use exact small-modulus
CRT interval counts. A few modest rows are independently checked by direct
cofactor progression enumeration. This is finite numerical evidence, not a
Lean proof or a uniform tail estimate.
"""

import argparse
from functools import lru_cache
import hashlib
import json
import math
import os
from pathlib import Path
import resource
import time


UNITS = (1, 5, 7, 11)
SELECTED_OWNERS = (17, 19, 101, 1009)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def small_primes(bound):
    flags = bytearray(b"\x01") * (bound + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, math.isqrt(bound) + 1):
        if flags[p]:
            flags[p * p:bound + 1:p] = b"\x00" * ((bound - p * p) // p + 1)
    return [p for p in range(2, bound + 1) if flags[p]]


def interval_count(lo, hi, residue, period):
    if hi < lo:
        return 0
    return (hi - residue) // period - (lo - 1 - residue) // period


@lru_cache(maxsize=None)
def inverse(period, prime):
    return pow(period, -1, prime)


def collision_residues(E, p):
    return tuple(r for r in UNITS if (E - p * r) % 12 in UNITS)


def raw_data(E, H, p, ell):
    lo = p
    hi = min(H // p, (E - ell * ell) // p) if ell * ell <= E else lo - 1
    if ell == p:
        assert E % p != 0, "The frozen ledger contains only nonresonant outer owners."
        return lo, hi, 12 * ell, (), None
    phase = E * inverse(p % ell, ell) % ell
    period = 12 * ell
    residues = tuple(r + 12 * (((phase - r) * inverse(12, ell)) % ell)
                     for r in collision_residues(E, p))
    return lo, hi, period, residues, phase


def count_raw(data):
    lo, hi, period, residues, _ = data
    return sum(interval_count(lo, hi, r, period) for r in residues)


def veto_count(data, t, ell):
    lo, hi, period, residues, phase = data
    if not residues or hi < lo or t in (2, 3):
        return 0
    if t == ell:
        return count_raw(data) if phase == 0 else 0
    inv = inverse(period, t)
    combined = period * t
    return sum(interval_count(lo, hi, r + period * ((-r * inv) % t), combined)
               for r in residues)


def pair_count(data, E, p, ell, t):
    """For t<ell, ell's square clip is already the joint proper clip."""
    assert t < ell
    lo, hi, period, residues, _ = data
    if not residues or hi < lo or t == p:
        return 0
    phase_t = E * inverse(p % t, t) % t
    inv = inverse(period, t)
    combined = period * t
    return sum(interval_count(lo, hi,
                              r + period * (((phase_t - r) * inv) % t), combined)
               for r in residues)


def whole_pattern_counts(E, H, p, P, D, bank):
    """Enumerate only a small period that actually fits the physical window.

    No |R|/(ell-1) identity is presumed. Incorporated coefficients are counted
    in the original pattern itself. Large periods are never enumerated.
    """
    n = max(0, H // p + 1 - p)
    if p < 5 or n < D:
        return None
    assert D <= 1_100_000, (p, D)
    phases = {ell: E * inverse(p % ell, ell) % ell for ell in bank if ell < p}
    incorporated = {ell: 0 for ell in phases}
    mass = exact_J = 0
    for r12 in collision_residues(E, p):
        for r in range(r12, D, 12):
            if math.gcd(r, P) == 1:
                mass += 1
                exact_J += interval_count(p, H // p, r, D)
                for ell, phase in phases.items():
                    incorporated[ell] += r % ell == phase
    return mass, incorporated, exact_J


def enumerate_raw(E, H, p, ell):
    """Independent progression construction, without CRT or modular inverses."""
    lo = p
    hi = min(H // p, (E - ell * ell) // p) if ell * ell <= E else lo - 1
    first = next((lo + d for d in range(ell) if (p * (lo + d) - E) % ell == 0), None)
    if first is None or hi < lo:
        return []
    return [k for k in range(first, hi + 1, ell)
            if k % 12 in UNITS and (E - p * k) % 12 in UNITS
            and ell * ell <= E - p * k and (E - p * k) % ell == 0]


def validate_selected(E, H, p, bank, earlier_primes, computed):
    raw_sets = {}
    per_source = []
    exact_owned_union = set()
    visits = 0
    for i, ell in enumerate(bank):
        raw = enumerate_raw(E, H, p, ell)
        raw_sets[ell] = set(raw)
        visits += len(raw)
        assert len(raw) == computed["raw"][i]
        vetoes = {t: sum(k % t == 0 for k in raw) for t in earlier_primes
                  if t != ell or E % ell == 0}
        raw_crt = raw_data(E, H, p, ell)
        for t, cardinality in vetoes.items():
            assert cardinality == veto_count(raw_crt, t, ell), (E, p, ell, t)
        assert sum(vetoes.values()) == computed["veto_sum"][i]
        owned = {k for k in raw if all(k % t != 0 for t in earlier_primes)}
        exact_owned_union.update(owned)
        assert computed["lower"][i] <= len(owned)
        per_source.append({"ell": ell, "raw": len(raw), "veto_sum": sum(vetoes.values()),
                           "lower": computed["lower"][i], "exact_owned_credit": len(owned)})
    for i, ell in enumerate(bank):
        pairs = [len(raw_sets[ell] & raw_sets[t]) for t in bank[:i]]
        assert sum(pairs) == computed["earlier_raw_pair_sum"][i]
        assert pairs == [pair_count(raw_data(E, H, p, ell), E, p, ell, t)
                         for t in bank[:i]]
    assert computed["combined_lower"] <= len(exact_owned_union)
    return {"E": E, "p": p, "direct_raw_addresses": visits,
            "exact_owned_credit_union": len(exact_owned_union),
            "combined_lower": computed["combined_lower"],
            "raw_veto_and_pair_counts_match": True,
            "sources": per_source}


def point_diagnostic(point, primes, periods, bank):
    E, H = point["E"], point["H"]
    output_rows = []
    validations = []
    pattern_checks = []
    prime_index = {p: i for i, p in enumerate(primes)}
    for old in point["rows"]:
        p = old["p"]
        assert p in prime_index and E % p != 0
        assert old["A"] <= old["J"] <= old["O"]
        assert old["A"] <= old["old_b"]
        row = {k: old[k] for k in ("p", "earlier", "O", "C", "J", "A", "old_b")}
        row["rejected"] = old["J"] - old["A"]
        if p < 5:
            row.update(low_source_preserved=True, combined_lower=0,
                       prior_later_whole_max=0, incorporated_whole_max=0,
                       prior_whole_max=0, max_single=0, first_source_union_lower=0,
                       prior_later_whole_cap=old["old_b"], prior_whole_cap=old["old_b"],
                       short_single_cap=old["old_b"], short_union_cap=old["old_b"],
                       combined_cap=old["old_b"], joint_only_cap=old["old_b"])
            output_rows.append(row)
            continue
        earlier = primes[:prime_index[p]]
        raw_counts, veto_sums, lowers, pair_sums, first_floors = [], [], [], [], []
        for i, ell in enumerate(bank):
            data = raw_data(E, H, p, ell)
            raw = count_raw(data)
            vetoes = sum(veto_count(data, t, ell) for t in earlier
                         if t != ell or E % ell == 0)
            lower = max(0, raw - vetoes)
            overlap = sum(pair_count(data, E, p, ell, t) for t in bank[:i])
            raw_counts.append(raw)
            veto_sums.append(vetoes)
            lowers.append(lower)
            pair_sums.append(overlap)
            first_floors.append(max(0, lower - overlap))
        P, D = periods[p]
        stats = whole_pattern_counts(E, H, p, P, D, bank)
        later_whole, incorporated_whole = [], []
        if stats is not None:
            mass, incorporated_mass, exact_J = stats
            assert exact_J == old["J"], (E, p, exact_J, old["J"])
            pattern_checks.append({"p": p, "D": D, "joint_pattern_card": mass,
                                   "incorporated_pattern_cards": incorporated_mass,
                                   "exact_joint_window_card": exact_J})
        for ell in bank:
            n = max(0, min(H // p, (E - ell * ell) // p) + 1 - p)
            later_whole.append((n // (D * ell)) * stats[0]
                               if stats and p < ell and ell * ell <= E else 0)
            incorporated_whole.append((n // D) * stats[1][ell]
                                      if stats and ell < p and ell * ell <= E else 0)
        max_single = max(lowers, default=0)
        first_union = sum(first_floors)
        later_max = max(later_whole, default=0)
        incorporated_max = max(incorporated_whole, default=0)
        whole_max = max(later_max, incorporated_max)
        combined = max(first_union, max_single, whole_max)
        assert 0 <= combined <= row["rejected"] <= old["J"], (E, p, combined, row["rejected"])
        assert combined <= old["credit_union"][0], (E, p, combined, old["credit_union"][0])
        prior_later_cap = min(old["old_b"], old["J"] - later_max)
        prior_cap = min(old["old_b"], old["J"] - whole_max)
        cap = min(old["old_b"], prior_cap, old["J"] - combined)
        assert old["A"] <= cap <= prior_cap <= prior_later_cap <= old["old_b"]
        row.update(raw=raw_counts, veto_sum=veto_sums, lower=lowers,
                   earlier_raw_pair_sum=pair_sums, first_source_floor=first_floors,
                   later_whole_floor=later_whole, incorporated_whole_floor=incorporated_whole,
                   prior_later_whole_max=later_max, incorporated_whole_max=incorporated_max,
                   prior_whole_max=whole_max, max_single=max_single,
                   first_source_union_lower=first_union, combined_lower=combined,
                   joint_only_cap=min(old["old_b"], old["J"]),
                   prior_later_whole_cap=prior_later_cap, prior_whole_cap=prior_cap,
                   short_single_cap=min(old["old_b"], prior_cap, old["J"] - max_single),
                   short_union_cap=min(old["old_b"], prior_cap, old["J"] - max(max_single, first_union)),
                   combined_cap=cap)
        if (point["M"] == 2097153 and p in SELECTED_OWNERS) or (
                point["M"] == 111546646 and p == 1009):
            validations.append(validate_selected(E, H, p, bank, earlier, row))
        output_rows.append(row)
    assert sum(r["A"] for r in output_rows) == point["actual_losses"]
    assert point["winners"] + sum(r["A"] for r in output_rows) == point["supply"]
    assert sum(r["A"] for r in output_rows if r["earlier"]) == point["actual_earlier_losses"]
    metrics = {}
    for field in ("old_b", "joint_only_cap", "prior_later_whole_cap", "prior_whole_cap",
                  "short_single_cap", "short_union_cap", "combined_cap"):
        full = sum(r[field] for r in output_rows)
        earlier = sum(r[field] for r in output_rows if r["earlier"])
        combined = earlier + point["guarded_last_source_capacity"]
        metrics[field] = {"full_cap": full, "earlier_cap": earlier,
                          "guarded_final_capacity": point["guarded_last_source_capacity"],
                          "guarded_combined_cap": combined,
                          "supply_minus_guarded_cap": point["supply"] - combined,
                          "candidate_floor": max(0, point["supply"] - earlier),
                          "strict_margin": combined < point["supply"]}
    selected = []
    for p in SELECTED_OWNERS:
        row = next((r for r in output_rows if r["p"] == p), None)
        selected.append(row if row else {"p": p, "status": "pruned because p divides E",
                                         "p_divides_E": E % p == 0})
    high = [r for r in output_rows if r["p"] >= 5]
    return {"M": point["M"], "E": E, "H": H, "anchor_E": point["anchor_E"],
            "supply": point["supply"], "winners_from_frozen_ledger": point["winners"],
            "actual_losses_from_frozen_ledger": point["actual_losses"],
            "last_source_q": point["q"], "next_source_r": point["r"],
            "metrics": metrics,
            "efficacy": {"owner_rows": len(output_rows),
                         "rows_with_positive_single_short_floor": sum(r["max_single"] > 0 for r in high),
                         "rows_with_positive_first_source_floor": sum(r["first_source_union_lower"] > 0 for r in high),
                         "rows_where_additive_floor_exceeds_single_max":
                             sum(r["first_source_union_lower"] > r["max_single"] for r in high),
                         "rows_with_short_gain_over_previous_whole_period_cap":
                             sum(r["combined_cap"] < r["prior_whole_cap"] for r in high),
                         "full_cap_reduction_from_short_counts":
                             metrics["prior_whole_cap"]["full_cap"] - metrics["combined_cap"]["full_cap"],
                         "high_rows_with_all_single_short_floors_zero":
                             sum(r["max_single"] == 0 for r in high)},
            "small_period_pattern_checks": pattern_checks,
            "selected_owners": selected, "independent_progression_checks": validations,
            "rows": output_rows}


def write_report(path, data):
    lines = ["# Short-window proper credit: four frozen targets", "",
             "**Finite arithmetic evidence.** This diagnostic reuses the frozen per-owner "
             "O/C/J/A counts in `PromotionCapacityDiagnostic.json`. It does not rerun the large "
             "sieve, query primality of reflected addresses, certify a new prefix, or prove a uniform tail margin.", "",
             "## Exact arithmetic evaluated", "",
             "The source bank is Q={" + ", ".join(map(str, data["credit_bank"])) + "}. For each nonresonant "
             "prime owner p≥5, the raw source row uses k∈[p,min(⌊H/p⌋,⌊(E−ℓ²)/p⌋)], "
             "the actual collision mask modulo 12, and p·k≡E (mod ℓ). Exact CRT interval counts "
             "give raw cardinalities and each veto count for primes t<p dividing k. The self-veto "
             "t=ℓ is omitted exactly when ℓ∤E. The diagonal ℓ=p is empty because these owner rows "
             "already satisfy p∤E. The low p=3 row retains its frozen exact aligned cap.", "",
             "The single-source lower bound is Lℓ=max(0,rawℓ−Σ vetoℓ,t). The first-source additive "
             "floor is U_L=Σℓ max(0,Lℓ−Σt<ℓ |rawℓ∩rawt|). The pair count uses "
             "lcm(12,ℓ,t) and ℓ's square clip. The retained credit is max(U_L,maxℓ Lℓ," 
             "later whole-period maximum, incorporated whole-period maximum). Each final row is "
             "capped by both the old collision bound and J minus this retained credit.", "",
             "Incorporated whole-period coefficients are counted in the exact small original pattern "
             "only where a complete period fits. No unproved |R|/(ℓ−1) replacement is used.", "",
             "## Global promotion comparison", "",
             "Every displayed cap is the earlier-owner cap plus the guarded final-source capacity. "
             "The final capacity is one at each of these frozen points.", "",
             "| M | Supply | Old collision cap + final | Prior later floor cap + final | Both whole-period caps + final | Short combined cap + final | Supply − short cap |",
             "|---:|---:|---:|---:|---:|---:|---:|"]
    for p in data["points"]:
        m = p["metrics"]
        vals = [m[k]["guarded_combined_cap"] for k in
                ("old_b", "prior_later_whole_cap", "prior_whole_cap", "combined_cap")]
        lines.append(f"| {p['M']:,} | {p['supply']:,} | " + " | ".join(f"{v:,}" for v in vals)
                     + f" | {m['combined_cap']['supply_minus_guarded_cap']:+,} |")
    lines += ["", "| M | Single-short floor cap + final | Additive/fallback cap + final | Owners improved beyond whole periods | Full-cap reduction from short counts |",
              "|---:|---:|---:|---:|---:|"]
    for p in data["points"]:
        m, e = p["metrics"], p["efficacy"]
        lines.append(f"| {p['M']:,} | {m['short_single_cap']['guarded_combined_cap']:,} | "
                     f"{m['combined_cap']['guarded_combined_cap']:,} | "
                     f"{e['rows_with_short_gain_over_previous_whole_period_cap']:,} | "
                     f"{e['full_cap_reduction_from_short_counts']:,} |")
    strict = [p for p in data["points"] if p["metrics"]["combined_cap"]["strict_margin"]]
    lines += ["", f"The final arithmetic margin is strict at {len(strict)} of these four targets. "
              "These are comparisons of the stated conservative formulas against saved supply counts; "
              "a positive observed winner count does not replace a missing cap margin.", "",
              "## Selected owners", "",
              "The previous later-source whole-period term vanishes on many short windows. "
              "The table separates recovery from incorporated whole periods and recovery from the new small-modulus counts.", "",
              "| M | p | J | Actual rejected J−A | Later whole max | Incorporated whole max | max Lℓ | U_L | Retained credit | New row cap |",
              "|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|"]
    for p in data["points"]:
        for row in p["selected_owners"]:
            if "status" in row:
                lines.append(f"| {p['M']:,} | {row['p']} | pruned: p∣E | — | — | — | — | — | — | — |")
            else:
                fields = [row[k] for k in ("J", "rejected", "prior_later_whole_max",
                          "incorporated_whole_max", "max_single", "first_source_union_lower",
                          "combined_lower", "combined_cap")]
                lines.append(f"| {p['M']:,} | {row['p']} | " + " | ".join(f"{v:,}" for v in fields) + " |")
    lines += ["", "## Directly measured credit retained by the lower bound", "",
              "These selected exact Q-union counts use cofactor progression enumeration and ownership "
              "vetoes only. Here exact means finite enumeration by this diagnostic; these numerical "
              "counts are not Lean certificates or formal coverage results. They make the arithmetic "
              "loss visible without testing reflected primality.", "",
              "| M | p | Exact owned credit union for this Q | Retained lower bound | Credit omitted by this bound |",
              "|---:|---:|---:|---:|---:|"]
    for p in data["points"]:
        for check in p["independent_progression_checks"]:
            exact, lower = check["exact_owned_credit_union"], check["combined_lower"]
            lines.append(f"| {p['M']:,} | {check['p']} | {exact:,} | {lower:,} | {exact-lower:,} |")
    lines += ["", "## What limits this bound", "",
              "The raw collision carriers retain their short tails exactly, so a zero full-period quotient "
              "does not force the new single-source floor to vanish. The remaining loss is caused by the "
              "one-veto-at-a-time subtraction: a cofactor divisible by several earlier primes is charged "
              "several times before subtraction is truncated at zero. Similarly, raw pair intersections "
              "can overestimate overlap between the owned credit rows. The additive first-source floor "
              "is valid but can discard later-source contributions when those ceilings exceed their individual floors.", "",
              "At M=111,546,646 and p=1009, all nine current single-source floors vanish, "
              "although their exact owned credit union contains 3,096 addresses. For ℓ=5 alone, "
              "the raw count is 3,651 and the summed veto count is 4,243, while the exact owned "
              "credit count is 1,298. This identifies repeated veto charging as a concrete loss "
              "of usable credit. Adding further sources does not tighten these existing veto sums; "
              "a sharper veto-union ceiling would target the measured loss directly. "
              "The optional bank through 59 was not run.", "",
              "## Formal interface still to complete", "",
              "The compiled ShortWindowCredit module identifies raw and individual-veto sets with their "
              "small-modulus windows. The compiled ShortCreditUnion module proves the first-source partition "
              "and the conservative union floor using cardinalities of actual raw-set intersections. "
              "This diagnostic evaluates those pair cardinalities by the exact CRT interval formula at "
              "lcm(12,ℓ,t), and checks selected cases by direct enumeration. A dedicated Lean equality "
              "connecting each physical raw-pair intersection to that clipped CRT window has not yet "
              "been supplied. The finite computations do not fill that formal interface gap. Even after "
              "that bridge is proved, the four observed strict-margin deficits remain quantitative obligations.", "",
              "## Independent finite checks and resources", "",
              "Direct progression enumeration checks every selected source's raw row, every individual earlier-prime veto, "
              "and all selected source-pair intersections for p=17,19,101,1009 at M=2,097,153, plus p=1009 "
              "at M=111,546,646. This also counts the exact owned credit union on those modest rows, without "
              "testing reflected primality. The JSON preserves every owner result and each selected validation.", "",
              f"Direct validation visits {data['resources']['direct_raw_addresses']:,} raw addresses in total. "
              f"The run uses one CPU, peaks at {data['resources']['peak_rss_kib']:,} KiB RSS, "
              f"and takes {data['resources']['elapsed_seconds']:.3f} seconds. The only prime table constructed "
              f"ends at {data['resources']['small_prime_table_horizon']:,}; it supplies source labels and veto primes.", "",
              "The smaller anchor E≤4,194,304 retains its independently compiled status. "
              "The larger anchor E≤223,093,290 remains source-inspected only. No anchor status is changed by this diagnostic.", "",
              "Reproduce with `python ShortWindowCreditDiagnostic.py` in this directory. "
              "The default bank ends at 31. All frozen inputs and referenced source hashes are checked for changes during the run.", ""]
    path.write_text("\n".join(lines))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--bank-max", type=int, default=31)
    args = parser.parse_args()
    if args.bank_max not in (31, 59):
        raise ValueError("This focused diagnostic permits only the planned bank horizons 31 or 59.")
    resource.setrlimit(resource.RLIMIT_AS, (512 * 1024**2, 512 * 1024**2))
    if hasattr(os, "sched_getaffinity"):
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    started = time.monotonic()
    here = Path(__file__).resolve().parent
    root = here.parent
    frozen = here / "PromotionCapacityDiagnostic.json"
    frozen_hash = digest(frozen)
    previous = json.loads(frozen.read_text())
    assert [p["M"] for p in previous["points"]] == [2097153, 2097154, 111546646, 111546648]
    names = ("ShortWindowCredit", "ShortCreditUnion", "ProperCreditClock", "ProperCreditBudget",
             "IncorporatedCreditClock", "JointPlacementCredit", "PromotionOwnerLedger")
    source_hashes = {f"MURClosure/{name}.lean": digest(root / "MURClosure" / f"{name}.lean")
                     for name in names}
    horizon = max(p["q"] for p in previous["points"])
    primes = small_primes(horizon)
    bank = [p for p in primes if 5 <= p <= args.bank_max]
    periods = {}
    primorial = 1
    for p in primes:
        periods[p] = (primorial, math.lcm(primorial, 12))
        primorial *= p
    points = []
    for p in previous["points"]:
        result = point_diagnostic(p, primes, periods, bank)
        points.append(result)
        m = result["metrics"]["combined_cap"]
        print(f"M={p['M']}: combined={m['guarded_combined_cap']} "
              f"supply={p['supply']} margin={m['supply_minus_guarded_cap']}", flush=True)
    assert digest(frozen) == frozen_hash
    for relative, sha in source_hashes.items():
        assert digest(root / relative) == sha, f"Source changed during run: {relative}"
    result = {"status": "Finite deterministic arithmetic evidence, not a Lean proof, prefix certificate, or uniform tail bound.",
              "credit_bank": bank, "bank_max": args.bank_max,
              "frozen_input": {"path": frozen.name, "sha256": frozen_hash},
              "source_sha256": source_hashes,
              "diagnostic_sha256": {Path(__file__).name: digest(Path(__file__))},
              "anchor_provider_status": previous["anchor_provider_status"],
              "formulas": {"lower": "max(0,raw_ell - sum individual earlier-prime veto counts)",
                           "first_source_union_lower": "sum_ell max(0,lower_ell - sum_{t in Q,t<ell} raw_pair(ell,t))",
                           "combined_lower": "max(first_source_union_lower,max single lower,max later whole floor,max incorporated whole floor)",
                           "row_cap": "min(old_b,previous whole-period cap,J-combined_lower)",
                           "promotion_cap": "sum earlier-owner row caps + guarded final-source capacity"},
              "points": points,
              "checks": {"frozen_input_unchanged": True, "referenced_sources_unchanged": True,
                         "no_large_sieve_rerun": True, "no_reflected_primality_queries": True,
                         "all_combined_floors_le_saved_rejected_counts": True,
                         "all_combined_floors_le_saved_larger_source_unions": True,
                         "all_new_caps_bound_actual_losses": True, "row_nonregression": True,
                         "source_three_exact_row_preserved": True,
                         "all_raw_veto_pair_progression_checks_pass": True,
                         "small_period_joint_counts_match_frozen_ledger": True},
              "resources": {"cpu_count": 1, "address_space_limit_mib": 512,
                            "small_prime_table_horizon": horizon,
                            "direct_raw_addresses": sum(c["direct_raw_addresses"] for p in points
                                                        for c in p["independent_progression_checks"]),
                            "peak_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                            "elapsed_seconds": time.monotonic() - started},
              "limits": ["Four frozen targets only; no new adaptive scan.",
                         "Saved O/C/J/A and prime supply counts are reused as prior finite evidence.",
                         "Pattern coefficients are counted directly only for small periods that fit; no unproved density formula is used.",
                         "Exact selected owned-credit union counts are finite enumeration, not Lean certificates or formal coverage.",
                         "The formal bound uses physical raw-pair intersection cardinalities; a dedicated Lean equality with the numerical small-CRT pair formula is still missing.",
                         "The veto and pair-intersection union bounds can be conservative.",
                         "No uniform strict margin or new anchor certificate is established."]}
    out = here / "ShortWindowCreditDiagnostic.json"
    out.write_text(json.dumps(result, indent=2) + "\n")
    write_report(here / "ShortWindowCreditDiagnostic.md", result)
    print(json.dumps(result["resources"]), flush=True)


if __name__ == "__main__":
    main()
