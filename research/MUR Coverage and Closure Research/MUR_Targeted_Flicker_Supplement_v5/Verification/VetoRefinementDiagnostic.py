#!/usr/bin/env python3
"""Finite grouped-veto arithmetic on the frozen short-credit diagnostics.

No large sieve or reflected-address primality queries are used. Exact grouped
counts use small-block inclusion/exclusion with CRT interval counts; modest
pilot rows are independently enumerated. Numerical results are not Lean
certificates or uniform margin claims.
"""

import argparse
from functools import lru_cache
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
import time


HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
_spec = importlib.util.spec_from_file_location("frozen_short_credit", HERE / "ShortWindowCreditDiagnostic.py")
SHORT = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(SHORT)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


@lru_cache(maxsize=None)
def block_terms(block):
    terms = [(1, 1)]
    for prime in block:
        terms += [(product * prime, -sign) for product, sign in terms.copy()]
    return tuple(terms)


def raw_multiple_count(raw, ell, divisor):
    lo, hi, period, residues, _ = raw
    if not residues or hi < lo or divisor % 2 == 0 or divisor % 3 == 0:
        return 0
    common = math.gcd(period, divisor)
    reduced = divisor // common
    if reduced == 1:
        return sum(SHORT.interval_count(lo, hi, r, period) for r in residues if r % common == 0)
    inv = SHORT.inverse(period // common, reduced)
    return sum(SHORT.interval_count(lo, hi,
                                   r + period * ((-(r // common) * inv) % reduced), period * reduced)
               for r in residues if r % common == 0)


def raw_pair_data(E, H, p, ell, t):
    assert t < ell
    lo, hi, period, residues, _ = SHORT.raw_data(E, H, p, ell)
    if not residues or t == p:
        return lo, hi, period * t, (), None
    phase_t = E * SHORT.inverse(p % t, t) % t
    inv = SHORT.inverse(period, t)
    combined = tuple(r + period * (((phase_t - r) * inv) % t) for r in residues)
    return lo, hi, period * t, combined, None


def grouped_pair_count(E, H, p, ell, t, primes, threshold):
    # Union of the two effective source blocks: the other source's block
    # includes any omitted nonresonant self-veto, which is empty anyway.
    block_union = [v for v in primes if 5 <= v < p and v <= threshold]
    data = raw_pair_data(E, H, p, ell, t)
    return grouped_multiple_count(data, ell, block_union)


def grouped_multiple_count(raw, ell, block, extra=1):
    result = sum(sign * raw_multiple_count(raw, ell, product * extra)
                 for product, sign in block_terms(tuple(block)))
    assert result >= 0
    return result


def grouped_row(E, H, p, ell, primes, threshold):
    sources = [t for t in primes if t < p and (t != ell or E % ell == 0)]
    # Sources 2 and 3 have empty vetoes on the retained mod-12 unit carrier.
    block = [t for t in sources if 5 <= t <= threshold]
    remaining = [t for t in sources if t > threshold and t >= 5]
    raw = SHORT.raw_data(E, H, p, ell)
    grouped = grouped_multiple_count(raw, ell, block)
    remaining_counts = {t: grouped_multiple_count(raw, ell, block, t) for t in remaining}
    remaining_sum = sum(remaining_counts.values())
    lower = max(0, grouped - remaining_sum)
    return {"ell": ell, "block": block, "grouped_raw": grouped,
            "remaining_veto_sum": remaining_sum, "lower": lower}, remaining_counts


def pilot(data, threshold):
    point = next(p for p in data["points"] if p["M"] == 111546646)
    row = next(r for r in point["rows"] if r["p"] == 1009)
    E, H, p = point["E"], point["H"], row["p"]
    bank = data["credit_bank"]
    primes = SHORT.small_primes(p - 1)
    sources = []
    exact_union = set()
    grouped_sets = {}
    total_raw = 0
    for index, ell in enumerate(bank):
        calc, remaining_counts = grouped_row(E, H, p, ell, primes, threshold)
        raw = SHORT.enumerate_raw(E, H, p, ell)
        total_raw += len(raw)
        grouped = [k for k in raw if all(k % t != 0 for t in calc["block"])]
        grouped_sets[ell] = set(grouped)
        assert len(grouped) == calc["grouped_raw"]
        for t, count in remaining_counts.items():
            assert sum(k % t == 0 for k in grouped) == count
        owned = {k for k in raw if all(k % t != 0 for t in primes)}
        exact_union.update(owned)
        assert row["lower"][index] <= calc["lower"] <= len(owned)
        calc.update(old_raw=row["raw"][index], old_veto_sum=row["veto_sum"][index],
                    old_lower=row["lower"][index], exact_owned_credit=len(owned))
        sources.append(calc)
    pair_sums = []
    for i, ell in enumerate(bank):
        pairs = [grouped_pair_count(E, H, p, ell, t, primes, threshold) for t in bank[:i]]
        assert pairs == [len(grouped_sets[ell] & grouped_sets[t]) for t in bank[:i]]
        assert sum(pairs) <= row["earlier_raw_pair_sum"][i]
        pair_sums.append(sum(pairs))
    first = [max(0, src["lower"] - pair_sums[i]) for i, src in enumerate(sources)]
    combined = max(row["combined_lower"], max(s["lower"] for s in sources), sum(first))
    assert combined <= len(exact_union)
    return {"M": point["M"], "p": p, "block_threshold": threshold,
            "sources": sources, "grouped_pair_sums": pair_sums,
            "first_source_floors_with_grouped_pair_ceilings": first,
            "first_source_floor_with_original_raw_pairs": sum(max(0, src["lower"] - row["earlier_raw_pair_sum"][i])
                                                                 for i, src in enumerate(sources)),
            "max_single": max(s["lower"] for s in sources), "first_source_floor": sum(first),
            "combined_lower": combined, "old_combined_lower": row["combined_lower"],
            "exact_owned_union": len(exact_union), "new_row_cap": min(row["combined_cap"], row["J"] - combined),
            "old_row_cap": row["combined_cap"], "actual_aligned_losses": row["A"],
            "direct_raw_memberships": total_raw, "all_grouped_counts_and_vetoes_match_enumeration": True}


def constrain():
    resource.setrlimit(resource.RLIMIT_AS, (512 * 1024**2, 512 * 1024**2))
    allowed = sorted(os.sched_getaffinity(0))
    # Exactly the first CPU among the same first-six pool used by run_lean.py.
    os.sched_setaffinity(0, {allowed[0]})


def run_backend(data, threshold):
    bank = data["credit_bank"]
    parts = [f"{len(data['points'])} {len(bank)} {threshold}", " ".join(map(str, bank))]
    for point in data["points"]:
        parts.append(f"{point['M']} {point['E']} {point['H']} {len(point['rows'])}")
        parts.append(" ".join(str(row["p"]) for row in point["rows"]))
    with tempfile.TemporaryDirectory(prefix="veto-refinement-") as temporary:
        binary = Path(temporary) / "grouped-counts"
        subprocess.run(["g++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror",
                        str(HERE / "VetoRefinementDiagnostic.cpp"), "-o", str(binary)], check=True)
        result = subprocess.run([str(binary)], input="\n".join(parts) + "\n", text=True,
                                stdout=subprocess.PIPE, check=True)
    return json.loads(result.stdout)


def validate_full_row(point, row, bank, threshold):
    E, H, p = point["E"], point["H"], row["p"]
    primes = SHORT.small_primes(p - 1)
    grouped_sets = {}
    exact_union = set()
    per_source = []
    for i, ell in enumerate(bank):
        raw = SHORT.enumerate_raw(E, H, p, ell)
        block = [t for t in primes if 5 <= t <= threshold and (t != ell or E % ell == 0)]
        grouped = {k for k in raw if all(k % t != 0 for t in block)}
        remaining = [t for t in primes if t > threshold and (t != ell or E % ell == 0)]
        sum_veto = sum(sum(k % t == 0 for k in grouped) for t in remaining)
        assert len(grouped) == row["grouped_raw"][i]
        assert sum_veto == row["remaining_veto_sum"][i]
        owned = {k for k in raw if all(k % t != 0 for t in primes)}
        assert row["lower"][i] <= len(owned)
        exact_union.update(owned)
        grouped_sets[ell] = grouped
        per_source.append({"ell": ell, "raw": len(raw), "grouped_raw": len(grouped),
                           "summed_remaining_vetoes": sum_veto, "lower": row["lower"][i],
                           "exact_owned_credit": len(owned),
                           "actual_remaining_veto_union": len(grouped) - len(owned),
                           "remaining_veto_overcharge": sum_veto - (len(grouped) - len(owned))})
    for i, ell in enumerate(bank):
        overlap = sum(len(grouped_sets[ell] & grouped_sets[t]) for t in bank[:i])
        assert overlap == row["grouped_pair_sum"][i]
    assert row["combined_lower"] <= len(exact_union)
    return {"p": p, "exact_owned_credit_union": len(exact_union),
            "previous_lower": row["previous_lower"], "new_lower": row["combined_lower"],
            "remaining_union_gap": len(exact_union) - row["combined_lower"],
            "sources": per_source, "all_group_veto_pair_counts_match_direct_enumeration": True}


def merge_points(previous, backend, threshold):
    points = []
    for old_point, numeric in zip(previous["points"], backend["points"]):
        assert old_point["M"] == numeric["M"]
        rows = []
        validations = []
        for old, new in zip(old_point["rows"], numeric["rows"]):
            assert old["p"] == new["p"]
            p = old["p"]
            row = {"p": p, "earlier": old["earlier"], "J": old["J"], "A": old["A"],
                   "rejected": old["J"] - old["A"], "previous_lower": old["combined_lower"],
                   "previous_cap": old["combined_cap"]}
            row.update({k: v for k, v in new.items() if k != "p"})
            if p < 5:
                row.update(low_source_preserved=True, combined_lower=0, max_single=0, first_source_union_lower=0,
                           first_source_with_original_pair_ceilings=0, grouped_single_cap=old["combined_cap"],
                           grouped_original_pair_cap=old["combined_cap"], combined_cap=old["combined_cap"])
            else:
                for i in range(len(previous["credit_bank"])):
                    assert old["lower"][i] <= new["lower"][i]
                    assert new["grouped_pair_sum"][i] <= old["earlier_raw_pair_sum"][i]
                    assert new["first_source_floor"][i] >= old["first_source_floor"][i]
                max_single = max(new["lower"])
                first_sum = sum(new["first_source_floor"])
                old_pairs_first = sum(max(0, new["lower"][i] - old["earlier_raw_pair_sum"][i])
                                      for i in range(len(previous["credit_bank"])))
                combined = max(old["combined_lower"], max_single, first_sum)
                assert combined <= row["rejected"]
                cap = min(old["combined_cap"], row["J"] - combined)
                assert row["A"] <= cap <= old["combined_cap"]
                row.update(max_single=max_single, first_source_union_lower=first_sum,
                           first_source_with_original_pair_ceilings=old_pairs_first,
                           combined_lower=combined, combined_cap=cap,
                           grouped_single_cap=min(old["combined_cap"], row["J"] - max_single),
                           grouped_original_pair_cap=min(old["combined_cap"], row["J"] -
                                                         max(old["combined_lower"], max_single, old_pairs_first)))
                if (old_point["M"] == 2097153 and p in SHORT.SELECTED_OWNERS) or (
                        old_point["M"] == 111546646 and p == 1009):
                    validations.append(validate_full_row(old_point, row, previous["credit_bank"], threshold))
            rows.append(row)
        assert sum(row["A"] for row in rows) == old_point["actual_losses_from_frozen_ledger"]
        assert old_point["winners_from_frozen_ledger"] + sum(row["A"] for row in rows) == old_point["supply"]
        final_capacity = old_point["metrics"]["combined_cap"]["guarded_final_capacity"]
        metrics = {}
        for field in ("previous_cap", "grouped_single_cap", "grouped_original_pair_cap", "combined_cap"):
            full = sum(row[field] for row in rows)
            earlier = sum(row[field] for row in rows if row["earlier"])
            combined = earlier + final_capacity
            metrics[field] = {"full_cap": full, "earlier_cap": earlier,
                              "guarded_last_capacity": final_capacity, "guarded_combined_cap": combined,
                              "supply_minus_guarded_cap": old_point["supply"] - combined,
                              "candidate_floor": max(0, old_point["supply"] - earlier),
                              "strict_margin": combined < old_point["supply"]}
        assert metrics["previous_cap"]["guarded_combined_cap"] == old_point["metrics"]["combined_cap"]["guarded_combined_cap"]
        selected = []
        for p in SHORT.SELECTED_OWNERS:
            row = next((r for r in rows if r["p"] == p), None)
            selected.append(row if row else {"p": p, "status": "pruned because p divides E"})
        points.append({"M": old_point["M"], "E": old_point["E"], "H": old_point["H"],
                       "supply": old_point["supply"], "last_source_q": old_point["last_source_q"],
                       "next_source_r": old_point["next_source_r"], "metrics": metrics,
                       "efficacy": {"owner_rows": len(rows),
                                    "rows_improved": sum(r["combined_cap"] < r["previous_cap"] for r in rows),
                                    "rows_with_further_gain_from_grouped_pair_ceilings":
                                        sum(r["combined_cap"] < r["grouped_original_pair_cap"] for r in rows),
                                    "full_cap_reduction": metrics["previous_cap"]["full_cap"] - metrics["combined_cap"]["full_cap"]},
                       "selected_owners": selected, "direct_progression_validation": validations, "rows": rows})
    return points


def write_report(path, data):
    lines = ["# Grouped veto refinement on four frozen targets", "",
             "**Finite arithmetic evidence, not a Lean numerical certificate or a uniform margin claim.** "
             "The computation reuses the fixed nine-source bank through 31, the same four targets, and all "
             "saved owner/supply counts. It performs no large sieve and no reflected-address primality queries.", "",
             "## Chosen block and arithmetic", "",
             "The grouped block B contains the primes at most 13. For each source ℓ it is intersected with "
             "the existing earlier-veto source set. Primes 2 and 3 already have empty vetoes on the raw "
             "mod-12 unit carrier. The nonresonant self-veto is omitted exactly as in the existing definitions.", "",
             "Write Gℓ=rawℓ minus the union of grouped vetoes. The refined single-source floor is "
             "L_B,ℓ=max(0,|Gℓ|−Σ_remaining |Gℓ∩veto_t|). Every count is evaluated by exact CRT interval "
             "arithmetic and finite inclusion–exclusion over at most four effective small primes. "
             "Pair ceilings are tightened to |Gℓ∩Gt|, using avoidance of the union of the two effective "
             "blocks and both proper square clips. The additive floor is Σℓ max(0,L_B,ℓ−Σt<ℓ|Gℓ∩Gt|). "
             "The retained credit is the maximum of the frozen previous credit, the largest grouped single "
             "floor, and this grouped additive floor. The previous row cap is retained by a minimum.", "",
             "## Pilot choice at M=111,546,646, p=1009", "",
             "The exact owned credit union for the fixed Q contains 3,096 addresses on this selected row. "
             "The existing lower bound was zero. The following finite pilot justified the modest block through 13.", "",
             "| Block limit | ell=5 grouped raw | Remaining veto sum | ell=5 floor | Retained union floor | Exact owned Q-union |",
             "|---:|---:|---:|---:|---:|---:|"]
    for item in data["pilot"]:
        s = item["sources"][0]
        lines.append(f"| {item['block_threshold']} | {s['grouped_raw']:,} | {s['remaining_veto_sum']:,} | "
                     f"{s['lower']:,} | {item['combined_lower']:,} | {item['exact_owned_union']:,} |")
    lines += ["", "All pilot grouped raw counts, every remaining-veto count, and every grouped pair count "
              "were independently checked by cofactor progression enumeration. Exact here means finite "
              "arithmetic enumeration, not a newly certified Lean coverage result.", "",
              "## Full four-target promotion comparison", "",
              "Each cap below is the earlier-owner sum plus the unchanged guarded final-source capacity, "
              "which is one at all four points. The final source is not silently replaced by its observed zero-loss row.", "",
              "| M | Supply | Frozen previous cap | Grouped singles only | Grouped floors with original raw pairs | Full grouped floor and pairs | Supply minus new cap |",
              "|---:|---:|---:|---:|---:|---:|---:|"]
    for pt in data["points"]:
        vals = [pt["metrics"][k]["guarded_combined_cap"] for k in
                ("previous_cap", "grouped_single_cap", "grouped_original_pair_cap", "combined_cap")]
        lines.append(f"| {pt['M']:,} | {pt['supply']:,} | " + " | ".join(f"{v:,}" for v in vals)
                     + f" | {pt['metrics']['combined_cap']['supply_minus_guarded_cap']:+,} |")
    strict = sum(p["metrics"]["combined_cap"]["strict_margin"] for p in data["points"])
    lines += ["", f"The new strict arithmetic margin holds at {strict} of the four sampled targets. "
              "Every new row cap bounds the saved actual losses and is at most its frozen previous cap. "
              "This is fixed-Q nonregression; no claim of monotonicity under arbitrary changes to Q is made.", "",
              "## Selected owners", "",
              "| M | p | J | Actual rejected J−A | Previous credit | New credit | Previous cap | New cap |",
              "|---:|---:|---:|---:|---:|---:|---:|---:|"]
    for pt in data["points"]:
        for row in pt["selected_owners"]:
            if row.get("status"):
                lines.append(f"| {pt['M']:,} | {row['p']} | pruned: p divides E | — | — | — | — | — |")
            else:
                vals = [row[k] for k in ("J", "rejected", "previous_lower", "combined_lower", "previous_cap", "combined_cap")]
                lines.append(f"| {pt['M']:,} | {row['p']} | " + " | ".join(f"{v:,}" for v in vals) + " |")
    lines += ["", "## Remaining veto loss on independently enumerated rows", "",
              "| M | p | Exact owned Q-union | Previous floor | Grouped floor | Credit still omitted |",
              "|---:|---:|---:|---:|---:|---:|"]
    for pt in data["points"]:
        for check in pt["direct_progression_validation"]:
            lines.append(f"| {pt['M']:,} | {check['p']} | {check['exact_owned_credit_union']:,} | "
                         f"{check['previous_lower']:,} | {check['new_lower']:,} | {check['remaining_union_gap']:,} |")
    lines += ["", "For the obstructed p=1009 row at M=111,546,646 and ell=5, grouping through 13 leaves "
              "2,628 raw addresses and an actual remaining-veto union of 1,330, hence 1,298 owned credits. "
              "The residual single-veto sum is 2,247: the remaining 917 repeated charges exactly explain "
              "the gap between the single-source floor 381 and its exact owned count 1,298. "
              "Grouping therefore recovers real credit while leaving a measurable residual overlap problem. "
              "The exact first-veto partition is a suitable place to account for that residual; no additional "
              "block beyond 13, source bank beyond 31, or pair-correction scan was performed here.", "",
              "## Verification scope and resources", "",
              "The helper uses general CRT compatibility checks, integer floor division, and small-block "
              "inclusion–exclusion. Python independently enumerates the selected raw/grouped cofactor "
              "progressions and all remaining vetoes and grouped pairs. Numerical counts are not Lean "
              "certificates. The source manifest records the formal definitions and clock/ledger modules "
              "used as the mathematical interface; formal verification of those general statements is separate "
              "from this finite execution.", "",
              f"The arithmetic helper took {data['resources']['cpp_elapsed_seconds']:.3f} seconds. "
              f"The total run including compilation and independent checks took {data['resources']['elapsed_seconds']:.3f} seconds, "
              f"using one CPU in affinity {data['resources']['affinity']} and peak parent/child RSS "
              f"{data['resources']['parent_peak_rss_kib']:,}/{data['resources']['child_peak_rss_kib']:,} KiB. "
              "The address-space limit was 512 MiB. The only prime-label table ends at 10,559.", "",
              "The E≤4,194,304 anchor retains its previously compiled status; the E≤223,093,290 anchor "
              "remains source-inspected only. These finite comparisons do not change either status.", "",
              "Reproduce with `python VetoRefinementDiagnostic.py`. The wrapper compiles the adjacent C++17 "
              "helper into a temporary directory and deletes the executable afterward. `--pilot` evaluates "
              "only the three stated pilot blocks. All frozen inputs and referenced source files remain unchanged.", ""]
    path.write_text("\n".join(lines))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--pilot", action="store_true")
    args = parser.parse_args()
    constrain()
    started = time.monotonic()
    frozen = HERE / "ShortWindowCreditDiagnostic.json"
    frozen_hash = sha256(frozen)
    data = json.loads(frozen.read_text())
    assert data["bank_max"] == 31
    pilots = [pilot(data, threshold) for threshold in (7, 11, 13)]
    for item in pilots:
        first = item["sources"][0]
        print(f"B<={item['block_threshold']}: ell5 G={first['grouped_raw']} "
              f"remaining={first['remaining_veto_sum']} L={first['lower']}; "
              f"union_lower={item['combined_lower']} exact_union={item['exact_owned_union']}", flush=True)
    assert sha256(frozen) == frozen_hash
    result = {"status": "Finite grouped-veto arithmetic; not a Lean proof or uniform margin estimate.",
              "credit_bank": data["credit_bank"], "pilot": pilots,
              "frozen_input": {"path": frozen.name, "sha256": frozen_hash},
              "resources": {"cpu_count": 1, "affinity": sorted(os.sched_getaffinity(0)),
                            "peak_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                            "elapsed_seconds": time.monotonic() - started}}
    if args.pilot:
        (HERE / "VetoRefinementDiagnostic.json").write_text(json.dumps(result, indent=2) + "\n")
        return
    source_names = ("VetoOwnerLedger", "VetoCreditBudget", "GroupedVetoClock",
                    "ShortWindowCredit", "ShortCreditUnion")
    source_hashes = {f"MURClosure/{name}.lean": sha256(HERE.parent / "MURClosure" / f"{name}.lean")
                     for name in source_names}
    backend = run_backend(data, 13)
    points = merge_points(data, backend, 13)
    for relative, expected in source_hashes.items():
        assert sha256(HERE.parent / relative) == expected, f"Source changed during run: {relative}"
    assert sha256(frozen) == frozen_hash
    for point in points:
        m = point["metrics"]["combined_cap"]
        print(f"M={point['M']}: new grouped cap={m['guarded_combined_cap']} "
              f"margin={m['supply_minus_guarded_cap']}", flush=True)
    result.update(block_threshold=13, requested_block=SHORT.small_primes(13), points=points,
                  source_sha256=source_hashes,
                  diagnostic_sha256={f"VetoRefinementDiagnostic{suffix}": sha256(HERE / f"VetoRefinementDiagnostic{suffix}")
                                     for suffix in (".py", ".cpp")},
                  anchor_provider_status=data["anchor_provider_status"],
                  checks={"frozen_input_unchanged": True, "formal_sources_unchanged": True,
                          "no_large_sieve": True, "no_reflected_primality_queries": True,
                          "fixed_Q_row_nonregression": True, "all_caps_bound_saved_actual_losses": True,
                          "all_grouped_single_floors_ge_old_single_floors": True,
                          "all_grouped_pair_sums_le_old_raw_pair_sums": True,
                          "all_grouped_first_source_floors_ge_old_first_source_floors": True,
                          "all_pilot_and_selected_progression_checks_pass": True,
                          "low_source_three_preserved": True},
                  limits=["Four fixed targets and Q through 31 only.",
                          "Only pilot blocks through 7,11,13 and the selected full block through13 were used.",
                          "No monotonicity claim under arbitrary changes to Q.",
                          "Exact selected owned-credit counts are finite enumeration, not Lean numerical certificates.",
                          "Remaining vetoes are still charged individually and can overlap.",
                          "Uniform strict margins remain unproved."])
    result["resources"] = {"cpu_count": 1, "affinity": sorted(os.sched_getaffinity(0)),
                           "address_space_limit_mib": 512,
                           "parent_peak_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                           "child_peak_rss_kib": resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
                           "cpp_elapsed_seconds": backend["cpp_elapsed_seconds"],
                           "elapsed_seconds": time.monotonic() - started,
                           "small_prime_table_horizon": backend["small_prime_horizon"],
                           "inverse_cache_entries": backend["inverse_cache_entries"]}
    (HERE / "VetoRefinementDiagnostic.json").write_text(json.dumps(result, indent=2) + "\n")
    write_report(HERE / "VetoRefinementDiagnostic.md", result)
    print(json.dumps(result["resources"]), flush=True)


if __name__ == "__main__":
    main()
