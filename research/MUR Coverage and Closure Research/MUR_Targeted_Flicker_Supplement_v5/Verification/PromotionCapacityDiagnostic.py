#!/usr/bin/env python3
"""Evaluate the new promotion capacity at four frozen beyond-anchor samples.

This is finite numerical evidence, not a Lean certificate. Only the previously
saved successful cutoff and its immediate predecessor are evaluated. The old
diagnostic, full-wave scans, and adaptive cutoff sweep are not rerun or changed.
Requires Python 3 and g++ with C++17; uses at most 900 MiB of child address space.
"""

import hashlib
import json
import math
import os
from pathlib import Path
import resource
import subprocess
import tempfile
import time


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def constrain_child():
    resource.setrlimit(resource.RLIMIT_AS, (900 * 1024**2, 900 * 1024**2))
    if hasattr(os, "sched_getaffinity"):
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})


def prime_list(bound):
    flags = bytearray(b"\x01") * (bound + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, math.isqrt(bound) + 1):
        if flags[p]:
            flags[p * p:bound + 1:p] = b"\x00" * ((bound - p * p) // p + 1)
    return [p for p in range(2, bound + 1) if flags[p]]


def period_geometry(point, primes):
    """Inspect exact integer periods without enumerating giant CRT alphabets.

    D=lcm(product(primes<p),12). For fixed p, ell>p, the proper square clip
    cannot increase with ell, and D*ell increases. Therefore zero complete
    periods at the smallest eligible ell implies zero at every later ell.
    This does not make the physical tail or its actual credit union empty.
    """
    E, H, final_q = point["E"], point["H"], point["q"]
    cuts = [entry["z"] for entry in point["cutoffs"]]
    prior_primorial = 1
    rows = []
    for index, p in enumerate(primes):
        if p >= final_q:
            break
        D = math.lcm(prior_primorial, 12)
        prior_primorial *= p
        if p < 5:
            continue
        ell = primes[index + 1]
        length = max(0, min(H // p, max(0, E - ell * ell) // p) + 1 - p)
        whole = length // (D * ell)
        rows.append({"p": p, "smallest_later_prime": ell,
                     "joint_period_D": D, "lift_period_D_times_ell": D * ell,
                     "square_clipped_length": length, "complete_period_quotient": whole,
                     "active_nonresonant_owner": E % p != 0,
                     "source_square_onset": ell * ell <= E})
    first_geometric = next(row for row in rows if row["complete_period_quotient"] == 0)
    summaries = []
    for cut in cuts:
        eligible = [row for row in rows if row["active_nonresonant_owner"]
                    and row["smallest_later_prime"] <= cut and row["source_square_onset"]]
        first = next(row for row in eligible if row["complete_period_quotient"] == 0)
        earlier = [row for row in eligible if row["p"] < first["p"]]
        assert all(row["complete_period_quotient"] == 0 for row in eligible if row["p"] >= first["p"])
        summaries.append({"credit_cutoff": cut,
                          "first_active_owner_with_all_later_source_whole_period_terms_zero": first,
                          "last_active_owner_with_a_nonzero_smallest_source_quotient": earlier[-1] if earlier else None,
                          "owners_with_later_credit_available": len(eligible),
                          "owners_with_zero_whole_period_terms_despite_later_credit_available":
                              sum(row["complete_period_quotient"] == 0 for row in eligible),
                          "owners_without_any_later_credit_source_in_cutoff":
                              sum(row["active_nonresonant_owner"] and row["smallest_later_prime"] > cut for row in rows)})
    return {"status": "Exact elementary integer computation of period quotients; no CRT residue enumeration.",
            "D": "lcm(product of primes strictly below p, 12)",
            "lift_period": "D*ell for a prime ell>p",
            "clip_length": "max(0,min(floor(H/p),floor(max(0,E-ell^2)/p))+1-p)",
            "first_geometric_zero_owner_before_resonance_pruning": first_geometric,
            "initial_owner_geometry": [row for row in rows if row["p"] <= 29],
            "by_credit_cutoff": summaries,
            "interpretation": "A zero quotient removes only the complete-period lower term. The exact residue tail and actual proper credit union may remain large."}


def write_report(path, data):
    lines = ["# Promotion capacity: four beyond-anchor diagnostics", "",
             "**Status: finite numerical evidence, not a Lean certificate or a universal tail bound.** "
             "The two residual midpoints immediately beyond each recorded anchor are reused. "
             "The stronger anchor retains its source-only verification status. No old diagnostic artifact was modified.", "",
             "## Physical candidate bank and final source", "",
             "Let H=M−1, C(M)={prime g : M+1≤g≤2M−3}, and S=|C(M)|. "
             "Choose q as the largest prime at or below √H and r as the next prime. "
             "The candidate bank keeps g exactly when its reflection n=2M−g is prime or minFac(n)≥q. "
             "Prime seeds below q remain candidates. Its actual failed donors are counted independently of the owner-row sums.", "",
             "| M | q / r | S | Earlier-clear candidates | Actual final-source failures | π(⌊H/q⌋)−π(q−1) | Guarded cap | H<q·r |",
             "|---:|---:|---:|---:|---:|---:|---:|:---:|"]
    for p in data["points"]:
        lines.append(f"| {p['M']:,} | {p['q']:,} / {p['r']:,} | {p['supply']:,} | "
                     f"{p['actual_earlier_clear_candidates']:,} | {p['actual_final_source_failures']:,} | "
                     f"{p['raw_last_source_capacity']:,} | {p['guarded_last_source_capacity']:,} | "
                     f"{'yes' if p['square_only_H_lt_qr'] else 'no'} |")
    lines += ["", "The guarded cap is zero when q divides 2M and otherwise equals the displayed prime-prefix difference. "
              "None of these four final sources divides its target. All four intervals lie below q·r, "
              "so the sole catalog entry is q². Whether that entry is an actual failure is determined by primality of its reflected donor.", "",
              "| M | H | q² | q·r | ⌊H/q⌋ | Sole reflected donor 2M−q² | Prime? |",
              "|---:|---:|---:|---:|---:|---:|:---:|"]
    for p in data["points"]:
        entry = p["final_source_catalog"][0]
        lines.append(f"| {p['M']:,} | {p['H']:,} | {p['q_squared']:,} | {p['q_times_r']:,} | "
                     f"{p['floor_H_over_q']:,} | {entry['g']:,} | {'yes' if entry['g_prime'] else 'no'} |")
    lines += ["", "## Earlier credits plus guarded final capacity", "",
              "For each nonresonant earlier owner p<q, the computation retains "
              "min(old row cap, |Jₚ|−|Xₚ,Q|), where Jₚ is the actual LPF-owned/collision intersection "
              "and Xₚ,Q is the union of proper reflected strikes from prime sources at most z. "
              "A physical address struck by several sources is subtracted once. The p=3 row retains its exact aligned count. "
              "The final q row is excluded from the earlier sum and charged by the guarded catalog capacity.", "",
              "| M | Credit cutoff z | Role | Earlier cap | Final cap | Combined cap | S−combined cap | Candidate floor |",
              "|---:|---:|:---|---:|---:|---:|---:|---:|"]
    for p in data["points"]:
        for c in p["cutoffs"]:
            lines.append(f"| {p['M']:,} | {c['z']:,} | {'prior first success' if c['role']=='prior_first_success' else 'predecessor'} | "
                         f"{c['promotion_earlier_credit_cap']:,} | {p['guarded_last_source_capacity']:,} | "
                         f"{c['guarded_combined_cap']:,} | {c['supply_minus_guarded_cap']:+,} | {c['candidate_lower_bound']:,} |")
    first_margins = [p["cutoffs"][1]["supply_minus_guarded_cap"] for p in data["points"]]
    lines += ["", "At all four previously successful cutoffs, the new quantitative promotion inequality remains strict; "
              f"the margins are {', '.join(f'{v:,}' for v in first_margins)}. "
              "At all four predecessor cutoffs it remains non-strict. The two saved cutoffs bracket the transition "
              "for the new cap at every sampled target; no new adaptive cutoff sweep was performed.", "",
              "The actual candidate bank is much larger than its formula-derived numerical floor at these cutoffs. "
              "The one-address final-source capacity is small; the difficulty lies in bounding the earlier losses tightly enough. "
              "Replacing a zero refined final row by the unconditional one-address catalog can lose one unit of sharpness. "
              "The JSON preserves both values rather than silently substituting the sharper observed row.", "",
              "## Where whole-period credit floors vanish", "",
              "For an outer owner p≥5 and a later prime credit source ℓ>p, the verified clock construction uses "
              "D=lcm(∏ₛ<ₚ s,12), period Dℓ, and the exact square-clipped cofactor length "
              "N=max(0,min(⌊H/p⌋,⌊(2M−ℓ²)/p⌋)+1−p). Its complete-period lower term is "
              "⌊N/(Dℓ)⌋·|Rₚ|. The following geometry is computed with arbitrary-precision integers, "
              "without enumerating the enormous residue alphabets.", "",
              "| M | First geometric zero owner | First included nonresonant zero owner | Smallest later ℓ | D | Dℓ | Clipped length N |",
              "|---:|---:|---:|---:|---:|---:|---:|"]
    for p in data["points"]:
        geo = p["whole_period_geometry"]
        first = geo["by_credit_cutoff"][1]["first_active_owner_with_all_later_source_whole_period_terms_zero"]
        lines.append(f"| {p['M']:,} | {geo['first_geometric_zero_owner_before_resonance_pruning']['p']} | "
                     f"{first['p']} | {first['smallest_later_prime']} | {first['joint_period_D']:,} | "
                     f"{first['lift_period_D_times_ell']:,} | {first['square_clipped_length']:,} |")
    lines += ["", "For a fixed p, increasing ℓ enlarges the period and cannot enlarge the square-clipped interval. "
              "Consequently, if the smallest available later source already yields zero complete periods, "
              "every later source in either saved cutoff has zero such term. The JSON separately records "
              "owners for which no later source is available at the chosen cutoff. A zero whole-period floor "
              "does not mean zero actual credit: the exact partial-period term remains. This quantifies why "
              "the complete-period floor alone cannot recover the observed union credits throughout these samples.", "",
              "## Verification scope and reproducibility", "",
              "The C++ program uses an odd least-prime-factor sieve through the largest target. "
              "It checks the candidate/earlier-loss identity, winner/final-failure partition, exact catalog failures, "
              "all individual row minima, proper strike guards, monotonicity at the two cutoffs, and source-three preservation. "
              "The Python wrapper confirms that supply, winners, losses, and both reproduced full caps match "
              "the frozen anchored diagnostic exactly. It also checks source hashes before and after execution. "
              "No output here constitutes a new formally verified finite anchor or an all-target estimate.", "",
              "Run `python PromotionCapacityDiagnostic.py` from this directory. The wrapper compiles a temporary C++17 "
              "executable, confines it to 900 MiB of address space and one available CPU, then removes the executable. "
              "The JSON includes every nonresonant owner row at both cutoffs, exact input/source hashes, anchor "
              "verification statuses, and resource measurements.", ""]
    path.write_text("\n".join(lines))


def main():
    here = Path(__file__).resolve().parent
    root = here.parent
    cpp = Path(__file__).with_suffix(".cpp")
    output = Path(__file__).with_suffix(".json")
    previous_path = here / "AnchoredJointCreditDiagnostic.json"
    previous = json.loads(previous_path.read_text())
    previous_hashes = {f"AnchoredJointCreditDiagnostic{suffix}":
                       sha256(here / f"AnchoredJointCreditDiagnostic{suffix}")
                       for suffix in (".cpp", ".py", ".json")}
    modules = ("NativePromotionMUR", "LastSourceCapacity", "PromotionOwnerLedger",
               "JointPlacementCredit", "UpperRasterCollision", "UpperRasterMUR", "ProperCreditClock")
    source_hashes = {f"MURClosure/{name}.lean": sha256(root / "MURClosure" / f"{name}.lean") for name in modules}
    args = []
    for point in previous["points"]:
        a = point["adaptive"]
        args.extend(map(str, (point["M"], point["anchor_E"], a["previous_prime_cutoff"], a["first_strict_prime_cutoff"])))
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="promotion-capacity-") as temporary:
        executable = Path(temporary) / "diagnostic"
        subprocess.run(["g++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror", str(cpp), "-o", str(executable)],
                       check=True, preexec_fn=constrain_child)
        result = subprocess.run([str(executable), *args], check=True, text=True, stdout=subprocess.PIPE,
                                preexec_fn=constrain_child)
    data = json.loads(result.stdout)
    primes = prime_list(math.isqrt(max(p["E"] for p in data["points"])) + 100)
    for old, point in zip(previous["points"], data["points"]):
        for key in ("M", "E", "anchor_E", "supply", "winners", "actual_losses"):
            assert point[key] == old[key], (point["M"], key)
        a = old["adaptive"]
        assert point["cutoffs"][0]["reproduced_full_credit_cap"] == a["cap_at_previous_prime"]
        assert point["cutoffs"][1]["reproduced_full_credit_cap"] == a["cap_at_first_strict_prime"]
        for i, cut in enumerate(point["cutoffs"]):
            assert sum(row["refined"][i] for row in point["rows"]) == cut["reproduced_full_credit_cap"]
            assert sum(row["refined"][i] for row in point["rows"] if row["earlier"]) == cut["promotion_earlier_credit_cap"]
            for row in point["rows"]:
                assert row["old_b"] == (row["A"] if row["p"] < 5 else min(row["O"], row["C"]))
                assert row["refined"][i] == min(row["old_b"], row["J"] - row["credit_union"][i])
        point["whole_period_geometry"] = period_geometry(point, primes)
    for relative, expected in source_hashes.items():
        assert sha256(root / relative) == expected, f"Source changed during run: {relative}"
    for name, expected in previous_hashes.items():
        assert sha256(here / name) == expected, f"Frozen diagnostic changed: {name}"
    data["status"] = "Finite deterministic numerical evidence, not a Lean proof, a new prefix certificate, or a universal tail bound."
    data["selection"] = "Exactly the four M values and two saved cutoffs per point from the frozen anchored diagnostic; no new adaptive sweep or full-wave scan."
    data["anchor_provider_status"] = previous["anchor_provider_status"]
    data["source_sha256"] = source_hashes
    data["frozen_input_sha256"] = previous_hashes
    data["diagnostic_sha256"] = {cpp.name: sha256(cpp), Path(__file__).name: sha256(Path(__file__))}
    data["checks"] = {"frozen_inputs_unchanged": True, "source_hashes_unchanged_during_run": True,
                      "old_supply_winners_losses_reproduced": True, "old_caps_at_both_cutoffs_reproduced": True,
                      "all_json_row_minima_rechecked": True, "candidate_ledgers_checked": True,
                      "actual_failure_catalogs_checked": True, "exact_period_quotients_checked": True}
    data["resources"]["wrapper_elapsed_seconds"] = time.monotonic() - started
    data["limits"] = ["Four specified targets only; not an all-target theorem.",
                       "The larger anchor retains its prior source-only status.",
                       "The exact credit union uses actual reflected least-prime-factor information.",
                       "Only the two saved cutoffs were evaluated; no new adaptive cutoff sweep was performed.",
                       "Complete-period exhaustion leaves the exact partial-period credit term unresolved.",
                       "No theorem count is added by this numerical diagnostic."]
    output.write_text(json.dumps(data, indent=2) + "\n")
    write_report(Path(__file__).with_suffix(".md"), data)
    print(json.dumps({"output": str(output), "resources": data["resources"],
                      "points": [{key: value for key, value in point.items()
                                  if key not in ("rows", "whole_period_geometry", "checks")}
                                 for point in data["points"]],
                      "period_first_active_zero": [{"M": p["M"], "p": p["whole_period_geometry"]["by_credit_cutoff"][1]
                                                    ["first_active_owner_with_all_later_source_whole_period_terms_zero"]["p"]}
                                                   for p in data["points"]],
                      "checks": data["checks"]}, indent=2))


if __name__ == "__main__":
    main()
