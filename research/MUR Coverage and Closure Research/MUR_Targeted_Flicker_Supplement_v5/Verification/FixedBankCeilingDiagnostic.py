#!/usr/bin/env python3
"""Reconcile the already-recorded exact Q<=31 cap with the current receiver.

This script reads frozen evidence and source text. It performs no new full
enumeration, sieve, cofactor progression scan, or reflected-primality query.
"""

import hashlib
import json
import os
from pathlib import Path
import resource
import time


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
TARGETS = [2097153, 2097154, 111546646, 111546648]
BANK = [5, 7, 11, 13, 17, 19, 23, 29, 31]
UNITS = (1, 5, 7, 11)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def location(relative, anchor):
    path = ROOT / relative
    hits = [(i + 1, line.strip()) for i, line in enumerate(path.read_text().splitlines()) if anchor in line]
    assert hits, (relative, anchor)
    return {"path": relative, "absolute_path": str(path), "sha256": digest(path),
            "line": hits[0][0], "anchor": anchor, "observed_source_line": hits[0][1]}


def report(path, data):
    lines = ["# Fixed-bank ceiling: exact saved Q≤31 evidence", "",
             "**The frozen exact counts already rule out closure by perfect veto/overlap accounting "
             "alone for Q={5,7,11,13,17,19,23,29,31} on these four targets, while the current carrier "
             "and old row cap are retained.** No new full enumeration was performed. This report "
             "reuses the existing exact finite qCut31 results and reconciles them with the current "
             "native row definitions and guarded promotion receiver.", "",
             "## Exact fixed-bank ceiling", "",
             "For each nonresonant owner, the ideal row cap is min(old_b, J−|X_Q|), where X_Q is "
             "the exact union of proper reflected strikes from this fixed bank. These are the "
             "already-recorded `refined_caps_by_qcut` values at qCut31. The final-owner row has "
             "J=1, exact Q-credit=1, and ideal cap0 at every point. Removing that row therefore "
             "does not change the earlier-owner sum. The guarded final-source capacity remains1.", "",
             "| M | Supply | Saved exact full cap | Final-owner row cap | Guarded final capacity | Ideal promotion cap | Supply minus ideal cap |",
             "|---:|---:|---:|---:|---:|---:|---:|"]
    for pt in data["points"]:
        lines.append(f"| {pt['M']:,} | {pt['supply']:,} | {pt['saved_exact_full_cap']:,} | "
                     f"{pt['final_owner']['ideal_row_cap']} | {pt['guarded_final_capacity']} | "
                     f"{pt['ideal_guarded_promotion_cap']:,} | {pt['supply_minus_ideal_cap']:+,} |")
    lines += ["", "## Separate the two remaining losses", "",
              "The first difference below can in principle be recovered by exact ownership and overlap "
              "accounting for the existing bank. The second difference remains even after that recovery.", "",
              "| M | Current grouped promotion cap | Ideal fixed-Q promotion cap | Remaining counting overestimate | Deficit that remains with exact Q accounting |",
              "|---:|---:|---:|---:|---:|"]
    for pt in data["points"]:
        lines.append(f"| {pt['M']:,} | {pt['current_grouped_promotion_cap']:,} | "
                     f"{pt['ideal_guarded_promotion_cap']:,} | {pt['remaining_counting_overestimate']:,} | "
                     f"{pt['exact_fixed_bank_deficit']:,} |")
    lines += ["", "Thus further B-only tightening at fixed Q≤31 cannot make this particular cap receiver "
              "strict at any of the four points. More source support or an independently stronger row "
              "bound is required for that inequality. This conclusion is scoped to the current J carrier, "
              "old_b minimum, and credit-bank construction; it is not a statement that a target lacks a witness.", "",
              "## Definition and row reconciliation", "",
              "| Issue | Reconciliation |",
              "|---|---|"]
    for item in data["definition_reconciliation"]:
        lines.append(f"| {item['topic']} | {item['result']} |")
    lines += ["", "## Final-owner evidence", "",
              "These rows are directly present in the frozen original `selected_rows`, so their zero "
              "caps are checked from exact saved Q-credit counts, independently of the newer lower floors.", "",
              "| M | Final owner q | O | J | old_b | Exact Q-credit | Ideal row cap | Current grouped row cap |",
              "|---:|---:|---:|---:|---:|---:|---:|---:|"]
    for pt in data["points"]:
        row = pt["final_owner"]
        lines.append(f"| {pt['M']:,} | {row['q']:,} | {row['O']} | {row['J']} | {row['old_b']} | "
                     f"{row['exact_credit']} | {row['ideal_row_cap']} | {row['current_grouped_row_cap']} |")
    lines += ["", "## Existing larger-bank evidence", "",
              "The earlier adaptive diagnostic already recorded the following first strict prime cutoffs "
              "for the exact full cap. The promotion margins below come from the separately frozen "
              "PromotionCapacityDiagnostic at those same cutoffs. No new search or scaling law is inferred.", "",
              "| M | Saved first strict cutoff | Saved guarded promotion margin |",
              "|---:|---:|---:|"]
    for pt in data["points"]:
        lines.append(f"| {pt['M']:,} | {pt['saved_adaptive_first_strict_cutoff']:,} | "
                     f"{pt['saved_adaptive_guarded_margin']:+,} |")
    lines += ["", "## Evidence locations and limits", "",
              "The JSON records SHA256 hashes and exact source anchors for the historical measurement "
              "and the current carrier, ownership, collision, credit, and promotion definitions. "
              "The reconciliation script confirms baseline sums and all retained original selected rows "
              "against the later full owner ledger. It also checks current grouped/short rows, exact "
              "saved final-owner credit, low-source preservation, and the final guarded capacity.", "",
              "The original full per-owner qCut31 credit table was not retained: the original JSON has "
              "exact aggregate caps and selected rows. The complete aggregate cap is therefore reused "
              "from that frozen execution, not reconstructed from a new enumeration. Its original C++ "
              "source and stored hashes match the frozen evidence. The general set identification is "
              "a source/algebra crosswalk; this script does not certify the original numerical execution "
              "inside Lean. No fresh bitset run, sieve, prime test, or cofactor scan was performed.", "",
              "The smaller E≤4,194,304 anchor retains its independently compiled status, and the larger "
              "E≤223,093,290 anchor remains source-inspected only. No verification status is upgraded here.", "",
              "Reproduce with `python FixedBankCeilingDiagnostic.py`. The script reads only the named "
              "frozen evidence/source files and writes this crosswalk and its JSON receipt.", ""]
    path.write_text("\n".join(lines))


def main():
    started = time.monotonic()
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    paths = {name: HERE / name for name in ["AnchoredJointCreditDiagnostic.json",
             "AnchoredJointCreditDiagnostic.cpp", "AnchoredJointCreditDiagnostic.py",
             "PromotionCapacityDiagnostic.json", "ShortWindowCreditDiagnostic.json",
             "VetoRefinementDiagnostic.json"]}
    hashes = {name: digest(p) for name, p in paths.items()}
    anchored = json.loads(paths["AnchoredJointCreditDiagnostic.json"].read_text())
    promotion = json.loads(paths["PromotionCapacityDiagnostic.json"].read_text())
    short = json.loads(paths["ShortWindowCreditDiagnostic.json"].read_text())
    veto = json.loads(paths["VetoRefinementDiagnostic.json"].read_text())
    assert anchored["qCuts"] == [7, 19, 31, 97]
    index = anchored["qCuts"].index(31)
    assert short["credit_bank"] == veto["credit_bank"] == BANK
    for data in (anchored, promotion, short, veto):
        assert [p["M"] for p in data["points"]] == TARGETS
        assert data["anchor_provider_status"] == anchored["anchor_provider_status"]
    for name, expected in anchored["diagnostic_sha256"].items():
        assert digest(HERE / name) == expected
    for relative, expected in anchored["source_sha256"].items():
        assert digest(ROOT / relative) == expected
    locations = [location("Verification/AnchoredJointCreditDiagnostic.cpp", anchor) for anchor in [
        "constexpr std::array<u32, 4> CUTS", "if (E % p == 0) continue;",
        "for (u32 n = 3; n <= U; n += 2)", "const bool joint = p < 5",
        "const u32 first_strike = sieve.odd_lpf[g / 2]", "first_strike) * first_strike <= g",
        "if (first_strike <= CUTS[i])", "row.old_cap = row.p < 5",
        "row.refined[i] = std::min"]]
    for file, anchor in [
        ("MURClosure/NativePvenCofactor.lean", "theorem mem_ownedPvenCofactors_iff_product"),
        ("MURClosure/JointPlacementCredit.lean", "def jointOwnedCofactors"),
        ("MURClosure/JointPlacementCredit.lean", "def jointProperCredit"),
        ("MURClosure/JointPlacementCredit.lean", "def jointCreditUnion"),
        ("MURClosure/JointPlacementCredit.lean", "def murUpperJointCreditCap"),
        ("MURClosure/SixFamilyCollision.lean", "def cofactorCollisionResidues"),
        ("MURClosure/UpperRasterCollision.lean", "def murUpperCollisionRowCap"),
        ("MURClosure/UpperRasterMUR.lean", "def murUpperPrimeBank"),
        ("MURClosure/PromotionOwnerLedger.lean", "def promotionEarlierOwners"),
        ("MURClosure/PromotionOwnerLedger.lean", "def promotionEarlierCreditCap"),
        ("MURClosure/LastSourceCapacity.lean", "theorem native_promotion_upper_failure_card_le_guarded")]:
        locations.append(location(file, anchor))
    points = []
    for old, prom, sh, gr in zip(anchored["points"], promotion["points"], short["points"], veto["points"]):
        M, E, H, q = old["M"], old["E"], prom["H"], prom["q"]
        assert E == 2 * M and H == M - 1
        assert M >= 6 and all(p["supply"] == old["supply"] for p in (prom, sh, gr))
        old_rows = {r["p"]: r for r in old["selected_rows"]}
        prom_rows = {r["p"]: r for r in prom["rows"]}
        short_rows = {r["p"]: r for r in sh["rows"]}
        group_rows = {r["p"]: r for r in gr["rows"]}
        assert set(prom_rows) == set(short_rows) == set(group_rows)
        assert len(prom_rows) == old["source_rows"] and max(prom_rows) == q
        assert sum(r["O"] for r in prom_rows.values()) == old["ambient_owner_sum"]
        assert sum(r["J"] for r in prom_rows.values()) == old["raw_joint_mass"]
        assert sum(r["old_b"] for r in prom_rows.values()) == old["old_B"]
        assert sum(r["A"] for r in prom_rows.values()) == old["actual_losses"]
        assert 2 not in prom_rows and (3 in prom_rows) == (E % 3 != 0)
        for p, row in prom_rows.items():
            assert p >= 3 and p % 2 == 1 and p * p <= H and E % p != 0
            assert row["earlier"] == (p < q)
            assert row["old_b"] == (row["A"] if p == 3 else min(row["O"], row["C"]))
            assert 0 <= row["A"] <= row["J"] <= row["O"]
            for key in ("O", "C", "J", "A", "old_b"):
                assert row[key] == short_rows[p][key]
            assert group_rows[p]["J"] == row["J"] and group_rows[p]["A"] == row["A"]
            if p >= 5:
                # Original subtraction mask agrees with the current existential rail mask.
                for r in UNITS:
                    assert (((E % 12 + 12 - (p % 12) * r % 12) % 12) in UNITS) == (
                        any((s + (p % 12) * r) % 12 == E % 12 for s in UNITS))
        for p, row in old_rows.items():
            for key in ("O", "C", "J", "A", "old_b"):
                assert row[key] == prom_rows[p][key]
            X = row["credit_union_by_qcut"][index]
            ideal = min(row["old_b"], row["J"] - X)
            assert ideal == row["refined_by_qcut"][index]
            assert row["A"] <= ideal <= group_rows[p]["combined_cap"]
            if p == 3:
                assert ideal == row["A"] == group_rows[p]["combined_cap"]
        final = old_rows[q]
        exact_full = old["refined_caps_by_qcut"][index]
        exact_final = final["refined_by_qcut"][index]
        assert final["J"] == final["credit_union_by_qcut"][index] == 1
        assert exact_final == short_rows[q]["combined_cap"] == group_rows[q]["combined_cap"] == 0
        assert prom["q_squared"] <= H < prom["r_squared"] and E % q != 0
        assert prom["raw_last_source_capacity"] == prom["pi_floor_H_over_q"] - prom["pi_q_minus_one"]
        guarded = 0 if E % q == 0 else prom["raw_last_source_capacity"]
        assert guarded == prom["guarded_last_source_capacity"] == 1
        ideal_promotion = exact_full - exact_final + guarded
        current = gr["metrics"]["combined_cap"]["guarded_combined_cap"]
        assert ideal_promotion > old["supply"] and current >= ideal_promotion
        assert M + 1 >= max(BANK) ** 2
        cutoff = old["adaptive"]["first_strict_prime_cutoff"]
        adaptive = next(c for c in prom["cutoffs"] if c["z"] == cutoff)
        points.append({"M": M, "E": E, "H": H, "supply": old["supply"],
                       "saved_exact_full_cap": exact_full, "saved_exact_earlier_cap": exact_full - exact_final,
                       "guarded_final_capacity": guarded, "ideal_guarded_promotion_cap": ideal_promotion,
                       "supply_minus_ideal_cap": old["supply"] - ideal_promotion,
                       "exact_fixed_bank_deficit": ideal_promotion - old["supply"],
                       "current_grouped_promotion_cap": current,
                       "remaining_counting_overestimate": current - ideal_promotion,
                       "ideal_fixed_bank_strict": False,
                       "minimum_reflected_address": M + 1, "maximum_bank_source_square": max(BANK) ** 2,
                       "all_bank_square_clips_inactive_inside_carrier": True,
                       "owner_rows_baseline_reconciled": len(prom_rows),
                       "saved_selected_exact_credit_rows_reconciled": len(old_rows),
                       "final_owner": {"q": q, "O": final["O"], "J": final["J"], "old_b": final["old_b"],
                                       "exact_credit": final["credit_union_by_qcut"][index],
                                       "ideal_row_cap": exact_final,
                                       "current_grouped_row_cap": group_rows[q]["combined_cap"]},
                       "saved_adaptive_first_strict_cutoff": cutoff,
                       "saved_adaptive_guarded_margin": adaptive["supply_minus_guarded_cap"]})
    reconciliation = [
        {"topic": "Physical bank and interval", "result": "The saved odd n∈[3,M−1] reflects to g=2M−n in the native upper bank [M+1,2M−3]. Even reflected lower addresses cannot pair with a prime upper donor in this regime."},
        {"topic": "Full ownership", "result": "The old least-factor row minFac(p*k)=p agrees with the compiled native owner/cofactor bridge. k≥p and p*k≤M−1 preserve the full square-cutoff carrier and every cofactor rank."},
        {"topic": "Target-dividing outer owners", "result": "Both constructions omit exactly p∣2M; all retained p satisfy p²≤M−1 and p∤2M. Owner2 is consequently absent."},
        {"topic": "Joint carrier", "result": "For p≥5 both use the same owned row intersected with k and reflected g on mod-12 unit rails. The original residue expression matches the current existential collision-mask definition."},
        {"topic": "Low source3", "result": "When present, p=3 keeps J=O and old_b=A. The exact union subtraction cannot reduce the cap below A, and the saved refined row equals A at every recorded cutoff."},
        {"topic": "Credit sources2 and3", "result": "The historical Q≤31 bank and current Q={5,…,31} give the same credit union: g is odd throughout; high-owner J forces g mod12 to be a unit, and for p=3, g≡E mod3≠0 because that owner is retained only when3∤E."},
        {"topic": "Diagonal ell=p", "result": "No retained row has a diagonal credit: p∣(E−p*k) would imply p∣E, contrary to the outer-owner filter."},
        {"topic": "Target-dividing credit sources", "result": "Credit sources are not globally pruned by ell∣E. Earlier resonant sources are automatically empty through cofactor ownership; later target-dividing sources remain eligible. The original reflected-LPF threshold respects this distinction."},
        {"topic": "Proper square onset", "result": "The original code checks LPF(g)²≤g before recording credit. For these four points and Q≤31, g≥M+1>31², so the explicit reciprocal square clips do not further shorten the physical carrier."},
        {"topic": "Union and multiplicity", "result": "For the contiguous prime bank≤31, an address has any proper strike iff its reflected LPF≤31. Recording its LPF counts that physical address once, agreeing with jointCreditUnion."},
        {"topic": "Exact cap", "result": "The historical min(old_b,J−credit_union) is exactly the current ideal row expression. Its saved aggregate is reused; selected exact rows and full baseline sums are reconciled without re-enumeration."},
        {"topic": "Promotion", "result": "All owners lie at or below the stored final q. Its saved exact row cap is0, while the target-aware final-source capacity is1, so ideal guarded promotion cap equals the saved exact full cap plus1."}]
    for name, expected in hashes.items():
        assert digest(paths[name]) == expected
    data = {"status": "Reused exact finite counts with source/data reconciliation; no fresh full enumeration or Lean numerical certification.",
            "method": "frozen_qCut31_evidence_crosswalk", "fresh_full_enumeration": False,
            "credit_bank": BANK, "historical_credit_bank": "All primes≤31; sources2 and3 are empty on this J carrier.",
            "historical_qcut_index": index, "points": points, "definition_reconciliation": reconciliation,
            "frozen_input_sha256": hashes,
            "source_sha256": {item["path"]: item["sha256"] for item in locations},
            "evidence_locations": locations,
            "diagnostic_sha256": {Path(__file__).name: digest(Path(__file__))},
            "anchor_provider_status": anchored["anchor_provider_status"],
            "checks": {"all_frozen_inputs_unchanged": True, "original_recorded_source_hashes_match": True,
                       "all_four_targets_and_supplies_match": True, "anchor_statuses_preserved": True,
                       "all_owner_baseline_fields_reconciled": True, "all_saved_selected_exact_rows_reconciled": True,
                       "source_three_preserved": True, "historical_and_current_collision_masks_agree": True,
                       "final_owner_exact_rows_zero": True, "guarded_final_capacity_one": True,
                       "all_fixed_bank_ideal_margins_non_strict": True},
            "unverified_or_reused": ["The original numerical execution is reused as finite evidence; it is not a Lean-certified finite proof.",
                                     "Full per-owner qCut31 credit rows were not retained. Exact aggregate caps are imported from the frozen original output; only its stored selected credit rows are individually reconciled.",
                                     "No original sieve or full credit enumeration was rerun. Carrier equivalence is supported by source inspection, the compiled ownership bridge, and the recorded arithmetic reconciliation."],
            "scope": "Perfect fixed-Q ownership/overlap accounting with the current J and old_b cannot make this particular strict receiver succeed on these four targets. No claim about every possible proof or every target is made.",
            "resources": {"cpu_count": 1, "affinity": sorted(os.sched_getaffinity(0)),
                          "peak_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                          "elapsed_seconds": time.monotonic() - started}}
    (HERE / "FixedBankCeilingDiagnostic.json").write_text(json.dumps(data, indent=2) + "\n")
    report(HERE / "FixedBankCeilingDiagnostic.md", data)
    for p in points:
        print(f"M={p['M']} exact fixed-Q promotion cap={p['ideal_guarded_promotion_cap']} "
              f"margin={p['supply_minus_ideal_cap']} counting_overestimate={p['remaining_counting_overestimate']}")


if __name__ == "__main__":
    main()
