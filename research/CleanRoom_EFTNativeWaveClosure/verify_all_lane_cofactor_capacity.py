#!/usr/bin/env python3
"""Check cofactor caps on physical primorial subwaves using integer Flicker."""

from bisect import bisect_left, bisect_right
from collections import defaultdict
from math import isqrt
from pathlib import Path
import json
import re

from probe_native_wave_turnover import exact_species, profile, pulse

HERE = Path(__file__).resolve().parent
CATALOG = HERE.parents[1] / "_a_NOTES/5UP_Prime_Record_Gap_RSC_PseudoSquare_Crosswalk_2026-11-05.md"
GENERATORS = (2, 3, 5, 7, 11, 13, 17)
STAGES = ((6, 5), (30, 7), (210, 11), (2310, 13), (30030, 17))


def source_bank(limit):
    """First-incidence generation through the destination square frontier."""
    primes = []
    for value in range(2, limit + 1):
        for p in primes:
            if p * p > value:
                primes.append(value)
                break
            if pulse(p, value):
                break
        else:
            primes.append(value)
    return primes


def prefix_waves():
    """Replicate the old prefix and erase one struck copy per old lane."""
    width, residues = 1, (0,)
    result = {}
    for p in GENERATORS:
        copies = [[r + i * width for r in residues] for i in range(p)]
        survivors = tuple(x for tile in copies for x in tile if not pulse(p, x))
        assert len(survivors) == (p - 1) * len(residues)
        width *= p
        residues = survivors
        result[width] = residues
    return result


def clipped_residues(residues, W, lo, hi):
    for t in range(lo // W, hi // W + 1):
        origin = t * W
        first = bisect_left(residues, lo - origin)
        last = bisect_right(residues, hi - origin)
        for r in residues[first:last]:
            yield origin + r


def has_prime_divisor(x, bank):
    for p in bank:
        if p * p > x:
            return False
        if x % p == 0:
            return True
    return False


def read_frame(bank, residues, W, q, start, H, inspect=False):
    last = start + H - 1
    assert H % W == 0 and W <= start
    supply = (H // W) * len(residues)
    adaptive = max(q - 1, isqrt(H))
    cutoffs = (q - 1, adaptive, max(adaptive, isqrt(isqrt(last))))
    first_source = bisect_left(bank, q)
    end_source = bisect_right(bank, isqrt(last))
    rank_by_row = defaultdict(list) if inspect else None
    debit = [0, 0, 0]
    edge_examples = []
    for index in range(first_source, end_source):
        p = bank[index]
        lo = max(p, (start - 1) // p + 1)
        hi = last // p
        if lo > hi:
            continue
        stop = min(index, bisect_right(bank, min(cutoffs[-1], isqrt(hi))))
        earlier = bank[first_source:stop]
        for u in clipped_residues(residues, W, lo, hi):
            s = next((d for d in earlier if pulse(d, u)), cutoffs[-1] + 1)
            for k, bound in enumerate(cutoffs):
                debit[k] += bound < s
            if rank_by_row is not None:
                x = p * u
                t, r = divmod(x, W)
                assert start <= x <= last and r in residues and x >= p * p
                rank_by_row[x].append((p, s))
                if len(edge_examples) < 2 and s <= cutoffs[-1]:
                    hit = profile(x, bank)
                    edge_examples.append({"t_wave": t, "r_slot": r, "physical": x,
                                          "divisor": p, "u_cof": u, "rem": 0,
                                          "predecessor": s, "source_depth": hit,
                                          "species": exact_species(hit), "mod4": x % 4})
    margins = [supply - d for d in debit]
    assert margins == sorted(margins)
    result = {"start": start, "t_wave": start // W, "phase": start % W,
              "end_exclusive": start + H, "H": H, "supply": supply,
              "cutoffs": cutoffs, "debits": debit, "margins": margins}
    if rank_by_row is not None:
        prime_count = 0
        collision = [0, 0, 0]
        sparse_refunds = []
        for x in clipped_residues(residues, W, start, last):
            rows = rank_by_row[x]
            truth = not has_prime_divisor(x, bank)
            assert truth == (not rows)
            prime_count += truth
            for i, bound in enumerate(cutoffs):
                accepted = sum(bound < s for _, s in rows)
                collision[i] += max(len(rows) - 1, 0) if rows and rows[0][0] > bound else 0
                assert accepted == int(bool(rows)) + (max(len(rows) - 1, 0) if rows and rows[0][0] > bound else 0)
            if rows and rows[0][0] > adaptive:
                s = rows[0][0]
                for p, _ in rows[1:]:
                    product = p * s
                    assert H < product and x == product * ((start - 1) // product + 1)
                    if len(sparse_refunds) < 2:
                        sparse_refunds.append({"p": p, "first_owner": s, "physical": x})
        assert all(m == prime_count - x for m, x in zip(margins, collision))
        result.update(independent_prime_count=prime_count, residual_collision=collision,
                      sample_shear_rows=edge_examples, sample_sparse_refunds=sparse_refunds)
    return result


def archived_gaps():
    pattern = r"^\| \d+ \| N \| ([\d,]+)–([\d,]+) \|"
    pairs = [(int(a.replace(',', '')), int(b.replace(',', '')))
             for a, b in re.findall(pattern, CATALOG.read_text(), re.MULTILINE)]
    return [(a, b) for a, b in pairs if 30 <= isqrt(a) <= 765000]


def test_frames():
    cases = []
    for W, q in STAGES:
        B = q * W
        first_flexible = (B + W) // 2
        last_fixed_pair = 3 * B // 2 - 1
        regions = (W, 2 * W * W, (first_flexible - 1) * (first_flexible - 1),
                   B * B, last_fixed_pair * last_fixed_pair + W)
        for H in (2 * W, B):
            for i, x in enumerate(regions):
                for phase in (0, 1, W // 2, W - 1):
                    L = x - x % W + phase
                    cases.append(("relay", W, q, L, H, (W <= 210 and i in (2, 4) and phase == 1)))
    for p, next_prime in archived_gaps():
        N = isqrt(p)
        W, q = max(stage for stage in STAGES if stage[0] <= N)
        cases.append(("archived gap shell", W, q, N * N + 1, 2 * W, W <= 210))
        assert p < next_prime
    # Two real dead pairs. They must never get a strictly positive lower bound.
    cases.extend((("dead W=6 pair", 6, 5, 115, 12, True),
                  ("dead W=30 pair", 30, 7, 134521, 60, True)))
    return list(dict.fromkeys(cases))


def main():
    cases = test_frames()
    bank = source_bank(max(isqrt(L + H - 1) for _, _, _, L, H, _ in cases))
    prefixes = prefix_waves()
    results = []
    for label, W, q, L, H, inspect in cases:
        result = read_frame(bank, prefixes[W], W, q, L, H, inspect)
        result.update(case=label, width=W, next_prime=q)
        if label.startswith("dead"):
            assert result["independent_prime_count"] == 0
            assert all(m <= 0 for m in result["margins"])
        elif result["margins"][-1] > 0:
            witness = next(x for x in clipped_residues(prefixes[W], W, L, L + H - 1)
                           if not has_prime_divisor(x, bank))
            result["cross_check_witness"] = witness
        results.append(result)
    summary = {}
    for W, _ in STAGES:
        rows = [r for r in results if r["width"] == W and r["case"] == "relay"]
        summary[str(W)] = {"frames": len(rows),
                           "strict_at_cutoff": [sum(r["margins"][i] > 0 for r in rows) for i in range(3)],
                           "smallest_margin": [min(r["margins"][i] for r in rows) for i in range(3)]}
    out = {"all_checks_ok": True,
           "native_operator_receipts": {"square_frontier_frames": len(results),
                                        "independently_replayed_profiles": sum(
                                            "sample_shear_rows" in r for r in results)},
           "lean_operators": ["struckCopyQuotientPerm_bijOn_and_copy_erasure",
                              "b_pulse_z_eq_one_iff_dvd",
                              "properFlicker_witness_iff",
                              "cofactor_square_horizon_first_owner_iff",
                              "wave_truncated_predecessor_iff",
                              "wave_sparse_pair_first_multiple"],
           "carrier": "physical [start,end) with length a multiple of W and the full anchored unit prefix",
           "cutoff_order": ["old prefix", "square root of frame length", "raised to fourth root of top address"],
           "source_frontier": "only source primes up to the square root of the last address",
           "summary": summary, "frames": results}
    (HERE / "all_lane_cofactor_capacity_receipt.json").write_text(json.dumps(out, sort_keys=True, indent=2) + "\n")
    print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
