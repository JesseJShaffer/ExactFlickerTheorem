"""Audit received first incidences, matched controls and owner counts by native prime family."""

import argparse
import csv
import importlib.util
from collections import Counter, defaultdict
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
from statistics import mean

from sympy import factorint, isprime

ROOT = Path(__file__).resolve().parents[2]
WAVE = ROOT / "research/5UP_Primorial_Wave_FirstIncidence_Research_v1_Package"
LOCATOR = ROOT / "research/5UP_OMC_Squarorial_RecordGap_Locator_v2_Package (1)"
RAILS = (1, 5, 7, 11)


def family(p):
    """Use only on a known prime. The value 5 has a separate geometric rail."""
    if p in (2, 3, 5):
        return "P_Lower"
    assert p >= 7 and p % 12 in RAILS
    return f"P_R{p % 12}"


def csv_rows(path):
    with path.open(newline="") as src:
        return list(csv.DictReader(src))


def save(path, rows):
    with path.open("w", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=rows[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


@cache
def certify_prime(p):
    if p < 1_000_000:
        return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))
    # Factorization proposes a certificate. Recursion, the product check and
    # Lucas's order criterion verify it with exact integer arithmetic.
    factors = {int(q): int(e) for q, e in factorint(p - 1).items()}
    assert prod(q**e for q, e in factors.items()) == p - 1
    for q in factors:
        assert certify_prime(q)
        assert any(pow(a, p - 1, p) == 1 and gcd(pow(a, (p - 1) // q, p) - 1, p) == 1
                   for a in range(2, min(p, 10000)))
    return True


def certify_composite(n):
    if n % 2 == 0:
        return n > 2
    if pow(2, n - 1, n) != 1:
        return True
    return any(1 < int(d) < n and n % int(d) == 0 for d in factorint(n))


@cache
def prime_status(n):
    if n < 2:
        return False
    if isprime(n):
        assert certify_prime(n)
        return True
    assert certify_composite(n)
    return False


def twin_role(p):
    lower = prime_status(p+2)
    upper = prime_status(p-2)
    if lower and upper:
        assert p == 5
        return "both"
    return "lower" if lower else "upper" if upper else "neither"


def received_gaps(study):
    events = defaultdict(list)
    models = {int(r["gap_g"]): r for r in csv_rows(WAVE / "v08_gate1_w210_all_gaps.csv")}
    for filename, label in (("v08_gate1_w210_all_gaps.csv", "v08"),
                            ("v08_gate1_w210_high_scale.csv", "high")):
        for g, p in study.read_dataset(WAVE / filename):
            events[p, g].append(label)
    for filename, label in (("exact_first_occurrences_by_width.csv", "locator widths"),
                            ("exact_local_first_occurrence_records.csv", "locator records")):
        for row in csv_rows(LOCATOR / "5up_locator_v2_exact_2m" / filename):
            p, q, g = (int(row[k]) for k in ("p1", "p2", "gap"))
            assert q - p == g
            events[p, g].append(label)
    out = []
    for (p, g), memberships in sorted(events.items(), key=lambda item: (item[0][1], item[0][0])):
        q = p + g
        assert certify_prime(p) and certify_prime(q)
        assert all(certify_composite(x) for x in range(p + 1, q))
        assert g % 12 == (q % 12 - p % 12) % 12
        row = dict(p=p, q=q, gap=g, g_mod12=g % 12, left=family(p), right=family(q),
                   left_twin_role=twin_role(p), right_twin_role=twin_role(q),
                   physical_left_rail=p % 12, physical_right_rail=q % 12,
                   memberships="|".join(memberships))
        if g > 2:
            assert row["left_twin_role"] in ("upper", "neither") and row["right_twin_role"] in ("lower", "neither")
        for field in ("err_hl", "err_w210_typ", "err_w2310_typ", "err_w210_max_tail"):
            row[field] = models[g][field] if "v08" in memberships else None
        for width in study.STAGES:
            record = study.phase_record(p, g, width)
            absolute = conditional = size = None
            anchor_rank = conditional_anchor = None
            if record:
                absolute = record["open_W_phase_favorability"]
                anchor_rank = record["near_anchor_favorability"]
                # Each a has two lifts modulo 2W. At most one lift has the
                # physical start rail. The other endpoint then follows by +g.
                base = study.phase_population(width, g)
                selected = [(a, count) for a, count in base
                            for start in (a, a + width) if start % 12 == p % 12]
                population = [count for _, count in selected]
                size = len(population)
                full_hist = Counter(count for _, count in base)
                sub_hist = Counter(population)
                assert all(total*size == sub_hist[k]*len(base) for k, total in full_hist.items())
                conditional = round(study.phase_midrank(population, record["open_W_interior"]), 8)
                distances = [min(a, width-a) for a, _ in selected]
                conditional_anchor = round(study.phase_midrank(distances, record["start_anchor_distance"]), 8)
                assert absolute == conditional
            row.update({f"W{width}_rank": absolute, f"W{width}_family_rank": conditional,
                        f"W{width}_family_n": size, f"W{width}_anchor": anchor_rank,
                        f"W{width}_family_anchor": conditional_anchor})
        out.append(row)
    return out


def matched_controls(study):
    primes = study.v1_prime_generator(WAVE)(2_000_000)
    lookup = set(primes)
    assert primes[-1]+2 <= 2_000_000
    def roles(p, g):
        return (p-2 in lookup, p+2 in lookup, p+g-2 in lookup, p+g+2 in lookup)
    events = defaultdict(list)
    for p, q in zip(primes, primes[1:]):
        if p >= 7 and q - p >= 6:
            events[q - p].append(p)
    rows = []
    for width in (210, 2310):
        for g, starts in sorted(events.items()):
            p = starts[0]
            if p < width:
                continue
            first = study.next_wave_audit(p, g, width)
            if first is None:
                continue
            later = [u for u in starts[1:] if (family(u), family(u + g)) == (family(p), family(p + g))]
            if len(later) < 20:
                continue
            sample = later if len(later) <= 25 else [later[(len(later) - 1) * i // 24] for i in range(25)]
            values = [study.next_wave_audit(u, g, width)["joint_closure_favorability"] for u in sample]
            actual = first["joint_closure_favorability"]
            roles_later = [u for u in later if roles(u, g) == roles(p, g)]
            roles_rank = None
            if len(roles_later) >= 20:
                sub = roles_later if len(roles_later) <= 25 else [
                    roles_later[(len(roles_later)-1)*i//24] for i in range(25)]
                vals = [study.next_wave_audit(u, g, width)["joint_closure_favorability"] for u in sub]
                roles_rank = round(study.phase_midrank(vals, actual, "large"), 7)
            rows.append(dict(W=width, gap=g, p=p, left=family(p), right=family(p+g),
                             eligible=len(later), sampled=len(values), first_score=actual,
                             mean_control=round(mean(values), 8),
                             first_percentile=round(study.phase_midrank(values, actual, "large"), 7),
                             same_twin_role_eligible=len(roles_later), same_twin_role_percentile=roles_rank))
    return rows


def owner_window():
    lo, hi = 1_000_001, 1_003_999
    rows = []
    for cutoff in (71, 100):
        totals = {r: Counter() for r in RAILS}
        masks = {r: [] for r in RAILS}
        for n in range(lo, hi + 1, 2):
            r = n % 12
            owners = [p for p in range(3, isqrt(n) + 1, 2) if n % p == 0 and certify_prime(p)]
            prime = not owners
            assert prime == (not certify_composite(n))
            for rail in RAILS:
                masks[rail].append(int(prime and rail == r))
            if any(p <= cutoff for p in owners):
                continue
            totals[r].update(head=1, raw=len(owners), union=bool(owners), prime=prime)
        for r, counts in totals.items():
            assert counts["head"] - counts["union"] == counts["prime"]
            hits = [sum(masks[r][i:i+36]) for i in range(len(masks[r]) - 35)]
            rows.append(dict(cutoff=cutoff, physical_rail=r, **counts, windows=len(hits),
                             windows_without_this_family=hits.count(0), max_in_window=max(hits)))
    return rows


def inspect_gap_282():
    products = Counter()
    base = 436_273_009
    for n in range(base + 2, base + 283, 2):
        factors = sorted(int(p) for p, e in factorint(n).items() for _ in range(e))
        assert prod(factors) == n and all(certify_prime(p) for p in factors)
        if factors[0] > 758:
            if len(factors) == 1:
                assert n == base + 282 and family(n) == "P_R7"
            else:
                a, b = factors
                assert a < b and (a % 12 * (b % 12)) % 12 == n % 12
                products[family(a), family(b)] += 1
    assert sum(products.values()) == 22
    return products


def bounded_locator():
    ledger = csv_rows(LOCATOR / "5up_locator_v2_audit/lpf_gpf_bounded_ledger.csv")
    owners, unresolved = Counter(), 0
    exact = []
    for row in ledger:
        n = int(row["n"])
        factors = sorted(int(q) for q, e in factorint(n).items() for _ in range(e))
        assert prod(factors) == n and all(certify_prime(q) for q in factors)
        if row["lpf_known"]:
            p = int(row["lpf_known"])
            assert p == factors[0]
            owners["lpf", family(p)] += 1
        if row["fully_factored"] == "True" and row["gpf_exact"]:
            p = int(row["gpf_exact"])
            assert p == factors[-1]
            owners["gpf", family(p)] += 1
        else:
            assert not row["gpf_exact"]
            unresolved += 1
        exact.append(dict(n=n, corridor=row["candidate_p"], received_status=row["prime_status"],
                          received_lpf=row["lpf_known"], received_gpf=row["gpf_exact"],
                          factors="*".join(map(str, factors)), lpf=factors[0], lpf_family=family(factors[0]),
                          gpf=factors[-1], gpf_family=family(factors[-1]),
                          prime_family=family(n) if len(factors) == 1 else "",
                          twin=twin_role(n) if len(factors) == 1 else ""))
    return owners, unresolved, exact


def corridor_endpoints():
    rows = csv_rows(LOCATOR / "5up_locator_v2_100k/phase_ranked_candidates.csv")
    result = []
    for row in rows:
        p, g = int(row["candidate_p"]), int(row["prior_window_gap"])
        for n in (p, p+g):
            if prime_status(n):
                result.append((n, family(n), twin_role(n)))
            else:
                q = int(min(factorint(n)))
                assert certify_prime(q) and 1 < q < n and n % q == 0
                result.append((n, "composite", q))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    package = importlib.util.spec_from_file_location("wave_study", WAVE / "5UP_Primorial_Wave_Gap_Phase_Research_v1.py")
    study = importlib.util.module_from_spec(package)
    package.loader.exec_module(study)
    gaps = received_gaps(study)
    controls = matched_controls(study)
    owners = owner_window()
    save(args.out / "Goldbach_Gap_Subspecies_2026-11-21.csv", gaps)
    save(args.out / "Goldbach_Gap_Subspecies_Controls_2026-11-21.csv", controls)
    save(args.out / "Goldbach_Owner_Window_Subspecies_2026-11-21.csv", owners)
    print("Certified gap rows", len(gaps), "overlapping memberships", Counter(
        k for row in gaps for k in row["memberships"].split("|")))
    for width in (210, 2310):
        group = [r for r in controls if r["W"] == width]
        print("Conditional controls", width, len(group), mean(r["first_percentile"] for r in group))
    print("Gap 282, ordered least/greatest families", sorted(inspect_gap_282().items()))
    factors, unresolved, exact = bounded_locator()
    save(args.out / "Goldbach_Locator_Subspecies_2026-11-21.csv", exact)
    print("Bounded locator, reported factor families and unresolved greatest factors", factors, unresolved)
    print("Resolved ledger primes", Counter(r["prime_family"] for r in exact if r["prime_family"]))
    print("Ranked corridor endpoints", corridor_endpoints())
