"""Replay B116 weights and project its unpaid rows to physical FTDM addresses."""

import argparse
import csv
import io
from collections import Counter
from itertools import count
from math import isqrt
from pathlib import Path
from zipfile import ZipFile


FIXTURES = [(10_000, 2, 2), (100_000, 2, 11), (1_000_000, 3, 23),
            (2_000_000, 5, 17), (5_000_000, 5, 29), (10_000_000, 5, 41),
            (56_000_002, 17, 73)]
BOUNDARY = 223_092_870


def primes_through(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit-p*p)//p+1)
    return [n for n in range(2, limit+1) if sieve[n]]


def factors(n, primes):
    result = []
    for p in primes:
        if p*p > n:
            break
        while n % p == 0:
            result.append(p)
            n //= p
    if n > 1:
        result.append(n)
    return tuple(result)


def species(fs, b):
    if len(fs) == 1:
        return "prime"
    if len(fs) > 2:
        return "higher"
    if fs[0] == fs[1]:
        return "square"
    return "mixed_credit" if fs[0] <= b else "mixed_tail"


def multipliers(E, H, q, s):
    stop = min(H, (E - s*(H+1))//q)
    if stop <= q or q % s == 0:
        return range(0)
    odd_lift = E * pow(q, -1, s) % s
    if odd_lift % 2 == 0:
        odd_lift += s
    start = q + 1 + (odd_lift - q - 1) % (2*s)
    return range(start, stop+1, 2*s)


def direct_rows(E, H, q, primes, owners):
    """Independent oracle. Factor the actual complement at each odd r."""
    rows = set()
    for r in range(q + 1 + q%2, H + 1, 2):
        complement = E - q*r
        if complement <= H:
            continue
        for s in set(factors(complement, primes)) & owners:
            if complement//s > H:
                rows.add((r, s))
    return rows


def read_archive(path):
    with ZipFile(path) as archive:
        def read(name):
            with archive.open(name) as handle:
                return list(csv.DictReader(io.TextIOWrapper(handle)))
        weights = {(int(d["E"]), int(d["q"])): int(d["weight"])
                   for d in read("b116_weighted_q.csv")}
        frontiers = {(int(d["E"]), int(d["v"]), int(d["b"])): d
                     for d in read("b116_frontier.csv")}
    return weights, frontiers


def audit(E, v, b, archive_weights=None, frontier=None, keep_details=False):
    H = isqrt(E-3)
    z = next(x for x in count(1) if x**3 >= E)
    primes = primes_through(H)
    owners = {s for s in primes if z < s and E % s}
    mass = Counter()
    stats = Counter()
    details = []
    folded = set()
    nonzero = {}
    for q in range(z+1, H+1):
        fs = factors(q, primes)
        if fs[0] <= v:
            continue
        category = species(fs, b)
        residual = category in ("higher", "mixed_tail")
        if not residual and frontier is None:
            continue
        if residual:
            stats["candidate_q"] += 1
        # The least eligible reflected source and the first possible odd k
        # bound every rough q in these fixtures (v >= 2).
        clipped = not owners or q*(q+2) + min(owners)*(H+1+H%2) > E
        if not residual:
            weight = 0 if clipped else sum(len(multipliers(E,H,q,s)) for s in owners)
        else:
            if not clipped:
                stats["q_passing_clip"] += 1
            from_pulses = set() if clipped else {
                (r,s) for s in owners for r in multipliers(E,H,q,s)}
            # Direct enumeration deliberately ignores the sharpened clip.
            assert from_pulses == direct_rows(E,H,q,primes,owners), (E,q)
            weight = len(from_pulses)
            if weight:
                nonzero[q] = weight
            for r,s in sorted(from_pulses):
                product = q*r
                complement = E-product
                lower = min(product, complement)
                folded.add(lower)
                stats["product_above_midpoint"] += int(2*product > E)
                if keep_details:
                    # The 19# wavelength matches the stage of the historical target.
                    A = 9_699_690
                    j, phase = divmod(product,A)
                    k = complement//s
                    assert A*j+phase == product and s*k+product == E and k > H
                    ls, us = factors(lower,primes), factors(E-lower,primes)
                    assert len(ls) >= 2 and len(us) >= 2
                    details.append(dict(q=q, q_factors="*".join(map(str,fs)), r=r,
                                        s=s, long_quotient=k, product=product,
                                        reflected=complement, product_copy=j,
                                        product_phase=phase, folded_lower=lower,
                                        lower_lpf=ls[0], lower_gpf=ls[-1],
                                        upper_lpf=us[0], upper_gpf=us[-1],
                                        source_mod12=s%12))
        if archive_weights is not None:
            assert weight == archive_weights.get((E,q),0), (E,q,weight)
            stats["archive_q_compared"] += 1
        mass[category] += weight
    residual_weight = mass["higher"] + mass["mixed_tail"]
    margin = exact_margin = ""
    if frontier is not None:
        for name, field in (("prime","prime_raw"), ("square","square_credit"),
                            ("mixed_credit","mixed_partial"), ("higher","higher_remaining"),
                            ("mixed_tail","mixed_remaining")):
            assert mass[name] == int(frontier[field]), (E,name)
        assert sum(mass.values()) == int(frontier["U115"])
        assert mass["prime"] + residual_weight == int(frontier["U116"])
        margin = int(frontier["cert_margin"])
        exact_margin = margin + residual_weight
        assert exact_margin == int(frontier["complete_margin"])
    summary = dict(E=E, even_rail=E%12, v=v, b=b, z=z, H=H,
                   first_external_source=min(owners, default=""),
                   archive_q_compared=stats["archive_q_compared"],
                   candidate_q=stats["candidate_q"], q_passing_clip=stats["q_passing_clip"],
                   positive_q=len(nonzero), mixed_tail=mass["mixed_tail"], higher=mass["higher"],
                   residual_weight=residual_weight, distinct_folded=len(folded),
                   product_above_midpoint=stats["product_above_midpoint"],
                   archived_margin=margin, exact_external_margin=exact_margin)
    return summary, details, nonzero


def save(path, rows):
    with path.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=rows[0].keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("output_dir", type=Path)
    args = parser.parse_args()
    weights, frontiers = read_archive(args.archive)
    summary = []
    for E, v, b in FIXTURES:
        example = E == 56_000_002
        row, details, nonzero = audit(E,v,b,weights,frontiers[E,v,b],example)
        summary.append(row)
        if example:
            assert nonzero == {6557:93, 6859:43, 7031:14}
            save(args.output_dir/"Goldbach_B116_Physical_Rows_2026-11-21.csv", details)
    for E in range(BOUNDARY, BOUNDARY+12, 2):
        summary.append(audit(E,23,103)[0])
    save(args.output_dir/"Goldbach_B116_Weight_Replay_2026-11-21.csv", summary)
    print(f"{sum(r['archive_q_compared'] for r in summary)} archived coordinate comparisons; "
          f"{len(summary)} targets; all residual rows independently factored")
    print(summary[len(FIXTURES)-1])


if __name__ == "__main__":
    main()
