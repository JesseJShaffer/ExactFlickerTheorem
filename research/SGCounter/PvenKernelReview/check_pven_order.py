"""Replay disjoint owner partitions on rational intervals and two primary disks."""

import json
import sys
from collections import Counter
from math import isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "C4_Gamorial_LowFreq_v2"))
import v2_common as c


def rational_replay(bound):
    data = c.rational_primes_and_factorizations(bound)
    primes = data["prime_set"]
    sources = [p for p in data["primes"] if p*p <= bound and p > 2]
    owners = {}
    for n in range(3, bound+1, 2):
        hits = [p for p in sources if p*p <= n and c.b_pulse_z(p, n)]
        if hits:
            owners[n] = hits[0]
            assert hits[0] == data["factors_map"][n][0][0]
        assert (not hits) == (n in primes)
    assert {n for n in range(1, bound+1, 2)} == {1} | (primes - {2}) | set(owners)
    odd_primes = sorted(primes - {2})
    for left, right in zip(odd_primes, odd_primes[1:]):
        by_owner = Counter(owners[n] for n in range(left+2, right, 2))
        assert sum(by_owner.values()) == (right-left)//2 - 1
    for s in range(2, isqrt(bound)-1):
        shell = range(s*s+1, (s+1)**2)
        odd_rows = [n for n in shell if n%2]
        assert len(odd_rows) == s
        assert all(owners[n] <= s and owners[n] < n//owners[n] for n in odd_rows if n in owners)
        assert sum(n in primes for n in odd_rows) + sum(n in owners for n in odd_rows) == s
    rail_counts = Counter()
    for target in range(6, 421, 2):
        buckets = Counter()
        for a in range(3, target//2+1, 2):
            key = (owners.get(a), owners.get(target-a))
            buckets[key] += 1
        assert buckets[(None,None)] == sum(a in primes and target-a in primes for a in range(3,target//2+1,2))
        rail_counts[target%12] += 1
    return dict(bound=bound, odd_primes=len(odd_primes), odd_owned_composites=len(owners),
                gaps=len(odd_primes)-1, shell_indices=[2,isqrt(bound)-2],
                goldbach_targets_per_rail=dict(sorted(rail_counts.items())),
                gap_113_to_127=[[n,owners[n]] for n in range(115,127,2)])


def disk_replay(name, bound, data, norm, pulse, order, dyadic, primary, conj):
    sources = sorted((pi for pi in data["primes"] if norm(pi)**2 <= bound), key=order)
    counts = Counter()
    phases = Counter()
    bad_even = []
    tied = []
    conjugation_owner_changes = 0
    for z in data["primaries"]:
        n = norm(z)
        hits = [pi for pi in sources if norm(pi)**2 <= n and pulse(pi,z)]
        factors = data["factors_map"][z]
        if n == 1:
            role = "unit"
            assert z == (1,0) and not hits and not factors
        elif hits:
            role = "composite"
            owner = hits[0]
            assert owner == min((pi for pi,e in factors), key=order)
            same_norm = [pi for pi in hits if norm(pi) == norm(owner)]
            if len(same_norm) > 1:
                tied.append((z, same_norm))
            reflected = data["factors_map"][primary(conj(z))]
            assert dict(reflected) == {primary(conj(pi)):e for pi,e in factors}
            changed = min((pi for pi,e in reflected), key=order) != primary(conj(owner))
            assert changed == (len(same_norm) > 1)
            conjugation_owner_changes += changed
            if n%2 == 0 and owner != dyadic:
                bad_even.append((z,owner))
        else:
            role = "seed"
            assert factors == [(z,1)]
        assert (role == "seed") == (z in data["prime_set"])
        assert (n%2 == 0) == bool(pulse(dyadic,z))
        if n%2:
            phases[(z[0]%2,z[1]%2)] += 1
            if name == "gaussian":
                assert n%4 == 1
        counts[("odd" if n%2 else "even") + "_" + role] += 1
    lanes = {(1,0),(0,1)} if name == "gaussian" else {(1,0),(0,1),(1,1)}
    assert set(phases) == lanes
    z, tie = tied[0]
    assert primary(conj(tie[0])) == tie[1] and primary(conj(z)) == z
    result = dict(norm_bound=bound, rows=len(data["primaries"]), by_norm_parity_and_role=dict(counts),
                  odd_coordinate_classes={str(k):v for k,v in sorted(phases.items())},
                  least_norm_ties=len(tied), first_tie=dict(address=z, competing=tie, owner=tie[0]),
                  owner_changes_under_normalized_conjugation=conjugation_owner_changes,
                  even_norm_composites_owned_away_from_two=len(bad_even))
    if name == "gaussian":
        assert not bad_even
        result["rational_axis_15_owner"] = data["factors_map"][(15,0)][0][0]
        assert result["rational_axis_15_owner"] == (1,2)
    else:
        z,owner = bad_even[0]
        assert z == (4,2) and owner == (2,1) and norm(dyadic)**2 > norm(z)
        result["first_dyadic_priority_failure"] = dict(address=z, norm_ordered_owner=owner,
                                                      address_norm=norm(z), dyadic_square=norm(dyadic)**2)
    return result


def hnf_check():
    p, q = c.d23_prime_ideals_of_p(2)
    assert p != q and c.ideal_norm(p) == c.ideal_norm(q) == 2
    mixed = c.ideal_mul_hnf(23, p, q)
    assert mixed == (2,0,2) and c.ideal_norm(mixed) == 4
    return dict(primes_above_two=[p,q], mixed_product=mixed)


if __name__ == "__main__":
    bound = 10000
    gauss = disk_replay("gaussian", bound, c.gauss_primes_and_factorizations(bound), c.gauss_norm,
                        c.b_pulse_gauss, c.gauss_order_key, (1,1),
                        lambda z: c.gauss_primary_decompose(z)[1], c.gauss_conj)
    eisen = disk_replay("eisenstein", bound, c.eisen_primes_and_factorizations(bound), c.eisen_norm,
                        c.b_pulse_eisen, c.eisen_order_key, (2,0),
                        lambda z: c.eisen_primary_decompose(z)[2], c.eisen_conj)
    print(json.dumps(dict(rational=rational_replay(4096), gaussian=gauss, eisenstein=eisen,
                          discriminant_minus_23=hnf_check()), indent=2, sort_keys=True))
