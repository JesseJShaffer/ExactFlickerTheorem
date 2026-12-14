"""Find minimum offset sets within the measured window by physical shell coverage."""
import argparse
import gzip
import itertools
import json
from math import gcd, isqrt
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
LIMIT = 250_000
OFFSETS = range(9)


def load_words(name, shape):
    body = gzip.decompress((ROOT / name).read_bytes())
    return np.frombuffer(body, dtype="<u8").reshape(shape)


def sieve(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((limit - p*p) // p + 1)
    return flags


def compute():
    anchors = load_words("a/witnesses.u64.gz", (LIMIT, 3, 2))
    sheets = load_words("klein_hits/signed_sheets.u64.gz", (LIMIT, 9, 2))
    index = np.arange(1, LIMIT + 1, dtype=np.uint64)
    anchored = ((anchors[:, 0, 1] >> 32) == 1) | (((anchors[:, 2, 1] >> 32) == 1) & (index % 3 != 0))
    anchored[0] = True  # The domain starts at N=2.
    deficits = (np.flatnonzero(~anchored) + 1).tolist()
    primes = sieve((max(deficits) + 1)**2)
    masks = [[set() for _ in OFFSETS] for _ in range(2)]
    witnesses = {}
    # An independent exact sieve and direct enumeration reprice every
    # coordinate that could change coverage, including absent witnesses.
    for n in deficits:
        lo, hi = n*n, (n+1)**2
        for m in OFFSETS:
            a = n + m
            for sign_idx in (0, 1):
                first = 0
                for k in range(1, isqrt((a*a+hi)//3)+1):
                    v = a*a-3*k*k
                    if sign_idx:
                        v = -v
                    if lo < v < hi and a%3 and ((a^k)&1) and gcd(a,k)==1 and primes[v]:
                        first = k
                        masks[sign_idx][m].add(n)
                        witnesses[n,m,sign_idx] = {"N": n, "m": m, "k": k, "sign": 1-2*sign_idx, "prime": v}
                        break
                assert first == sheets[n-1,m,sign_idx]
    tracks = {}
    for both in (False, True):
        offset_sets = [masks[0][m] | (masks[1][m] if both else set()) for m in OFFSETS]
        all_misses = {}
        encoded = [sum(1 << i for i,n in enumerate(deficits) if n in group) for group in offset_sets]
        for size in range(len(OFFSETS)+1):
            for choice in itertools.combinations(OFFSETS, size):
                live = set().union(*(offset_sets[m] for m in choice))
                bitmap = 0
                for m in choice:
                    bitmap |= encoded[m]
                absent = set(deficits) - live
                assert absent == {n for i,n in enumerate(deficits) if not bitmap & (1 << i)}
                all_misses[choice] = absent
        winners = [ms for ms, missed in all_misses.items() if not missed]
        min_size = min(map(len, winners))
        best = [ms for ms in winners if len(ms)==min_size]
        smaller = [v for ms,v in all_misses.items() if len(ms) < min_size]
        obstacles = set(deficits)
        for n in deficits:
            if all((obstacles - {n}) & miss for miss in smaller):
                obstacles.remove(n)
        assert all(miss & obstacles for miss in smaller)
        name = "both_sheets" if both else "native_positive_sheet_only"
        tracks[name] = {
            "subsets_tested": len(all_misses), "minimum_size": min_size,
            "all_minimum_offset_sets": best, "obstructing_shells_for_smaller_choices": sorted(obstacles),
            "missed_shells_for_each_single_offset": {str(m): sorted(all_misses[(m,)]) for m in OFFSETS},
            "native_offsets_234_misses": sorted(all_misses[(2,3,4)]),
            "positive_prime_witness_for_each_anchor_miss_using_first_minimum_set": [
                next(witnesses[n,m,sign] for m in best[0] for sign in range(1+int(both)) if (n,m,sign) in witnesses)
                for n in deficits]}
    return {"evidence_class": "post_opening_exact_finite_subset_search",
            "N_inclusive": [2,LIMIT], "candidate_m_inclusive": [0,8],
            "anchored_forms": ["N^2+k^2","N^2+3k^2"], "missed_by_both_anchors": deficits, "tracks": tracks}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = (json.dumps(compute(),sort_keys=True,indent=2)+"\n").encode()
    dest = ROOT / "offset_cover.json"
    if args.write:
        dest.write_bytes(result)
    else:
        assert dest.read_bytes()==result
    print("Exact offset search: 512 subsets per sign convention.")
