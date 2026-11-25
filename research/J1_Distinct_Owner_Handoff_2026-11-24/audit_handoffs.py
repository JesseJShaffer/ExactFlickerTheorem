"""Replay the J1 old-owner release bound using guarded factor clocks."""

from __future__ import annotations
from collections import defaultdict
from dataclasses import dataclass
from math import factorial, gcd, isqrt
import argparse
import json
from time import perf_counter

@dataclass
class Tile:
    first: int
    last: int
    supply: int = 0
    raw: int = 0
    conditioned: int = 0

def sieve(limit):
    bits = bytearray(b"\1") * (limit + 1)
    bits[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if bits[p]:
            bits[p*p::p] = b"\0" * ((limit-p*p)//p+1)
    return bits

def cube_root(n):
    lo, hi = 0, 1
    while hi**3 <= n:
        hi *= 2
    while hi - lo > 1:
        m = (lo + hi) // 2
        if m**3 <= n:
            lo = m
        else:
            hi = m
    return lo

def smallest_source(E, r, first, last, sources):
    # Returns the first proper head source on the whole rail interval.
    marks = [0] * (last-first+1)
    for p, p2, reciprocal in sources:
        final = min(last, (E-r-p2)//12)
        start = first + ((E-r)*reciprocal-first) % p
        for j in range(start, final+1, p):
            if not marks[j-first]:
                marks[j-first] = p
    return marks

def receiver_step(E, h, lower, upper, lower_primes, head, tail, tile_frames):
    """Return a witness and certified release counts on a shared physical bank."""
    new_E = E + h
    totals = defaultdict(int)
    witness = None
    for r in (1, 5, 7, 11):
        if gcd(E-r, 6) != 1 or gcd(new_E-r, 6) != 1:
            continue
        first, last = (lower-r+11)//12, (upper-r)//12
        old_marks = smallest_source(E, r, first, last, head)
        new_marks = smallest_source(new_E, r, first, last, head)
        tiles = {}
        chosen = []
        for j in range(first, last+1):
            p = old_marks[j-first]
            if p and not new_marks[j-first] and lower_primes[12*j+r]:
                key = p, (j-first)//tile_frames
                if key not in tiles:
                    tiles[key] = Tile(j, j)
                tile = tiles[key]
                tile.last = j
                tile.supply += 1
                chosen.append(j)
        # For every late source solve its receiver clock across the *ambient*
        # rail. Ownership and intersecting the old row hull implement the
        # first CRT congruence without querying upper-endpoint primality.
        hits = set()
        for q, q2, reciprocal in tail:
            final = min(last, (new_E-r-q2)//12)
            start = first + ((new_E-r)*reciprocal-first)%q
            for j in range(start, final+1, q):
                p = old_marks[j-first]
                tile = tiles.get((p,(j-first)//tile_frames))
                if tile and tile.first <= j <= tile.last:
                    tile.raw += 1
                    if not new_marks[j-first]:
                        tile.conditioned += 1
                        assert j not in hits, ("cubic uniqueness", E, j, q)
                        hits.add(j)
        totals["supply"] += len(chosen)
        totals["actual"] += sum(j not in hits for j in chosen)
        totals["raw_floor"] += sum(max(0,t.supply-t.raw) for t in tiles.values())
        totals["conditioned_floor"] += sum(max(0,t.supply-t.conditioned) for t in tiles.values())
        totals["multiple_donor_floor"] += sum(max(0,t.supply-t.conditioned)
                                              for t in tiles.values() if t.supply>=2)
        totals["cofactor_credit"] += sum(t.raw-t.conditioned for t in tiles.values())
        totals["tiles"] += len(tiles)
        totals["multiple_donor_tiles"] += sum(t.supply>=2 for t in tiles.values())
        if witness is None:
            witness = next((12*j+r for j in chosen if j not in hits), None)
    return witness, dict(totals)

def run(order, delta, donor_top, tile_frames, steps, verify):
    if order < 5 or delta <= 0 or delta % 2 or tile_frames <= 0:
        raise ValueError("Use factorial order >= 5, a positive even reset, and positive tile size.")
    if steps is not None and steps <= 0:
        raise ValueError("Limit the replay to a positive number of targets.")
    H, width = factorial(order), factorial(order-1)//4
    shift = 12
    lo = 2*delta+1
    # The oldest receiving sample's predecessor is H+2-shift.
    # Tighten the lower bank so even that reflected predecessor stays
    # strictly inside (H-width+delta, H-delta).
    hi = min(donor_top, width-delta-shift+1, (H+2-shift)//2)
    if not 0 < 2*delta < width <= H or lo > hi:
        raise ValueError("The chosen reset has no common legal donor interval.")
    assert H-width+delta < H+2-shift-hi
    assert H+delta-lo < H-delta
    z = cube_root(H)
    assert H < (z+1)**3
    limit = max(isqrt(H),hi)
    prime = sieve(limit)
    sources = [(p,p*p,pow(12,-1,p)) for p in range(5,isqrt(H)+1) if prime[p]]
    cutoff = [x for x in sources if x[0]<=z]
    tail = [x for x in sources if x[0]>z]
    prime_check = [2,3]+[x[0] for x in sources]
    def trial(n):
        if n < 2:
            return False
        for p in prime_check:
            if p*p > n:
                break
            if n % p == 0:
                return False
        return True

    record = []
    for index, next_E in enumerate(range(H+2,H+delta+1,2)):
        if steps is not None and index == steps:
            break
        witness, counts = receiver_step(
            next_E-shift, shift, lo, hi, prime, cutoff, tail, tile_frames
        )
        assert 0 <= counts["raw_floor"] <= counts["conditioned_floor"] <= counts["actual"]
        assert 0 <= counts["multiple_donor_floor"] <= counts["conditioned_floor"]
        if verify and counts["conditioned_floor"]:
            assert witness is not None
            assert trial(witness) and trial(next_E-witness)
            assert not trial(next_E-shift-witness)
        record.append(dict(E=next_E, rail=next_E%12, witness=witness, **counts))
    count=len(record)
    fields=("supply","raw_floor","conditioned_floor","multiple_donor_floor","actual","cofactor_credit")
    f_summary={}
    for field in fields:
        x=[r[field] for r in record]
        f_summary[field]=dict(min=min(x),max=max(x),sum=sum(x),positive=sum(v>0 for v in x))
    return dict(order=order,H=H,delta=delta,width=width,donor_clip=[lo,hi],
                tile_frames=tile_frames,z=z,rows=count,trial_audit=verify,metrics=f_summary,records=record)

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("order",type=int)
    parser.add_argument("--delta",type=int,default=720)
    parser.add_argument("--donor-top",type=int,default=12000)
    parser.add_argument("--tile-frames",type=int,default=256)
    parser.add_argument("--steps",type=int)
    parser.add_argument("--output")
    parser.add_argument("--verify",action="store_true")
    opt=parser.parse_args()
    t=perf_counter()
    evidence=run(opt.order,opt.delta,opt.donor_top,opt.tile_frames,opt.steps,opt.verify)
    if opt.output:
        with open(opt.output,"w",encoding="utf-8") as out:
            json.dump(evidence,out,indent=2)
            out.write("\n")
    print(json.dumps({k:v for k,v in evidence.items() if k!="records"},indent=2))
    print("seconds", round(perf_counter()-t, 3))
