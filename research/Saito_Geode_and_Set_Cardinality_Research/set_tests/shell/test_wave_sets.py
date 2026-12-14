"""Replay the published wave and small independent finite oracles for boundary cases."""
from bisect import bisect_right
from fractions import Fraction
import json
from math import comb, gcd, isqrt, prod
from pathlib import Path
from set_wave import SetCounter, cells_for, floor_log_tick, floor_root, primes_to, stable_digest, wave

ARCHIVED = 'de49656dfaa0a5e7a40488ba8d6e397a691bde6b712423bb85acda059b2582b7'


def check_cell_oracle(counter, first, last, head, stage):
    # This isolated validation path intentionally enumerates short reference intervals.
    ps = counter.primes
    upto_head = bisect_right(ps,head)
    upto_stage = bisect_right(ps,stage)
    actual_primes = [q for q in range(first,last+1) if q > 1
                     and all(q%d != 0 for d in range(2,isqrt(q)+1))]
    assert counter.cube_count(first,last) == len(actual_primes)
    assert counter.weighted_prime(first,last) == (len(actual_primes),
                                                  sum(floor_log_tick(q) for q in actual_primes))
    free_stage = [q for q in range(first,last+1)
                  if all(q<p*p or q%p for p in ps[:upto_stage])]
    moments = [len(free_stage)] + [0]*4
    for q in free_stage:
        hits = sum(q>=p*p and q%p == 0 for p in ps[upto_stage:])
        for order in range(1,5):
            moments[order] += comb(hits,order)
    assert counter.moments(first,last,upto_stage) == moments
    for depth,p in enumerate(ps[upto_head:upto_stage],upto_head):
        bins = [0]*p
        for q in range(max(first,p*p),last+1):
            if all(q < t*t or q%t != 0 for t in ps[:depth]):
                bins[q%p] += 1
        assert bins == [counter.progression(max(first,p*p),last,p,r,depth) for r in range(p)]
    return len(actual_primes)


def main():
    old = wave(10000,31,60)
    assert stable_digest(old['results']) == ARCHIVED
    far = wave(250001,10000,10001)
    counter = SetCounter(far['basis_bound'])
    n = far['N']
    first, end = far['j']
    cutoff = floor_root(n**9,8)
    openings = []
    for x,y in ((n*n,n*n+2*n),(n*n,n*n+n),(n*n+n,n*n+2*n)):
        for j in range(first,end+1):
            a,b = max(cutoff,x//j)+1,y//j
            count = check_cell_oracle(counter,a,b,47,97)
            openings.append({'j':j,'interval_inclusive':[a,b],'primes':count})
    # These overlap the low prime seeds, proper square onsets and cutoff boundaries.
    small = SetCounter(41)
    tested = 0
    for a in (1,2,4,7,10,16,23,47,100,119,127,139,900,999):
        for span in (0,1,4,29,50):
            check_cell_oracle(small,a,a+span,3,11)
            tested += 1
    assert small.cube_count(10,9) == 0
    general = wave(37,2,5,Fraction(8,7),head=3,stage=11,
                   banks={'identity':lambda j:1},denominator=1)
    assert 'cell3_upper' in general['results']['identity']['both']
    empty = wave(2,1000,1002,head=47,stage=1000000000)
    assert empty['basis_bound'] == 0 and empty['largest_basis_prime'] is None
    assert empty['results']['canonical_30']['both']['actual'] == [0,0]
    # Truncated alternating sums must not turn into artificial equalities.
    ranked = SetCounter(190)
    ms = ranked.moments(30030,30030,0)
    assert ms == [1,6,15,20,15]
    # A window with 10^100 complete residue periods, with no low prime seeds.
    deep = SetCounter(101)
    depth = bisect_right(deep.primes,97)
    assert deep.period == [1]
    per, units = prod(deep.primes[:depth]),prod(p-1 for p in deep.primes[:depth])
    blocks = 10**100
    a = 97**2 + 132
    b = a + 101*per*blocks - 1
    counts = [deep.progression(a,b,101,r,depth) for r in (0,1,32,100)]
    assert counts == [units*blocks]*4
    assert len(deep.period) == depth+1
    square = 1801*1801
    short = SetCounter(1796)
    try:
        short.cube_count(square,square)
    except ValueError as exc:
        assert "needs primes through 1801" in str(exc)
    else:
        raise AssertionError("Undersized input basis accepted.")
    dynamic = SetCounter.for_endpoint(square)
    assert dynamic.period == [1]
    assert dynamic.cube_count(square,square) == 0
    assert 1801 in dynamic.primes
    assert dynamic.period[-1] <= square
    receipt = {
        'published_wave_results_sha256':ARCHIVED,
        'published_wave_fields':'five banks, three scopes, every owner and phase total, moments and directed log sums',
        'outside_original_limits':{'N':n,'j':[first,end],'basis_bound':far['basis_bound'],
            'largest_basis_prime':far['largest_basis_prime'],'actual_reference_windows':openings,
            'all_results_sha256':stable_digest(far['results'])},
        'beyond_old_basis_square':{'address':square,'needed_horizon':1801,
            'undersized_1796_rejected':True,'dynamic_prime_count':0},
        'small_reference_intervals':tested,'rank_six_moments_through_four':ms,
        'enormous_head_fibre':{'head':97,'modulus':101,'sampled_residues':[0,1,32,100],
            'period_of_physical_addresses':101*per,'complete_periods':str(blocks),
            'interval_width':str(b-a+1),'exact_count_each':str(counts[0])},
        'implementation':'No target address iteration in production. Independent enumeration confined to tiny oracle cells.'}
    dest = Path(__file__).with_name('set_wave_receipt.json')
    material = json.dumps(receipt,indent=2)+'\n'
    if dest.exists():
        assert dest.read_text() == material
    else:
        dest.write_text(material)
    print('Verified complete v2 wave, dynamic off-range wave, seed/onset tests, and enormous head fibre.')


if __name__ == '__main__':
    main()
