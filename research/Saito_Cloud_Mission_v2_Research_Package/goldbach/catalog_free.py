"""Catalog-free projected V13 quotas, sparse CRT floors and finite dual prices.

Run: python catalog_free.py --output goldbach_receipt.json
Optional: --archive native_species_owner_quota.json   (post-computation only).
No lower endpoints are factored. No prime cofactor address list is used.
"""
import argparse
import json
from bisect import bisect_right
from collections import defaultdict
from functools import lru_cache
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path


MIDPOINTS = (2097153, 2097154, 111546646, 111546648)
WIDTHS = (30, 12, 4)


def prime_basis(limit):
    """Small owner primes only, up to the first few above the lower square horizon."""
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = b'\0\0'
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit - p*p)//p + 1)
    return tuple(i for i in range(2, limit+1) if sieve[i])


def cubert(x):
    lo, hi = 0, 1
    while hi*hi*hi <= x:
        hi *= 2
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid*mid*mid <= x:
            lo = mid
        else:
            hi = mid
    return lo


def inverse(a, m):
    """Bézout coefficient for coprime positive modulus."""
    x, y, u, v = a % m, m, 1, 0
    while y:
        q = x//y
        x, y = y, x-q*y
        u, v = v, u-q*v
    assert x == 1
    return u % m


def interval_word(start, stop):
    return (1 << max(stop-start+1, 0)) - 1


def sparse_class(start, stop, residue, period):
    """Incidence word and exact floor count of a clipped residue class."""
    n = (stop-residue)//period - (start-1-residue)//period if stop >= start else 0
    if not n:
        return 0
    first = start + (residue-start) % period
    if n == 1:
        return 1 << (first-start)
    repeated = ((1 << (period*n)) - 1) // ((1 << period)-1)
    return repeated << (first-start)


def division_clock(start, stop, intercept, step, modulus):
    common = gcd(step, modulus)
    if intercept % common:
        return 0
    m = modulus//common
    if m == 1:
        return interval_word(start, stop)
    residue = inverse(step//common, m)*(intercept//common) % m
    return sparse_class(start, stop, residue, m)


def lower_owner_union(start, stop, E, step, basis, horizon):
    """Union owners in disjoint successive pairs; verify each lcm overlap independently."""
    if start > stop:
        return 0, 0, 0
    full = interval_word(start, stop)
    clear = full ^ (division_clock(start, stop, E, step, 2)
                    | division_clock(start, stop, E, step, 3))
    owners = [p for p in basis if 5 <= p <= horizon and p*p <= E - step*start]
    occupied = 0
    raw_pair_overlap = 0
    cross_group_overlap = 0
    for j in range(0,len(owners),2):
        p = owners[j]
        upper = min(stop, (E-p*p)//step)
        left = division_clock(start, upper, E, step, p) & clear
        hit = left
        if j+1 < len(owners):
            t = owners[j+1]
            upper = min(stop, (E-t*t)//step)
            right = division_clock(start, upper, E, step, t) & clear
            both = division_clock(start, upper, E, step, p*t) & clear
            assert both == left & right
            hit = left | right
            assert hit.bit_count() == left.bit_count() + right.bit_count() - both.bit_count()
            raw_pair_overlap += both.bit_count()
        cross_group_overlap += (occupied & hit).bit_count()
        occupied |= hit
    return occupied, raw_pair_overlap, cross_group_overlap


def rough_word(start, stop, basis, limit):
    mask = interval_word(start, stop)
    for p in basis:
        if p > limit:
            break
        mask &= ~sparse_class(start, stop, 0, p)
    return mask


def small_pi(basis):
    """Return prime-prefix counts at queried endpoints by Legendre's phi recursion."""
    @lru_cache(maxsize=None)
    def phi(n, a):
        if n < 2 or a == 0:
            return n
        if basis[a-1] >= n:
            return 1
        return phi(n, a-1) - phi(n//basis[a-1], a-1)

    @lru_cache(maxsize=None)
    def count(n):
        if n < 2:
            return 0
        a = bisect_right(basis, isqrt(n))
        return phi(n, a) + a - 1
    return count


def selected_word(M, ell, basis):
    """Two scalar inputs and an independently generated prime basis."""
    E = 2*M
    horizon = isqrt(M-1)
    start, stop = max(ell, M//ell+1), (E-3)//ell
    assert ell > horizon and start <= stop
    head = cubert(stop)
    assert head < start and head*head*head <= stop < (head+1)*(head+1)*(head+1)
    owners, pair_ov, group_ov = lower_owner_union(start, stop, E, ell, basis, horizon)
    base = owners & rough_word(start,stop,basis,head)
    debits = {}
    removed = 0
    for r in basis:
        if r > isqrt(stop):
            break
        if r <= head:
            continue
        first = max(r, (start+r-1)//r)
        last = stop//r
        if first>last:
            continue
        col = sparse_class(start, stop, 0, r)
        col &= ~interval_word(start, max(start-1, r*r-1))
        col &= base
        assert not removed & col
        # Independent arithmetic on the complementary s-axis of k=r*s.
        # On it s must clear the cofactor head; each reflected owner has step ell*r.
        proj, _, _ = lower_owner_union(first,last,E,ell*r,basis,horizon)
        count = (proj & rough_word(first,last,basis,head)).bit_count()
        assert count == col.bit_count()
        removed |= col
        debits[r] = col
    return start,stop,head,owners,base,debits,base ^ removed, (pair_ov,group_ov)


def block_bounds(start,stop,word,count_pi,width):
    prior = count_pi(start-1)
    prices, cumulative, costs = [],[],[]
    for cut in range(start,stop+1,width):
        hi = min(stop,cut+width-1)
        prefix = count_pi(hi)-prior
        mass = prefix - (cumulative[-1] if cumulative else 0)
        cap = ((word >> (cut-start)) & interval_word(cut,hi)).bit_count()
        prices.append(int(mass<cap))
        costs.append(cap)
        cumulative.append(prefix)
    dual = sum((1-price)*cap + (price-nxt)*prefix
               for price,nxt,prefix,cap in zip(prices,prices[1:]+[0],cumulative,costs))
    raw = sum(min(cap,prefix-prior_prefix)
              for cap,prefix,prior_prefix in zip(costs,cumulative,[0]+cumulative[:-1]))
    assert dual == raw
    return {'upper':dual,'nonzero_prefix_coefficients':sum(a!=b for a,b in zip(prices,prices[1:]+[0]))}


def hash_addresses(start, word):
    # Post hoc validation only, after all count and dual computations.
    addresses = []
    while word:
        one = word & -word
        addresses.append(start+one.bit_length()-1)
        word ^= one
    return sha256(json.dumps(addresses,separators=(',',':')).encode()).hexdigest()


def frame_comparison(M,ell,basis,first):
    A,U,_,_,_,_,sel,_=first
    a,u,_,_,_,_,nxt,_=selected_word(M+1,ell,basis)
    common_a,common_u=max(A,a),min(U,u)
    use=interval_word(common_a,common_u)
    old=(sel >> (common_a-A)) & use
    new=(nxt >> (common_a-a)) & use
    both=old&new
    # In simultaneous clearance k lies on ell*k = E+1 mod 3.
    residue=division_clock(common_a,common_u,2*M+1,ell,3)
    assert not both & ~residue
    if M%3==1:
        assert not both
    shared_bits=both
    transported=0
    # On common addresses H_0 and H_1 are represented by their respective
    # owner clocks. The same proper odd clock cannot witness both frames.
    for p in basis:
        if p>isqrt(M-1):
            break
        if p<5:
            continue
        x=division_clock(common_a,min(common_u,(2*M-p*p)//ell),2*M,ell,p)
        y=division_clock(common_a,min(common_u,(2*M+2-p*p)//ell),2*M+2,ell,p)
        assert not x & y
        transported |= x & shared_bits
    assert transported == shared_bits
    return {'M_mod_3':M%3,'common_inclusive':[common_a,common_u],
            'retained_with_changed_owner':both.bit_count(),'released':(old&~new).bit_count(),
            'newly_blocked':(new&~old).bit_count(),'old_only_window':sel.bit_count()-old.bit_count(),
            'new_only_window':nxt.bit_count()-new.bit_count()}


def row(M,ell,basis,count_pi):
    data=selected_word(M,ell,basis)
    A,U,head,owners,base,debits,sel,overlaps=data
    rowout={'M':M,'ell':ell,'window_inclusive':[A,U],'cofactor_head':head,
            'reflected_proper_pair_overlap':overlaps[0],'reflected_cross_group_overlap':overlaps[1],
            'shared_prime_ceiling':count_pi(U)-count_pi(A-1),'cofactor_head_candidate_count':base.bit_count(),
            'clock_intersection_debits':[[r,w.bit_count()] for r,w in debits.items()],
            'exact_upper':sel.bit_count(),'tiers':{}}
    for name,limit in [('wheel7',7),('cube_head',head),('2head',2*head),('3head',3*head),
                       ('full',isqrt(U))]:
        if name=='wheel7':
            remaining=owners & rough_word(A,U,basis,7)
        else:
            remaining=base
            for r,col in debits.items():
                if r<=limit:
                    remaining &= ~col
        rowout['tiers'][name]={'residual_cutoff':min(limit,isqrt(U)),'cap_only':remaining.bit_count(),
                               'width':{b:block_bounds(A,U,remaining,count_pi,b) for b in WIDTHS}}
        assert remaining & sel == sel
    rowout['frame_M_to_Mplus1']=frame_comparison(M,ell,basis,data)
    rowout['selected_address_digest']=hash_addresses(A,sel)
    return rowout


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,default=Path(__file__).with_name('goldbach_receipt.json'))
    parser.add_argument('--archive',type=Path,help='Optional published reference checked only after construction.')
    args=parser.parse_args()
    basis=prime_basis(isqrt(max(MIDPOINTS))+200)
    pi=small_pi(basis)
    rows=[]
    for M in MIDPOINTS:
        start=bisect_right(basis,isqrt(M-1))
        for ell in basis[start:start+3]:
            rows.append(row(M,ell,basis,pi))
    checks='not supplied'
    if args.archive:
        catalog=json.loads(args.archive.read_text())['rows']
        for r in rows:
            match=next(x for x in catalog if x['M']==r['M'] and x['upper_owner_ell']==r['ell'])
            assert r['selected_address_digest']==match['selected_sha256']
            assert r['exact_upper']==match['selected_tail_count']
        checks='all 12 archived selected-address digests and exact counts agree, post hoc'
    tiers={t:{'cap_only':sum(r['tiers'][t]['cap_only'] for r in rows),
              'width':{b:sum(r['tiers'][t]['width'][b]['upper'] for r in rows) for b in WIDTHS}}
           for t in rows[0]['tiers']}
    receipt={'method':'Proper-onset lower clock union, cube-root cofactor head, disjoint proper residual debits; exact integer Abel prices.',
             'posthoc_comparison':checks,'aggregate':{'shared_prime_ceiling':sum(r['shared_prime_ceiling'] for r in rows),
             'exact_upper':sum(r['exact_upper'] for r in rows),'tiers':tiers},'rows':rows}
    args.output.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt['aggregate'],indent=2))

if __name__=='__main__':
    main()
