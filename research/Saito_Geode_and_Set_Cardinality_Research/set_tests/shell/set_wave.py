"""Exact cardinalities for signed quotient waves, without scanning physical addresses."""
import argparse
from bisect import bisect_left, bisect_right
from functools import lru_cache
from fractions import Fraction
from hashlib import sha256
import json
from math import gcd, isqrt, prod
from pathlib import Path


def primes_to(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit - p*p)//p + 1)
    return [p for p in range(2, limit + 1) if sieve[p]]


def floor_root(n, degree):
    if n < 2:
        return n
    lo, hi = 0, 1 << ((n.bit_length() + degree - 1)//degree)
    while hi - lo > 1:
        m = (lo + hi)//2
        if m**degree <= n:
            lo = m
        else:
            hi = m
    return lo if hi**degree > n else hi


def floor_log_tick(q):
    return (q**256).bit_length() - 1


def ceiling_div(a, b):
    return -(-a//b)


class SetCounter:
    """Finite arithmetic progressions, nested rough-head complements and proper seeds."""
    def __init__(self, complete_through):
        if not isinstance(complete_through,int) or complete_through < 0:
            raise ValueError("The complete prime-basis horizon must be a nonnegative integer.")
        self.complete_through = complete_through
        self.primes = primes_to(complete_through)
        self.period = [1]
        self.units = [1]
        self.units210 = [r for r in range(210) if gcd(r,210) == 1]

    @classmethod
    def for_endpoint(cls, last):
        if last < 0:
            raise ValueError("The physical upper endpoint must be nonnegative.")
        return cls(isqrt(last))

    def require_square_horizon(self, last):
        need = isqrt(last)
        if need > self.complete_through:
            raise ValueError(f"Physical endpoint {last} needs primes through {need}; "
                             f"this basis is complete through {self.complete_through}.")

    def foldable_period(self, depth, length):
        # Extend only if the next complete wheel can fit inside this actual fibre.
        while len(self.period) <= depth:
            p = self.primes[len(self.period)-1]
            if self.period[-1] > length//p:
                return None
            self.period.append(self.period[-1]*p)
            self.units.append(self.units[-1]*(p-1))
        if self.period[depth] <= length:
            return self.period[depth],self.units[depth]
        return None

    def wheel_prefix(self, t):
        periods, residue = divmod(t, 210)
        return periods*48 + bisect_right(self.units210, residue)

    @lru_cache(maxsize=100000)
    def prefix(self, n, depth):
        if n < 2 or not depth:
            return n
        prime = self.primes[depth-1]
        if prime >= n:
            return 1
        wheel = self.foldable_period(depth,n)
        if wheel is not None:
            period, units = wheel
            turns, rest = divmod(n,period)
            return turns*units + self.prefix(rest,depth)
        if depth < 4:
            return self.prefix(n,depth-1) - self.prefix(n//prime,depth-1)
        # The remaining strikes partition by smallest active owner. A recursive
        # edge now decreases n by a prime factor rather than walking the head.
        total = self.wheel_prefix(n)
        for i in range(4,depth):
            total -= self.prefix(n//self.primes[i],i)
        return total

    @lru_cache(maxsize=20000)
    def inverse(self, a, modulus):
        return pow(a, -1, modulus)

    def progression(self, first, last, modulus, residue, depth):
        """Head-coprime addresses in the closed interval and a unit-modulus fibre.

        The modulus must be coprime to all excluded head primes.
        """
        if first > last:
            return 0
        if modulus == 1:
            return self.prefix(last,depth) - self.prefix(first-1,depth)
        left = ceiling_div(first-residue, modulus)
        right = (last-residue)//modulus
        length = right - left + 1
        if length <= 0:
            return 0
        if not depth:
            return length
        wheel = self.foldable_period(depth,length)
        if wheel is not None:
            period, units = wheel
            turns, rest = divmod(length,period)
            tail = self.progression(first, residue+modulus*(left+rest-1),
                                    modulus,residue,depth) if rest else 0
            return turns*units + tail
        if depth >= 4:
            shift = residue*self.inverse(modulus % 210,210)
            total = self.wheel_prefix(right+shift)-self.wheel_prefix(left-1+shift)
            start = 4
        else:
            total = length
            start = 0
        for i in range(start,depth):
            p = self.primes[i]
            begin, end = ceiling_div(first,p), last//p
            if begin <= end:
                reduced = residue*self.inverse(p % modulus,modulus) % modulus
                total -= self.progression(begin,end,modulus,reduced,i)
        return total

    def proper_clear(self, first, last, depth):
        if first > last:
            return 0
        head_primes = bisect_right(self.primes,last,0,depth)-bisect_left(self.primes,first,0,depth)
        return self.progression(first,last,1,0,depth) + head_primes

    def cube_count(self, first, last):
        if first > last:
            return 0
        self.require_square_horizon(last)
        a = bisect_right(self.primes,floor_root(last,3))
        rough = self.progression(first,last,1,0,a)
        debits = 0
        for p in self.primes[a:bisect_right(self.primes,isqrt(last))]:
            debits += self.progression(ceiling_div(max(first,p*p),p),last//p,1,0,a)
        # The rough set also contains 1; add back any prime seeds removed by the head.
        seeds = bisect_right(self.primes,last,0,a)-bisect_left(self.primes,first,0,a)
        return rough - debits + seeds - int(first <= 1 <= last)

    def weighted_prime(self, first, last):
        """Layer-cake for floor(256 log_2 q), with exact integer threshold roots."""
        count = self.cube_count(first,last)
        bottom, top = floor_log_tick(first), floor_log_tick(last)
        lower = count*bottom
        for level in range(bottom+1,top+1):
            # Smallest integer q with q^256 >= 2^level.
            threshold = floor_root((1 << level)-1,256)+1
            lower += self.cube_count(max(first,threshold),last)
        return count, lower

    def moments(self, first, last, depth):
        """Square-onset lcm intersections in increasing owner order through order four."""
        if first > last:
            return [0]*5
        self.require_square_horizon(last)
        result = [self.proper_clear(first,last,depth),0,0,0,0]
        tail = self.primes[depth:bisect_right(self.primes,isqrt(last))]
        def visit(index, product, order):
            for i in range(index,len(tail)):
                p = tail[i]
                joint = product*p
                if joint > last:
                    break
                begin = ceiling_div(max(first,p*p),joint)
                end = last//joint
                if begin > end:
                    continue
                card = self.progression(begin,end,1,0,depth)
                result[order] += card
                if card and order < 4:
                    visit(i+1,joint,order+1)
        visit(0,1,1)
        return result


def make_banks():
    def reset(head, count):
        groups = [1]*count
        phi = [1]*count
        for p in head:
            i = min(range(count),key=groups.__getitem__)
            groups[i] *= p
            phi[i] *= p-1
        jump = {1:20}
        jump.update({g:-(20*value//count) for g,value in zip(groups,phi)})
        period = prod(head)
        return lambda j:jump.get(gcd(j,period),0)
    can = {1:20,2:0,3:0,5:0,6:-20,10:-20,15:-20,30:-20}
    rms = {1:20,2:-1,3:-1,5:0,6:-17,10:-16,15:-16,30:-32}
    return {'canonical_30':lambda j:can[gcd(j,30)],
            'minimum_jump_30':lambda j:rms[gcd(j,30)],
            'sharp_30_k1':reset([2,3,5],1),
            'distributed_210_k2':reset([2,3,5,7],2),
            'distributed_257primorial_k2':reset(primes_to(257),2)}


def cells_for(counter, start, end, cutoff, x, y, head, stage):
    first_depth = bisect_right(counter.primes,head)
    last_depth = bisect_right(counter.primes,stage)
    owners = counter.primes[first_depth:last_depth]
    cells = []
    for j in range(start,end+1):
        first, last = max(cutoff,x//j)+1, y//j
        if first > last:
            continue
        count47 = counter.proper_clear(first,last,first_depth)
        h, a, b, c, d = counter.moments(first,last,last_depth)
        lower1 = max(0,h-a)
        upper2 = min(h,h-a+b)
        lower3 = max(lower1,h-a+b-c)
        upper4 = min(upper2,h-a+b-c+d)
        count, log_sum = counter.weighted_prime(first,last)
        assert lower1 <= lower3 <= count <= upper4 <= upper2 <= count47
        phases = {}
        for index,p in enumerate(owners,first_depth):
            # Above p^2, every divisor from a strictly earlier head is a proper strike.
            phases[p] = [counter.progression(max(first,p*p),last,p,r,index) for r in range(p)]
        cells.append((j, floor_log_tick(first), floor_log_tick(last)+1, count47, phases,
                      lower1,upper2,lower3,upper4,count,log_sum))
    return cells, owners


def score(cells, owners, bank, head=47):
    baseline = second = fourth = actual_low = actual_high = 0
    minima = {p:0 for p in owners}
    pooled = {p:[0]*p for p in owners}
    for j,low,high,cap,phases,l1,u2,l3,u4,count,log_sum in cells:
        w = bank(j)
        if w > 0:
            baseline += w*high*cap
            for p,hits in phases.items():
                minima[p] += w*high*min(hits)
                for r,h in enumerate(hits):
                    pooled[p][r] += w*high*h
        second += w*(high*u2 if w>=0 else low*l1)
        fourth += w*(high*u4 if w>=0 else low*l3)
        actual_low += w*log_sum + min(0,w)*count
        actual_high += w*log_sum + max(0,w)*count
    rows = [{'p':p,'independent_phase':minima[p],'shared_phase':min(pooled[p]),
             'original_phase':pooled[p][0]} for p in owners]
    def upper(key):
        return baseline - sum(row[key] for row in rows)
    assert actual_low <= actual_high <= fourth <= second <= upper('original_phase')
    assert upper('original_phase') <= upper('shared_phase') <= upper('independent_phase') <= baseline
    return {f'cell{head}_upper':baseline,'independent_unknown_phases_upper':upper('independent_phase'),
            'shared_unknown_phase_upper':upper('shared_phase'),'true_phase_upper':upper('original_phase'),
            'per_owner_debits':rows,'upper_through_two_lower_through_one':second,
            'upper_through_four_lower_through_three':fourth,'actual':[actual_low,actual_high]}


def wave(n, start, end, beta=Fraction(9,8), head=47, stage=97, *, banks=None, denominator=20):
    if n < 2 or start < 2 or end < start or beta <= 1 or not 2 <= head <= stage:
        raise ValueError('Require N>=2, 2<=j0<=j1, beta>1 and 2<=head<=stage.')
    l = n*n
    mid, u = l+n, l+2*n
    cutoff = floor_root(n**beta.numerator,beta.denominator)
    basis_bound = isqrt(u//start)
    counter = SetCounter(basis_bound)
    basis = counter.primes
    if banks is None:
        if denominator != 20:
            raise ValueError("Built-in banks use denominator 20.")
        banks = make_banks()
    if denominator <= 0:
        raise ValueError("Require a positive common weight denominator.")
    results = {name:{} for name in banks}
    for side,(x,y) in {'both':(l,u),'lower':(l,mid),'upper':(mid,u)}.items():
        cells, owners = cells_for(counter,start,end,cutoff,x,y,head,stage)
        for bank,fn in banks.items():
            results[bank][side] = score(cells,owners,fn,head)
    counter.prefix.cache_clear()
    counter.inverse.cache_clear()
    return {'N':n,'j':[start,end],'beta':str(beta),'proper_head':head,'proper_stage':stage,
            'basis_bound':basis_bound,'largest_basis_prime':basis[-1] if basis else None,
            'tick_unit':f'log(2)/(256*{denominator})','results':results}


def stable_digest(value):
    data = json.dumps(value,sort_keys=True,separators=(',',':')).encode()
    return sha256(data).hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--N',type=int,default=10000)
    p.add_argument('--j',nargs=2,type=int,default=[31,60])
    p.add_argument('--beta',type=Fraction,default=Fraction(9,8))
    p.add_argument('--head',type=int,default=47)
    p.add_argument('--stage',type=int,default=97)
    p.add_argument('--output',type=Path)
    args = p.parse_args()
    result = wave(args.N,*args.j,args.beta,args.head,args.stage)
    material = json.dumps(result,indent=2)+'\n'
    if args.output:
        args.output.write_text(material)
    else:
        print(material,end='')


if __name__ == '__main__':
    main()
