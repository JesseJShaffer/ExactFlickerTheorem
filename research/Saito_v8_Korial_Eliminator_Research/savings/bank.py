"""First-owner deductions from a complete prime seed. Uses integer arithmetic only."""
from bisect import bisect_left, bisect_right
from collections import Counter
from itertools import takewhile
from math import isqrt
import argparse
import json

def extend_by_strikes(primes, known_through, high):
    """Return all primes through high, keeping the prime seed out of its own strikes."""
    out=list(primes)
    while known_through<high:
        # Every composite through known_through^2 has an old source.
        end=min(high,known_through*known_through)
        max_target=end
        prime_bank_max=known_through
        assert isqrt(max_target)<=prime_bank_max
        left=known_through+1
        while left<=end:
            right=min(left+65535,end)
            struck=bytearray(right-left+1)
            for p in out:
                if p*p>right:break
                start=max(p*p,((left+p-1)//p)*p)
                for j in range(start,right+1,p):
                    struck[j-left]=1
            out.extend(left+j for j,v in enumerate(struck) if not v)
            left=right+1
        known_through=end
    return out

def first_after(primes,x):
    # The least surviving integer above an exhaustive seed is prime: any
    # smaller prime factor beyond x would have survived earlier.
    n=x+1
    while any(n%p==0 for p in takewhile(lambda p:p*p<=n,primes)):
        n+=1
    return n

class DeductionBank:
    def __init__(self,x,upper):
        if x<2 or upper<x:raise ValueError('Require upper >= x >= 2')
        self.x=x;self.upper=upper
        self.old=extend_by_strikes([2],2,x)
        self.q=first_after(self.old,x)
        self.factor_limit=max(x,upper//self.q)
        self.primes=extend_by_strikes(self.old,x,self.factor_limit)
        self.start=len(self.old)
        self.memo={}
        self.phi_memo={}
    def cofactor_counts(self,t,first):
        """Counts nonempty nondecreasing prime-factor words by length."""
        key=t,first
        if key in self.memo:return self.memo[key]
        last=bisect_right(self.primes,t)
        if first>=last:return {}
        result=Counter({1:last-first})
        for i in range(first,bisect_right(self.primes,isqrt(t))):
            for length,count in self.cofactor_counts(t//self.primes[i],i).items():
                result[length+1]+=count
        self.memo[key]=dict(result)
        return self.memo[key]
    def owner_rows(self,left,right):
        """Disjoint debits for the open-left closed-right interval."""
        if not 0<=left<=right<=self.upper:raise ValueError('Interval outside bank')
        rows=[]
        for i in range(self.start,bisect_right(self.primes,isqrt(right))):
            r=self.primes[i];lo=max(r,(left//r)+1);hi=right//r
            if hi<lo:continue
            # Counts by cofactor rank include repeated primes and every admissible GPF.
            pos=self.cofactor_counts(hi,i);neg=self.cofactor_counts(lo-1,i)
            ranks={str(k+1):v-neg.get(k,0) for k,v in pos.items() if v>neg.get(k,0)}
            square=int(left<r*r<=right)
            rows.append(dict(lpf=r,cofactor_interval=[lo,hi],square=square,
                             distinct_semiprimes=ranks.get('2',0)-square,
                             multiplicity_ranks=ranks,debit=sum(ranks.values())))
        return rows
    def rough_through(self,t):
        """Old-head survivor count including 1, via exact quotient recurrence."""
        if not 0<=t<=self.upper:raise ValueError('Outside bank')
        memo=self.phi_memo;target=(t,self.start);stack=[target]
        while stack:
            n,k=stack.pop();key=n,k
            if key in memo:continue
            if n==0:memo[key]=0;continue
            if k==0:memo[key]=n;continue
            if n<=self.old[k-1]:memo[key]=1;continue
            # A tabulated prime prefix may shorten a proven prime-only subproblem.
            if n<=self.factor_limit and self.old[k-1]**2>=n:
                memo[key]=1+max(0,bisect_right(self.primes,n)-k);continue
            a=(n,k-1);b=(n//self.old[k-1],k-1)
            if a in memo and b in memo:
                memo[key]=memo[a]-memo[b]
            else:
                stack.append(key)
                if a not in memo:stack.append(a)
                if b not in memo:stack.append(b)
        return memo[target]
    def interval(self,left,right):
        rows=self.owner_rows(left,right)
        debit=sum(z['debit'] for z in rows)
        rough=self.rough_through(right)-self.rough_through(left)
        seeds=bisect_right(self.old,right)-bisect_right(self.old,left)
        unit=int(left<1<=right)
        return dict(x=self.x,first_new=self.q,open_left=left,closed_right=right,
            prime_factors_banked_through=self.factor_limit,old_primes_in_window=seeds,
            old_head_survivors_including_unit=rough,unit=unit,rough_composite_debit=debit,
            exact_prime_count=seeds+rough-unit-debit,owners=rows)
    def reflected(self,m):
        """Project post-head upper debits onto a fixed, strict lower-prime arm."""
        if not (4<=m<=self.x*self.x and 2*m-3<=self.upper):
            raise ValueError('Require 4 <= M <= x^2 and 2M-3 <= bank endpoint')
        lowpr=extend_by_strikes(self.old,self.x,m)
        low={a for a in lowpr if 3<=a<m}
        # a+u=2M, u>M. The prime seed is never its own proper obstruction.
        def survives(u):
            return all(u==p or u%p for p in self.old)
        head_clear={a for a in low if survives(2*m-a)}
        addresses=[]
        for row in self.owner_rows(m,2*m-3):
            r=row['lpf'];lo,hi=row['cofactor_interval']
            for s in self.primes[bisect_left(self.primes,lo):bisect_right(self.primes,hi)]:
                u=r*s;a=2*m-u
                if a in low:
                    assert a in head_clear
                    addresses.append([r,s,u,a])
        hits={a for r,s,u,a in addresses}
        assert len(hits)==len(addresses)
        witnesses=sorted(head_clear-hits)
        return dict(midpoint=m,lower_prime_count=len(low),head_clear_count=len(head_clear),
            post_head_obstructions=len(addresses),owner_cofactor_upper_lower=addresses,
            strict_witness_count=len(witnesses),strict_lower_witnesses=witnesses,
            separate_diagonal_prime=(bisect_right(lowpr,m)>bisect_left(lowpr,m)))

    def pronic_shell(self,n):
        L=n*n;P=n*(n+1);U=P+n
        if n<self.x or U>min(self.upper,2*self.x*self.x):
            raise ValueError('Shell must be contained in the doubled square annulus')
        out=[]
        for i in range(self.start,bisect_right(self.primes,n)):
            r=self.primes[i];halves=[]
            for l,u in ((L,P),(P,U)):
                b=l//r+1
                if b%2==0:b+=1
                if b*r>u:
                    halves.append(None);continue
                assert b>=r and b+2>u//r and b<=self.factor_limit
                j=bisect_left(self.primes,b)
                prime=j<len(self.primes) and self.primes[j]==b
                halves.append(dict(cofactor=b,product=r*b,deduct=prime))
            out.append(dict(lpf=r,lower_half=halves[0],upper_half=halves[1]))
        return out

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('x',type=int,help='all primes <= x form the old primorial head')
    parser.add_argument('--left',type=int,help='excluded lower endpoint, default x^2')
    parser.add_argument('--right',type=int,help='included upper endpoint, default 2*x^2')
    parser.add_argument('--shell',type=int,help='also show each one-bit pronic half-shell selector')
    parser.add_argument('--midpoint',type=int,help='also intersect the tail with the strict lower-prime rail at 2M')
    args=parser.parse_args();left=args.x**2 if args.left is None else args.left
    right=2*args.x**2 if args.right is None else args.right
    bank=DeductionBank(args.x,right)
    out=bank.interval(left,right)
    if args.shell is not None:out['pronic_rows']=bank.pronic_shell(args.shell)
    if args.midpoint is not None:out['reflected_arm']=bank.reflected(args.midpoint)
    print(json.dumps(out,indent=2))
if __name__=='__main__':main()
