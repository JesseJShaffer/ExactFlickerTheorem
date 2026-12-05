"""Exact rough species and conservative harmonic mass from multiplicative residue sets."""
import argparse
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt, lcm
import json

def small_primes(limit):
    flags=bytearray([1])*(limit+1)
    for p in range(2,isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p]=bytes((limit-p*p)//p+1)
    return [p for p in range(2,limit+1) if flags[p]]

def jacobi(a,n):
    if n%2==0 or n<1:
        raise ValueError("Jacobi denominator must be positive and odd")
    sign=1
    a%=n
    while a:
        while a%2==0:
            a//=2
            if n%8 in (3,5):
                sign=-sign
        if n%4==a%4==3:
            sign=-sign
        a,n=n%a,a
    return sign if n==1 else 0

def fundamental(D):
    if D<=3:
        return False
    n=-D
    if n%4==1:
        rad=D
    elif n%4==0 and (n//4)%4 in (2,3):
        rad=D//4
    else:
        return False
    return all(rad%(p*p) for p in small_primes(isqrt(rad)))


class Channels:
    """Group is (quadratic sign, reversal-even mod-12 sign), with XOR product."""
    def __init__(self,D):
        if not fundamental(D):
            raise ValueError("Expected a negative fundamental discriminant -D < -3")
        self.D=D
        self.period=lcm(12,D)
        self.labels=[None]*self.period
        self.table=[[0] for _ in range(4)]
        for n in range(1,self.period+1):
            label=None
            if gcd(n,self.period)==1:
                label=2*int(jacobi(-D,n)<0)+int(n%12 in (5,7))
            self.labels[n%self.period]=label
            for i in range(4):
                self.table[i].append(self.table[i][-1]+int(label==i))

    def seeds(self,n):
        if n < 1:
            return [0,0,0,0]
        blocks,tail=divmod(n,self.period)
        return [blocks*t[-1]+t[tail]-int(i==0) for i,t in enumerate(self.table)]


class PrimeRanks:
    def __init__(self,x,channels):
        self.x=x
        self.root=r=isqrt(x)
        self.ps=small_primes(r)
        # Unit integers from 2 upwards on each distinct quotient are the initial set.
        small=[None]+[channels.seeds(i) for i in range(1,r+1)]
        large=[None]+[channels.seeds(x//j) for j in range(1,r+1)]
        for p in self.ps:
            h=channels.labels[p%channels.period]
            if h is None:
                continue
            a,b,c,d=(i^h for i in range(4))
            prior=small[p-1]
            pa,pb,pc,pd=prior[a],prior[b],prior[c],prior[d]
            stop=min(r,x//(p*p))
            for j in range(1,stop+1):
                q=j*p
                src=large[q] if q<=r else small[x//q]
                dst=large[j]
                dst[0]-=src[a]-pa
                dst[1]-=src[b]-pb
                dst[2]-=src[c]-pc
                dst[3]-=src[d]-pd
            for v in range(r,p*p-1,-1):
                src=small[v//p]
                dst=small[v]
                dst[0]-=src[a]-pa
                dst[1]-=src[b]-pb
                dst[2]-=src[c]-pc
                dst[3]-=src[d]-pd
        self.small,self.large=small,large

    def at(self,v):
        if v<1:
            return (0,0,0,0)
        if v<=self.root:
            return self.small[v]
        j=self.x//v
        if j==0 or self.x//j!=v:
            raise ValueError("Requested point is outside this quotient lattice")
        return self.large[j]


def rough(D):
    y,z=D*D,D**8
    ch=Channels(D)
    ranks=PrimeRanks(z,ch)
    ps=ranks.ps[bisect_right(ranks.ps,y):]
    split=Counter()
    q3=Counter()
    all_ranks=Counter()
    def take(signs,distinct,count):
        n=len(signs)
        if count==0:
            return
        if count<0:
            raise ArithmeticError("Negative owner fiber")
        all_ranks[n]+=count
        if all(s==0 for s in signs):
            split[f"rank{n}_distinct{distinct}"]+=count
        if signs[0]==1 and sum(signs[1:])%2==1:
            species={(2,1):"inert_square",(2,2):"two_distinct_inert",
                     (3,2):"rank3_repeated",(3,3):"rank3_squarefree"}[n,distinct]
            q3[species]+=count
    def signs_between(lo,hi):
        a,b=ranks.at(lo),ranks.at(hi)
        return [b[0]+b[1]-a[0]-a[1], b[2]+b[3]-a[2]-a[3]]
    for sign,count in enumerate(signs_between(y,z)):
        take([sign],1,count)
    for i,p in enumerate(ps):
        s=ch.labels[p%ch.period]//2
        take([s,s],1,1)
        for t,count in enumerate(signs_between(p,z//p)):
            take([s,t],2,count)
        if p**3>z:
            continue
        for j in range(i,bisect_right(ps,isqrt(z//p))):
            q=ps[j]
            t=ch.labels[q%ch.period]//2
            take([s,t,t],1+(p!=q),1)
            for v,count in enumerate(signs_between(q,z//(p*q))):
                take([s,t,v],2+(p!=q),count)
    sub=signs_between(y,y*y)
    return dict(D=D,horizon=z,largest_required_basis=isqrt(z),species_counts_with_all_factors_split=dict(split),
                Q3_counts=dict(q3),all_rank_counts=dict(all_ranks),subwindow={'rough':sum(sub),'split':sub[0],'Q3':0})


def harmonic_band(D,bins):
    if bins<1:
        raise ValueError("Need at least one bin")
    ch=Channels(D)
    y=D*D
    cuts=sorted({y+y*i//bins for i in range(bins+1)})
    prev=PrimeRanks(cuts[0],ch).at(cuts[0])
    mass=[[Fraction(),Fraction()] for _ in range(4)]
    counts=[0]*4
    for a,b in zip(cuts,cuts[1:]):
        now=PrimeRanks(b,ch).at(b)
        for i in range(4):
            n=now[i]-prev[i]
            counts[i]+=n
            mass[i][0]+=Fraction(n,b)
            mass[i][1]+=Fraction(n,a+1)
        prev=now
    gaps=[]
    for i in range(2):
        s,t=mass[i],mass[i+2]
        # 2*min(S/(S+I), I/(S+I)) is monotone in either ratio in opposite directions.
        sums=s[0]+t[1],t[0]+s[1]
        gaps.append(2*min(s[0]/sums[0],t[0]/sums[1]) if all(sums) else Fraction(0))
    scale=10**9
    low=sum(mass[i][0] for i in (0,1))
    high=sum(mass[i][1] for i in (0,1))
    return {'D':D,'bins':len(cuts)-1,'basis_max':isqrt(cuts[-1]),'counts':counts,'scale':scale,
            'split_harmonic_interval':[int(low*scale),-int((-high*scale).__floor__())],
            'relative_contraction_lower':int(min(gaps)*scale)}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('task',choices=['rough','band'])
    p.add_argument('D',type=int)
    p.add_argument('--bins',type=int,default=16)
    a=p.parse_args()
    print(json.dumps(rough(a.D) if a.task=='rough' else harmonic_band(a.D,a.bins),indent=2))
