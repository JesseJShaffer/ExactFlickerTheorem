"""Exact lower certificates on bilateral endpoint-mask tiles; rank-zero means clear to B."""
from math import comb, gcd
from collections import Counter
from corridors import primes
def b(n,k):return comb(n,k) if 0<=k<=n else 0
def g(d,r):
    t=d*(d+1)//2
    z=t*sum((-1)**j*b(r,j) for j in range(d-1))+(-1)**(d-1)*(t-1)*b(r,d-1)+(-1)**d*d*(d-1)//2*b(r,d)
    assert z==(t if r==0 else (-1)**d*b(r-1,d-2)*(r-d)*(r-d-1)//2)
    return z
def two(a,b_):
    r=a+b_;bon=sum((-1)**j*b(r,j) for j in range(6))
    assert bon==(1 if r==0 else -b(r-1,5))
    return 9*bon+b(a,2)*b(b_,2)*(r-5)
def tile(c,k0,count,ps):
    base,m=c['r0'],c['M']
    hist=Counter();wave=m
    for k in range(k0,k0+count):
        x=base+m*k
        ranks=[]
        for u in [-c['L'],c['R']]:
            n=x+u
            rank=sum(n%q==0 for q in ps)
            # All sources admitted to the search have q^2<=n.
            assert ps[-1]**2<=n and divmod(x,m)==(k,base)
            ranks.append(rank)
        hist[tuple(ranks)]+=1
    r0=hist[(0,0)];totals=[sum(v*g(d,a+b_) for (a,b_),v in hist.items()) for d in (5,7)]
    g2=sum(v*two(a,b_) for (a,b_),v in hist.items())
    assert totals[0]<=15*r0 and totals[1]<=28*r0 and g2<=9*r0 and two(3,3)==0
    return dict(first_k=k0,count=count,B=8192,paired_clear=r0,G5_num=totals[0],G7_num=totals[1],
                P5_2D_diag_m2_num=g2,denominators=[15,28,9],rank_histogram=[[a,b_,v] for (a,b_),v in sorted(hist.items())])
def run(c):
    ps=primes(8192)
    return [tile(c,k,256,ps) for k in [1,c['K']//2+1,c['K']-255]]
