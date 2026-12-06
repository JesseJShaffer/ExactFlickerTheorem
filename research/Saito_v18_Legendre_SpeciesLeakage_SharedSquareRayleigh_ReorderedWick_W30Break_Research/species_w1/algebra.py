"""Prime-factor graph and kernel tests on permitted abstract head columns."""
from functools import cache
from itertools import combinations
from math import prod,isqrt
from model import *
@cache
def factors(s):
    if s<2:return ()
    out=[];m=s
    for p in ex.primes(33000):
        if p*p>m:break
        while m%p==0:out.append(p);m//=p
    if m>1:out.append(m)
    return tuple(out)

def profile(f,n):
    events=[(i,j,f[i]*f[j]) for i,j in combinations(range(len(f)),2) if f[i]*f[j]<=2*n]
    triples=sum(f[i]*f[j]*f[k]<=2*n for i,j,k in combinations(range(len(f)),3))
    roots=list(range(len(f)))
    def root(i):
        while i!=roots[i]:i=roots[i]
        return i
    for i,j,_ in events:roots[root(i)]=root(j)
    cc=len({root(q) for q in range(len(f))})
    small=[(i,j) for i,j,v in events if v<=n]
    matching=len(f)==4 and any(len({a,b,c,d})==4 for i,(a,b) in enumerate(small) for c,d in small[i+1:])
    return (len(f),len(events),len(small),triples,len(events)-len(f)+cc,int(matching))

def run():
    tests=[];badB=None;badA=None
    for n in [512,1024,2048,4096,8192,16384,32768]:
        for w in (2,6):
            data=geom(n,w,1);keys=data[3][data[4]:]
            # For odd s with two pair-products <= n, both are odd, hence
            # <= n-1. The collar starts at (n-1)^2-1, forcing equality.
            possible=int((n-1)**2 in keys)
            multiplicity=possible if len(factors(n-1))==2 else 0
            obs=[]
            for k in keys:
                if k<=n*n and len(factors(int(k)))==4 and profile(factors(int(k)),n)[-1]:
                    obs.append(int(k))
                if badB is None:
                    f=factors(int(k))
                    if len(f)==4 and len(set(f))==4:
                        g=profile(f,n)
                        if g[4]>0 and g[3]==0 and g[1]>g[2] and all(any(p!=r and p*r<=2*n for p in f) for r in f):
                            badB=dict(N=n,W=w,s=int(k),prime_factors=f,graph=g,unavailable_mixed_heads=[a*b for a,b in combinations(f,2)if n<a*b<=2*n])
                if badA is None:
                    f=factors(int(k))
                    if len(f)==3 and len(set(f))<3 and all(a*b>2*n for a,b in combinations(f,2)):
                        badA=dict(N=n,W=w,s=int(k),prime_factors=f,repeated_coordinate=next(x for x in f if f.count(x)>1))
            assert obs==([(n-1)**2]if multiplicity else [])
            tests.append(dict(N=n,W=w,legal_BUF1_columns=len(keys),subsquare=sum(map(int,keys<=n*n)),
                              occurrence_matchings=obs,four_distinct_prime_matchings=0))
    dump(ROOT/'receipts/w1_topology.json',dict(evidence_class='CERTIFIED_FINITE',target_label_queries=0,rows=tests,
        reaction_B_missing_mixed_head_example=badB,reaction_A_repeated_prime_example=badA))
if __name__=='__main__':run()
