#!/usr/bin/env python3
"""Independent exact arithmetic audit for LedgerLog Batch 034 (ET10, L4, ESR)."""
from collections import Counter
from math import gcd,isqrt,lcm,factorial,prod,comb
from pathlib import Path
import json
LIM=2100
spf=list(range(LIM+1))
for p in range(2,isqrt(LIM)+1):
    if spf[p]==p:
        for v in range(p*p,LIM+1,p):
            if spf[v]==v:spf[v]=p
pr=lambda n:n>1 and spf[n]==n
def fac(n):
    d={}
    while n>1:
        p=spf[n];d[p]=d.get(p,0)+1;n//=p
    return d
def own(n):return 0 if pr(n) else spf[n]
def rad(E):
    M=E//2
    return range((M+1)%2,M-2,2)
def v_p(n,p):
    if n==0:return 999
    a=0
    while n%p==0:a+=1;n//=p
    return a
prime=[p for p in range(2,LIM+1) if pr(p)]
count=Counter();cls=Counter();R={}
for E in range(6,2001,2):
    M=E//2;rows={}
    assert len(rad(E))==(M-1)//2
    for r in rad(E):
        a,b=M-r,M+r;c=a*b
        assert 3<=a<=b<=E-3 and a%2==b%2==1
        assert c+r*r==M*M and E*E-4*c==4*r*r
        assert (sum(fac(a).values())+sum(fac(b).values())==2)==(pr(a) and pr(b))
        assert (M*M-c)==r*r
        for t in (a,b):assert prod(q**e for q,e in fac(t).items())==t
        rows[a]=(r,b,c)
        cls[(E%12,'rows')]+=1
        if pr(a) and pr(b):cls[(E%12,'pp')]+=1
        count['physical_row_geometry_and_species']+=1
    R[E]=rows
assert len(R)==998 and sum(map(len,R.values()))==249500
assert sum(cls[(k,'pp')] for k in (0,2,4,6,8,10))==26550
# ET10 source-preserving complete-shell conservation and stage-independent real event counts.
agg=Counter();by_shift={}
for s in (2,6,12):
    v=Counter()
    for E,src in R.items():
        dst=R.get(E+s)
        if dst is None:continue
        v['transitions']+=1
        dst_lower=set(dst);src_lower=set(src)
        assert src_lower<=dst_lower
        for a,(r,b,c) in src.items():
            rn,bn,cn=dst[a]
            assert bn==b+s and rn==r+s//2 and cn==c+s*a
            w0=pr(a) and pr(b);w1=pr(a) and pr(bn)
            flip=(w0!=w1)
            assert flip==(pr(a) and (pr(b)!=pr(bn)))
            if flip:assert own(b)!=own(bn) and pr(a)
            v['matched']+=1
            v['kept_witness']+=int(w0 and w1)
            v['matched_gain']+=int(w1 and not w0)
            v['matched_loss']+=int(w0 and not w1)
            count['transport_and_flip_checks']+=1
        for a in dst_lower-src_lower:
            r,b,c=dst[a]
            assert a%2==1 and a>=3
            v['entrant_rows']+=1
            v['entrant_gain']+=int(pr(a) and pr(b))
        G0=sum(pr(a) and pr(b) for a,(r,b,c) in src.items())
        G1=sum(pr(a) and pr(b) for a,(r,b,c) in dst.items())
        # per-complete-target identity and exact entrant-only partition
        oldkept=sum(pr(a) and pr(b) for a,(r,b,c) in src.items())
        assert G1+sum(pr(a) and pr(b) and not (pr(a) and pr(dst[a][1])) for a,(r,b,c) in src.items())==G0 + sum(pr(a) and pr(dst[a][1]) and not pr(b) for a,(r,b,c) in src.items())+sum(pr(a) and pr(dst[a][1]) for a in dst_lower-src_lower)
        count['per_target_signed_conservation']+=1
    by_shift[str(s)]=dict(v)
    agg.update(v)
assert agg['transitions']==2984 and agg['matched']==743517
assert agg['entrant_rows']==4966
assert agg['matched_gain']==53610 and agg['entrant_gain']==802
assert agg['matched_loss']==54019 and agg['kept_witness']==25224
assert agg['matched_gain']+agg['entrant_gain']+agg['matched_loss']==108431
# Exact six-class totals
assert [(t,cls[(t,'rows')],cls[(t,'pp')]) for t in (0,2,4,6,8,10)]==[(0,41417,6528),(2,41583,3224),(4,41583,3512),(6,41750,6546),(8,41750,3193),(10,41417,3547)]
# All-anchor divisible period and valuation tower / cap agreement for 2<=N<=25.
for N in range(2,26):
    W=prod(p for p in prime if p<=N);La=lcm(*range(1,N+1));A=factorial(N)
    assert A%La==La%W==0
    if N>=3:
        old=lcm(*range(1,N))
        if La>old:
            f=fac(N);assert len(f)==1 and La//old==next(iter(f))
        else:assert len(fac(N))!=1
    for x in range(1,301):
        j,u=divmod(x,A);c,rem=divmod(u,La);b,a=divmod(rem,W)
        assert x==j*A+c*La+b*W+a
        assert (gcd(x,W)==1)==(gcd(x,La)==1)==(gcd(x,A)==1)
        for p in prime:
            if p>N:break
            d0=min(v_p(x,p),1);dL=min(v_p(x,p),v_p(La,p));dA=min(v_p(x,p),v_p(A,p))
            assert d0<=dL<=dA
            assert min(v_p(x+A,p),v_p(A,p))==dA
            count['threelevel_prime_depth']+=1
        count['threelevel_coordinate_reconstruction']+=1
# global integer species minima via independent exhaustive factorization to 100000.
for odd in (False,True):
    pseq=[p for p in prime if (p>2 or not odd)]
    for total in range(1,8):
        for distinct in range(1,total+1):
            low=pseq[0]**(total-distinct)*prod(pseq[:distinct])
            if low>100000:continue
            got=None
            for n in range(3 if odd else 2,low+1,2 if odd else 1):
                # simple trial to factor large n without SPF bound
                rr=n;z=[]
                for p in prime:
                    if p*p>rr:break
                    while rr%p==0:z.append(p);rr//=p
                if rr>1:z.append(rr)
                if len(z)==total and len(set(z))==distinct:got=n;break
            assert got==low,(odd,total,distinct,got,low)
            count['species_minima_exhaustive_cases']+=1
# L4 algebra and fixed-target chord formula across wide signed integer test grid.
for E in range(6,130,2):
    for aa in range(3,E//2+1,2):
        bb=E-aa;C=aa*bb
        for x in (0,aa,(aa+bb)//2,bb,E,E+7):
            assert x*x-(E*x-C)==(x-aa)*(x-bb)
            assert (E*x-C)-E*x==-C
            for h in (2,6,12):
                assert (E+h)*x-(C+h*aa)-(E*x-C)==h*(x-aa)
            count['l4_secant_affine_pivot']+=1
        for h in (1,2,5):
            B=aa+h
            assert (E*B-B*B)-(E*aa-aa*aa)==h*(E-2*aa-h)
            count['l4_product_secant_delta']+=1
        for x in (aa,aa+1,bb):
            assert (E*x-x*x)-((E*aa-aa*aa)+(x-aa)*(E-aa-bb))==(x-aa)*(bb-x)
            count['l4_chord_deficit']+=1
# fixed prime support reflected congruence CRT, physical placement and period identity
for E in range(6,302,2):
    M=E//2
    for r in rad(E):
        a,b=M-r,M+r
        for q in (3,5,7,11,13):
            assert ((a*b)%q==0)==(r%q==M%q or r%q==(-M)%q)
            count['paired_prime_phase_checks']+=1
    for dl in range(2,19):
        for du in range(2,19):
            target=E%gcd(dl,du)==0
            actual=any(x%dl==0 and (E-x)%du==0 for x in range(0,lcm(dl,du)*2))
            assert target==actual
            count['crt_two_endpoint_solvability']+=1
out={'batch':34,'all_passed':True,'scope':{'targets':'998 complete even E=6..2000; finite L4, CRT, 3-level and species-minimum grids','increment_families':[2,6,12],'prime_classes':'All six even residues modulo 12'},'counts':dict(count),'total_events':sum(count.values()),'baseline':{'targets':998,'rows':249500,'witnesses':26550,'blocked':222950},'signed_totals':dict(agg),'by_shift':by_shift,'mod12':{str(t):{'rows':cls[(t,'rows')],'witness':cls[(t,'pp')]} for t in (0,2,4,6,8,10)}}
Path('/mnt/data/Batch_034_Independent_Audit.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
print(json.dumps({'total_events':out['total_events'],'signed_totals':dict(agg),'by_shift':by_shift},indent=2))
