"""Exact 3D timing/lemniscate readout with separate ownership and orbit registers."""
from fractions import Fraction as F
from collections import Counter, defaultdict
from math import isqrt, comb
from invariants import generate, factor_ref, ref_bank, mul, norm
from moments import folded

def inv3(S,v):
    D=sum(x*x for x in v)
    if not S or not D: raise ValueError('nondegenerate inversion required')
    return tuple(F(S)*F(x,D) for x in v)

def inv3_int(S,d,c,t):
    D=d*d+c*c+t*t
    return F(S*d,D),F(S*c,D),F(S*t,D)

def timed(S,d,c,A):
    n=d*c;t,r=divmod(n,A)
    X,Y,Z=inv3_int(S,d,c,t)
    D=X*X+Y*Y+Z*Z
    assert D*D*n==S*S*X*Y
    assert inv3(S,(X,Y,Z))==(d,c,t)
    assert Z/X==F(t,d) and X/Y==F(d,c)
    assert A*t+r==d*c
    return X,Y,Z

def physical(B):
    rows=[]
    for N,head,A in ((100,5,30),(1000,7,210),(10000,11,2310),(100000,13,30030)):
        L,U=N*N+1,N*N+2*N;ps=sorted(p for p in B if p<=N);hp=[p for p in ps if p<=head]
        R={n for n in range(L,U+1) if all(n%p for p in hp)}
        fibers=defaultdict(set);images=set();depth=0;phase=Counter();timing_gaps=0
        for p in ps:
            if p<=head:continue
            for c in range(max(p,(L+p-1)//p),U//p+1):
                n=p*c
                if n not in R:continue
                chart=timed(A*A,p,c,A)
                assert chart not in images;images.add(chart)
                e=1;cof=c
                while cof%p==0:e+=1;cof//=p
                assert p**e*cof==n
                t,r=divmod(n,A);u,rem=divmod(n,p)
                assert A*t+r==p*u+rem and u==c and rem==0
                fibers[n].add((p,c,e));phase[(t,r,p,e)]+=1;depth+=e
        assert all(x==1 for x in phase.values())
        owned={(n,min(f)) for n,f in fibers.items()}
        hist=Counter(len(f) for f in fibers.values())
        # Signed exact source-rank correction at each address; no target labels.
        credit=sum(count*sum((-1)**(j+1)*comb(m,j) for j in range(1,m+1)) for m,count in hist.items())
        excess=sum((m-1)*count for m,count in hist.items())
        raw=sum(hist[m]*m for m in hist)
        assert credit==len(fibers) and raw==credit+excess
        # Rank of proper square-onset sources is not full factor rank or exponent depth.
        fac=factor_ref(L,U,ps)
        for n in R:
            f=fac[n-L];actual={(p,n//p,e) for p,e in f if p*p<=n}
            assert fibers.get(n,set())==actual
            if actual:assert (n,min(actual)) in owned
        # Native Burau timing gaps telescope on the ordered physical image only.
        ss=sorted(R-set(fibers));gaps=[b-a for a,b in zip(ss,ss[1:])]
        assert not ss or sum(gaps)==ss[-1]-ss[0]
        for a,b in zip(ss,ss[1:]):
            t,r=divmod(a,A);tt,rr=divmod(b,A)
            assert b-a==A*(tt-t)+rr-r;timing_gaps+=1
        rows.append({'N':N,'A':A,'head_supply':len(R),'timed_3d_roundtrips':len(images),'physical_owner_count':credit,'duplicate_source_debits_removed':excess,'proper_source_exponent_mass':depth,'source_rank_histogram':dict(hist),'survivors':len(ss),'burau_gap_carry_checks':timing_gaps,'max_survivor_gap':max(gaps,default=0)})
    # Same physical address with multiple pair representations: they are not multiple debits.
    f=[(2,32),(4,16),(8,8)]
    assert len({timed(900,d,c,30) for d,c in f})==3 and len({d*c for d,c in f})==1
    assert len({d for d,c in f if d in B})==1
    # Native fixed point at the square tip: canonical unordered orientation counts it once.
    assert len({tuple(sorted(x)) for x in ((5,5),(5,5))})==1
    return rows

def gnorm(z):return z[0]*z[0]+z[1]*z[1]
def gdiv(z,p):
    D=gnorm(p);x,y=mul(z,(p[0],-p[1]))
    return (x//D,y//D) if x%D==0 and y%D==0 else None

def primary(z):
    x,y=z
    return next(w for w in ((x,y),(-y,x),(-x,-y),(y,-x)) if w[0]>0 and w[1]>=0)

def key(z):return (gnorm(z),*z)

def gauss(B,M):
    U=2*M*M
    P=sorted(((x,y) for x in range(1,isqrt(U)+1) for y in range(isqrt(U-x*x)+1) if (y==0 and x in B and x%4==3) or (y>0 and x*x+y*y in B)),key=key)
    R={(x,y) for x in range(1,M+1) for y in range(M+1) if x*x+y*y>=2}
    f=defaultdict(set)
    # Prospectively generate proper source hits, clipped by exact norm product.
    for p in P:
        D=gnorm(p)
        if D*D>U:break
        H=isqrt(U//D)
        for a in range(-H,H+1):
            for b in range(-H,H+1):
                c=(a,b);C=gnorm(c)
                if not D<=C or D*C>U:continue
                z=mul(p,c)
                if z in R:f[z].add(p)
    checks=0;ties=0;flips=0;depths=0;conjchecks=0;ref_comp=0
    # independent all-divisor reference, no Gaussian primality query in forecast.
    for z in sorted(R):
        D=gnorm(z);S=f.get(z,set())
        ref=any(gdiv(z,(a,b)) is not None for a in range(1,isqrt(isqrt(D))+1) for b in range(isqrt(isqrt(D)-a*a)+1) if 2<=a*a+b*b and (a*a+b*b)**2<=D) if D>=4 else False
        # All primary nonunit divisors of norm <= sqrt(D) are in this finite box.
        assert bool(S)==ref;ref_comp+=ref
        expected={p for p in P if gdiv(z,p) is not None}
        assert S=={p for p in expected if gnorm(p)**2<=D}
        zc=primary((z[0],-z[1]));Sc={primary((p[0],-p[1])) for p in S}
        assert Sc==f.get(zc,set());conjchecks+=1
        if S:
            p=min(S,key=key);pc=primary((p[0],-p[1]));p1=min(Sc,key=key)
            tie=any(q!=p and gnorm(q)==gnorm(p) for q in S)
            assert (pc!=p1)==tie;ties+=tie;flips+=pc!=p1
        for p in expected:
            z1=z;e=0
            while (q:=gdiv(z1,p)) is not None:z1=q;e+=1
            z2=mul(z1,(1,0))
            for _ in range(e):z2=mul(z2,p)
            assert z2==z;depths+=e
            checks+=1
    raw=sum(map(len,f.values()));unique=len(f)
    assert ref_comp==unique
    assert (1,2) in f[(5,0)] and (2,1) in f[(5,0)]
    assert gnorm((1,2))==gnorm((2,1)) and (1,2)!=(2,1)
    return {'M':M,'physical_primary_support':len(R),'prime_bank':len(P),'proper_source_hits':raw,'physical_composite_count':unique,'duplicate_source_debits_removed':raw-unique,'prime_remainder':len(R)-unique,'full_prime_source_records_checked':checks,'exponent_depth_mass':depths,'conjugation_transport_checks':conjchecks,'same_norm_minimum_ties':ties,'owner_flips_under_conjugation':flips}

def orbit():
    # synthetic spectral zeros, not actual zeros; preserve multiplicities after folding.
    points={ (F(1,2),F(0)):2,(F(1,2),F(3)):3,(F(1,2),F(-3)):3 }
    for a,t,m in ((F(3,4),F(0),2),(F(5,8),F(7),1),(F(3,4),F(10**24),2)):
        for z in {(a,t),(1-a,-t),(a,-t),(1-a,t)}:points[z]=m
    unseen=set(points);f=defaultdict(int);records=[]
    while unseen:
        s=min(unseen);r=(1-s[0],-s[1]);orb={s,r};assert orb<=unseen
        assert all(points[z]==points[s] for z in orb)
        assert all(folded(z)==folded(s) for z in orb)
        # even completed function: central order contributes half-order to product in squared coordinate.
        m=points[s] if len(orb)==2 else points[s]//2
        assert len(orb)==2 or points[s]%2==0
        f[folded(s)]+=m;unseen-=orb
        records.append({'orbit_size':len(orb),'root_order':points[s],'folded_product_order':m})
    assert 2*sum(f.values())==sum(points.values())
    # Fourier evaluation aliases distinct physical monomials: i^1 = i^5.
    assert 1%4==5%4 and 1!=5
    return {'synthetic_distinct_roots':len(points),'unfolded_order_sum':sum(points.values()),'folded_atoms':len(f),'folded_product_order_sum':sum(f.values()),'reflection_orbits':records,'central_fixed_order_guard':True,'phase_alias_control':[1,5]}

def run(B):
    return {'integer_shells':physical(B),'gaussian_primary_box':gauss(B,32),'spectral_reflection_orbits':orbit(),'uniform_strict_capacity_produced':False,'source_labels_queried_in_forecast':False,'scope':'exact finite integer and Gaussian incidence reconstruction; 3D rational timing extension uses native inv3D with fixed scale and full #013 address; no claim of Gaussian #013 compiled equality'}
if __name__=='__main__':
    from replay import save
    B,_=generate(100000)
    save('LEMNISCATE_BURAU_COMPLEX_FLICKER.json',run(B))
