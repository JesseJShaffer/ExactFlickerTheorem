"""Pure integer and rational Crescent experiments; no future prime labels in producers."""
from fractions import Fraction as F
from math import isqrt
from itertools import product
from collections import Counter


def norm(z): return z[0]**2+z[1]**2

def mul(z,w): return (z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0])

def inv(z):
    m=norm(z)
    return (z[0]/m,-z[1]/m)

def u(z):
    x,y=inv(z)
    return (1-x,-y)

def defect(z,r): return (z[0]-1+r)**2+z[1]**2-r*r

def bang(n,z):
    if z==(0,0):return (F(0),F(0))
    x,y=inv(z); return (-n*x,-n*y)

def beltrami(z):
    x,y=z; den=1-norm(z)
    if den<=0:raise ValueError("Beltrami domain requires normSq < 1")
    return tuple(a/den for a in ((1-x)**2+y*y,-2*y,(1+x)**2+y*y))

def geom():
    radii=(F(1,8),F(1,4),F(1,2),F(1),F(2),F(5,3))
    sigmas=(F(-1,4),F(0),F(1,8),F(1,2),F(9,16),F(3,4),F(7,8),F(1),F(5,4))
    heights=(F(0),F(1,7),F(-1,7),F(1),F(-3,2),F(10**4),F(10**12),F(10**24))
    count=Counter()
    for s,t in product(sigmas,heights):
        if s==t==0:continue
        z=u((s,t)); R=(1-z[0])**2+z[1]**2
        assert R*(s*s+t*t)==1
        assert inv((1-z[0],-z[1]))==(s,t)
        count['inverse']+=1
        for r in radii:
            D=defect(z,r)
            assert D==(1-2*r*s)*R
            assert D/R==1-2*r*s
            for k in (1,2,3,7,64,10**6):
                zk=u((k*s,k*t))
                assert zk==(1+(z[0]-1)/k,z[1]/k)
                assert k*k*defect(zk,r/k)==D
                count['dilation']+=1
            count['pencil']+=1
        for r1,r2 in zip(radii,radii[1:]):
            d1,d2=defect(z,r1),defect(z,r2)
            assert (r2*d1-r1*d2)/(r2-r1)==R
            assert (d1-d2)/(2*(r2-r1)*R)==s
            count['two_circle_recovery']+=1
        h=2*s-1; do=-defect(z,F(1));di=defect(z,F(1,2))
        assert do+2*di==R and do/R==h
        if (s,t)!=(1,0):
            zr=u((1-s,-t))
            assert mul(z,zr)==(1,0)
            assert -defect(zr,F(1))/((1-zr[0])**2+zr[1]**2)==-h
            count['reflection']+=1
        A=mul((s,t),(1-s,-t))
        assert A==((1-h*h+4*t*t)/4,-h*t)
        count['absorber']+=1
        if h>0:
            a,b,d=beltrami(z)
            assert (a,b,d)==(1/h,-2*t/h,h+4*t*t/h)
            assert a*d-b*b==1
            for x,y in ((F(1),F(0)),(F(0),F(1)),(F(2,3),F(-7,5)),(2*t,F(1))):
                q=a*x*x+2*b*x*y+d*y*y
                assert q==(x-2*t*y)**2/h+h*y*y
                assert q>=min(h,1/h)*((x-2*t*y)**2+y*y)
                count['shear_form']+=1
    # Positive-weight determinant / variance identity; signed controls kept separate.
    for H in ((F(1,8),F(3,4)),(F(1,2),F(7,8)),(F(1,16),F(1,3))):
        for T in ((F(0),F(0)),(F(1,3),F(2)),(F(10**24),F(10**24+1))):
            for w in ((F(1),F(1)),(F(2),F(5,3)),(F(3),F(-1))):
                S=sum(wi/hi for wi,hi in zip(w,H))
                M=sum(wi*ti/hi for wi,hi,ti in zip(w,H,T))
                P=sum(wi*hi for wi,hi in zip(w,H))
                V=sum(wi*ti*ti/hi for wi,hi,ti in zip(w,H,T))
                det=S*(P+4*V)-4*M*M
                assert det==S*P+4*(w[0]/H[0])*(w[1]/H[1])*(T[0]-T[1])**2
                count['signed_aggregate']+=1
                if S:
                    bar=M/S
                    assert det==S*(P+4*sum(wi/hi*(ti-bar)**2 for wi,hi,ti in zip(w,H,T)))
                    count['aggregate_schur']+=1
    # Both tensors are SPD, yet their signed difference is indefinite.
    a=beltrami(u((F(3,4),F(0))));b=beltrami(u((F(7,8),F(0))))
    c=tuple(x-y for x,y in zip(a,b));assert c[0]*c[2]-c[1]**2<0
    # Symmetry alone cannot exclude an interior zero: explicit polynomial control.
    def sub(z,w):return (z[0]-w[0],z[1]-w[1])
    def poly(s,z):
        w=sub(s,(F(1,2),F(0)));v=mul(w,w);zz=mul(z,z)
        return mul(sub(v,zz),sub(v,(zz[0],-zz[1])))
    for h,t in ((F(1,4),F(0)),(F(1,2),F(3)),(F(1,8),F(10**24))):
        z=((1+h)/2,t)
        assert 0 < -defect(u(z),F(1)) and defect(u(z),F(1,2))>0
        off=(h/2,t)
        assert poly(z,off)==(0,0)
        assert poly((1-z[0],-z[1]),off)==(0,0)
        assert poly((z[0],-z[1]),off)==(0,0)
        count['synthetic_symmetry_controls']+=1
    try:beltrami((-1,0))
    except ValueError:count['singular_tensor_rejected']+=1
    else:raise AssertionError('singular tensor accepted')
    return {'checks':dict(count),'signed_indefinite_difference':c,'degeneracy_guard':'u=1 excluded; h=0 tensor singular; |u| near 1 is not evidence of h near 0'}


def extend(B,M,U):
    if not (2<=M<=U<(M+1)**2):raise ValueError('incomplete source horizon')
    S=set(range(M+1,U+1))
    for p in sorted(B):
        if p*p>U:break
        S.difference_update(range(max(p*p,((M+p)//p)*p),U+1,p))
    return B|S

def generate(U):
    B={2};M=2;stages=[]
    while M<U:
        T=min(U,(M+1)**2-1);B=extend(B,M,T);stages.append([M,T,len(B)]);M=T
    return B,stages

def ref_bank(U):
    # independent direct Eratosthenes reference, used only post-open
    b=bytearray(b'\x01')*(U+1);b[0:2]=b'\x00\x00'
    for p in range(2,isqrt(U)+1):
        if b[p]:b[p*p:U+1:p]=bytes((U-p*p)//p+1)
    return {i for i,x in enumerate(b) if x}

def promote():
    B={2};W=M=2;H={2};U={1};rows=[]
    while W<30030:
        candidates={x for x in B if x>max(H)}
        if candidates:q=min(candidates)
        else:q=next(x for x in range(2,W+2) if all(x%p for p in H))
        if q<=max(H):raise ValueError('next head')
        W1=q*W;U1={j*W+a for j in range(q) for a in U if (j*W+a)%q}
        # Native raw recurrence; preserve previous bank lead.
        T=max(W1,M);B1=extend(B,M,T)
        assert len(U1)==(q-1)*len(U)
        assert U1=={a for a in range(W1) if all(a%p for p in H|{q})}
        assert B<=B1 and B1==ref_bank(T)
        rows.append({'W':W,'new_W':W1,'q':q,'head_card':len(H),'raw_slots':len(U1),'bank_card':len(B1),'M':T})
        H.add(q);W,M,U,B=W1,T,U1,B1
    b0,_=generate(210);assert b0==ref_bank(210)
    # Bounded Euclidean witness; first admissible r is found without a future table.
    witness=210
    for p in b0:witness*=p
    r=next(x for x in range(211,witness+2) if all(x%p for p in b0))
    # General first-unknown frontier; no requirement that r=M+1.
    lead=set(range(211,r*r))
    for p in b0:lead.difference_update(range(max(p*p,((210+p)//p)*p),r*r,p))
    lead|=b0
    assert lead==ref_bank(r*r-1)
    # Retain already certified lead through two promotions, without a generation scan.
    assert extend(lead,r*r-1,r*r-1)==lead
    retained=[];w=210;h={2}|{x['q'] for x in rows if x['new_W']<=210};m=r*r-1
    raw={a for a in range(w) if all(a%p for p in h)}
    for _ in range(2):
        q=min(x for x in lead if x>max(h));w1=q*w;target=max(m,w1)
        new_raw={j*w+a for j in range(q) for a in raw if (j*w+a)%q}
        next_bank=lead if target==m else extend(lead,m,target)
        assert next_bank is lead and target==m and len(new_raw)==(q-1)*len(raw)
        retained.append({'W':w,'next_W':w1,'M':m,'reused_bank':True,'new_raw_slots':len(new_raw)})
        w,raw=w1,new_raw;h.add(q)
    shadow=[]
    ps=sorted(b0)
    for p,q in zip(ps,ps[1:]):
        if p>97:break
        assert p*p<p*q<q*q
        # On each birth point, source ratio and shadow-switch are exact.
        for d,c in ((p,p),(p,q),(q,q)):
            z=u((F(c,d+c),F(0)))
            assert z==(-F(d,c),0)
            assert bang(d*c,(F(d),F(0)))==(-F(c),0)
            assert bang(d*c,(-F(c),F(0)))==(F(d),0)
        # Earliest owned composite after square is min(mixed,cube).
        next_birth=min(p*q,p**3)
        assert next(x for x in range(p*p+1,next_birth+1) if x%p==0 and all(x%z for z in ps if z<p))==next_birth
        shadow.append({'p':p,'q':q,'p_square':p*p,'mixed':p*q,'q_square':q*q,'next_p_owned':next_birth})
    return {'retained_lead_promotions':retained,'shadow_births':shadow,'stages':rows,'B210':len(b0),'first_unknown':r,'lead':r*r-1,'lead_bank_count':len(lead),'first_missed_composite':r*r,'replay_discrepancies':0}


def ray_count(a,b,L,U):
    assert 1<=a<=b and 1<=L<=U
    t=a*b
    return isqrt(U//t)-isqrt((L-1)//t)

def decode(a,b,L,U):
    k=isqrt(U//(a*b))
    if k and L<=k*k*a*b and ray_count(a,b,L,U)==1:return (k*a,k*b)
    return None

def direct_decode(a,b,N):
    if not (0<a<=b and N>=1):return None
    L,U=N*N+1,N*N+2*N
    d=isqrt(U*a//b)
    if d==0 or d*b%a:return None
    c=d*b//a
    return (d,c) if d<=c and L<=d*c<=U else None

def source_ray(p,c):
    # p is prime, so cancellation is either by p or by 1; no general carrier gcd.
    return (1,c//p) if c%p==0 else (p,c)

def factor_ref(L,U,ps):
    # Different physical reconstruction: strip full valuations from an address array.
    rem=list(range(L,U+1)); fac=[[] for _ in rem]
    for p in ps:
        if p*p>U:break
        for x in range(((L+p-1)//p)*p,U+1,p):
            i=x-L;e=0
            while rem[i]%p==0:rem[i]//=p;e+=1
            if e:fac[i].append((p,e))
    for i,v in enumerate(rem):
        if v>1:fac[i].append((v,1))
    return fac

def shell_study(B):
    rows=[];checks=Counter()
    for N,head in ((100,5),(1000,7),(10000,11),(100000,13)):
        L,U=N*N+1,N*N+2*N
        ps=sorted(p for p in B if p<=N)
        hp=[p for p in ps if p<=head]
        R={x for x in range(L,U+1) if all(x%p for p in hp)}
        raw={};owner={};classif=Counter();rays={};minimum=Counter();source_visits=0
        for p in ps:
            if p<=head:continue
            source_visits+=1
            # exact quotient-first, clipped to proper square onset.
            for c in range(max(p,(L+p-1)//p),U//p+1):
                x=p*c
                if x not in R:continue
                key=source_ray(p,c)
                assert key not in rays
                assert ray_count(*key,L,U)==1 and decode(*key,L,U)==(p,c)
                assert direct_decode(p,c,N)==(p,c) and direct_decode(*key,N)==(p,c)
                checks['unreduced_direct_decode']+=1
                rays[key]=(p,c);raw.setdefault(x,[]).append(p)
                owner.setdefault(x,p)
                checks['prime_source_ray_roundtrip']+=1
                if key[0]==1:checks['shared_source_ray']+=1
        # No target labels have been supplied. Independent factorization follows.
        ref=factor_ref(L,U,ps)
        truth=set();expect_raw={};expect_owner={};refR=set()
        for i,fs in enumerate(ref):
            x=L+i
            v=1
            for p,e in fs:v*=p**e
            assert v==x
            if fs[0][0]<=head:continue
            refR.add(x)
            if len(fs)==1 and fs[0][1]==1:truth.add(x);continue
            expect_raw[x]=[p for p,e in fs if p*p<=x]
            expect_owner[x]=fs[0][0]
            # Records retained as a source signature, not redefined species taxonomy.
            classif['one_source_power' if len(fs)==1 else ('two_source_semiprime' if len(fs)==2 and sum(e for p,e in fs)==2 else 'other_multi_source')]+=1
        assert R==refR and raw==expect_raw and owner==expect_owner and R-set(owner)==truth
        # Direct ratio-band separation, bound to all d<=N, not just occupied owner rays.
        assert all((d+1)**2*L>d*d*U for d in range(1,N))
        checks['adjacent_divisor_band_seams']+=N-1
        # Independent first-owner admission from decoded ray (source-only contraction).
        pred=set()
        for key,(p,c) in rays.items():
            if key[0]>1:
                assert key[0]==p and key[1]==c
            else:assert c==p*key[1]
            limit=min(p-1,isqrt(c))
            rejected=False
            for q in ps:
                if q>limit:break
                if c%q==0:rejected=True;break
            if not rejected:pred.add(key)
        assert pred=={source_ray(p,x//p) for x,p in owner.items()}
        checks['first_owner_admissions']+=len(rays)
        # Ray images of first-owner and raw incidences must be separated.
        ownerrays={source_ray(p,x//p) for x,p in owner.items()}
        assert len(ownerrays)==len(owner)
        assert len(rays)==sum(map(len,raw.values()))
        rows.append({'N':N,'head':head,'head_support':len(R),'raw_source_rays':len(rays),'owned_rays':len(ownerrays),'multiplicity':len(rays)-len(ownerrays),'prime_floor_exact_enumerated':len(R)-len(ownerrays),'reference_primes':len(truth),'source_visits':source_visits,'source_signatures':dict(classif),'ray_collisions':0,'discrepancies':0})
    # All-factor (not only prime-source) rays, including 1 and squares.
    allrows=[]
    for N in (5,20,100,1000):
        L,U=N*N+1,N*N+2*N
        rays={};pairs=set()
        for d in range(1,N+1):
            for c in range(max(d,(L+d-1)//d),U//d+1):
                key=F(d,c);a,b=key.numerator,key.denominator
                assert key not in rays and decode(a,b,L,U)==(d,c)
                assert direct_decode(d,c,N)==(d,c) and direct_decode(a,b,N)==(d,c)
                checks['unreduced_direct_decode']+=1
                rays[key]=(d,c);pairs.add((d,c));checks['all_factor_ray_roundtrip']+=1
        # Independent integer divisor enumeration for these small shells.
        ref={(d,x//d) for x in range(L,U+1) for d in range(1,isqrt(x)+1) if x%d==0}
        assert pairs==ref
        allrows.append({'N':N,'pair_count':len(pairs),'ray_count':len(rays),'discrepancies':0})
    # General interval ray-count formula; square boundary and multiple shells.
    for a,b in ((1,1),(1,7),(3,5),(7,11),(2,3),(13,17)):
        for L,U in ((1,100),(12,12),(15,60),(59,61),(100,10000),(10000,10200)):
            assert ray_count(a,b,L,U)==sum(L<=k*k*a*b<=U for k in range(1,isqrt(U)+1))
            checks['interval_ray_count']+=1
    assert F(3,5)==F(6,10) and 15!=60
    assert ray_count(1,1,16,25)==2 # closed endpoints are not a unit open shell
    return {'wide_shells':rows,'all_factor_shells':allrows,'checks':dict(checks),'closed_boundary_counterexample':[16,25]}


def bilateral(B):
    rows=[];checks=0
    for E in (30,210,420,2310,10000,518400):
        # generate source bank to sqrt(E), not targets; full clip has both endpoints >=2.
        ps=sorted(p for p in B if p*p<=E)
        V=set(range(2,E-1))
        C=set()
        for p in ps:C.update(range(p*p,E-1,p))
        L=C&V;U={E-x for x in L};P=V-(L|U)
        # transport using integer numerator of h=(E-2x)/E; retains E as mark.
        def image(S):return {E-2*x for x in S}
        v,l,r,p=image(V),image(L),image(U),image(P)
        assert r=={-x for x in l} and p==v-(l|r) and len(p)+len(l)+len(r)==len(v)+len(l&r)
        for x in V:
            h=F(E-2*x,E)
            assert E*(1-h)/2==x
            assert F(E+2-2*x,E+2)==(E*h+2)/(E+2)
            assert F(E+2-2*(x+2),E+2)==(E*h-2)/(E+2)
            checks+=1
        # Independent target reference via complete bank extension (after construction).
        audit=ref_bank(E)
        assert P=={x for x in audit if E-x in audit}
        rows.append({'E':E,'support':len(v),'lower_debit':len(l),'upper_debit':len(r),'overlap':len(l&r),'ordered_PA_PA':len(p)})
    return {'rows':rows,'affine_transport_checks':checks}


def parallax(B):
    # Compute inverse anchor indices at exact integer targets, using generated bank only.
    from math import factorial
    from bisect import bisect_right
    # 0-based count: W_0=F_0=1; factorial inverse max handles F_1=1.
    targets=[1,2,6,30,210,2310,30030,44520]+[10**k for k in (3,6,12,24,50,100,250,500,1000,2500)]
    cap=max(targets);fac=[1,1];n=1
    while fac[-1]<=cap:n+=1;fac.append(fac[-1]*n)
    prim=[1]
    for p in sorted(B):
        prim.append(prim[-1]*p)
        if prim[-1]>cap:break
    assert prim[-1]>cap
    rows=[]
    for X in targets:
        f=bisect_right(fac,X)-1;p=bisect_right(prim,X)-1
        cf=F(f,f+1);cp=F(p,p+1);delta=cf-cp
        assert f>=p+1 and delta>0
        assert delta/((1-cf)*(1-cp))==f-p
        assert delta/(1-cp)==F(f-p,f+1)
        rows.append({'X_digits':len(str(X)),'X':str(X) if X<10**7 else '10^'+str(len(str(X))-1),'f':f,'p':p,'index_gap':f-p,'parallax':delta,'normalized_relative_gap':F(f-p,f+1)})
    # Integer homogeneous bilinear difference of compression; additive clock shift.
    return {'rows':rows,'checks':len(rows),'identity':'(C(f)-C(p))/((1-C(f))(1-C(p)))=f-p','asymptotic_proof_executed':False}
