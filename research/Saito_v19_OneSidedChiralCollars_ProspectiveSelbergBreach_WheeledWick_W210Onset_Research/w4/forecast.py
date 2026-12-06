"""F7 and F8. Inputs are head primes, residue classes and interval endpoints."""
from collections import defaultdict
from decimal import Decimal,localcontext
from fractions import Fraction
from functools import cache
from hashlib import sha256
from math import gcd,lcm,isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import json,subprocess
R=Path(__file__).resolve().parents[1]
WHEELS=(30,210,2310,30030,510510)
MOD=(1,4,8,12,16,18,24,36,48,72)
def write(n,**data):
    dest=R/'forecasts';dest.mkdir(exist_ok=True)
    (dest/f'F{n}.json').write_text(json.dumps(dict(forecast=f'F{n}',evidence_class='PROSPECTIVE_SEALED',target_label_queries=0,**data),sort_keys=True,separators=(',',':'))+'\n')
@cache
def primes(n):
    return [p for p in range(2,n+1) if all(p%a for a in range(2,isqrt(p)+1))]
@cache
def terms(w):
    v=[(1,1)]
    for p in primes(20):
        if w%p==0:v.extend([(a*p,-s) for a,s in list(v)])
    assert max(a for a,_ in v)==w
    return v
@cache
def ctr(n,w,d):
    assert gcd(d,w)==1 and d*w<=2*n
    L=n*n;U=L+2*n
    for x in (L,U):
        t,r=divmod(x,w);u,rem=divmod(x,d)
        assert t*w+r==d*u+rem
    total=sum(s*(U//(a*d)-L//(a*d)) for a,s in terms(w))
    a,b=L//d,U//d;whole,tail=divmod(b-a,w)
    assert total==whole*sum(sign*(w//k) for k,sign in terms(w))+sum(gcd(v,w)==1 for v in range(b-tail+1,b+1))
    return total
def safe(n,w):
    # Alternating union through degree two on selectable Pven owners below the cube threshold.
    # Use the better of every head prefix, with physical anchored divisor moments.
    free=[p for p in primes(251) if w%p and w*p*p<=2*n and p**3<=n*n+2*n]
    lo=best=arg=0;ceiling=ctr(n,w,1)
    for j,p in enumerate(free):
        lo+=ctr(n,w,p)-sum(ctr(n,w,q*p) for q in free[:j])
        if lo>best:best,arg=lo,p
    assert 0<=best<=ceiling
    return dict(N=n,W=w,union_lower=best,all_wheel_slots=ceiling,alpha_star_lower=str(Fraction(best,ceiling)),last_prime=arg)
def F7():
    # This immutable list and the bracket choice are made without a shell census.
    ns=sorted(set([i*10**6 for i in range(15,46)]+[34280752]));assert len(ns)==32
    pts=[];pred=[]
    with localcontext() as ctx:
        ctx.prec=60;K=5*Decimal(2).ln()+Decimal(1)/2
        for w in (2,6,30,210):
            phi=sum(gcd(r,w)==1 for r in range(w))
            est=(K*w/phi).exp();pred.append([w,format(est,'.6f')])
            for n in sorted(set(ns if w==210 else ())|{10**4,10**5,10**6,10**7,45*10**6}):
                a=safe(n,w)
                from quantile_sieve import bound
                q=bound(n,w,ctr);a['bonferroni_alpha_lower']=a['alpha_star_lower'];a['selberg_prefix_square']=q
                a['alpha_star_lower']=str(max(Fraction(a['bonferroni_alpha_lower']),Fraction(q['alpha_lower'])))
                x=Decimal(n).ln();a['model_alpha_display']=format(1-(Decimal(2).ln()/x)/(Decimal(2)*phi/w-1/x),'.10f');pts.append(a)
    anchors=[]
    for n in (30_000_000,34_280_752,38_000_000,42_000_000,45_000_000):
        a,b=1,1_000_000
        while a+1<b:
            c=(a+b)//2
            if c**3<=n*n:a=c
            else:b=c
        p=next(t for t in range(a,2,-1) if all(t%j for j in range(2,isqrt(t)+1)))
        anchors.append([isqrt(p**3),p,p**3])
    write(7,predetermined_W210_shells=ns,algebraic_cube_controls=anchors,
        control_rule='Additional shells fixed in advance by N=floor(sqrt(p^3)); the Pven p is selected from the head-prime bank and p>q90 is tested only after opening.', approximate_model_crossings=pred,forecast_bracket=[25*10**6,40*10**6],
        bracket_status='heuristic model neighborhood; shell predicates may oscillate',
        alpha_lower=pts,method='C-S counts low-LPF composites. Bonferroni lower union of selected Pven head strikes divided by an upper bound C <= number of wheel slots. The second certified lower prices a squared prefix amplitude on all wheel slots, with integer normalized coefficients. Physical floor differences only, no target labels.',
        refinement_rule='first adjacent passing/crossing pair in ascending sample; bisect on the sign to adjacent observations, without claiming monotonicity; inspect the 50 centered integer shells.')
def crt_test(w,m,r,d,lo,hi):
    v=0
    for a,s in terms(w):
        D=a*d;g=gcd(D,m)
        if r%g:continue
        mm=m//g;u=0 if mm==1 else r//g*pow(D//g,-1,mm)%mm
        t=D*u;period=D*mm
        assert period<=hi-lo
        v+=s*((hi-t)//period-(lo-t)//period)
    return v
def F8():
    with TemporaryDirectory() as folder:
        e=Path(folder)/'pack';subprocess.run(['g++','-std=c++17','-O3',str(R/'w4/packing.cpp'),'-o',e],check=True)
        raw=subprocess.check_output([e],text=True);cases=[]
        for w in WHEELS:
            for m in MOD:
                for j in range(32):
                    d=next(p for p in primes(79) if p>j and w%p)
                    rs=[r for r in range(m) if gcd(r,m)==1];r=rs[(j*7+j//2)%len(rs)]
                    lo=10**9+17*j**2;span=d*lcm(m,w)+17*j+37
                    cases.append((w,m,r,d,lo,lo+span))
        direct=list(map(int,subprocess.check_output([e,'test'],input=''.join(' '.join(map(str,c))+'\n' for c in cases),text=True).split()))
        assert direct==[crt_test(*a) for a in cases]
        for (w,m,r,d,lo,hi),expected in zip(cases,direct):
            # Exactly one full d*lcm(W,M) tile plus a short, physically enumerated tail.
            start=lo+d*lcm(w,m)
            k=w//gcd(w,m)
            phi=k
            for p in primes(17):
                if k%p==0:phi-=phi//p
            tail=sum(x%d==0 and x%m==r and gcd(x,w)==1 for x in range(start+1,hi+1))
            assert phi+tail==expected
    cells=defaultdict(list)
    for line in raw.splitlines():
        n,w,m,r,tr,h,goal,h0,h1,h2,z,s,reserve=map(int,line.split());assert h==(2*n if tr else 2*n//lcm(m,w))
        cells[n,w,tr,m].append([r,h,goal,h0 or None,h1 or None,h2 or None,z,s,reserve])
    def key(x):return 10**7 if x is None else x
    out=[];winners=[];lower=lambda rows:sum(t[7] for t in rows)
    for n in (16384,32768,65536,131072):
        for w in WHEELS:
            for tr in (0,1):
                base=cells[n,w,tr,1];scores=[]
                for m in MOD:
                    rows=cells[n,w,tr,m];val=max([base[0][5]]+[a[5] for a in rows],key=key)
                    if tr:assert sum(a[2] for a in rows)==base[0][2]
                    scores.append(val);out.append(dict(N=n,W=w,M=m,track='conditioned' if tr else 'strict_raw',units=[z[0] for z in rows],rails=rows,cutoff=val,additive_survivors=lower(rows),full_square_cutoff_prime_floor=sum(t[8] for t in rows)))
                win=max(scores,key=key)
                winners.append([n,w,tr,win,[m for m,s in zip(MOD,scores) if s==win]])
    old=next(t for t in out if (t['N'],t['W'],t['M'],t['track'])==(65536,510510,8,'conditioned'))
    assert old['cutoff']==20123
    from reference import solve
    checks=[]
    for n in (65536,131072):
        cell=next(v for v in out if (v['N'],v['W'],v['M'],v['track'])==(n,510510,72,'conditioned'))
        active=next(r for r in cell['rails'] if r[5]==cell['cutoff'])
        t=solve(n,510510,72,active[0],True)
        assert active[3:6]==t['first_possible_cover'] and active[7]==t['survivors_at_cut']
        checks.append([n,510510,72,active[0],active[3:6],active[7]])
    floors=[]
    for n in (16384,32768):
        cell=next(v for v in out if (v['N'],v['W'],v['M'],v['track'])==(n,510510,72,'conditioned'))
        certified=0
        for a in cell['rails']:
            if a[8]:
                t=solve(n,510510,72,a[0],True)
                assert t['first_possible_cover'][2] is None and t['goal']-t['capacity'][2]==a[8]
                certified+=a[8]
        assert certified==cell['full_square_cutoff_prime_floor']
        floors.append([n,certified])
    write(8,independent_full_square_prime_floors=floors,independent_python_overlap_repricing=checks,rows=out,optimal_moduli=winners,direct_CRT_comparisons=len(cases),independent_complete_tile_and_enumerated_tail_checks=len(cases),columns=['residue','raw_or_conditioned_divisor_horizon','goal','simple_cover','pair_cover','star_cover','common_cut','survivors_at_common_cut','prime_floor_at_N'],meaning='Cutoff is first prime whose cumulative first-owner capacity can cover. Null means no such prime through N. Additive count is a certified surviving population at floor(sqrt(2N)).',historical_parity=old['cutoff'])
if __name__=='__main__':F7();F8()
