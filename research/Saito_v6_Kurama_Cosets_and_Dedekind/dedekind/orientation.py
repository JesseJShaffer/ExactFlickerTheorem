"""Complete v5 panels on the v6 conductors; new exact stratified physical triangle."""
from pathlib import Path
from fractions import Fraction as F
from math import gcd, isqrt
from tempfile import TemporaryDirectory
import shutil,subprocess
from common import CONDUCTORS, DISPLAY, S, interval, jacobi, prime_range
from panels import panel_ends, seam_mass, MESHES
from zeros import zero_free
HERE=Path(__file__).resolve().parent


def signatures(d):
    return [(jacobi(i,d),int(jacobi(i*i-1,d)>=0)) for i in range(d)]

def summaries(signs):
    pl, pu = signs[1]
    il, iu = signs[-1]
    assert 0 < pl <= pu and 0 < il <= iu
    return dict(split=interval(pl,pu), inert=interval(il,iu),
                C=interval(pl+il,pu+iu), T=interval(pl-iu,pu-il),
                T_over_C=interval((pl-iu)/(pl+iu),(pu-il)/(pu+il)))


def get_prefix(d,cuts,exe):
    y=d*d
    sig=signatures(d)
    if exe and cuts[-1]<=3000000000:
        request=[f'{d} {y} {len(cuts)}']+[f'{s} {f}' for s,f in sig]+list(map(str,cuts))
        response=subprocess.run([exe],input='\n'.join(request)+'\n',text=True,check=True,capture_output=True)
        vals=list(map(int,response.stdout.split()))
        assert len(vals)==9*len(cuts)
        return {u:{(s,g):(vals[i*9+1+2*k],vals[i*9+2+2*k]) for k,(s,g) in enumerate(((-1,False),(-1,True),(1,False),(1,True)))}
                for i,u in enumerate(cuts) if vals[i*9]==u}
    points=iter(prime_range(y,cuts[-1]));p=next(points,None)
    acc={(s,g):[0,0] for s in (-1,1) for g in (False,True)}
    result={}
    for cut in cuts:
        while p is not None and p<=cut:
            sign,gate=sig[p%d]
            for cell in ([False,True] if gate else [False]):
                row=acc[sign,cell]
                row[0]+=1; row[1]+=S//p
            p=next(points,None)
        result[cut]={k:tuple(v) for k,v in acc.items()}
    return result


def large(d,exe):
    y,end=d*d,d**4
    front=min(64*y,end)
    cuts=sorted({y,front}|{x for mesh in MESHES for x in panel_ends(y,end,mesh) if x<=front})
    pref=get_prefix(d,cuts,exe)
    assert set(pref)==set(cuts)
    if d==CONDUCTORS[0] and exe:
        assert pref==get_prefix(d,cuts,None)
    results=seam_mass(d,pref,front)
    return dict(D=d,exact_LPF_prefix_end=front,faces={k:summaries(v) for k,v in results.items()})



def stripe(d,W=30):
    y=d*d;end=2*y;tick=1<<72
    primes=list(prime_range(y,end))
    root=isqrt(end);assert isqrt(end)<=root
    factors=[p for p in range(2,isqrt(d)+1) if d%p==0 and all(p%q for q in range(2,isqrt(p)+1))]
    cofactor=d
    for p in factors:cofactor//=p
    if cofactor>1:factors.append(cofactor)
    assert all(d%(p*p) for p in factors) and d%4==3 and gcd(d,6)==1
    sig=signatures(d); local=[tuple(jacobi(a,p) for p in factors) for a in range(d)]
    counts={}; mass={};suffix={s:[0,0] for s in (-1,1)}
    for a in reversed(primes):
        sign,gate=sig[a%d]; n,t=suffix[sign]
        # Match actual GPFs strictly bigger than a, each with the same sign.
        if gate:
            k=(a%W,local[a%d])
            counts[k]=counts.get(k,0)+n
            lo,hi=mass.get(k,(0,0)); v=tick//a
            mass[k]=(lo+v*t,hi+(v+1)*(t+n))
        suffix[sign][0]+=1;suffix[sign][1]+=tick//a
    by={}
    for (r,g),num in counts.items():
        k='.'.join('+' if v==1 else '-' for v in g)
        by[f'{r}/{k}']=dict(pairs=num,weight_tick2=list(mass[r,g]))
    coarse={}
    for r in sorted({k[0] for k in counts}):
        sides={}
        for sign in (-1,1):
            keys=[k for k in counts if k[0]==r and (-1)**k[1].count(-1)==sign]
            sides[sign]=[sum(mass[k][i] for k in keys) for i in (0,1)]
        a,b=sides[1];c,e=sides[-1]
        if a+c:
            coarse[str(r)]=interval(F(a-e,a+e),F(b-c,b+c))
    ss=[p for p in primes if sig[p%d][0]==1][:2]
    assert len(ss)==2
    return dict(D=d,full_carrier=False,prefix_cap_used=True,physical_region=[y,end],
                genus_moduli=factors,coarse_modulus=W,mass_tick_denominator_squared=tick*tick,
                T_over_C_ticks_by_a_mod_30=coarse,by_coset_and_genus=by,
                first_two_split=ss,last_before_distinct=ss[0]*ss[1]-1,extra_over_D4=ss[0]*ss[1]-1-d**4)


def run():
    cc=shutil.which('g++') or shutil.which('clang++')
    if not cc:raise RuntimeError('C++17 compiler required for the complete seven-conductor panel replay')
    with TemporaryDirectory() as td:
        exe=Path(td)/'prefix'
        subprocess.run([cc,'-O3','-std=c++17',str(HERE/'prefix.cpp'),'-o',exe],check=True)
        whole=[large(d,exe) for d in CONDUCTORS]
    for r in whole:
        r.update(full_carrier=True,prefix_cap_used=True,
                 max_sieve_target=r['exact_LPF_prefix_end'],prime_bank_max=isqrt(r['exact_LPF_prefix_end']))
        assert isqrt(r['max_sieve_target'])<=r['prime_bank_max']
    return dict(display_denominator=DISPLAY,analytic_panels=whole,finite_triangle=[stripe(d) for d in CONDUCTORS],
                direct_real_axis=[zero_free(d) for d in CONDUCTORS])
