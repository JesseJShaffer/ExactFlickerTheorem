"""Recompute the physical LPF triangle and cross-seam carrier with outward bounds."""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from math import prod
from pathlib import Path
import json
import shutil
import subprocess
import tempfile
from common import S, DISPLAY, CONDUCTORS, ceildiv, interval, jacobi, prime_range
from panels import MESHES, panel_ends, seam_mass
from receiver import thresholds, zero_free

HERE = Path(__file__).resolve().parent


def summaries(signs):
    pl, pu = signs[1]
    il, iu = signs[-1]
    assert 0 < pl <= pu and 0 < il <= iu
    return dict(split=interval(pl,pu), inert=interval(il,iu),
                C=interval(pl+il,pu+iu), T=interval(pl-iu,pu-il),
                T_over_C=interval((pl-iu)/(pl+iu),(pu-il)/(pu+il)))


def join(pairs):
    """Binary summation of rational pairs; denominators multiply without gcd."""
    if not pairs:
        return 0,1
    while len(pairs)>1:
        vals = []
        it=iter(pairs)
        for a,b in it:
            c,d=next(it,(0,1))
            vals.append((a*d+c*b,b*d))
        pairs=vals
    return pairs[0]


def exact_small(d):
    y, seam, z = d*d,d**4,d**8
    primes=list(prime_range(y,z//(y+1)))
    families={face:{} for face in ('lower','cross','full')}
    species_counts={f:{} for f in families}
    fingerprints={f:{} for f in families}
    for s in (1,-1):
        rail=[p for p in primes if jacobi(p,d)==s]
        owners=[p for p in rail if p<=seam and jacobi(p*p-1,d)>=0]
        den=prod(owners)
        tails=[p for p in rail if p>seam]
        co=sum(den//p for p in owners)
        all_weights=[]
        n_parent=len(owners)
        cursor=0
        count_cross=0
        for a in reversed(owners):
            bin_end=z//a
            begin=cursor
            while cursor<len(tails) and tails[cursor]<=bin_end:
                cursor+=1
            # Increasing GPF b admits a decreasing prefix of allowed LPFs.
            if cursor>begin:
                numerator, denominator=join([(1,b) for b in tails[begin:cursor]])
                all_weights.append((co*numerator,denominator))
                count_cross+=(cursor-begin)*n_parent
            co-=den//a
            n_parent-=1
        num,div=join(all_weights)
        cross=F(num,div*den)
        low_ps=set(owners)
        prior=prior_n=0
        pieces=[]
        count_lower=0
        for b in rail:
            if b>seam:break
            pieces.append((prior,b))
            count_lower+=prior_n
            if b in low_ps:
                prior+=den//b
                prior_n+=1
        num,div=join(pieces)
        low=F(num,div*den)
        for face,value,count in [('lower',low,count_lower),('cross',cross,count_cross),('full',low+cross,count_lower+count_cross)]:
            families[face][s]=(value,value)
            species_counts[face][str(s)]=count
            fingerprints[face][str(s)]=[sha256(x.to_bytes((x.bit_length()+7)//8,'big')).hexdigest() for x in (value.numerator,value.denominator)]
    return dict(D=d,pair_counts=species_counts,faces={k:summaries(v) for k,v in families.items()},
                exact_reduced_fraction_sha256=fingerprints)


def signatures(d):
    return [(jacobi(i,d),int(jacobi(i*i-1,d)>=0)) for i in range(d)]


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


def main():
    p=ArgumentParser();p.add_argument('--write',action='store_true');p.add_argument('--python-only',action='store_true')
    args=p.parse_args()
    with tempfile.TemporaryDirectory() as td:
        cc=None if args.python_only else shutil.which('g++') or shutil.which('clang++')
        exe=None
        if cc:
            exe=str(Path(td)/'prefix')
            subprocess.run([cc,'-O3','-std=c++17',str(HERE/'prefix.cpp'),'-o',exe],check=True)
        rows=[large(d,exe) for d in CONDUCTORS]
    smalls=[exact_small(d) for d in (7,11)]
    for row in smalls+rows:
        for face in ('lower','cross','full'):
            lo,hi=row['faces'][face]['T_over_C']
            assert max(-lo,hi)*3 < DISPLAY
        lo,hi=row['faces']['full']['T_over_C']
        assert max(-lo,hi)*1000 < 306*DISPLAY
    result=dict(display_tick_denominator=DISPLAY,complete_small=smalls,
                outward_large=rows,conditional_receivers=thresholds(),
                finite_real_zero_checks=[zero_free(d) for d in (7,11)+CONDUCTORS])
    path=HERE/'receipt.json'
    if args.write:
        path.write_text(json.dumps(result,indent=2)+'\n')
    else:
        assert json.loads(path.read_text())==result
    print('Verified oriented seam on eight conductors, finite real-zero checks, and conditional mass thresholds.')


if __name__=='__main__':
    main()
