"""Oriented D^6 target with a genuine full raster at 163 and explicit tail mass elsewhere."""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import json,subprocess,tempfile,sys
from bounds import S,CONDUCTORS,interval,jacobi
from panels import MESHES,panel_ends,seam_mass
HERE=Path(__file__).resolve().parent
def analyze(d,exe):
    y=d*d;end=d**3;front=64*y
    cuts=sorted({y,front}|{c for ratio in MESHES for c in panel_ends(y,end,ratio) if c<=front})
    signatures=[(jacobi(r,d),int(jacobi(r*r-1,d)>=0)) for r in range(d)]
    request=[f'{d} {len(cuts)}']+[f'{s} {g}' for s,g in signatures]+list(map(str,cuts))
    raw=subprocess.check_output([str(exe)],input='\n'.join(request),text=True)
    pref={};cells=[];witness=[]
    for line in raw.splitlines():
        typ,*parts=line.split();a=list(map(int,parts))
        if typ=='C':
            row={}
            for j,sgn in ((0,-1),(2,1)):
                for g in (False,True):row[sgn,g]=tuple(a[1+(j*4)+g*2+i]+a[1+(j+1)*4+g*2+i] for i in (0,1))
            pref[a[0]]=row
        elif typ=='P':cells.append(a[1:])
        elif typ=='H':carrier_count,max_target,prime_bank_max=a
        elif typ=='W':
            key,p,q=a;x=p*q;lift=[]
            for h in (-1,1):
                for l in (-1,1):
                    for b in (-1,1):
                        xx=h*l*b*x;t,r=divmod(xx,30*d);co,rem=divmod(xx,p)
                        assert t*30*d+r==xx==p*co+rem and rem==0
                        lift.append([h,l,b,t,r,co])
            witness.append([key,p,q,lift])
    assert len(cells)==16 and len(witness)==16 and isqrt(max_target)<=prime_bank_max and carrier_count>0
    mass=lambda i,k:F(sum(cells[4*j+l][k] for j in range(2*i,2*i+2) for l in range(2*i,2*i+2)),S*S)
    actual={s:[mass(i,j) for j in (1,2)] for i,s in enumerate((-1,1))}
    panels=seam_mass(d,pref,front)
    for s,(lo,hi) in panels.items():
        assert actual[s][0]<=hi
        if d==163:assert lo<=actual[s][1]
    clipped={s:[max(actual[s][0],lo),min(hi,actual[s][1]) if d==163 else hi] for s,(lo,hi) in panels.items()}
    (a,b),(c,e)=clipped[1],clipped[-1]
    assert 0<a<=b and 0<c<=e
    lane_bounds=[]
    for j in range(4):
        for l in range(4):
            cnt,lb,ub=cells[4*j+l];lo,hi=F(lb,S*S),F(ub,S*S)
            if j//2==l//2:
                sign=1 if j//2 else -1
                rest=actual[sign][0]-lo
                upper=min(hi,clipped[sign][1]-rest) if d==163 else clipped[sign][1]-rest
                lane_bounds.append([j,l,*interval(lo,upper)])
    return dict(D=d,evidence_class='complete_census' if d==163 else 'partial_bank_constrained_lp',
          full_carrier_covered=True,full_pair_census=d==163,prefix_cap_used=d!=163,
          exact_prefix_end=front,max_target=max_target,prime_bank_max=prime_bank_max,carrier_count=carrier_count,
          full_ratio_ticks=interval((a-e)/(a+e),(b-c)/(b+c)),split_ticks=interval(a,b),inert_ticks=interval(c,e),
          cells_are_full=d==163,chiral_cells_prefix_or_full=cells,chiral_matched_full_bounds_ticks=lane_bounds,physical_octants=witness)
def generate():
    from threshold import threshold
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'prefix';subprocess.run(['c++','-std=c++17','-O3',str(HERE/'prefix.cpp'),'-o',str(exe)],check=True)
        rows=[analyze(d,exe) for d in CONDUCTORS]
    return dict(display_ticks=10**14,dyadic_scale=S,conductors=rows,conditional=threshold())
if __name__=='__main__':
    r=generate();p=HERE/'receipt.json'
    if '--write' in sys.argv:p.write_text(json.dumps(r,separators=(',',':'))+'\n')
    else:assert r==json.loads(p.read_text())
    print('Seven complete cubic-shell ratio enclosures, chiral products, signed lifts and asymptotic receiver.')
