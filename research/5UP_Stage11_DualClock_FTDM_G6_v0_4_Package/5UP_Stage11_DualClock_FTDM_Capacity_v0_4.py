#!/usr/bin/env python3
"""5UP Stage 11 v0.4 — generalized dual-shadow FTDM capacity.

EXACT universally valid facts (given the #128 single-square-shell decomposition):
 - M_W(J,a) = rough(J,a) - sum_{z<q<=S} U_W(q,J,a) <= primeCount(J,a)
 - W | W' with max prime factor(W') <= S => M_W' >= M_W
 - Interval partition: M_W(J,a) = sum M_W(J_i,a)
 - In the cube-root shell, every prospective r satisfies r < (z+1)^2;
   the unused cofactor capacity U_W-H is exactly the candidate r that
   are composite. These ghost slots have a least prime divisor <= z.

The algorithm deliberately reports INCONCLUSIVE when no positive capacity
certificate exists within chosen wheel/spatial limits. No primality oracle
is used in capacity construction or spatial selection. The optional
retrospective cofactor-ghost audit uses a <=z prime shadow sieve only.
"""
from __future__ import annotations
import argparse, csv, importlib.util, json, math, sys
from array import array
from collections import Counter
from pathlib import Path

HERE=Path(__file__).resolve().parent
SRC=HERE/'5UP_Stage11_SpatialTemporal_VoidCapacity_v0_2.py'
RAILS=(1,5,7,11)


def load_base():
    spec=importlib.util.spec_from_file_location('stage11_v04_base',SRC)
    if spec is None or spec.loader is None:raise RuntimeError('Missing Stage11 v0.2 base source')
    mod=importlib.util.module_from_spec(spec)
    sys.modules[spec.name]=mod
    spec.loader.exec_module(mod)
    return mod


def margin_rail_prefixes(field, wheel):
    """Four exact signed prefixes; they use rough + prospective pressure only."""
    size=field.size
    p={a:array('q',[0])*(size+1) for a in RAILS}
    pressure=field.pressure[wheel]
    rough=field.rough
    for i in range(size):
        a=(field.A+i)%12
        if a in RAILS:
            for k in RAILS:
                p[k][i+1]=p[k][i]
            p[a][i+1]+=int(rough[i])-int(pressure[i])
        else:
            for k in RAILS:p[k][i+1]=p[k][i]
            if rough[i] or pressure[i]:
                raise AssertionError('rough/capacity support outside modulo12 units')
    return p


def rail_cell_margin(prefixes,a,b,rail):
    return prefixes[rail][b]-prefixes[rail][a]


def scan_dyadic(field,prefixes,max_depth,min_width):
    """Return first positive carrier at the coarsest available depth."""
    L=field.size
    levels=[];winner=None
    for d in range(max_depth+1):
        bins=1<<d
        if bins>L:break
        best=None;positive_count=0
        for k in range(bins):
            a=k*L//bins;b=(k+1)*L//bins
            if b-a<min_width:continue
            for r in RAILS:
                v=rail_cell_margin(prefixes,a,b,r)
                if best is None or v>best:best=v
                if v>0:
                    positive_count+=1
                    if winner is None:
                        winner={'depth':d,'cell_index':k,'cell_count':bins,'rail':r,
                                'lo':field.A+a,'hi':field.A+b-1,
                                'width':b-a,'margin':v}
        levels.append({'depth':d,'bins':bins,'best_rail_margin':best,
                       'positive_carriers':positive_count})
        if winner is not None:break
    return winner,levels


def analyze(S, wheels=(210,2310,30030,510510), max_depth=12,
            min_cell_width=64, ps=None):
    base=load_base()
    if S<33:raise ValueError('S>=33; the earlier shells are covered by the kernel prefix')
    if ps is None:ps=base.prime_sources(2*S)
    eligible=tuple(w for w in wheels if w in base.WHEELS and base.WHEELS[w]<=S)
    if not eligible:raise ValueError('No admissible wheel at S')
    if tuple(sorted(eligible))!=eligible or any(eligible[i+1]%eligible[i] for i in range(len(eligible)-1)):
        raise ValueError('wheels must form a divisibility chain ordered smallest first')
    field=base.build_field(S,ps,eligible)
    out=[];prev_prefix=None
    for W in eligible:
        prefix=margin_rail_prefixes(field,W)
        full={f'P_R{r}':rail_cell_margin(prefix,0,field.size,r) for r in RAILS}
        best,levels=scan_dyadic(field,prefix,max_depth,min_cell_width)
        if prev_prefix is not None:
            # Explicit wheel-refinement invariant on every coordinate prefix:
            # a larger wheel never counts more prospective cofactor positions.
            for r in RAILS:
                for i in range(field.size+1):
                    if prefix[r][i]<prev_prefix[r][i]:
                        raise AssertionError(f'wheel-margin monotonicity S={S}, W={W}, rail={r}, index={i}')
        out.append({'S':S,'z':field.z,'W':W,'rough_voids':field.rough.count(1),
                    'global_margin':field.initial_margin(W),
                    'rail_margins':full,
                    'eight_carrier_max':max(full.values()),
                    'certificate':best,'levels':levels})
        prev_prefix=prefix
    # Also check exact cross-wheel sum identity.
    for row in out:
        assert row['global_margin']==sum(row['rail_margins'].values())
    return out


def cofactor_ghost_ledger(S,W,ps=None):
    """Retrospective EXACT identity U_W = BP2_hits + composite-cofactor ghosts.

    Uses only <=z proper shadow sieve on possible cofactors. This does NOT
    use the shell's prime labels, nor is it a proof of positive prime count.
    """
    base=load_base()
    if ps is None:ps=base.prime_sources(2*S)
    if base.WHEELS[W]>S:raise ValueError('Wheel prime factor exceeds S')
    A=S*S+1;B=(S+1)*(S+1)-1;z=base.icbrt(B)
    qs=[q for q in ps if z<q<=S]
    if not qs:return {'S':S,'W':W,'prospective':0,'actual_owner_hits':0,'ghosts':0,'ghost_by_lpf':{}}
    rmax=B//qs[0]
    if not (rmax<(z+1)**2):raise AssertionError('cofactor square-horizon failed')
    rmin=S+1
    # 0 means no prime factor <=z; such an r must be prime because r<(z+1)^2.
    least=array('I',[0])*(rmax-rmin+1)
    for p in ps:
        if p>z:break
        first=max(p*p,((rmin+p-1)//p)*p)
        for n in range(first,rmax+1,p):
            idx=n-rmin
            if least[idx]==0:least[idx]=p
    prospective=hits=0
    ghosts=Counter();ghost_tensor=Counter()
    rough_by_rail=Counter();hits_by_rail=Counter();pros_by_rail=Counter()
    # Lower source hits are deliberately NOT used to distinguish cofactor ghosts.
    for q in qs:
        lo,hi=base.q_cofactor_interval(S,A,B,q)
        for r in range(lo,hi+1):
            if math.gcd(r,W)!=1:continue
            n=q*r;ar=n%12
            if ar not in RAILS:raise AssertionError('nonunit cofactor with W divisible by six')
            prospective+=1;pros_by_rail[ar]+=1
            p=least[r-rmin]
            if p==0:
                hits+=1;hits_by_rail[ar]+=1
            else:
                ghosts[p]+=1;ghost_tensor[(q%12,r%12,p)]+=1
    # Independent actual LPF-owner hit count via small-prime shell screen.
    rough=bytearray(b'\x01')*(B-A+1)
    for p in ps:
        if p>z:break
        first=max(p*p,((A+p-1)//p)*p)
        if first<=B:rough[first-A::p]=b'\x00'*((B-first)//p+1)
    for i,v in enumerate(rough):
        if v:rough_by_rail[(A+i)%12]+=1
    assert prospective==hits+sum(ghosts.values())
    assert sum(rough_by_rail.values())==rough.count(1)
    return {'S':S,'W':W,'z':z,'Rz':rough.count(1),'prospective':prospective,
            'actual_owner_hits':hits,'ghosts':sum(ghosts.values()),
            'exact_prime_count_from_dual_screen':rough.count(1)-hits,
            'initial_lower_margin':rough.count(1)-prospective,
            'ghost_by_lpf':dict(sorted(ghosts.items())),
            'prospective_by_rail':{str(k):pros_by_rail[k] for k in RAILS},
            'hits_by_rail':{str(k):hits_by_rail[k] for k in RAILS},
            'ghost_tensor_rows':len(ghost_tensor)}


def write_csv(path,records):
    if not records:return
    cols=list(records[0])
    with path.open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=cols);w.writeheader();w.writerows(records)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--shells',type=int,nargs='+',default=[9489,10000,15000,20000,50000,100000,1000000])
    p.add_argument('--wheels',type=int,nargs='+',default=[210,2310,30030,510510])
    p.add_argument('--max-depth',type=int,default=12)
    p.add_argument('--min-cell-width',type=int,default=64)
    p.add_argument('--ghost-audit',type=int,nargs='*',default=[15000,50000])
    p.add_argument('--ghost-wheel',type=int,default=210)
    p.add_argument('--out-dir',type=Path,default=Path('stage11_ftdm_dual_clock_v0_4'))
    args=p.parse_args();args.out_dir.mkdir(parents=True,exist_ok=True)
    base=load_base();ps=base.prime_sources(2*max(args.shells+args.ghost_audit))
    results=[]
    for S in args.shells:
        rows=analyze(S,tuple(args.wheels),args.max_depth,args.min_cell_width,ps)
        results+=rows
        print(f'S={S}: '+', '.join(f'W={r["W"]}: global={r["global_margin"]}, '
              f'best={r["certificate"]["margin"] if r["certificate"] else "none"}, '
              f'depth={r["certificate"]["depth"] if r["certificate"] else "unresolved"}' for r in rows),flush=True)
    ghosts=[]
    for S in args.ghost_audit:
        v=cofactor_ghost_ledger(S,args.ghost_wheel,ps)
        ghosts.append(v)
        print(f'dual ghost S={S} W={args.ghost_wheel}: '
              f'U={v["prospective"]}=H{v["actual_owner_hits"]}+G{v["ghosts"]}, '
              f'pi={v["exact_prime_count_from_dual_screen"]}',flush=True)
    write_csv(args.out_dir/'adaptive_margin_summary.csv',
              [{k:(json.dumps(v) if isinstance(v,(dict,list)) else v) for k,v in r.items()}
               for r in results])
    write_csv(args.out_dir/'cofactor_ghost_summary.csv',
              [{k:(json.dumps(v) if isinstance(v,(dict,list)) else v) for k,v in r.items()}
               for r in ghosts])
    report={'version':'0.4','status':'general exact capacity inequalities; no unconditional Legendre proof',
            'results':results,'cofactor_ghost_audits':ghosts,
            'no_primality_oracle_used_to_select_positive_margin':True,
            'fixed_eight_carrier_conjecture': 'false (test S=15000 W210)'}
    (args.out_dir/'stage11_ftdm_dual_clock_summary.json').write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__':main()
