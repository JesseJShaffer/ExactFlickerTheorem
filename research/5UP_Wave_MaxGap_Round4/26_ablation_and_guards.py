#!/usr/bin/env python3
"""Graph-only ablation and arithmetic guard controls. Imports Round4 core."""
from importlib.util import spec_from_file_location,module_from_spec
from collections import Counter
from pathlib import Path
from math import isqrt
import argparse,hashlib,json
D=Path(__file__).resolve().parent
spec=spec_from_file_location('round4',D/'25_species_coupled_macro.py');M=module_from_spec(spec);spec.loader.exec_module(M)

def raw_rows(A,d,l,u,stats,mode):
    B=(u+1)*A+d-1;bank=M.primes(isqrt(B));H=[a for a in range(A) if all((d+a)%p for p in M.head_primes(A))]
    groups,ranges=M.old.projected(A,d,l,u,1,0,H,bank,True,stats)
    rows={a:[] for a in H}
    for p,g in groups.items():
        for b,S in g.items():
            for a in sorted(S):
                lo=max(l,M.ceildiv(p*p-d-a,A));rows[a].append((p,1,lo,u,p,b,'raw_lpf'))
    return H,rows,groups,ranges,Counter({'raw_lpf_phase_types':sum(map(len,rows.values()))})

def reduced_clock(A,h,p,e):
    pe=p**e;v=1
    while v<pe and A%(v*p)==0:v*=p
    if h%v:return None
    T=pe//v
    return (1,0) if T==1 else (T,(-h//v*pow(A//v,-1,T))%T)

def pulse_count(A,h,p,e,l,u):
    z=reduced_clock(A,h,p,e)
    return 0 if z is None else M.count(l,u,*z)

def controls():
    # independent small integer tests, post-open only. Includes incorporated prime powers.
    n=0;depth=0;root=0;screen=0;join=0;floor=0
    for A in [6,12,24,30,60,120,210,420]:
        for h in range(A):
            for p in [2,3,5,7,11]:
                for e in [1,2,3,4]:
                    for l,u in [(0,0),(0,11),(2,17),(17,31)]:
                        x=pulse_count(A,h,p,e,l,u);y=sum((A*j+h)%p**e==0 for j in range(l,u+1))
                        assert x==y;n+=1
                        x-=pulse_count(A,h,p,e+1,l,u)
                        assert x==sum((A*j+h)%p**e==0 and (A*j+h)%p**(e+1)!=0 for j in range(l,u+1));depth+=1
    for x in range(1,2500):
        for e in range(1,9):
            z=M.root(x,e);assert z**e<=x<(z+1)**e;root+=1
    # test floor joins and signed count against explicit independent finite sets.
    for l,u in [(0,0),(0,7),(1,8),(5,45),(71,93)]:
        for m in [1,3,9,25,49]:
            for r in range(m):
                p=3 if m in (3,9) else 5 if m==25 else 7 if m==49 else 2
                ev=[(l,u,m*p,r)] if m>1 else []
                ev += [(max(l,11),u,q,1%q) for q in [2,3,5,7,11] if m%q]
                expected=sum(all(not(lo<=j<=hi and j%q==b) for lo,hi,q,b in ev) for j in range(l,u+1) if j%m==r)
                for mode in ['strict','signed']:
                    a=M.unstruck((l,u,m,r),ev,Counter(),mode);assert a>=expected and (mode!='signed' or a==expected);screen+=1
    for A in [6,12,24,30,60,120,210,420]:
        bank=M.primes(200)
        for p in bank:
            if A%p==0:continue
            for k in [1,2,3]:
                a=M.next_eligible_floor(p,bank,A,k);q=[x for x in M.primes(1000) if x>p and A%x];assert a<=q[k-1];floor+=1
    return dict(reduced_clock_checks=n,valuation_difference_checks=depth,integer_root_checks=root,signed_or_upper_screen_checks=screen,eligible_floor_checks=floor,all_pass=True)

def main():
    p=argparse.ArgumentParser();p.add_argument('--out',type=Path,default=D/'GRAPH_ONLY_ABLATION_RECEIPT.json');p.add_argument('--controls-only',action='store_true');args=p.parse_args()
    if args.controls_only:
        r=controls();M.dump(args.out,r);print(r);return
    M.make_rows=raw_rows
    cases=[(6,2,31),(12,0,127),(24,0,127),(30,2,255),(60,0,511),(120,0,511),(210,0,511),(420,0,511)]
    R=[]
    for A,d,t in cases:
        r=M.run_case(A,d,t,'strict',2500);R.append(r);print('graph-only',A,d,r['K'],flush=True)
    f=dict(schema='ROUND4_GRAPH_ONLY_ABLATION',cases=R,mode='raw_lpf_plus_graph',destination_label_queries_in_producer=0,frame_index_enumeration_in_producer=0,cofactor_value_enumeration_in_producer=0,singleton_conditioned_macro_cells=0)
    fc=args.out.with_name(args.out.stem+'_FORECAST.json');M.dump(fc,f);f['forecast_sha256']=hashlib.sha256(fc.read_bytes()).hexdigest();f['post_open']=M.audit(R);M.dump(args.out,f);print(f['post_open'])
if __name__=='__main__':main()
