#!/usr/bin/env python3
"""Compile all lags of each fixed lower clip via residue prefixes and a
single sparse difference histogram. Compare the complete four-term ledger
against compile_flicker.py's direct formula, not just final witness counts."""
import csv,math,json,bisect,time,argparse
from pathlib import Path
from collections import defaultdict,Counter
from compile_flicker import Arm,M,count_classes,promotion,wave_horizon_primes

def compile_phase(F,R,l,h,k):
    f=F.cut(l,h);fc=Counter(i%M for i in f)
    by=defaultdict(list)
    for j in R.sorted:by[j%M].append(j)
    cross=[0]*k;inc=0
    for i in f:
        for j in R.sorted[bisect.bisect_left(R.sorted,i-k+1):bisect.bisect_right(R.sorted,i)]:
            cross[i-j]+=1;inc+=1
    phases={}
    for r in range(min(M,k)):
        common=F.rs & {(u+r)%M for u in R.rs}
        phases[r]=(count_classes(l,h,common),sum(fc[u] for u in common),[(u-r)%M for u in F.rs])
    out=[]
    for s in range(k):
        C,LF,rs=phases[s%M]
        LR=sum(bisect.bisect_left(by[r],h-s)-bisect.bisect_left(by[r],l-s) for r in rs)
        X=cross[s];out.append((C,LF,LR,X,C-LF-LR+X))
    return out,inc

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path,default=Path(__file__).parent);args=ap.parse_args();root=args.out
    rows=list(csv.DictReader((root/'lag_ledger.csv').open()));cells=defaultdict(list)
    for r in rows:
        if r['mode']=='extremis':cells[(int(r['N']),int(r['H']),int(r['delta']))].append(r)
    P=wave_horizon_primes(math.factorial(7)-1);ps={7:P}
    for N in (7,8):P=promotion(N,P);ps[N+1]=P
    report=[]
    for (N,H,delta),rr in cells.items():
        k=delta//2;l,h=int(rr[0]['i_lo']),int(rr[0]['i_hi']);assert all((int(r['i_lo']),int(r['i_hi']))==(l,h) for r in rr)
        F=Arm(3,2,l,h,ps[N]);R=Arm(H-1,-2,l-k+1,h,ps[N]);t=time.perf_counter();vals,inc=compile_phase(F,R,l,h,k);elapsed=time.perf_counter()-t
        for r,v in zip(rr,vals):assert int(r['s'])==rr.index(r) and tuple(int(r[x]) for x in ('C','LF','LR','X','W'))==v
        report.append(dict(N=N,H=H,k=k,lower_slots=h-l,base_classes=min(M,k),lower_defects=len(F.defects),upper_defects=len(R.defects),sparse_difference_incidences=inc,full_lag_slot_pairs=k*(h-l),min_W=min(v[-1] for v in vals),seconds=f'{elapsed:.6f}'))
    with (root/'phase_compiled.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(report[0]));w.writeheader();w.writerows(report)
    print(json.dumps(dict(cells=len(report),lags=sum(r['k'] for r in report),slot_pairs=sum(r['full_lag_slot_pairs'] for r in report),sparse_pairs=sum(r['sparse_difference_incidences'] for r in report)),indent=2))
if __name__=='__main__':main()
