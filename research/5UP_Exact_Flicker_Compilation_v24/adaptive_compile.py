#!/usr/bin/env python3
"""Optional growing complete-Coset conductor: each later source has at most
one address in each residual class over the full arm clip. Verify the same
ratchet output, not a new carrier or a new primality rule."""
import csv,math,json,time
from collections import defaultdict
from pathlib import Path
import compile_flicker as cf
import phase_compile as pc
ROOT=Path(__file__).parent

def choose_prefix(P,L):
    m=1;ps=[]
    for p in P:
        if p==2:continue
        if m*p>L:return m,tuple(ps),p
        m*=p;ps.append(p)
    raise ValueError('alphabet too short')

def main():
    cells=defaultdict(list)
    for r in csv.DictReader((ROOT/'lag_ledger.csv').open()):
        if r['mode']=='extremis':cells[(int(r['N']),int(r['H']),int(r['delta']))].append(r)
    P=cf.wave_horizon_primes(math.factorial(7)-1);ps={7:P}
    for N in (7,8):P=cf.promotion(N,P);ps[N+1]=P
    result=[]
    for (N,H,delta),rr in cells.items():
        k=delta//2;l,h=int(rr[0]['i_lo']),int(rr[0]['i_hi']);L=h-l+k-1
        m,prefix,q=choose_prefix(ps[N],L);assert m*q>L
        # Generic dense cutoff requires every endpoint strictly above the
        # largest dense prime (header exception cannot occur).
        assert min(3+2*l,H-1-2*(h-1))>max(prefix)
        cf.M=pc.M=m;cf.DENSE=prefix
        # Arm's initial prefix cut is hard-coded to 7 in the original class;
        # all dense p>7 are already excluded by its residue set, so no debit
        # is assigned to them. Owner calculation uses cf.DENSE in order.
        start=time.perf_counter();F=cf.Arm(3,2,l,h,ps[N]);R=cf.Arm(H-1,-2,l-k+1,h,ps[N]);vals,inc=pc.compile_phase(F,R,l,h,k)
        for arm in (F,R):
            assert len({(p,i%m) for i,p in arm.defects.items()})==len(arm.defects)
            assert all(p>=q for p in arm.defects.values())
        assert [v[-1] for v in vals]==[int(r['W']) for r in rr]
        result.append(dict(N=N,H=H,k=k,width=L,conductor=m,next_source=q,conductor_times_next=m*q,base_classes=len(F.rs),F_defects=len(F.defects),R_defects=len(R.defects),sparse_pairs=inc,min_W=min(v[-1] for v in vals),seconds=f'{time.perf_counter()-start:.6f}'))
    with (ROOT/'adaptive_compiled.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(result[0]));w.writeheader();w.writerows(result)
    print(json.dumps(dict(cells=len(result),sparse_pairs=sum(r['sparse_pairs'] for r in result)),indent=2))
if __name__=='__main__':main()
