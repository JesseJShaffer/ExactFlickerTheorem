#!/usr/bin/env python3
"""Fresh carry-aware cyclic re-certification; joint square-phase placement."""
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from collections import Counter
from math import isqrt
import argparse,json
D=Path(__file__).resolve().parent
sp=spec_from_file_location('pg5',D/'31b_profile_structural_subwave.py');P=module_from_spec(sp);sp.loader.exec_module(P);R=P.R

def produce():
    A=1680;d=0;l,u=1024,1151;H=list(P.units(A));stats=Counter();out=[]
    # Shift across the old seam, keeping the same physical address labels.
    S=H[-12:]+H[:12];gaps=[(b-a,a,b) for a,b in zip(sorted(S),sorted(S)[1:])]+[(A+min(S)-max(S),max(S),min(S))]
    gap,_,start=max(gaps);phase=(d+start)%A;carry=(d+start)//A;T=sorted((a-start)%A for a in S)
    HH,rows,_,_,_=R.make_rows(A,phase,l+carry,u+carry,stats,'strict',offsets=T)
    proof=P.clock_proof(A,phase,l+carry,u+carry,HH,rows,stats)
    cyc=dict(old_offsets=sorted(S),old_linear_diameter=max(S)-min(S),largest_cyclic_gap=gap,cyclic_diameter=max(T)-min(T),new_delta=phase,carry=carry,new_offsets=T,fresh_proof=proof)
    if proof:out.append(dict(A=A,delta=phase,l=l+carry,u=u+carry,W=proof['witness'],proof=proof))
    for start in (0,A//4,A//2,3*A//4):
        S=[a for a in H if a>=start][:48];ok=None
        for k in (12,24,48):
            HH,rows,_,_,_=R.make_rows(A,d,l,u,stats,'strict',offsets=S[:k]);ok=P.clock_proof(A,d,l,u,HH,rows,stats)
            if ok:break
        if ok:out.append(dict(A=A,delta=d,l=l,u=u,W=ok['witness'],proof=ok))
    Q=sorted({x*x%A for x in range(A)})
    def measures(c):
        a,b=min(c['W']),max(c['W']);c['diameter']=b-a;c['effective_start_phase']=(c['delta']+a)%A;c['D_square']=max(1+(c['delta']+a-r-1)%A for r in Q);c['single_phase_geometry_threshold']=(c['D_square']+c['diameter']+1)//2
        c['last_physical_start']=c['A']*c['u']+c['delta']+a;c['first_physical_start']=c['A']*c['l']+c['delta']+a
    for c in out:measures(c)
    D=max(min(1+(c['effective_start_phase']-r-1)%A+c['diameter'] for c in out) for r in Q)
    # Common horizon sufficient for every selected phase's first aligned witness.
    lo=max(2,(D+1)//2,P.R.ceildiv(0,1));h=max(c['first_physical_start']-A for c in out);q=isqrt(max(0,h));lo=max(lo,q+int(q*q<h));hi=isqrt(min(c['last_physical_start'] for c in out)-1)
    return dict(schema='PG5_CARRY_AWARE_PHASE',A=A,cyclic=cyc,certificates=out,square_residue_count=len(Q),joint_square_displacement_plus_diameter=D,joint_geometry_threshold=(D+1)//2,best_single_geometry_threshold=min(c['single_phase_geometry_threshold'] for c in out),common_placement_interval=[lo,hi],destination_label_queries=0,ops=dict(stats),source_bank_work=dict(P.WORK),negative_control=dict(A=10,S=[1,9],j=4,j_next=5,live_original=[41,59],wrapped_composites=[49,51]))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--out',type=Path,required=True);a=p.parse_args();r=produce();R.dump(a.out,r);print({k:r[k] for k in ['square_residue_count','joint_geometry_threshold','best_single_geometry_threshold','common_placement_interval']},'cyclic',r['cyclic']['cyclic_diameter'],bool(r['cyclic']['fresh_proof']))
