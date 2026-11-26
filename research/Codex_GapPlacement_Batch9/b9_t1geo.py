"""Literal 3/2 checkpoints supplement the distinct integer-multiplier rungs."""
from b9_common import *
import b9_t1a as energy
import b9_t1crt as crt
from math import factorial

def schedule():
    base=list(energy.geometry());allrows=[];added=[]
    for N in (10,11,12,13):
        A,V,L,R=energy.shape(N,energy.DELTA)
        H=A;end=factorial(N+1);i=0
        while True:
            first=H-energy.DELTA+2 if H==end else H
            same=next((r for r in base if r[0]==N and r[3]==H and r[4]==first),None)
            allrows.append(dict(N=N,i=i,H=H,canonical_rung=same[2] if same else None))
            if same is None:added.append((N,A,i,H,first,L,R))
            if H==end or (N==13 and i==3):break
            i+=1
            if A*3**i<end*2**i:assert (A*3**i)%(2**i)==0
            H=min(end,A*3**i//2**i);assert H%2==0
    return allrows,added
def build():
    path,extra=schedule()
    return dict(path=path,frames=energy.build(extra),rational=crt.build(extra))
def audit(result):
    path,extra=schedule();assert result['path']==path
    a=energy.audit(result['frames'],extra)
    b=crt.audit(result['rational'],extra,result['frames'])
    return dict(soundness_violations=a['soundness_violations']+b['soundness_violations'],
                literal_checkpoints=len(path),additional_checkpoints=len(extra),cells=a['stride420_cells'],
                weighted_GMP_checks=b['GMP80_crosschecks'],extremizers=b['exact_extremal_candidates'])
