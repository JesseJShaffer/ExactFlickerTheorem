"""Test signed, shared strike phases on the original 10,000 wave. No target primes as constraints."""
import json, math
from pathlib import Path
from benchmark import BANKS, DEN, eighth
HERE=Path(__file__).resolve().parent
N=10000
L=N*N; M=L+N; U=L+2*N
PS=[p for p in range(2,math.isqrt(U//31)+1) if all(p%d for d in range(2,math.isqrt(p)+1))]
def tick(q):
    return (q**256).bit_length()-1
def run(bank,side):
    T=eighth(N**9)
    X,Y={'both':(L,U),'lower':(L,M),'upper':(M,U)}[side]
    cells=[]
    for j in range(31,61):
        lo=max(T,X//j)+1
        hi=Y//j
        w=bank(j)
        eligible=[q for q in range(lo,hi+1) if all(q%p or q<p*p for p in PS if p<=47)]
        cells.append((j,w,tick(lo),tick(hi)+1,eligible))
    baseline=sum(w*b*len(e) for j,w,a,b,e in cells if w>0)
    separate=shared=anchored=0
    counts=[]
    for p in (53,59,61,67,71,73,79,83,89,97):
        pooled=[0]*p;indiv=0
        for j,w,lo,hi,eligible in cells:
            if w<=0: continue
            cw=[0]*p
            for q in eligible:
                if q>=p*p and all(q%v or q<v*v for v in PS if 47<v<p):
                    cw[q%p]+=w*hi
            indiv+=min(cw)
            pooled=[a+b for a,b in zip(pooled,cw)]
        separate+=indiv;shared+=min(pooled);anchored+=pooled[0]
        counts.append([p,indiv,min(pooled),pooled[0]])
    assert separate<=shared<=anchored
    fine=second=reflo=refhi=0
    for j,w,lo,hi,eligible in cells:
        surv=[q for q in eligible if all(q%p or q<p*p for p in PS if 47<p<=97)]
        # Computed as clock intersections. Occupancy is used separately to validate.
        singles=pairs=triples=quads=actual=0
        for q in surv:
            hits=sum(q%p==0 for p in PS if 97<p and p*p<=q)
            singles+=hits; pairs+=math.comb(hits,2);triples+=math.comb(hits,3);quads+=math.comb(hits,4)
            if hits==0:
                actual+=1
                v=tick(q)
                reflo+=w*(v if w>=0 else v+1);refhi+=w*(v+1 if w>=0 else v)
        l1=max(0,len(surv)-singles)
        u2=min(len(surv),len(surv)-singles+pairs)
        l3=max(l1,len(surv)-singles+pairs-triples)
        u4=min(u2,len(surv)-singles+pairs-triples+quads)
        assert l1<=l3<=actual<=u4<=u2 and u4==l3
        second+=w*(hi*u2 if w>=0 else lo*l1)
        fine+=w*(hi*u4 if w>=0 else lo*l3)
    assert refhi<=fine<=second<=baseline-anchored
    return {'cell47_upper':baseline,'independent_unknown_phases_upper':baseline-separate,
            'shared_unknown_phase_upper':baseline-shared,'true_phase_upper':baseline-anchored,
            'per_owner_debits':[{'p':p,'independent_phase':a,'shared_phase':b,'original_phase':c} for p,a,b,c in counts],
            'upper_through_two_lower_through_one':second,'upper_through_four_lower_through_three':fine,
            'actual':[reflo,refhi]}
if __name__=='__main__':
    out={'units':'log(2)/(256*20) per tick. Divide by 20 for the previous wave receipt units.',
         'N':N,'j':[31,60],'beta':'9/8','results':{g:{s:run(bank,s) for s in ('both','lower','upper')}
              for g,bank in BANKS.items()}}
    assert out['results']['canonical_30']['both']['cell47_upper']==2824725*20
    (HERE/'wall.json').write_text(json.dumps(out,indent=2)+'\n')
