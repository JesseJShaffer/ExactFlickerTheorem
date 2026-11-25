#!/usr/bin/env python3
"""v19: exact interval products, conditional phase potentials, and signed CRT residuals.
No target-column success data used in the certificate; optional direct audit afterward.
"""
import argparse,csv,math
from collections import Counter
from pathlib import Path
import numpy as np
from energy import setup,split,ap,add,union_add,masked,moments,cross
from native_v07_reference import wave_horizon_primes
HERE=Path(__file__).parent
SCALE=10**9

def prod_bounds(ps,k):
    l=u=SCALE
    for p in ps:
        p=int(p);l=l*(p-k)//p;u=(u*(p-k)+p-1)//p
    return l,u

def pair_bounds(ps,span):
    d=prod_bounds(ps,1);l,u=prod_bounds(ps,2)
    lo=np.full(span+1,l,dtype=np.int64);hi=np.full(span+1,u,dtype=np.int64)
    for p in ps:
        p=int(p)
        lo[p::p]=lo[p::p]*(p-1)//(p-2)
        hi[p::p]=(hi[p::p]*(p-1)+p-3)//(p-2)
    lo[0],hi[0]=d
    return d,lo,hi

def potentials(F,ps,p):
    """Scaled interval bounds on sum of tail clearance probabilities and pair probabilities,
    conditional on a single next source phase u. All sums nonnegative."""
    n=len(F);span=int(F[-1]-F[0]);d,lo,hi=pair_bounds(ps,span)
    # int64 row and total sums must be safe; use smaller tiles / Python integers if extending.
    assert n*n*int(max(hi))<2**63
    bins=F%p;h=np.bincount(bins,minlength=p);R=[]
    for table in (lo,hi):
        rows=np.zeros(p,dtype=np.int64);inner=np.zeros(p,dtype=np.int64)
        for a,u in zip(F,bins):
            w=table[np.abs(F-a)];rows[u]+=w.sum();inner[u]+=w[bins==u].sum()
        total=int(rows.sum());B=[total-2*int(rows[u])+int(inner[u]) for u in range(p)]
        assert min(B)>=0;R.append(B)
    A=[[int(n-x)*d[k] for x in h] for k in (0,1)]
    return A,R

def energy_bounds(A,B,c):
    return [[int(B[k][u])-2*c*int(A[1-k][u])+SCALE*c*c for u in range(len(A[0]))] for k in (0,1)]

def weighted_interval(weights,coeff):
    lo,hi=weights
    return (sum(x*(a if x>=0 else b) for x,a,b in zip(coeff,lo,hi)),sum(x*(b if x>=0 else a) for x,a,b in zip(coeff,lo,hi)))

def reference(F,ps,e,h,J):
    p=int(ps[0]);tail=ps[1:];A,B=potentials(F,tail,p)
    # Choose integer reference center from the complete period first moment,
    # without seeing any target column or late event.
    c=max(1,(sum(A[0])+sum(A[1])+p*SCALE)//(2*p*SCALE))
    W=energy_bounds(A,B,c)
    counts=[0]*p
    for u in range(p):
        t=((u-e)*pow(h,-1,p))%p
        counts[u]=0 if t>=J else 1+(J-1-t)//p
    coeff=[p*x-J for x in counts]
    elo,ehi=weighted_interval(W,coeff)
    # uniform bound over the unknown starting phase of this external clock
    s=J%p
    range_hi=max(W[1])-min(W[0]);osc=s*(p-s)*range_hi
    assert -osc<=elo<=ehi<=osc
    # Actual orbit order u = h*j mod p. All possible remainder arcs,
    # not all target lags. Cyclic prefix sums compute the sharp one-stage
    # envelope with the given interval weights in O(p).
    if s:
        lw=[W[0][(h*j)%p] for j in range(p)]
        uw=[W[1][(h*j)%p] for j in range(p)]
        sl,su=sum(lw),sum(uw)
        cl=[0];cu=[0]
        for x,y in zip(lw+lw,uw+uw):cl.append(cl[-1]+x);cu.append(cu[-1]+y)
        cyhi=max((p-s)*(cu[i+s]-cu[i])-s*(sl-(cl[i+s]-cl[i])) for i in range(p))
        cylo=min((p-s)*(cl[i+s]-cl[i])-s*(su-(cu[i+s]-cu[i])) for i in range(p))
        cyhi=min(cyhi,osc);cylo=max(cylo,-osc)
    else:cyhi=cylo=0
    assert cylo<=elo<=ehi<=cyhi
    # signed prefix correction cancels full cycles; interval numerator scale*p
    den=p*SCALE
    main=(J*sum(W[0]),J*sum(W[1]))
    conditioned=(p*sum(cu*w for cu,w in zip(counts,W[0])),p*sum(cu*w for cu,w in zip(counts,W[1])))
    # These are exact interval enclosures for conditional complete-tail reference.
    return dict(p=p,center=c,den=den,main_lo=main[0],main_hi=main[1],prefix_error_lo=elo,prefix_error_hi=ehi,prefix_osc_hi=osc,prefix_cyclic_lo=cylo,prefix_cyclic_hi=cyhi,conditioned_lo=conditioned[0],conditioned_hi=conditioned[1],reference_mean_lo=sum(A[0]),reference_mean_hi=sum(A[1]),reference_B_lo=sum(B[0]),reference_B_hi=sum(B[1]))

def clock_ledgers(F,ps,products,e,h,J,cut):
    dense=[Counter() for _ in F];tail=[[] for _ in F];late=Counter()
    for p0 in ps:
        p=int(p0);rr=((F-e)*pow(h,-1,p))%p
        for i in np.flatnonzero(rr<J):
            a=ap(int(rr[i]),p,0,J-1)
            if p<=cut:union_add(dense[i],a)
            else:tail[i].append(a)
    early=Counter()
    for d,ts in zip(dense,tail):
        add(early,d)
        # G0.4 disjointness: after dense clearance no two tail sources
        # can be active at the same physical address. No square cutoff dropped.
        for a in ts:add(early,masked(a,d))
    for x in products:
        delta=x+F-e
        for i in np.flatnonzero((delta>=0)&(delta%h==0)&(delta//h<J)):
            t=int(delta[i]//h);late[(t,1,t)]+=1
    return early,late

def calc(row,P,cond,audit):
    E,J,Q,z,hi,products=setup(row,P);out=[]
    # same exact G0.4 frontier as v18
    for k in range(len(P)-1):
        if int(P[k])**2*int(P[k+1])>hi:
            cut=int(P[k-1]);break
    for r in range(min(cond,J)):
        e=E+420*r;h=420*cond;j=1+(J-1-r)//cond
        F=Q.copy()
        for p0 in P[P<z]:
            p=int(p0)
            if h%p==0:F=F[(e-F)%p!=0]
        ps=[int(p) for p in P[P<z] if h%int(p)]
        n=len(F);ref=reference(F,ps,e,h,j);c=ref['center'];den=ref['den']
        L,H=clock_ledgers(F,ps,products,e,h,j,cut)
        R=Counter({(0,1,j-1):n});add(R,L,-1)
        A,B,V,_=moments(R,j)
        # Work with AP sums/cross terms, not target columns. H is late loss count.
        H1,H2,_,_=moments(H,j);RH=cross(R,H)
        early_energy=B-2*c*A+j*c*c
        late_delta=H2-2*RH+2*c*H1
        final_energy=early_energy+late_delta
        A2=A-H1;B2=B-2*RH+H2
        assert final_energy==B2-2*c*A2+j*c*c and final_energy>=0
        # tail boundary is signed exact CRT energy less conditional periodic reference.
        tail_lo=den*early_energy-ref['conditioned_hi'];tail_hi=den*early_energy-ref['conditioned_lo']
        # Valid but independently rounded interval sum; not assumed small.
        budget_hi=ref['main_hi']+ref['prefix_error_hi']+tail_hi+den*late_delta
        # A stronger prefix envelope independent of external starting phase.
        budget_osc=ref['main_hi']+ref['prefix_osc_hi']+tail_hi+den*late_delta
        budget_cyclic=ref['main_hi']+ref['prefix_cyclic_hi']+tail_hi+den*late_delta
        assert den*final_energy<=budget_hi<=budget_cyclic<=budget_osc
        centered_floor=max(0,n-(j*n-A2+math.isqrt((j-1)*(j*B2-A2*A2)))//j)
        # exact integer floor from rational energy upper bound (floor sqrt)
        floor=max(0,c-math.isqrt(budget_hi//den))
        rec=dict(N=row['N'],phase=row['phase'],subframe=row['subframe'],E0=E,lags=J,residue=r,child_lags=j,bank=n,cut=cut,catalog=len(products),**ref,early_A=A,early_B=B,late_H1=H1,late_H2=H2,early_late_cross=RH,early_energy=early_energy,late_delta=late_delta,tail_error_lo=tail_lo,tail_error_hi=tail_hi,final_energy=final_energy,budget_hi=budget_hi,budget_osc_hi=budget_osc,budget_cyclic_hi=budget_cyclic,periodic_only_pass=ref['main_hi']<den*c*c,reference_floor=floor,centered_floor=centered_floor,actual_min='')
        if audit:
            vals=[]
            for t in range(j):
                x=e+h*t-F;ok=np.ones(n,bool)
                for p0 in P[P<=math.isqrt(int(x.max()))]:ok&=x%int(p0)!=0
                vals.append(int(ok.sum()))
            assert sum(vals)==A2 and sum(x*x for x in vals)==B2
            assert min(vals)>=max(floor,centered_floor);rec['actual_min']=min(vals)
        out.append(rec)
    return out

def main():
    a=argparse.ArgumentParser();a.add_argument('--N',nargs='+',type=int,default=[9,10,11,12,13]);a.add_argument('--depth',type=int,default=1);a.add_argument('--audit',action='store_true');a.add_argument('--out',type=Path,default=HERE/'clearance.csv');args=a.parse_args()
    src=list(csv.DictReader((HERE/'v15_cells.csv').open()));out=[]
    for N in args.N:
        P=np.asarray(wave_horizon_primes(2*math.isqrt(3*math.factorial(N)//2)+100),np.int64)
        row=min([r for r in src if int(r['N'])==N],key=lambda r:int(r['portfolio']))
        for d in range(args.depth+1):
            rr=[];_,_,Q0,*_=setup(row,P)
            for ch in split(row,d):
                _,_,Q,*_=setup(ch,P);assert np.all(np.isin(Q0,Q))
                rec=calc(ch,P,11 if int(row['lags'])>=33 else 1,args.audit)
                for x in rec:x['depth']=d
                rr+=rec
            out+=rr
            print(N,d,'reference',min(x['reference_floor'] for x in rr),'centered',min(x['centered_floor'] for x in rr),'periodic pass',sum(x['periodic_only_pass'] for x in rr),'/',len(rr),'actual',min(x['actual_min'] for x in rr),flush=True)
            with args.out.open('w',newline='') as f:w=csv.DictWriter(f,fieldnames=list(out[0]));w.writeheader();w.writerows(out)
if __name__=='__main__':main()
