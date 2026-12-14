"""Native #169 cofactor contraction + head-coset count; disjoint owner rows."""
from math import isqrt
from bisect import bisect_right
from collections import Counter
from invariants import generate, factor_ref

def predict(B,N,head):
    L,U=N*N+1,N*N+2*N
    H=sorted(p for p in B if p<=head);P=sorted(p for p in B if head<p<=N)
    W=1;R=[0]
    for p in H:
        R=sorted(j*W+a for j in range(p) for a in R if (j*W+a)%p);W*=p
    def prefix(x):
        if x<=0:return 0
        t,r=divmod(x,W);return t*len(R)+bisect_right(R,r)
    def clipped(lo,hi,D):
        a=(lo+D-1)//D;b=hi//D
        return prefix(b)-prefix(a-1) if a<=b else 0
    supply=clipped(L,U,1);counts={};subset_checks=0;positive=0;maxdepth=0;rowchecks=0;raw=0
    for q in P:
        lo=max(q,(L+q-1)//q);hi=U//q
        base=clipped(lo,hi,1);rowchecks+=1;raw+=base
        # Every smaller prime divisor of u>=q forces a least divisor <=sqrt(u).
        cut=bisect_right(P,min(q-1,isqrt(hi)))
        if base==0:counts[q]=0;continue
        def correction(start,D,depth):
            nonlocal subset_checks,positive,maxdepth
            ans=0
            for i in range(start,cut):
                T=D*P[i]
                if T>hi:break
                k=clipped(lo,hi,T);subset_checks+=1
                if not k:continue
                positive+=1;maxdepth=max(maxdepth,depth)
                ans+=(-1 if depth%2 else 1)*k+correction(i+1,T,depth+1)
            return ans
        count=base+correction(0,1,1)
        assert 0<=count<=base
        counts[q]=count
    final=sum(counts.values())
    # Post-open independent full factorization reference, bound to actual owner rows.
    fac=factor_ref(L,U,sorted(p for p in B if p<=N));ref=Counter();sref=0;rr=0
    for n,f in zip(range(L,U+1),fac):
        if any(p<=head for p,e in f):continue
        sref+=1
        rr+=sum(p*p<=n for p,e in f)
        if sum(e for p,e in f)>1:ref[f[0][0]]+=1
    assert sref==supply and rr==raw and all(counts[q]==ref[q] for q in P) and sum(ref.values())==final
    return {'N':N,'head':head,'W':W,'head_supply':supply,'raw_source_mass':raw,'disjoint_owner_composites':final,'multiplicity_removed':raw-final,'prime_floor':supply-final,'source_rows':rowchecks,'contracted_subset_checks':subset_checks,'row_plus_subset_evaluations':rowchecks+subset_checks,'positive_subsets':positive,'max_nonempty_subset_depth':maxdepth,'owner_row_discrepancies':0,'forecast_destination_enumerations':0}

def run(B):return {'rows':[predict(B,N,h) for N,h in ((100,5),(1000,7),(10000,11),(100000,13))],'scope':'exact quotient-set owner counts with complete source horizon and clipped head coset. Work counters are row/subset interval evaluations, not total primitive operations or asymptotic bounds.'}
if __name__=='__main__':
    from replay import save
    B,_=generate(100000);save('OWNER_QUOTIENT_CONTRACTION.json',run(B))
