"""Head-coset quotient intersections; no target-address generation in forecast."""
from bisect import bisect_right
from collections import Counter
from math import isqrt
from invariants import generate, factor_ref

def predict(B,N,head):
    L,U=N*N+1,N*N+2*N
    H=sorted(p for p in B if p<=head);P=sorted(p for p in B if head<p<=N)
    W=1;R=[0]
    # Seed width-one coset represents all integer residues; promote by generated head sources.
    for p in H:
        R=sorted(j*W+a for j in range(p) for a in R if (j*W+a)%p);W*=p
    assert len(R)>0 and R[0]>=1
    def prefix(x):
        if x<=0:return 0
        t,r=divmod(x,W)
        return t*len(R)+bisect_right(R,r)
    supply=prefix(U)-prefix(L-1)
    moments=Counter();nodes=Counter();positive=Counter();count_ops=0
    def visit(start,D,depth):
        nonlocal count_ops
        for i in range(start,len(P)):
            p=P[i];T=D*p
            if T>U:break
            nodes[depth]+=1
            # Intersection with square-onset of every source, strongest onset is largest p.
            lo=max(L,p*p);loq=(lo+T-1)//T;hiq=U//T
            count_ops+=1
            K=prefix(hiq)-prefix(loq-1) if loq<=hiq else 0
            if not K:continue
            assert K>0
            positive[depth]+=1;moments[depth]+=K
            visit(i+1,T,depth+1)
    visit(0,1,1)
    final=sum((-1)**(j+1)*m for j,m in moments.items())
    bounds=[];partial=0
    for j in range(1,max(moments,default=0)+1):
        partial+=(-1)**(j+1)*moments[j]
        if j%2:assert partial>=final
        else:assert partial<=final
        bounds.append({'degree':j,'intersection_sum':moments[j],'composite_partial':partial,'certified_prime_lower_if_odd':max(0,supply-partial) if j%2 else None})
    # Separate post-open independent valuation stripping on the physical interval.
    fac=factor_ref(L,U,sorted(p for p in B if p<=N))
    Rref=[(L+i,f) for i,f in enumerate(fac) if all(p>head for p,e in f)]
    actual=sum(sum(e for p,e in f)>1 for n,f in Rref)
    assert len(Rref)==supply and actual==final
    assert all((r['composite_partial']>=actual if r['degree']%2 else r['composite_partial']<=actual) for r in bounds)
    return {'N':N,'head':head,'W':W,'head_supply':supply,'composite_exact_signed_overlap':final,'prime_floor':supply-final,'source_subset_intersections_evaluated':count_ops,'positive_subsets':dict(positive),'candidate_subsets_by_degree':dict(nodes),'intersection_moments':dict(moments),'bonferroni_bounds':bounds,'forecast_destination_enumerations':0,'post_open_discrepancies':0}

def run(B):return {'rows':[predict(B,N,h) for N,h in ((100,5),(1000,7),(10000,11))],'scope':'all-degree finite set identity, finite prospective quotient-intersection calculation. Subset work is charged; not a uniformly compressed producer.'}
if __name__=='__main__':
    from replay import save
    B,_=generate(100000);save('SYMBOLIC_OVERLAP.json',run(B))
