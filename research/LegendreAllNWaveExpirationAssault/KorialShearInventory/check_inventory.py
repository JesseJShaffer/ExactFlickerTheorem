"""Independent odd endpoint, full prime signatures and transposed pair costs."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
PARENT=HERE.parent/"SharedPairPressure"
sys.path.insert(0,str(PARENT))
from paired_pressure import record_rows, pulse, second, frozen


def ppm(v,den):
    return (v*1000000)//den


def endpoint(n,data,tally):
    b,s,z,T,cols,early,h,twin,bank,by_owner,by_slot,credit=data
    lo=n*n
    hi=lo+2*n
    head=bytearray(2*n+1)
    for r in frozen(b):
        for a in range(lo//r+1,hi//r+1):
            head[a*r-lo]=1
    D=[p for p in bank if b<p<=z]
    H=[q for q in bank if q>z]
    edges={p:{} for p in D}
    trans=defaultdict(list)
    raw=bad=missing=total=0
    example=None
    # #163. Carry the upper endpoint down q, then p. Test every cell once.
    for q in H:
        v,r=divmod(hi,q)
        for p in D:
            d=p*q
            m=v//p
            a=max(0,m-(1-m%2))
            i=d*a-lo
            admissible=i>0
            shifted=((lo+d)%(2*d)+2*n>=2*d)
            assert admissible==shifted
            naive=lo%(2*d)>2*d-2*n
            bad+=naive!=admissible
            if not admissible:
                continue
            assert d>n and a%2 and i<=2*n
            assert hi==lo+i+r+q*(v%p)+(m-a)*d
            raw+=1
            if head[i]:
                missing+=1
                continue
            edges[p][q]=i
            trans[q].append(p)
            total+=1
            if n==80 and p==11 and q==19:
                example=dict(n=n,p=p,q=q,composite_shear=d,quotient=a,
                    x=lo+i,wave_slot=list(divmod(lo+i,30)),offset=i,upper_residue=r,
                    lifted=v%p,endpoint_loss=hi-lo-i,uncorrected_phase=naive)
    assert total+missing==raw
    assert total==sum(len(v) for v in trans.values())
    tally.update(mixed_endpoint_carry=raw,mixed_address_exact=total,
                 crossed_unique_on_clip=total,phase_check=len(D)*len(H))
    if n==80:
        assert example["x"]==6479 and example["quotient"]==31
    return D,H,edges,trans,dict(cells=len(D)*len(H),odd=raw,blocked=missing,edges=total,
        phase_mismatches=bad,example=example)


def signatures(n,data,D,H,edges,tally):
    b,s,z,T,cols,early,h,twin,bank,by_owner,by_slot,credit=data
    lo=n*n
    ans={}
    K=prod(H) if n<=2310 else None
    for p in D:
        support={}
        U=[]
        Z=O=B=0
        for i in by_owner.get(p,()):
            x=lo+i
            u=x//p
            assert x==p*u and u>n
            U.append(u)
            high=[q for q in by_slot[i] if q>z]
            assert len(high)==h[i]<=2
            for q in high:
                assert q not in support and pulse(q,u)
                support[q]=i
            if not high:
                Z+=1
            elif len(high)==1:
                O+=1
            else:
                q,r=high
                assert p<q<r and u==q*r
                assert x//(p*q)==r and x//(p*r)==q
                B+=1
        if K is not None:
            product=prod(U)
            assert {q for q in H if pulse(q,product) and pulse(q,K)}==set(support)
            assert B==sum(pulse(u,K) for u in U)
            tally['small_literal_products']+=1
        assert support==edges[p]
        M=len(U)
        J=len(support)
        assert M==Z+O+B and J==O+2*B and M-J==Z-B
        ans[p]=(M,J,Z,B)
    tally.update(upper_inventory_charge=len(D),upper_product_support=len(D))
    return ans


def short_pairs(n,data,D,tally):
    b,s,z,T,cols,early,h,twin,bank,by_owner,by_slot,credit=data
    lo=n*n
    hi=lo+2*n
    stats=Counter()
    for p,a in combinations((p for p in D if p<=s),2):
        d=p*a
        assert d<n
        k=hi//d-lo//d
        assert k>=2 and k in (2*n//d,2*n//d+1)
        stats['pairs']+=1
        stats['raw']+=k
        seen=[]
        for u in range(lo//d+1,hi//d+1):
            if not u%2:
                continue
            stats['odd']+=1
            i=d*u-lo
            if i not in by_slot:
                continue
            assert p in early[i] and a in early[i] and h[i]<=1
            stats['neutral' if h[i] else 'positive']+=1
            seen.append(i)
        stats['empty']+=not seen
        stats['positive_empty']+=all(h[i] for i in seen)
    assert sum(len(v)*(len(v)-1)//2 for v in early.values())==stats['neutral']+stats['positive']
    tally['two_lower_sign']+=stats['positive']+stats['neutral']
    return dict(stats)


def lag_scan(n,data,H,tally):
    b,s,z,T,cols,early,h,twin,bank,by_owner,by_slot,credit=data
    read=0
    boundary=None
    hist=Counter()
    diag=0
    for q in H:
        hits=by_owner.get(q,())
        diag+=q*len(hits)
        for i,j in combinations(hits,2):
            k,r=divmod(j-i,2*q)
            assert r==0 and 0<k<=b and q*k<n
            assert all(p not in by_slot[j] or p==q for p in by_slot[i])
            x,y=n*n+i,n*n+j
            # Every common cofactor factor divides 2k. Read those signatures directly.
            assert y//q==x//q+2*k and not pulse(2,x//q)
            assert all(not pulse(d,x//q) for d in range(2,k+1) if pulse(d,k))
            if k==b and boundary is None:
                boundary=dict(q=q,x=x,y=y,u=x//q,v=y//q,k=k)
            hist[k]+=2*q
            read+=2
    assert sum(hist.values())==sum(q*second(len(by_owner.get(q,()))) for q in H)
    tally.update(high_excludes_shared=read,upper_lag_coprime=read)
    return dict(boundary=boundary,ordered=read,diagonal=diag,price=sum(hist.values()),max_k=max(hist,default=0),
                k_eq_b=hist[b],lag_cost=dict(sorted(hist.items())))


def band(ps,table,trans,A):
    L=sum((Q(1,p) for p in ps),Q(0))
    if not L:
        return dict(on=0,off=0,row=0,col=0,vector=0,exact=0,Z=0,B=0,cross=0)
    M={p:table[p][0] for p in ps}
    J={p:table[p][1] for p in ps}
    Z={p:table[p][2] for p in ps}
    B={p:table[p][3] for p in ps}
    C={p:M[p]-J[p] for p in ps}
    def mean(v):
        return Q(sum(v.values())**2,L)
    def gram(v):
        return sum(p*x*x for p,x in v.items())
    def var(v):
        return gram(v)-mean(v)
    vm,vh,vc=map(var,[M,J,C])
    assert 0<=vc<=2*(vm+vh)
    price=sum(p*second(C[p]) for p in ps)
    unsigned=sum(p*second(Z[p]+B[p]) for p in ps)
    cross=4*sum(p*Z[p]*B[p] for p in ps)
    assert gram({p:Z[p]+B[p] for p in ps})-gram(C)==cross
    raw=sum(p*second(M[p]) for p in ps)
    refund=sum(p*c*(c-1) for p,c in C.items() if c<0)
    # Linearize each edge of the exact ordered pair cost, in units of 1/5.
    delta={p:8*A-5*p*(2*M[p]-J[p]-1) for p in ps}
    sums=[sum(delta.get(p,0) for p in points) for points in trans.values()]
    base=5*raw-8*A*sum(J.values())
    row=base+sum(max(0,d)*J[p] for p,d in delta.items())
    col=base+sum(max(0,k) for k in sums)
    assert sum(sums)==sum(d*J[p] for p,d in delta.items())
    assert col<=row and base+sum(sums)==5*(price+refund)<=col
    vector=mean(C)+2*(vm+vh)
    assert price<=gram(C)<=vector
    # A column-only majorant after erasing all row identities.
    deg=Counter(sum(p in M for p in v) for v in trans.values())
    ferrers=sum(p*sum(k for d,k in deg.items() if d>=j)**2
                for j,p in enumerate(sorted(ps,reverse=True),1))
    assert ferrers>=gram(J)
    a2=A*A
    return dict(keys=len(ps),M=sum(M.values()),H=sum(J.values()),Z=sum(Z.values()),B=sum(B.values()),
        on=price,off=unsigned,raw=raw,exact=5*price,row=row,col=col,vector=(5*vector).__ceil__(),
        cross=cross,negative_refund=refund,lower_centroid_ppm=ppm(mean(C),a2),
        variance_ppm={k:ppm(var(v),a2) for k,v in zip("MHZTC",[M,J,Z,B,C])},
        fixed_ppm=ppm(gram(C)-Q(6*A,5)*sum(C.values())+Q(9*A*A,25)*L,a2),
        h2=gram(J),erased_h2=ferrers,pooled_loss=col-base,separate_loss=row-base)
