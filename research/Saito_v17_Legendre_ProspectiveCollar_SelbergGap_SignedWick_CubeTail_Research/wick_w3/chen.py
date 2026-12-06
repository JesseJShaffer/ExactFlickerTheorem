"""Exact semiprime upper certificates from quotient wheels and finite Selberg squares."""
from fractions import Fraction as F
from functools import cache
from math import isqrt, gcd, lcm, prod
from forecast import execute, SHAPES, ROOT, dump
from ladder import cbrt

@cache
def factors(x):
    f=[];d=2
    while d*d<=x:
        if x%d==0:
            f.append(d);x//=d
            if x%d==0:return None
        d+=1
    if x>1:f.append(x)
    return tuple(f)

def dots(gram):
    # Exact Gauss-Jordan minimization of a positive-semidefinite Gram
    # on lambda[0]=1. Its normal equations are consistent even if singular.
    A=[list(map(F,row[1:]))+[-F(row[0])] for row in gram[1:]]
    m=len(A);rank=0;piv=[]
    for j in range(m):
        pivot=next((r for r in range(rank,m) if A[r][j]),None)
        if pivot is None:continue
        A[rank],A[pivot]=A[pivot],A[rank]
        inv=1/A[rank][j]
        A[rank]=[v*inv for v in A[rank]]
        for r in range(m):
            if r!=rank and A[r][j]:
                coeff=A[r][j];A[r]=[a-coeff*b for a,b in zip(A[r],A[rank])]
        piv.append(j);rank+=1
    assert all(not any(row) for row in A[rank:])
    lam=[F(1)]+[F(0)]*m
    for i,j in enumerate(piv):lam[j+1]=A[i][-1]
    assert all(sum(v*t for v,t in zip(row,lam))==0 for row in gram[1:])
    upper=sum(v*t for v,t in zip(gram[0],lam))
    assert upper>=0
    return upper,lam

def case(n):
    q=2*n;L=n*n;U=L+q
    def raw(d):
        assert 1<=d<=q
        a=L//d+1;b=U//d;c=b-a+1
        u=d*a-L
        s1=c*u+d*c*(c-1)//2
        s2=c*u*u+u*d*c*(c-1)+d*d*c*(c-1)*(2*c-1)//6
        l=max(0,min(b,(L+n)//d)-a+1)
        return [c,(l*(2*u+d*(l-1))+(c-l)*q-s1)*n,q*s1-s2]
    raw=cache(raw)
    ladder,heads=execute(n,1,q,q,trace=True)
    start=cbrt(U)+1
    caps={};certs=[]
    for p,*_ in heads:
        if p<=start or p>n:continue
        y=q//p
        best=raw(p)[:]
        win=[(1,[1],["1"])]*3
        for v in range(1,y+1):
            ps=factors(v)
            if ps is None:continue
            terms=[(1,1)]
            for r in ps:terms+=[(r*t,-s) for t,s in terms]
            E=[t for t in range(1,isqrt(y//v)+1) if factors(t) is not None and gcd(t,v)==1]
            G=[[[sum(s*raw(p*lcm(t,b)*u)[k] for u,s in terms) for b in E] for t in E] for k in range(3)]
            for k,A in enumerate(G):
                val,lam=dots(A)
                unit=n if k==1 else 1
                bound=int(val//unit)*unit
                if bound<best[k]:
                    best[k]=bound;win[k]=(v,E,[str(t) for t in lam])
        caps[p]=best;certs.append([p,best,win])
    stages=[]
    cap=[sum(a[k] for a in caps.values()) for k in range(3)]
    # When z moves past a prime p, that smaller-factor slice leaves the tail.
    for i,(p,*values) in enumerate(heads):
        if p in caps:
            cap=[a-b for a,b in zip(cap,caps[p])]
        hi=heads[i+1][0]-1 if i+1<len(heads) else q
        left=max(start,p)
        if hi<left:continue
        stage=[]
        for k,v in enumerate(values):
            if left>ladder["shapes"][k]["z"]:
                stage.append(None);continue
            stage.append([v,cap[k],v-cap[k],str(F(v,cap[k])) if cap[k] else "+inf"])
        if any(a is not None for a in stage):
            stages.append([left,hi,stage])
    summary=[]
    for k,name in enumerate(SHAPES):
        active=[(a,b,rows[k]) for a,b,rows in stages if rows[k] is not None]
        maxdiff=max(active,key=lambda e:e[2][2])
        maxrat=max(active,key=lambda e:(e[2][1]==0,F(e[2][0],e[2][1] or 1)))
        summary.append(dict(shape=name,best_gap=maxdiff,best_ratio=maxrat))
    return dict(N=n,Q=q,window_lower=start,target_label_queries=0,quotient_witnesses=certs,
                prefix_intervals=stages,summary=summary)

if __name__=="__main__":
    dump(ROOT/'receipts/wick_chen.json',dict(evidence_class='CERTIFIED_FINITE',
        family='all squarefree quotient wheels v<=Q/p with optimized finite Gram on squarefree e<=isqrt(Q/(pv)), exact integer lattice rounding',
        alpha='For all 1/2<=alpha<=1 the residual prime lower is L-alpha*U-(1-alpha)*U=L-U since each surviving P2 has exactly one small prime.',
        rows=[case(1<<e) for e in range(6,16)]))
