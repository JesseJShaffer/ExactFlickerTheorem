"""Support-bounded, optimized 1D Selberg quotient squares and one-more-prime wheels."""
from exact import *
from bisect import bisect_right
import argparse

@cache
def squarefree(limit,base=1):
    return tuple(fit(limit,base)[1].keys())

def wheelcap(s,d,ps):
    y=s.Q//d;smallprod=1;inter=[(1,1)]
    best=s.row(d)
    for i in range(len(ps)+1):
        rail=sum(sg*s.row(d*v) for v,sg in inter)
        best=min(best,rail)
        if best==0:return 0
        for p in ps[i:bisect_right(ps,y//smallprod)]:
            excluded=sum(sg*s.row(d*v*p) for v,sg in inter)
            assert 0<=excluded<=rail
            best=min(best,rail-excluded)
            if best==0:return 0
        if i==len(ps) or smallprod*ps[i]>y:break
        p=ps[i];smallprod*=p
        inter +=[(v*p,-sg) for v,sg in inter]
    return best

def det(a):
    if not a:return 1
    b=[r.copy() for r in a];prev=1
    for k in range(len(b)-1):
        v=b[k][k]
        if not v:return 0
        for i in range(k+1,len(b)):
            for j in range(k+1,len(b)):
                b[i][j]=(b[i][j]*v-b[i][k]*b[k][j])//prev
        prev=v
    return b[-1][-1]

def selbergcap(s,d):
    e=squarefree(isqrt(s.Q//d))
    # Quotient has at least r^2-1 consecutive integers. Exact PSD division below.
    if len(e)==1:return s.row(d)
    gr=[[s.row(d*lcm(x,y)) for y in e] for x in e]
    a=[r[1:] for r in gr[1:]]
    den=det(a)
    if den<=0:
        # Existing principal subspace is PSD. Extract independent columns exactly.
        ix=[]
        for j in range(1,len(e)):
            t=ix+[j]
            if det([[gr[i][k] for k in t] for i in t])>0:ix=t
        den=det([[gr[i][k] for k in ix] for i in ix])
        t=[0]+ix
        gr=[[gr[i][k] for k in t] for i in t]
    num=det(gr)
    assert den>0 and num>=0
    return num//den

def caps(n):
    s=Support(n);ps=primes(n)
    out=[0,0]
    for d in range(2,n+1):
        w=wheelcap(s,d,ps)
        if w==0: out.append(0);continue
        z=selbergcap(s,d)
        out.append(min(w,z))
    return out,s

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('n',type=int);a=p.parse_args()
    v,s=caps(a.n)
    print(a.n,len(v),sum(v),s.max_period)
