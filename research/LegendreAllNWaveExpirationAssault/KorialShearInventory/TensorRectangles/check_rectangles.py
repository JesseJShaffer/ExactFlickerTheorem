"""Project the native two-label depth-band tensor along both reciprocal directions."""
from collections import Counter, defaultdict
from itertools import combinations
import json
from math import prod
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"BilateralRotorProbe"))
from fold import load,pulse
from replay import frozen

V=1<<96


def dense(n,lo,hi,carrier,edges,tally):
    # Independent signed reading using #051 directly on the retained offset set.
    g={p:tuple(p*pulse(p,30*t+r)-1 for t,r in carrier) for p in lo+hi}
    X={(p,q):sum(a*b for a,b in zip(g[p],g[q])) for p in lo for q in hi}
    a,b=prod(lo),prod(hi)
    norm=sum((a//p)**2 for p in lo)*sum((b//q)**2 for q in hi)
    squares=0
    for p,s in combinations(lo,2):
        for q,t in combinations(hi,2):
            x=X[p,q]-X[s,q]-X[p,t]+X[s,t]
            assert x==(p*q*((p,q) in edges)-s*q*((s,q) in edges)
                       -p*t*((p,t) in edges)+s*t*((s,t) in edges))
            squares+=(x*(a//(p*s))*(b//(q*t)))**2
    tally["multiStrandBurauTensor"]+=len(X)*len(carrier)
    tally["direct_rectangles"]+=len(lo)*(len(lo)-1)*len(hi)*(len(hi)-1)//4
    return squares,norm


def losses(lo,hi,edges):
    J=defaultdict(list)
    K=defaultdict(list)
    for p,q in edges:
        J[p].append(q)
        K[q].append(p)
    d=max(map(len,J.values()),default=0)
    e=max(map(len,K.values()),default=0)
    ab=[]
    for offset in (0,1):
        a={p:V//p+offset for p in lo}
        b={q:V//q+offset for q in hi}
        A=sum(v*v for v in a.values())
        B=sum(v*v for v in b.values())
        L=sum(sum(b[q] for q in row)**2 for row in J.values())
        R=sum(sum(a[p] for p in col)**2 for col in K.values())
        S=sum(a[p]*b[q] for p,q in edges)**2
        ab.append((A,B,L,R,S))
    low,high=ab
    def upper(x,y):
        return (V*x+y-1)//y
    l=V*low[2]//high[1]+V*low[3]//high[0]-upper(high[4],low[0]*low[1])
    h=upper(high[2],low[1])+upper(high[3],low[0])-V*low[4]//(high[0]*high[1])
    l,h=max(0,l),min(h,len(edges)*V,2*d*e*V)
    assert l<=h and h-l<V//10**12
    return l,h,d,e


def score(n,lo,hi,rows,mixed,mode,tally):
    I=[i for i,(_,_,_,_,d) in rows.items()
       if mode=="physical" or (d>1 if mode=="delete" else d%2==0)]
    keep=set(I)
    edges={(p,q) for i,p,q in mixed if i in keep}
    H=len(edges)
    A=len(I)
    C=sum(rows[i][3] for i in I)
    U=sum(len(rows[i][0]) for i in I)
    P=sum(rows[i][4]==1 for i in I)
    raw=A+C-U
    assert P==raw+H
    l,h,d,e=losses(lo,hi,edges)
    if n<=120 or n==210:
        squares,norm=dense(n,lo,hi,[divmod(n*n+i,30) for i in I],edges,tally)
        assert l*norm<=(H*norm-squares)*V<=h*norm
    floor=raw+H-h//V
    assert raw<=floor<=P and (mode=="physical" or floor<=0)
    return dict(A=A,C=C,U=U,H=H,P=P,raw=raw,loss=[l,h],row=d,column=e,floor=floor)


def trial(n,tally):
    b,z,T,rows,pairs,mixed,stats=load(n,tally)
    labels=frozen(n)
    lo=[p for p in labels if b<p<=z]
    hi=[p for p in labels if z<p]
    answers={k:score(n,lo,hi,rows,mixed,k,tally) for k in ("physical","delete","even")}
    for name in ("U","C","H","row","column","loss"):
        assert answers["physical"][name]==answers["delete"][name]
    assert T["P"]==answers["physical"]["P"]
    tally["physical_shells"]+=1
    return dict(n=n,b=b,z=z,lower=len(lo),upper=len(hi),**answers)


if __name__=="__main__":
    assert __debug__
    tally=Counter()
    ns=[*range(64,320),510,1024,2310,10000,30030,100003,510510]
    answers=[trial(n,tally) for n in ns]
    print(json.dumps(dict(all_checks_ok=True,native_operator_receipts=tally,rows=answers,
                          unit=V),sort_keys=True,separators=(",",":")))
