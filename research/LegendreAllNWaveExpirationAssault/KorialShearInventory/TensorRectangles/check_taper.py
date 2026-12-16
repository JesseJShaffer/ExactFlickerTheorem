"""Diagnostic only. The row weights are the overlap lengths of contained translates."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
from check_rectangles import V, load, frozen

HERE=Path(__file__).resolve().parent


def bounded(counts,a0,a1,d0,d1,tally):
    A,L,U,H,C,P=counts
    readings=[((V-a)*(V-d)*A,(V-d)*(V*L-a*A),(V-a)*(V*U-d*A),
               H*V*V-a*V*U-d*V*L+a*d*A) for a in (a0,a1) for d in (d0,d1)]
    assert all(B-F-R+X==(P-C)*V*V and 256*B>=33*A*V*V for B,F,R,X in readings)
    lo=sum(max(0,min(c),-max(c)) for c in list(zip(*readings))[1:])
    hi=sum(max(map(abs,c)) for c in list(zip(*readings))[1:])
    unit=V*V*A
    for m,w in ((33,256),(1,8)):
        assert w*hi<m*unit or m*unit<=w*lo
        assert w*hi>=m*unit or P>0
    tally["tensor_mean_account_weighted"]+=1
    return [lo,hi,unit,P]


def scan(r,tally):
    n=r["n"]
    b,z,_,rows,_,_,_=load(n,tally)
    primes=frozen(n)
    lower=[p for p in primes if b<p<=z]
    upper=[p for p in primes if z<p]
    a=sum(V//p for p in lower)
    d=sum(V//q for q in upper)
    result={"n":n}
    modes=("physical","delete","even")
    lengths=(1,n//8,n//2,n)
    for mode in modes:
        ans=[]
        src=[(i,k,len(ps)-k,c,int(v==1)) for i,(ps,k,g,c,v) in rows.items()
             if mode=="physical" or (v>1 if mode=="delete" else v%2==0)]
        for t in lengths:
            A=L=U=H=C=P=0
            for i,k,h,c,e in src:
                w=min(i,t,2*n+1-i)
                assert w==min(i-1,t-1)-max(0,i-(2*n+1-t))+1
                A+=w; L+=w*k; U+=w*h; H+=w*k*h; C+=w*c; P+=w*e
            assert A+C-L-U+H==P
            ans.append(bounded((A,L,U,H,C,P),a,a+len(lower),d,d+len(upper),tally))
        assert ans[0][:2]==r[mode]["debit"]
        result[mode]=ans
    return result


def profile(rows,mode,i):
    data=[(r["n"],r[mode][i],r[mode][0]) for r in rows]
    w,n=max((Q(v[1],v[2]),n) for n,v,_ in data)
    return dict(worst_n=n,ceiling_ppb=(10**9*w).__ceil__(),
                improves=sum(v[1]*o[2]<o[0]*v[2] for n,v,o in data),
                misses=[n for n,(l,h,u,p),o in data if 256*h>=33*u] if mode=="physical" else [],
                below33=sum(256*h<33*u for n,(l,h,u,p),o in data),
                below8=sum(8*h<u for n,(l,h,u,p),o in data))


if __name__=="__main__":
    assert __debug__
    initial=(HERE/"receipt_intercept.json").read_bytes()
    assert sha256(initial).hexdigest()=="0fe44031a0676419f124601140b78156a8c70612d819e0267abbabe40e8be5d8"
    tally=Counter()
    rows=[scan(r,tally) for r in json.loads(initial)["rows"]]
    stats={m:[profile(rows,m,i) for i in range(4)] for m in ("physical","delete","even")}
    print(json.dumps(dict(native_operator_receipts=tally,summary=stats,all_checks_ok=True,
                          rows=rows,unit=V),sort_keys=True,separators=(",",":")))
