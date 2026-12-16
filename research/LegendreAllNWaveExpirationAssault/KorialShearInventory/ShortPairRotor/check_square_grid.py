"""Non-square divisor channels. Only the bank through b feeds the physical test."""
from collections import Counter,defaultdict
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
from check_short import MODES,load,pulse,frozen
from replay import cube_root

HERE=Path(__file__).resolve().parent


def physical(n,tally):
    lo=n*n
    hi=lo+2*n
    b=cube_root(n)
    z=cube_root(hi)
    bank=frozen(b)
    assert z<(b+1)**2
    def clear(x):
        return all(not pulse(p,x) for p in bank)
    D={}
    forbidden=set()
    for p in bank:
        for u in range(lo//p+1,hi//p+1):
            forbidden.add(p*u)
    for q in range(b+1,z+1):
        if not clear(q):
            continue
        # The square cutoff after the b stroke resolves q.
        for u in range(lo//q+1,hi//q+1):
            x=q*u
            if x in forbidden:
                continue
            e=q
            for _ in range(hi.bit_length()):
                if not pulse(e*q,x):
                    break
                e*=q
            D[x]=D.get(x,1)*e
    cells=defaultdict(int)
    diagonal=defaultdict(int)
    for d in range(z+1,n+1):
        if not clear(d):
            continue
        sq=isqrt(d)**2==d
        for u in range(lo//d+1,hi//d+1):
            if not clear(u):
                continue
            x=d*u
            assert x not in forbidden and lo<x<=hi
            cells[x]+=1
            if sq:
                diagonal[x]+=1
    out={}
    for x in range(lo+1,hi+1):
        if x in forbidden:
            continue
        a=D.get(x,1)
        assert x%a==0
        out[x]=(int(a==1),int(n<a<x),cells.get(x,0),diagonal.get(x,0))
    tally["bilateral_shear"]+=sum(cells.values())
    tally["square_divisors"]+=sum(diagonal.values())
    tally["bank_split"]+=len(out)
    return out


def replay(n,tally,case):
    # Control selection and the independent factor check happen only after the physical pass.
    data=physical(n,tally)
    rows=load(n,tally)[3] if case else None
    P=frozen(n)
    result={m:[0]*7 for m in MODES}
    if rows is not None:
        assert set(data)=={n*n+i for i in rows}
    for x,(u,r,g,s) in data.items():
        if rows is None:
            factors=[p for p in P if pulse(p,x)]
            left=x
            depth=0
            for p in factors:
                for _ in range(x.bit_length()):
                    if not pulse(p,left):
                        break
                    depth+=1
                    left//=p
            depth+=int(left>1)
        else:
            factors,_,_,_,depth=rows[x-n*n]
        edges=sum(p*q<=n for p in factors for q in factors if p<q)
        assert g==sum(p>cube_root(n*n+2*n) for p in factors)+edges+s
        assert s==sum(p*p<=n and pulse(p*p,x) for p in factors)
        assert u+r+s-g<=int(depth==1)
        for m in MODES:
            if m=="delete" and depth==1 or m=="even" and depth%2:
                continue
            for i,v in enumerate((u,r,g,s,edges,int(depth==1),1)):
                result[m][i]+=v
    for m,t in result.items():
        u,r,g,s,j,p,a=t
        assert u+r+s-g<=p
        if case:
            h=case[m]
            assert u+r==h[0]+h[5]+h[7] and g==h[1]+h[6] and j+s==h[6]
            assert u+r+s-g==p-h[8]-j
        if m!="physical":
            assert p==0
    return dict(n=n,**result)


if __name__=="__main__":
    assert __debug__
    tally=Counter()
    prior=json.loads((HERE/"receipt_bank.json").read_bytes())
    rows=[replay(n,tally,None) for n in range(1,64)]
    rows.extend(replay(r["n"],tally,r) for r in prior["rows"])
    def hit(v):
        u,r,g,s,_,_,_=v
        return (int(u>g),int(u+r>g),int(u+s>g),int(u+r+s>g))
    fails=[r["n"] for r in rows if not hit(r["physical"])[3]]
    assert fails==[7]
    passes={m:list(map(sum,zip(*(hit(r[m]) for r in rows[63:])))) for m in MODES}
    assert passes["physical"][-1]==990 and not any(passes["delete"]+passes["even"])
    pins={n:sha256((HERE/n).read_bytes()).hexdigest() for n in
          ["check_square_grid.py","check_short.py","receipt_bank.json","../../replay.py"]}
    print(json.dumps(dict(all_checks_ok=True,native_operator_receipts=tally,sources=pins,
       fields=["unit","residual","grid","square_columns","short_pairs","prime","count"],
       tests=["unit","add_residual","drop_squares","both"],passes_from_64=passes,
       nonpositive_combined=fails,rows=rows),sort_keys=True,separators=(",",":")))
