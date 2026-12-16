"""Rebuild every local refund at the lower cutoff before reading upper labels."""
from collections import Counter, defaultdict
from itertools import combinations
from math import isqrt
from pathlib import Path
import json
from check_short import V, MODES, frozen, pulse, load


def low_pass(n,b,z,tally):
    lo=n*n
    hi=lo+2*n
    assert b**3<=n<(b+1)**3 and z**3<=hi<(z+1)**3
    shadow=set()
    labels=defaultdict(list)
    bank=frozen(z)
    for p in bank:
        for u in range(lo//p+1,hi//p+1):
            x=p*u
            assert pulse(p,x)
            if p<=b:
                shadow.add(x)
            elif x not in shadow:
                labels[x].append(p)
    clipped=[p for p in bank if b<p<=isqrt(n)]
    out={}
    for x in range(lo+1,hi+1):
        if x in shadow:
            continue
        hits=labels.get(x,())
        j=tax=t=0
        if len(hits)>1:
            a,q=hits[:2]
            # If the first prime repeats, that second pulse preempts q.
            if n<a*q and not pulse(a,x//a) and q<x//a//q:
                t=1
            for p,q in combinations(hits,2):
                if p*q>n:
                    continue
                j+=1
                if a!=p:
                    v=x//(a*p*q)
                    assert q<v<=n and a*v>n and x==a*p*q*v
                    tax+=int(any(pulse(d,v) for d in clipped))
                    tally["short_partner_test"]+=1
        D=1
        # The retained PrimeEX heights, independent of the upper profile.
        for p in hits:
            power=p
            for _ in range(x.bit_length()+1):
                if not pulse(power,x):
                    break
                D*=p
                power*=p
            else:
                raise AssertionError("height horizon")
        assert x%D==0
        products=j+sum(p*p<=n and pulse(p*p,x) for p in hits)
        residual=int(D==1 or n<D<x and x//D<=n)
        cart=int(1<D<=z)
        assert not cart or len(hits)==1
        out[x]=(len(hits),j,tax,t,products,residual,cart)
    tally["cube_bank_rows"]+=len(out)
    return out


def replay(case,tally):
    n,b,z=(case[k] for k in ("n","b","z"))
    low=low_pass(n,b,z,tally)
    upper=Counter()
    hi=[]
    for p in frozen(n):
        if p<=z:
            continue
        hi.append(p)
        for u in range(n*n//p+1,(n*n+2*n)//p+1):
            if p*u in low:
                upper[p*u]+=1
    part=sum(V//p for p in hi)
    # Separate reference reads, with directed rounding before recombination.
    full0,full1=case["center"]
    bank0=full0+part*V
    bank1=full1+(part+len(hi))*V
    base=n*n
    _,_,_,rows,_,_,_=load(n,tally)
    assert set(low)=={base+i for i in rows}
    stats={key:Counter() for key in MODES}
    for x,(s,j,r,t,d,residual,cart) in low.items():
        labels,k,_,_,depth=rows[x-base]
        h=upper[x]
        assert s==k and h==len(labels)-s and (h==0 or h<=2)
        assert t==int(depth==3 and len(labels)==3 and k>=2)
        assert j==sum(p*q<=n for p,q in combinations(labels,2))
        assert r==((k-1)*(k-2)//2 if depth==5 else 0)
        credit=1-s+j-r+2*t
        assert credit-h<=int(depth==1)
        if credit<0:
            tally["low_negative"]+=1
            tally["low_negative_"+str(depth)]+=1
            assert len(labels)<depth==4
        clipped=max(0,credit)
        assert clipped<=residual and residual+cart*h==h+int(depth==1)
        if cart*h:
            assert h in (1,2) and depth==3
        if clipped<residual:
            assert len(labels)<depth
        tally["short_grid_dominance"]+=1
        for key in MODES:
            if key=="delete" and depth==1 or key=="even" and depth%2:
                continue
            stats[key].update(dict(s=s,h=h,j=j,r=r,t=t,supply=credit,clipped=clipped,products=d,omitted=residual-clipped,single=cart*h,loss=h+int(depth==1)-credit))
    # A second transpose. Only the b-bank is used on d and u in this read.
    B=frozen(b)
    def cleared(v):
        return all(not pulse(p,v) for p in B)
    grid=sum(cleared(u) for d in range(z+1,n+1) if cleared(d)
             for u in range(base//d+1,(base+2*n)//d+1))
    assert grid==stats["physical"]["products"]+stats["physical"]["h"]
    tally["bilateral_transpose"]+=1
    values={}
    for key,w in stats.items():
        t=case[key]["count"]
        a=t["A"]
        assert w["s"]+w["h"]==t["L"] and w["j"]==t.get("edges",0)
        assert w["r"]==t.get("rejected",0) and w["t"]==t.get("inner",0)
        assert w["supply"]-w["h"]==case[key]["raised"]
        c=a*V*V
        low0,low1=bank0*a-w["supply"]*V*V,bank1*a-w["supply"]*V*V
        up0=w["h"]*V*V-a*(part+len(hi))*V
        up1=w["h"]*V*V-a*part*V
        def close(l,h):
            ok=40*h<c
            assert ok or c<=40*l
            return int(ok)
        def mag(l,h):
            return (max(0,l,-h),max(abs(l),abs(h)))
        u,v=mag(low0,low1)
        i,j=mag(up0,up1)
        ab=close(u+i,v+j)
        both=close(low0+up0,low1+up1)
        assert both==case[key]["tests"][-2]
        pos=close(max(0,low0)+max(0,up0),max(0,low1)+max(0,up1))
        gain=w["clipped"]-w["supply"]
        new=close(low0+up0-gain*V*V,low1+up1-gain*V*V)
        assert key=="physical" or not (ab or both or new or pos)
        assert w["loss"]==gain+w["omitted"]+w["single"]
        values[key]=[w["supply"],w["h"],w["loss"],low1,up1,gain,w["products"],w["omitted"],w["single"],ab,pos,both,new]
    return dict(n=n,**values)


if __name__=="__main__":
    assert __debug__
    tally=Counter()
    raw=json.loads(Path("receipt_short.json").read_text())
    scans=[replay(case,tally) for case in raw["rows"]]
    passed={m:[sum(c[m][j] for c in scans) for j in (-4,-3,-2,-1)] for m in MODES}
    print(json.dumps(dict(all_checks_ok=True,native_operator_receipts=tally,unit=V*V,
        columns=["supply","outer_hits","unused","corrected_low_hi","high_hi","gain","bank_products","omitted","singleton","absolute","positive_parts","signed","clipped"],
        passes=passed,rows=scans),sort_keys=True,separators=(",",":")))
