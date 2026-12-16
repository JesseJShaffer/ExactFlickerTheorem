"""Reconstruct the first successful head and every change, even below the cube gate."""
from array import array
from collections import Counter
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
from check_short import frozen, MODES, pulse
from replay import cube_root

HERE=Path(__file__).resolve().parent


def ladder(case,tally):
    n=case["n"]
    b,z=map(cube_root,(n,n*n+2*n))
    bank=frozen(b)
    rows=2*n
    low=n*n
    hi=low+rows
    D=array('Q',[1])*rows
    first=array('I',[z+1])*rows
    depth=bytearray(rows)
    cells=array('I',[0])*rows
    for p in range(2,z+1):
        if p<=b:
            if p not in bank:
                continue
        elif any(pulse(a,p) for a in bank):
            continue
        power=p
        for _ in range(hi.bit_length()):
            if power>hi:
                break
            for x in range((low//power+1)*power,hi+1,power):
                i=x-low-1
                D[i]*=p
                depth[i]+=1
                if first[i]==z+1:
                    first[i]=p
            power*=p
    for d in range(z+1,n+1):
        if isqrt(d)**2==d:
            continue
        for i in range(d-1-low%d,rows,d):
            cells[i]+=1
    tally["grid_address_rows"]+=rows
    tally["non_square_cells"]+=sum(cells)
    bins=Counter()
    even=Counter()
    direct={m:Counter() for m in MODES}
    units=primes=0
    for i,(a,k,g,p) in enumerate(zip(D,depth,cells,first)):
        x=low+1+i
        assert x%a==0 and (a==1)==(p==z+1)
        if p<=z:
            assert pulse(p,x)
        r=int(n<a<x and x//a<=n)
        assert g>=r
        if r:
            v=x//a
            assert z<v<=n and isqrt(v)**2!=v and pulse(v,x)
            tally["reserved_residual_column"]+=1
        # A unit is either a prime or one product of two primes above z.
        if a==1:
            assert g in (0,1)
        unit=int(a==1)
        units+=unit
        prime=int(unit and g==0)
        primes+=prime
        dep=k+int(a<x)+int(a<=z and g>0)
        bins[p]+=g-r
        if dep%2==0:
            even[p]+=g-r
        if p>b:
            for m in MODES:
                if m=="delete" and prime or m=="even" and dep%2==1:
                    continue
                direct[m].update(dict(unit=unit,residual=r,g=g,prime=prime,addresses=1))
    u=units-sum(bins.values())
    v=units-primes-sum(even.values())
    start=u
    passed=0 if u>0 else None
    prev=0
    last=start
    for p,mass in sorted(bins.items()):
        if p==z+1:
            break
        assert p>prev and mass>=0
        prev=p
        u+=mass
        v+=even[p]
        if passed is None and u>0:
            passed=p
        assert u-primes<=0 and v<=0
        if p<=b:
            last=u
    assert u==primes and v==0
    for mode,w in direct.items():
        unit,r,g,s,j,p,count=case[mode]
        assert [w[k] for k in ("unit","residual","g","prime","addresses")]==[unit,r,g-s,p,count]
    assert last==direct["physical"]["unit"]+direct["physical"]["residual"]-direct["physical"]["g"]
    return dict(n=n,b=b,z=z,hit=passed,initial=start,margin=last,
        prime=primes,steps=[[p,m] for p,m in sorted(bins.items()) if p<=b and m])


if __name__=="__main__":
    assert __debug__
    source=HERE/"receipt_square_grid.json"
    doc=json.loads(source.read_bytes())
    tally=Counter()
    rows=[ladder(r,tally) for r in doc["rows"]]
    assert [r["n"] for r in rows if r["hit"] is None or r["hit"]>r["b"]]==[7]
    print(json.dumps(dict(rows=rows,all_checks_ok=True,native_operator_receipts=tally,
          source=sha256(source.read_bytes()).hexdigest()),sort_keys=True,separators=(",",":")))
