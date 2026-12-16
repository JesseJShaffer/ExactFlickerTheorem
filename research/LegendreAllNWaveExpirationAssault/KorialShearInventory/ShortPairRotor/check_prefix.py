"""Compute the small boundary below the existing 64..1024 table independently."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
from check_bank import low_pass
from check_short import frozen,pulse
from replay import cube_root

HERE=Path(__file__).resolve().parent


def run(n,tally):
    lo=n*n
    hi=lo+2*n
    b=cube_root(n)
    z=cube_root(hi)
    kept=low_pass(n,b,z,tally)
    S=frozen(n)
    totals=[[0]*5 for _ in range(3)]
    paid=[]
    for x in range(lo+1,hi+1):
        t,r=divmod(x,30)
        assert t*30+r==x
        if any(pulse(p,t*30+r) for p in S if p<=b):
            assert x not in kept
            continue
        k,j,d,a,products,baseline,cart=kept[x]
        h=sum(pulse(p,x) for p in S if z<p)
        c=max(0,1+j-d+2*a-k)
        P=int(all(not pulse(p,x) for p in S))
        rem=x
        dep=0
        for p in S:
            for _ in range(x.bit_length()):
                if rem<p or not pulse(p,rem):
                    break
                rem//=p
                dep+=1
        dep+=int(rem>1)
        assert P==int(dep==1)
        tally["proper_bank_prime_test"]+=1
        assert c<=baseline and baseline+h*cart==P+h
        if P:
            paid.append(x)
        for i,include in enumerate((True,not P,dep%2==0)):
            if include:
                for m,v in enumerate((c,h,baseline-c,h*cart,P)):
                    totals[i][m]+=v
    assert totals[0][-1]>0
    for c,h,o,s,p in totals:
        assert c+o+s==h+p
    assert all(c<=h and not p for c,h,o,s,p in totals[1:])
    return dict(n=n,rows=totals,primes=paid)


if __name__=="__main__":
    assert __debug__
    tally=Counter()
    rows=[run(n,tally) for n in range(1,64)]
    nonpositive=[r["n"] for r in rows if r["rows"][0][0]<=r["rows"][0][1]]
    assert nonpositive==[7]
    sources={name:sha256((HERE/name).read_bytes()).hexdigest() for name in
        ("check_bank.py","check_short.py","check_prefix.py","../../replay.py")}
    print(json.dumps(dict(all_checks_ok=True,native_operator_receipts=tally,
        columns=["lower","upper","omitted","singleton","prime"],sources=sources,
        modes=["physical","delete","even"],rows=rows,nonpositive=nonpositive),
        sort_keys=True,separators=(",",":")))
