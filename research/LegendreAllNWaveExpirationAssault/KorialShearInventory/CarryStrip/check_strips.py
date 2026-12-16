"""Remove two contiguous label ranges, always charging their actual occupied addresses."""
from collections import Counter
from itertools import combinations
from math import isqrt
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
PRIOR=HERE.parent/"LongLag"
sys.path.insert(0,str(PRIOR))
from check_mates import record_rows, pulse
from check_long import score, UNIT
from check_schedule import check


def trial(row,audit):
    n=row["n"]
    b,s,z,T,_,_,h,twin,bank,by_key,by_slot,credit=record_rows(n,audit)
    A=T["b_rows"]
    assert (A,credit["real"],T["P"])==(row["A"],row["C"],row["P"])
    columns=[]
    for p,hits in by_key.items():
        high=p>z
        net=len(hits) if high else len(hits)-sum(h[i] for i in hits)
        even=sum(twin[i]*(1 if high else 1-h[i]) for i in hits)
        raw=sum(twin[i] for i in hits)
        assert even%2==raw%2==0
        columns.append((p,high,net,even//2,len(hits),raw//2))
    assert A+credit["real"]-sum(d[2] for d in columns)==T["P"]
    assert sum(twin)+credit["twin"]==2*sum(d[3] for d in columns)
    U=n*n+2*n
    cuts=[]
    for M in (2,4,8):
        keep=[]
        even=[]
        low=upper=evstrip=bare=far=near=0
        for p,high,net,clone,m,cm in columns:
            if p<=2*M*(z if high else b):
                low+=m*(not high)
                upper+=m*high
                evstrip+=cm
                continue
            keep.append((p,high,net))
            even.append((p,high,clone))
            if high:
                assert m<=M or p*M<n
                for x,y in combinations(by_key[p],2):
                    k,e=divmod(y-x,2*p)
                    assert not e and 0<k<=b//M and k*p<n
                    if k>=M:
                        assert p<=n//M
                        far+=6*p
                        audit["distant_pairs"]+=1
                    else:
                        near+=6*p
                continue
            support=set()
            for i in by_key[p]:
                for q in by_slot[i]:
                    if q<=z:
                        continue
                    d=p*q
                    a,r=divmod(U,d)
                    assert q not in support and d>=2*n and d>M*n
                    assert r<2*n and d*a==n*n+i and a%2 and M*a<n+2
                    assert pulse(d,n*n+i)
                    # Reverse the high-modulus division. Carry can persist at a.
                    back,left=divmod(U,a)
                    assert (back,left)==(d+r//a,r%a)
                    assert U//p//a == q + r//(p*a)
                    audit["reciprocal_carries"]+=back!=d
                    if a>z:
                        assert U//(p*a)==q
                        if a not in by_slot[i]:
                            assert any(pulse(w,a) and w<a for w in by_slot[i])
                            audit["composite_returns"]+=1
                        audit["exact_returns"]+=1
                    support.add(q)
            assert m-net==len(support)
            bare+=len(support)
        bound,F,rate,hi,lo=score(A,credit["real"],keep,M)
        assert hi<=far
        cap=low+upper
        clear=bound-cap
        safe=score(sum(twin)//2,credit["twin"]//2,even,M)[0]-evstrip
        unfolded=A+credit["real"]-cap-F-isqrt(rate*(far+lo)//UNIT)
        off=score(A,credit["real"],[(p,g,m) for p,g,_,_,m,_ in columns
                                   if p>2*M*(z if g else b)],M)[0]-cap
        assert safe<=0 and unfolded<=clear<=T["P"] and off<=T["P"]
        audit.update(raw_factor_of_long=bare,pressure_tests=1,even_control=1)
        cuts.append([M,cap,low,upper,F,rate,hi,lo,bare,clear,safe,near,far,unfolded,off])
    return dict(n=n,cuts=cuts)

if __name__=="__main__":
    assert __debug__
    constants=check()
    source=json.loads((PRIOR/"receipt_long.json").read_bytes())["rows"]
    audit=Counter()
    rows=[trial(r,audit) for r in source]
    print(json.dumps(dict(all_checks_ok=True,constants=constants,native_operator_receipts=audit,
        unit=UNIT,columns="M raw low high heads rate highCost lowCost cells floor even near far lagFloor unsigned".split(),
        rows=rows),sort_keys=True,separators=(",",":")))
