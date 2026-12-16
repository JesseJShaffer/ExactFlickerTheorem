"""Use the same generated bank through z to finish a clipped pair at most once."""
from collections import Counter
from itertools import combinations
from fractions import Fraction
import json

from check_depth_pairs import HERE, MODES, V, bits, frozen, load, pulse


def sample(row,tally):
    n,b,z,D=(row[k] for k in ("n","b","z","den"))
    slots=load(n,tally)[3]
    low=frozen(z)
    gain={k:Counter() for k in MODES}
    examples={}
    for i,(ps,k,g,c,depth) in slots.items():
        x=n*n+i
        paid=0
        m=0
        for p,q in combinations(sorted(ps),2):
            d=p*q
            if d**6>n**7:
                continue
            u=x//d
            assert u<(z+1)**2 and x==u*d and u**6>n**5
            assert q**6<n**5 and p<q<u and pulse(d,x)
            tally["terminal_reads"]+=1
            m+=1
            clear=all(not pulse(t,u) for t in low)
            assert clear==(depth==3)
            if clear:
                assert len(ps)==2+int(d>n)
                assert (u<=n)==(d>n)
                assert not paid
                paid=(1+int(d>n))*D-bits(p)-bits(q)
                assert paid>0
                arm="inner" if d>n else "outer"
                if n in (118,143,510510) and arm not in examples:
                    examples[arm]=dict(x=x,wave=divmod(x,30),p=p,q=q,d=d,u=u)
        if paid:
            assert m==1
            for mode in ("physical","delete"):
                gain[mode][arm]+=paid
                gain[mode][arm+"_slots"]+=1
    readings={}
    for mode in MODES:
        r=row[mode]
        a=gain[mode]
        v=a["inner"]+a["outer"]
        num=r["floors"][5]+v
        test=[int(num>0)]
        for gain0 in (a["inner"],a["outer"],v):
            ok=160*(r["err"][1]-gain0*V*V)<r["A"]*D*V*V
            assert ok or 160*(r["err"][0]-gain0*V*V)>=r["A"]*D*V*V
            test.append(int(ok and 160*row["reference"][0]>=D*V*V))
        assert num<=D*r["P"]
        assert mode=="physical" or not any(test)
        readings[mode]=dict(A=r["A"],gain=a,floor=num,tests=test)
    return dict(n=n,D=D,examples=examples,**readings)


if __name__=="__main__":
    assert __debug__
    tally=Counter()
    prior=json.loads((HERE/"receipt_depth_pairs.json").read_text())
    rows=[sample(r,tally) for r in prior["rows"]]
    passes={m:list(map(sum,zip(*(r[m]["tests"] for r in rows)))) for m in MODES}
    small,n=min((Fraction(r["physical"]["floor"],r["D"]*r["physical"]["A"]),r["n"]) for r in rows)
    print(json.dumps(dict(native_operator_receipts=tally,all_checks_ok=True,rows=rows,passes=passes,
                     tests=["direct","inner_160","outer_160","both_160"],
                     smallest=[n,small.numerator,small.denominator]),sort_keys=True,separators=(",",":")))
