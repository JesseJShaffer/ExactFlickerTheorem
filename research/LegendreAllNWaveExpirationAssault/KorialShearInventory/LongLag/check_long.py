"""Full shell replay. Compare exact clipped signs, distant pairs and prime-free controls."""
from collections import Counter
from itertools import combinations
from math import isqrt
import json
from check_mates import PARENT, reflect, record_rows

UNIT=1<<60
CUTS=(1,2,4,8,16,32,64)


def score(A,credit,entries,M):
    paid=rate=upper=lower=tail=0
    for q,high,m in entries:
        keep=max(0,m)
        paid+=min(M,keep)
        cost=keep-M
        if cost<=0:
            continue
        tail+=cost
        w=(3 if high else 5)*q
        rate+=(UNIT+w-1)//w
        if high:
            upper+=w*cost*cost
        else:
            lower+=w*cost*cost
    assert tail*tail*UNIT<=rate*(upper+lower)
    floor=A+credit-paid-isqrt(rate*(upper+lower)//UNIT)
    return [floor,paid,rate,upper,lower]


def measure(ref,audit):
    n=ref["n"]
    data=record_rows(n,audit)
    b,s,z,T,_,_,h,twin,bank,rows,digits,credit=data
    A=T["b_rows"]
    assert A==ref["A"]
    geom,example=reflect(n,data,ref,audit)
    cols=[]
    controls=[]
    absolute=[]
    charges=Counter()
    hist=Counter()
    for p,seq in rows.items():
        high=p>z
        vals=[1 if high else 1-h[i] for i in seq]
        net=sum(vals)
        clone=sum(twin[i]*v for i,v in zip(seq,vals))
        assert clone%2==0
        if high:
            for i,j in combinations(seq,2):
                k,rem=divmod(j-i,2*p)
                assert rem==0 and 1<=k<=b and k*p<n
                hist[k]+=2*p
            for M in CUTS:
                # Direct count in physical coordinates, independent of the lag histogram.
                far=sum(j-i>=2*p*M for i,j in combinations(seq,2))
                m=max(0,len(seq)-M)
                assert m*(m+1)<=2*far
                charges[M]+=2*far*p
        else:
            H={q for i in seq for q in digits[i] if q>z}
            assert net==len(seq)-len(H)
            assert net==sum(h[i]==0 for i in seq)-sum(h[i]==2 for i in seq)
        cols.append((p,high,net))
        controls.append((p,high,clone//2))
        absolute.append((p,high,sum(abs(v) for v in vals)))
    assert sum(hist.values())==ref["lag"]["price"]
    assert hist==Counter({int(k):v for k,v in ref["lag"]["lag_cost"].items()})
    assert T["P"]==A+credit["real"]-sum(a for _,_,a in cols)
    assert sum(twin)+credit["twin"]==2*sum(a for _,_,a in controls)
    table=[]
    for M in CUTS:
        floor,paid,rate,upper,lower=score(A,credit["real"],cols,M)
        crude=sum(min(M,len(seq)) for seq in rows.values())
        assert paid<=crude and all(p*M<n for p,_,m in cols if m>M)
        far=3*sum(charge for k,charge in hist.items() if k>=M)
        assert far==3*charges[M] and far>=upper
        far_floor=A+credit["real"]-paid-isqrt(rate*(far+lower)//UNIT)
        naive=score(A,credit["real"],absolute,M)[0]
        even=score(sum(twin)//2,credit["twin"]//2,controls,M)[0]
        deleted=score(A-T["P"],credit["real"],cols,M)[0]
        assert max(even,deleted)<=0 and max(far_floor,naive)<=floor<=T["P"]
        table.append([M,floor,far_floor,naive,paid,crude,rate,upper,lower,far,even,deleted])
    audit.update(clipped_pair_square=len(cols)*len(CUTS),quota_shell_floor=len(CUTS),
                 distant_upper_count=len(hist),missed_prime_controls=2*len(CUTS))
    return dict(n=n,A=A,C=credit["real"],P=T["P"],geometry=geom,examples=example,
                previous=A-ref["controls"]["prices"][0],previous_reduced=ref["controls"]["floors"][0],
                cuts=table)


if __name__=="__main__":
    assert __debug__
    source=json.loads((PARENT/"receipt_shear.json").read_text())
    audit=Counter()
    pack=[measure(row,audit) for row in source["rows"]]
    assert len(pack)==263
    for n in (53,54,56,64,80,128,256,512):
        logn=1<<n
        exponent=logn//32000000000000
        digits=exponent+((logn+2)**2).bit_length()-1
        assert 200000000*(80000*(digits+7)+5)<=logn+2
        assert exponent>=281
    tests=dict(all_positive=sum(min(t[1] for t in r["cuts"])>0 for r in pack),
               far_positive=sum(min(t[2] for t in r["cuts"])>0 for r in pack),
               improved=sum(max(t[1] for t in r["cuts"])>r["previous"] for r in pack),
               signed_improved=sum(max(t[1] for t in r["cuts"])>max(t[3] for t in r["cuts"]) for r in pack))
    tests["matched_per_cut"]=[sum(r["cuts"][i][1]>r["previous"] for r in pack) for i in range(len(CUTS))]
    tests["far_per_cut"]=[sum(r["cuts"][i][2]>r["previous"] for r in pack) for i in range(len(CUTS))]
    geom=Counter()
    for row in pack:
        geom.update(row["geometry"])
    geom["max_rebase"]=max(row["geometry"]["max_rebase"] for row in pack)
    assert geom["edges"]==source["native_operator_receipts"]["mixed_address_exact"]
    assert geom["zero_lower_neighbor"]==sum(geom[key] for key in ("bank_empty","phase_empty","none_available"))
    assert geom["T_equal"]>0 and geom["T_strict_forced"]>0
    print(json.dumps(dict(all_checks_ok=True,native_operator_receipts=audit,geometry=geom,
        summary=tests,rate_unit=UNIT,columns="M net_floor far_floor unsigned_floor paid raw rate upper lower far even deleted".split(),
        rows=pack),sort_keys=True,separators=(",",":")))
