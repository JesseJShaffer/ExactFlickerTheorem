"""Signed #051 panel with a V4 lock on exactly the short non-owner pairs."""
import json
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
DEPTH=HERE.parent/"LowerPairShear"
sys.path.insert(0,str(HERE.parent/"TensorRectangles"))
from check_rectangles import V,frozen,load,pulse
from fold import ROT

MODES=("physical","delete","even")
TESTS=("raw","least","unrestricted_diagnostic_only","flat_six","rotor","fortieth","discard_all_fifth_pairs","mirror_alone","inner_direct","inner_fortieth","inner_thirtieth")


def center(n,S,tally):
    m=len(S)
    a=[V//p for p in S]
    total=sum(a)
    left=right=0
    t=u=total
    for i,p in enumerate(S):
        t-=a[i]
        for _ in range(m):
            if S[m-1]*p<=n:
                break
            m-=1
            u-=a[m]
        if m<=i+1:
            break
        span=t+u-total
        assert p*S[m-1]<=n and (m==len(S) or n<p*S[m])
        left+=a[i]*span
        right+=(a[i]+1)*(span+m-i-1)
    lo=V*(V-total-len(S))+left
    hi=V*(V-total)+right
    assert lo<=hi
    if n<=128 or n==210:
        r=1-sum(Q(1,p) for p in S)+sum(Q(1,p*q) for p,q in combinations(S,2) if p*q<=n)
        assert lo<=V*V*r<=hi
        tally["direct_fraction"]+=1
    return lo,hi


def transpose(n,S,spots,tally):
    low=n*n
    high=low+2*n
    singles=sum(p*k in spots for p in S for k in range(low//p+1,high//p+1))
    root_bank=[r for r in S if r<=isqrt(n)]
    all_edges=debit=0
    for i,p in enumerate(S):
        if p*p>=n:
            break
        for j in range(i+1,len(S)):
            q=S[j]
            d=p*q
            if d>n:
                break
            assert low%d==low%p+p*(low//p%q)
            assert high%d==high%p+p*(high//p%q)
            tally["lifted_quotient_remainder_identity"]+=2
            for h in range(low//p//q+1,high//p//q+1):
                x=d*h
                if x not in spots:
                    continue
                all_edges+=1
                smaller=next((a for a in S[:i] if pulse(a,h)),None)
                if smaller:
                    v=h//smaller
                    assert q<v<=n and smaller*v>n
                    # On the complementary side only the bank up to sqrt(N) is needed.
                    debit+=any(pulse(r,v) for r in root_bank)
                    tally["complementary_pulse"]+=1
    return singles,all_edges,debit


def trial(old,tally,examples):
    n=old["n"]
    b,z,_,rows,_,_,_=load(n,tally)
    S=[p for p in frozen(n) if p>b]
    lo,hi=center(n,S,tally)
    bank=frozen(z)
    bills={m:Counter() for m in MODES}
    sets={m:set() for m in MODES}
    for i,(ps,k,g,c,depth) in rows.items():
        x=n*n+i
        a=min(ps) if ps else x
        phase=ROT[depth%4]
        labels=set()
        e=Counter(A=1,prime=int(depth==1),L=len(ps),fifth=int(depth==5))
        # Two #066 peels, both drawn from the generated bank through z.
        first=next((d for d in bank if pulse(d,x)),0)
        inner=0
        if first:
            assert first==a
            left=x//first
            second=next((d for d in bank if pulse(d,left)),0)
            if second:
                tail=left//second
                assert x==first*second*tail
                if first<second<tail and first*second>n:
                    assert depth==3 and tail<=n and set(ps)=={first,second,tail}
                    inner=1
                    tally["two_lpf_crossings"]+=1
        assert bool(inner)==(depth==3 and len(ps)==3 and k>=2)
        e["inner"]=inner
        for p,q in combinations(sorted(ps),2):
            if p*q>n:
                continue
            assert pulse(p*q,x) and p<q<=z and a<=p
            e["edges"]+=1
            if a==p:
                dst=q
                e["star"]+=1
            else:
                v=x//(a*p*q)
                assert x==a*p*q*v and q<v<=n and a*v>n
                assert (phase[1]==1)==(depth==5)
                assert (phase[1]!=1)==(v in ps)
                if phase[1]==1:
                    e["rejected"]+=1
                    dst=0
                else:
                    dst=v
                    e["mirror"]+=1
                if n in (210,2310,510510) and (n,depth) not in examples:
                    examples[n,depth]=dict(n=n,x=x,wave_slot=divmod(x,30),a=a,p=p,q=q,v=v,
                                               destination=dst,phase=phase,depth=depth)
            if dst:
                assert dst in ps and dst!=a and dst not in labels
                labels.add(dst)
        assert e["edges"]==len(labels)+e["rejected"]
        if depth==5:
            e["five_pairs"]=e["edges"]
            assert k==len(ps) and e["rejected"]==(len(ps)-1)*(len(ps)-2)//2
        if e["edges"]>len(ps)-1 and depth>1:
            assert depth==5
            e["overcredit_rows"]+=1
        assert 1+len(labels)+2*inner<=e["prime"]+len(ps)
        if depth==4 and len(ps)==4:
            assert len(labels)==3
        tally["rotor_im_one_iff"]+=1
        tally["reciprocal_injections"]+=len(labels)
        for m in MODES:
            if m=="delete" and depth==1 or m=="even" and depth%2:
                continue
            bills[m].update(e)
            sets[m].add(x)
    out=dict(n=n,b=b,z=z,center=[lo,hi])
    for m,t in bills.items():
        base=t["A"]-t["L"]
        raw=base+t["edges"]
        score=raw-t["rejected"]
        assert t["A"]==old[m]["A"] and t["prime"]==old[m]["P"]
        assert t["L"]==old[m]["sums"]["contacts"]
        assert score==base+t["star"]+t["mirror"] and score<=t["prime"]
        if n<=319 or n in (510,1024,2310,10000,30030,100003,510510):
            assert transpose(n,S,sets[m],tally)==(t["L"],t["edges"],t["rejected"])
            tally["independent_transpose"]+=1
        price=t["A"]*hi-score*V*V
        ok=40*price<t["A"]*V*V
        assert ok or 40*(t["A"]*lo-score*V*V)>=t["A"]*V*V
        assert 40*lo>=V*V or 40*hi<V*V
        tests=[base>0,base+t["star"]>0,raw>0,raw>6*t["fifth"],score>0,
            ok and 40*lo>=V*V,raw>t["five_pairs"],raw>t["rejected"]+t["star"]]
        raised=score+2*t["inner"]
        assert raised<=t["prime"]
        tests.append(raised>0)
        for denom in (40,30):
            improved=denom*(t["A"]*hi-raised*V*V)<t["A"]*V*V
            assert improved or denom*(t["A"]*lo-raised*V*V)>=t["A"]*V*V
            assert denom*lo>=V*V or denom*hi<V*V
            tests.append(improved and denom*lo>=V*V)
        assert m=="physical" or not any(tests[:2]+tests[3:])
        out[m]=dict(count=t,score=score,raised=raised,price_upper=price,tests=[int(i) for i in tests])
    return out


if __name__=="__main__":
    assert __debug__
    tally=Counter()
    examples={}
    sample=json.loads((DEPTH/"receipt_depth_pairs.json").read_text())
    rows=[trial(r,tally,examples) for r in sample["rows"]]
    passed={m:dict(zip(TESTS,map(sum,zip(*(r[m]["tests"] for r in rows))))) for m in MODES}
    v,n=min((Q(r["physical"]["score"],r["physical"]["count"]["A"]),r["n"]) for r in rows)
    w,k=min((Q(r["physical"]["raised"],r["physical"]["count"]["A"]),r["n"]) for r in rows)
    g={i:Q(2*i+1,2*i*(i+1))+Q(1,5000) for i in range(6,18)}
    L=sum(g.values())
    f=sum(v*w/2 for i,v in g.items() for j,w in g.items() if i+j<=16)
    assert L<=Q(11032,10000) and f>=Q(12835,100000)
    assert sum(g[i] for i in range(6,11))<1 and 1-L+f-L/10000>Q(1,40)
    print(json.dumps(dict(native_operator_receipts=tally,all_checks_ok=True,rows=rows,passes=passed,
        raised_minimum=[k,w.numerator,w.denominator],smallest=[n,v.numerator,v.denominator],examples=list(examples.values()),grid=[str(L),str(f)],
        unit=V),sort_keys=True,separators=(",",":")))
