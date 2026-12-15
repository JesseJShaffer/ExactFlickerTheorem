"""Verify the first half correction with independent single-copy controls."""
from collections import Counter
from math import isqrt,prod
from pathlib import Path
import json
import sys
HERE=Path(__file__).resolve().parent
UP=HERE.parents[1]
sys.path[:0]=[str(HERE.parent),str(UP/"StrikeEnergySupply")]
from paired_pressure import control,record_rows,loss,ppm,frozen,pulse
from replay import cube_root
from check_strike import profile


def clipped(n,b,tally):
    # Uses the b-bank only. There is no shell census in this function.
    ps,bank,terms,den,J,ell,bill,full,mass,price,_=profile(b,tally)
    lo=n*n
    width=2*n
    mark=[0]*(width+1)
    paid=0
    for p in ps:
        a=lo//p
        u=(lo+width)//p
        paid+=(u-a)*mass[p]*den+price[p]**2
        for v in range(a+1,u+1):
            mark[p*v-lo]|=bank[p]
    refund=0
    weights={d:prod(1-p for p in ps if d&bank[p]) for d,*_ in terms}
    for mask,count in Counter(mark).items():
        if mask.bit_count()<2:
            continue
        value=sum(w*t*weights[d&mask] for d,r,w,t,h in terms)
        refund+=count*(mask.bit_count()-1)*value*value
    main=width*full*den-bill*bill-paid
    return main//(J*J),(main+refund)//(J*J)


def bank_only(n,tally):
    """TurnPulse. The only supplied primes are frozen through floor(cbrt(n))."""
    lo=n*n
    hi=lo+2*n
    b,s,z=cube_root(n),isqrt(n),cube_root(hi)
    assert 1<=b<=s<=z<(b+1)**2 and z<=n
    start,refund=clipped(n,b,tally)
    struck=bytearray(2*n+1)
    for p in frozen(b):
        for u in range(lo//p+1,hi//p+1):
            struck[p*u-lo]=1
    short,low={},{}
    k,upper,high=Counter(),Counter(),Counter()
    for d in range(b+1,n+1):
        for u in range(lo//d+1,hi//d+1):
            i=d*u-lo
            if struck[i]:
                continue
            assert pulse(d,lo+i) and (lo+i)//d==u
            if d<=z:
                low.setdefault(d,[]).append(i)
                k[i]+=1
                if d<=s:
                    short.setdefault(i,[]).append(d)
            elif all(not pulse(r,d) for r in short.get(i,())):
                high[d]+=1
                upper[i]+=1
    C=sum(j-1 for i,j in k.items() if not upper[i])
    signed={p:sum(1-upper[i] for i in offsets) for p,offsets in low.items()}
    signed.update(high)
    unit=1<<60
    once=sum(v==1 for v in signed.values())
    pairs=[((3 if p>z else 5)*p,v) for p,v in signed.items() if v>1]
    rec=sum((unit+w-1)//w for w,v in pairs)
    exposure=sum(w*v*(v-1) for w,v in pairs)
    weight=sum(w for w,v in pairs)
    cost=once+(len(pairs)+isqrt(rec*(4*exposure+weight)//unit))//2-C
    tally.update(head_digits=sum(map(len,short.values())),
        middle_digits=sum(k.values())-sum(map(len,short.values())),upper_digits=sum(high.values()))
    return start,refund,signed,dict(single=once,busy=len(pairs),rate_numerator=rec,
        weight=weight,exposure=exposure,credit=C,cost=cost)


def evaluate(n,data,kind,tally):
    b,s,z,T,cols,early,high,twin,bank,by_owner,by_slot,credit=data
    parity=kind=="even"
    net={}
    exposure=bonus=rec=once=busy=total=shift=clones=0
    unit=1<<60
    for p,column in by_owner.items():
        sign={i:(1 if p>z else 1-high[i]) for i in column if not parity or twin[i]}
        raw=sum(sign.values())
        m=max(0,raw)
        w=(5 if p<=z else 3)*p
        net[p]=[i for i,v in sign.items() if v>0][:m]
        assert len(net[p])==m
        once+=m==1
        total+=raw
        clones+=2*w*m
        if m>1:
            exposure+=w*m*(m-1)
            bonus+=w
            shift+=2*m-1
            busy+=1
            rec+=(unit+w-1)//w
    halves=2*once+busy
    assert 2*total<=halves+shift
    assert unit*shift*shift<=rec*(4*exposure+bonus)
    rem=isqrt(rec*(4*exposure+bonus)//unit)
    C=credit["twin"]//2 if parity else credit["real"]
    price=(halves+rem)//2-C
    weak=once+busy+isqrt(rec*exposure//unit)-C
    prior=loss(n,b,s,z,z,by_slot,net,tally)
    # Only now read the independently classified population for validation.
    A=sum(twin)//2 if parity else T["b_rows"]
    P=0 if parity else T["P"]
    assert A-total+C==P and price>=A-P
    assert A-P==sum(1 for i in by_slot if not parity or twin[i])
    tally.update(centered_pair_bound=1,net_repeat_square=busy)
    return dict(A=A,P=P,exposure=exposure,unique=exposure-prior["removed"],
        virtual_self_pairs=clones,cost=price,weak=weak,credit=C,single=once,busy=busy,
        centered=halves,weight=bonus,rate_numerator=rec,rate_denominator=unit,
        floor=A-price,ratio_ppm=ppm(exposure,3*A*A),
        unique_ppm=ppm(exposure-prior["removed"],3*A*A))


def check():
    assert control()["zero_prime_pass"] is False
    tally=Counter()
    backing=json.loads((HERE.parent/"receipt_pairs.json").read_bytes())["rows"]
    old={r["n"]:r for r in json.loads((UP/"StrikeEnergySupply/receipt_strike.json").read_bytes())["rows"]}
    rows=[]
    for r in backing:
        n=r["n"]
        lo,ref,columns,bank=bank_only(n,tally)
        if n in old:
            t=old[n]
            assert lo==t["clip_lower"]
            assert ref==lo+(t["coupled"]["early"]["supply"]-t["coupled"]["early"]["without_refund"])
        data=record_rows(n,tally)
        z,H,owners=data[2],data[6],data[9]
        assert columns=={p:(len(v) if p>z else sum(1-H[i] for i in v)) for p,v in owners.items()}
        tally["independently_matched_columns"]+=len(columns)
        even=evaluate(n,data,"even",tally)
        assert even["floor"]<=0
        assert 4*even["exposure"]+even["virtual_self_pairs"]==r["twin"]["terminal"]["charge"]
        on=evaluate(n,data,"on",tally)
        assert all(on[key]==value for key,value in bank.items())
        assert on["exposure"]==r["on"]["terminal"]["charge"]
        assert on["unique"]==r["on"]["terminal"]["unique"]
        assert lo<=ref<=on["A"]
        # Removing primes leaves all signed columns and the repeat credit unchanged.
        chopped=on["A"]-on["P"]
        assert chopped-on["cost"]<=0
        slots=dict(n=n,core=n in old,early_on=lo,with_refund=ref,even=even,on=on,
            bank_limit=cube_root(n),checked_columns=len(columns),
            clipped=lo-bank["cost"],refunded=ref-bank["cost"],weak=ref-on["weak"],
            no_credit=ref-on["cost"]-on["credit"],cut_floor=chopped-on["cost"],
            cut_ratio_ppm=ppm(on["exposure"],3*chopped*chopped))
        rows.append(slots)
    def stats(T):
        return dict(size=len(T),positive={k:sum(r[k]>0 for r in T)
                   for k in ["clipped","refunded","weak","no_credit","cut_floor"]},
                   one_copy=sum(r["even"]["floor"]>0 for r in T),
                   cut_price_pass=sum(r["cut_ratio_ppm"]<1000000 for r in T),
                   one_copy_price_pass=sum(r["even"]["ratio_ppm"]<1000000 for r in T),
                   min_clipped=min([r["clipped"],r["n"]] for r in T))
    print(json.dumps(dict(all_checks_ok=True,native_operator_receipts=tally,
        summary=stats(rows),core=stats([r for r in rows if r["core"]]),rows=rows),
        indent=2,sort_keys=True))


if __name__=="__main__":
    check()
