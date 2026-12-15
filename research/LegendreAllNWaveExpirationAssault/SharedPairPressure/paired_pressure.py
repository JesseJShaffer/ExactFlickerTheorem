"""Read the two signed bands and the physical off-diagonal pair assignment."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import sys

UP = Path(__file__).resolve().parent.parent
sys.path.insert(0,str(UP/"LabelOccupancy"))
from check_occupancy import control, physical, frozen, tick_read, floor
from replay import pulse


def ppm(x,y):
    return 1000000*x//y


def second(a):
    return max(a,0)*max(a-1,0)


def record_rows(n,tally):
    b,s,z,T,cols,early,high,twin = physical(n,tally)
    bank = frozen(n)
    # The independent PrimeEX read in physical checks the full screen and both signs.
    lo=n*n
    hi=lo+2*n
    clear=bytearray([1])*(2*n+1)
    for p in frozen(b):
        for u in range(lo//p+1,hi//p+1):
            clear[p*u-lo]=0
    clear[0]=0
    assert sum(clear)==T["b_rows"]
    by_owner=defaultdict(list)
    by_slot=defaultdict(list)
    seen=[0]*(2*n+1)
    for p in bank:
        if p<=b:
            continue
        for u in range(lo//p+1,hi//p+1):
            i=p*u-lo
            if not clear[i]:
                continue
            x=lo+i
            wave,slot=divmod(x,30)
            assert 30*wave+slot==x==p*u and pulse(p,x)
            assert pulse(p,x)==(hi//p>=u>lo//p)
            assert ((x-1)//p+1)==x//p
            assert u>n and (u+p)%2==0
            by_owner[p].append(i)
            by_slot[i].append(p)
            seen[i]+=p>z
            tally["strikeMass"]+=1
    assert seen==list(high)
    credit=Counter()
    occupied=Counter()
    midread=Counter()
    for i,ps in by_slot.items():
        full=[p for p in ps if p<=z]
        short=[p for p in ps if p<=s]
        assert short==early.get(i,[])
        for p in full[len(short):]:
            midread[p]+=1
        if high[i]==0:
            credit["real"]+=max(len(full)-1,0)
            credit["twin"]+=twin[i]*max(len(full)-1,0)
            credit["refund"]+=max(len(short)-1,0)
        for j,p in enumerate(ps):
            for q in ps[j+1:]:
                occupied[p,q]+=1
    assert midread==Counter({p:len(seq) for p,seq in cols.items()})
    for (p,q),count in occupied.items():
        if count>=2:
            assert b<p<q<=z and p<=s and p*q<n
    assert credit["refund"]==T["refund"]
    assert T["P"]==T["b_rows"]-len(by_slot)
    tally["reciprocal_band_account"]+=len(by_slot)
    return b,s,z,T,cols,early,high,twin,bank,by_owner,by_slot,credit


def loss(n,b,s,z,t,by_slot,net,tally):
    # For each retained positive x in p take every larger eligible common q.
    # Three different such owners on the same ordered pair are impossible.
    multiplicity=Counter()
    for p,rows in net.items():
        if p>t:
            continue
        for i in rows:
            for q in by_slot[i]:
                if p<q<=t:
                    multiplicity[p,q]+=1
    mixed=small=amount=0
    for (p,q),hits in multiplicity.items():
        if hits<2:
            continue
        assert p<=s and p*q<n
        if q>s:
            mixed+=second(hits)
        else:
            small+=second(hits)
        amount+=p*second(hits)
        assert second(hits)*(p*q)**2<=8*n*n
    assert b*amount <= 8*n*n
    # Independent full ordered-pair ledger on the smaller clips.
    if n<=2310:
        raw=Counter()
        for p,rows in net.items():
            if t<p<=z:
                continue
            for i in rows:
                for j in rows:
                    if i>=j:
                        continue
                    d=(j-i)//2
                    assert 0<d<n and pulse(p,d)
                    raw[i,j]+=2*p*(3 if p>z else 5)
        unique=0
        for (i,j),cost in raw.items():
            shared=set(by_slot[i]).intersection(by_slot[j])
            assert len(shared)<=2 and sum(p>s for p in shared)<=1
            if max(shared)>z:
                assert len(shared)==1
            if max(shared)<=z:
                shared={p for p in shared if p<=t}
            q=max(shared)
            if i in net[q] and j in net[q]:
                unique+=2*q*(3 if q>z else 5)
        assert sum(raw.values())==unique+5*amount
        tally["pair_rows_disjoint"]+=len(raw)
    tally["split_pair_price"]+=1
    return dict(small=small,mixed=mixed,large=0,removed=5*amount)


def pair_read(n,data,mode,tally):
    b,s,z,T,cols,early,high,twin,bank,by_owner,by_slot,credit=data
    doubled=mode=="twin"
    unsigned=mode=="unsigned"
    A=sum(twin) if doubled else T["b_rows"]
    net={}
    counts=Counter()
    for p,rows in by_owner.items():
        def charge(i):
            f=1 if p>z else 1-high[i]
            return abs(f) if unsigned else twin[i]*f if doubled else f
        a=sum(map(charge,rows))
        positives=[i for i in rows if charge(i)>0]
        if not doubled:
            assert a<=len(positives)
            net[p]=positives[:max(0,a)]
        k="high" if p>z else "middle" if p>s else "short"
        counts[k+"_charge"]+=a
        counts[k+"_starts"]+=any(twin[i] for i in rows) if doubled else 1
        counts[k+"_rest"]+=max(0,a-1)
        counts[k+"_exposed"]+=p*second(a)
        if a>1:
            counts[k+"_open"]+=1
    if not unsigned:
        assert A-counts["high_charge"]-counts["short_charge"]==T["parity_lift" if doubled else "lift"]
        assert A-counts["high_charge"]-counts["short_charge"]-counts["middle_charge"]+credit["twin" if doubled else "real"]==(0 if doubled else T["P"])
    results={}
    for t,stage in [(s,"supply"),(z,"terminal")]:
        keys=["high","short"]+["middle"]*(t==z)
        starts=sum(counts[k+"_starts"] for k in keys)
        after=sum(counts[k+"_rest"] for k in keys)
        full=sum(counts[k+"_exposed"]*(3 if k=="high" else 5) for k in keys)
        # Positive upper rounding for the exact reciprocal rates, error < N/2^60.
        unit=1<<60
        slope=sum((unit+(3 if p>z else 5)*p-1)//((3 if p>z else 5)*p)
                  for p in bank if p>z or b<p<=t)
        assert unit*after**2 <= slope*full
        debit=A-starts-isqrt(slope*full//unit)
        if t==z:
            debit+=credit["twin" if doubled else "real"]
        if not unsigned:
            assert debit<=((0 if doubled else T["P"]) if t==z else T["parity_lift" if doubled else "lift"])
        else:
            assert debit<=(T["P"] if t==z else T["lift"])
        row=dict(starts=starts,after=after,charge=full,ratio_ppm=ppm(full,3*A*A),
                 rate_num=slope,rate_den=unit,floor=debit)
        if not doubled:
            pairs=loss(n,b,s,z,t,by_slot,net,tally)
            assert 0<=pairs["removed"]<=full
            row.update(duplicates=pairs,unique=full-pairs["removed"],
                       owned_ppm=ppm(full-pairs["removed"],3*A*A))
        tally.update(pair_balance=1,after_both_square=1)
        results[stage]=row
    return dict(A=A,counts=counts,**results)
