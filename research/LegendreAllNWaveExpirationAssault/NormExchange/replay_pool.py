"""Signed late contacts and the exact split by subunit expected occupancy."""
from collections import Counter
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
from hashlib import sha256
import json
import sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"RailPressure"))
import replay_pressure as src
src.cells.replay_fold.HERE=HERE
from replay_powers import LARGE
U=1<<56


def test(n,x,ops,counts):
    s=isqrt(n)
    first=x[:9]
    F=x[9:18]
    B=x[18:27]
    E=[Q(i) for i in first]
    rates=[0]*3
    nums=[0]*3
    charges=Counter()
    agg=Counter()
    for i in range(27,len(x),10):
        p=x[i]
        if p<=s:
            for k in src.SPLIT[p%12]:
                for j in range(3*k,3*k+3):
                    E[j]*=Q(p-1,p+1)
            continue
        u=2*U//(p+1)
        for k in src.SPLIT[p%12]:
            rates[k]+=u
            nums[k]+=1
            j=3*k
            m=F[j]
            hits=x[i+1+j]
            err=hits*U-u*m
            assert (2*m<p+1)==(Q(2*m,p+1)<1)
            z="sparse" if 2*m<p+1 else "dense"
            if z=="sparse":assert (err>0)==(hits>0)
            ops["late_sources"]+=1
            charges[z,"signed"]+=err
            charges[z,"abs"]+=abs(err)
            charges[z,"hits"]+=hits
            charges[z,"count"]+=1
            charges[z,"occupied"]+=int(hits>0)
            charges[z,"mean_taken"]+=u*m*int(hits>0)
            agg[k,z,p.bit_length()]+=err
    assert charges["sparse","abs"]+charges["sparse","signed"]==2*(
        U*charges["sparse","hits"]-charges["sparse","mean_taken"])
    q=[]
    worst=max(a+b for a,b in zip(rates,nums))
    for j,kind in enumerate(("physical","deleted","double_even")):
        sel=list(range(j,9,3))
        A=sum(E[i] for i in sel)
        total=sum(F[i] for i in sel)
        mass=sum(B[i] for i in sel)
        D=U*mass-sum(rates[k]*F[i] for k,i in enumerate(sel))
        precision=sum(nums[k]*F[i] for k,i in enumerate(sel))
        high=D+sum((U-rates[k])*(E[i]-F[i]) for k,i in enumerate(sel))
        eps=sum(nums[k]*E[i] for k,i in enumerate(sel))
        low=high-eps
        allow=(U-worst)*A
        assert high==U*(mass-total)+sum((U-rates[k])*E[i] for k,i in enumerate(sel))
        if j==0:
            assert D==sum(charges[z,"signed"] for z in ["dense","sparse"])
            assert high<allow
            shortfall=allow-high
            for z in ["dense","sparse"]:
                counts[z+"_majority"]+=int(2*charges[z,"abs"]>
                    sum(charges[b,"abs"] for b in ["dense","sparse"])+3*precision)
            for key,cost in (("signed",D),("unsigned",charges["dense","abs"]+charges["sparse","abs"]),
                             ("pooled",sum(abs(v) for v in agg.values()))):
                gap=shortfall+D-cost
                tol=2*precision+2*eps+A*max(nums)
                assert gap>tol or gap< -tol
                counts[key+"_pass"]+=int(gap>tol)
            q.extend([dict(F=total,B=mass,late_hi=D,late_error=precision,octave_abs=sum(abs(v) for v in agg.values()))])
        else:
            assert mass>=total and low>=(U-max(rates))*A
            counts[kind+"_fails"]+=1
    return dict(physical=q[0],**{z:{a:v for (b,a),v in charges.items() if b==z} for z in ["dense","sparse"]})


def run():
    raw=src.cells.replay_fold.sweep("../RailPressure/pressure_scan.cpp")
    old=json.loads((HERE.parent/"RailPressure/receipt_pressure.json").read_text())
    assert old["sha256"]==sha256(raw).hexdigest()
    snapshots={}
    counts=Counter()
    ops=Counter()
    tested=[]
    for a in raw.splitlines():
        n,*x=map(int,a.split())
        tested.append(n)
        out=test(n,x,ops,counts)
        if n in LARGE or n in (30,210,2310):snapshots[n]=out
    assert tested==list(range(30,3501))+LARGE
    return dict(all_checks_ok=True,shells=len(tested),samples=snapshots,counts=counts,unit=U,
        native_operator_receipts=ops,source=old["sha256"],
        ablation="Fixed signed early term and matched maximum-rate allowance. OFF absolute per prime. ON pool per chart, octave and subunit flag, or keep both signs throughout.",
        rounding="Signed and absolute prices in units 2^-56, rounded rate downward, per-aggregate late_error bounds each absolute rounding displacement. Counts are unscaled.")


if __name__=="__main__":
    assert __debug__
    print(json.dumps(run(),sort_keys=True,separators=(",",":")))
