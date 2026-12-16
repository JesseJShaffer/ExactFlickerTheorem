"""Run the fifth-root pressure identity with certified rational bounds on both prices."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile
from replay_crescent import frozen, pulse, cube_root
from replay_signals import SAMPLES

HERE=Path(__file__).resolve().parent
DEN=1<<40


def sweep():
    with tempfile.TemporaryDirectory(dir=HERE/".work") as scratch:
        exe=Path(scratch)/"fifth"
        flag="-O2" if os.environ.get("PYTHONHASHSEED")=="17" else "-O3"
        subprocess.run(["g++","-std=c++17",flag,"-Wall","-Wextra","-Werror",
                        "packet_sweep.cpp","-o",exe],cwd=HERE,check=True,timeout=60)
        return subprocess.check_output([exe],timeout=180)


def independent(n,b,z,ops):
    """Read by physical address and its full modular signature. Return exact prices."""
    src=frozen(n)
    small=[p for p in src if p<=b]
    lower=[p for p in src if b<p<=z]
    clears=lambda v: all(not pulse(p,v) for p in small)
    cols=[d for d in range(z+1,n+1) if clears(d)]
    def k(v):
        result=0
        for p in lower:
            for j in range(4):
                if not pulse(p,v):
                    break
                result+=1
                v//=p
        return result
    A=K=M=T=P=H=bad=square=amp=0
    for x in range(n*n+1,n*n+2*n+1):
        if not clears(x):
            continue
        A+=1
        K+=k(x)
        prime=int(all(not pulse(p,x) for p in src))
        P+=prime
        # Independent signature on the physical address, without the d-filter.
        c=sum(pulse(d,x) for d in range(b+1,z+1))
        g=sum(pulse(d,x) for d in range(z+1,n+1))
        assert (1-(c-g)**2)*(1-g)==prime
        assert c==sum(pulse(d,x) for d in lower)
        H+=(c-g)**2
        bad+=int(c==g==1)
        square+=(c+g)**2
        amp+=c-g
        for d in cols:
            if pulse(d,x):
                u=x//d
                assert clears(u) and k(x)==k(d)+k(u)
                M+=1
                T+=k(u)
    ops["physical_fifth_axes"]+=M
    ops["physical_rows"]+=A
    return (A,K,M,T,P,H,bad,square,amp),sum((Q(1,p-1) for p in lower),Q()),sum((Q(1,d) for d in cols),Q())


def bounds(tab):
    result={"cases":len(tab),"checked_rows":sum(t["A"] for t in tab)}
    for name in ("signed","delete","even","no_mixed","unsigned","column_absolute","contrast","off_unweighted","off_diagonal_only","tie_floor"):
        result[name+"_pass"]=sum(t[name]>0 for t in tab)
    for key in ("fraction","reserve_lo","error_hi","sum_abs_hi","height_hi","contact_hi","mixed_hi"):
        a,n=min((t[key],t["n"]) for t in tab)
        c,m=max((t[key],t["n"]) for t in tab)
        result[key]={"min":[str(a),n],"max":[str(c),m]}
    for k in (7,25,100):
        result["error_below_1_"+str(k)]=sum(k*t["error_hi"]<1 for t in tab)
    return result


def main():
    stream=sweep()
    data=[]
    ops=Counter()
    for line in stream.splitlines():
        H,bad,square,zero,amp,loss,n,b,z,A,K,M,T,ab,unit,pos,pre,P,ext,rep,squares,deleted,even,a,ap,c,cd=map(int,line.split())
        assert b**5<=n*n+2*n<(b+1)**5 and z==cube_root(n*n+2*n)
        assert b<=z and n<(b+1)**3
        assert zero==P+bad and H+zero==A and H+loss==amp+2*M
        assert not loss%2 and square>=H
        assert bad+2*n//z<=2*n//b+2*ap
        F=A-K-M+T
        assert F+ext+rep==P and 0<=rep<=3*squares
        assert deleted==F-P<=0 and even<=0
        assert abs(M-T)<=ab<=unit and ab+M-T==2*pos
        lo,hi=Q(a,DEN),Q(a+ap,DEN)
        low,high=Q(c,DEN),Q(c+cd,DEN)
        assert hi<1 and high<1
        if n<=240 or n in (1161,1326,2310):
            vec,alpha,beta=independent(n,b,z,ops)
            assert vec==(A,K,M,T,P,H,bad,square,amp) and lo<=alpha<=hi and low<=beta<=high
        frac=Q(F,A)
        minmargin,maxmargin=(1-hi)*(1-high),(1-lo)*(1-low)
        hk,hc,ht=Q(K,A)-lo,Q(M,A)-low,high*hi-Q(T,A)
        absmax=max(abs(hk),abs(Q(K,A)-hi))+max(abs(hc),abs(Q(M,A)-high))+max(abs(ht),abs(low*lo-Q(T,A)))
        assert minmargin-frac<=maxmargin-frac<=hk+hc+ht<=absmax
        data.append(dict(n=n,b=b,z=z,A=A,K=K,M=M,T=T,P=P,twice_exterior=ext,
            fms_energy=H,double_zero=bad,zero_read=zero,contrast_sum=amp,pair_refund=loss,
            contrast=A-H-bad,off_unweighted=A-square-bad,off_diagonal_only=A-H-loss-bad,
            tie_floor=A-H-(2*n//b+2*ap-2*n//z),
            square_loss=rep,bitmap=squares,delete=deleted,even=even,signed=F,no_mixed=F-T,
            unsigned=A-K-unit,column_absolute=A-K-ab,prime_columns_only=A-K-pre,
            fraction=frac,alpha_lo=lo,alpha_hi=hi,beta_lo=low,beta_hi=high,
            reserve_lo=minmargin,reserve_hi=maxmargin,error_lo=minmargin-frac,error_hi=maxmargin-frac,
            height_hi=hk,contact_hi=hc,mixed_hi=ht,sum_abs_hi=absmax))
    assert [r["n"] for r in data]==[*range(30,20001),*SAMPLES]
    assert all(r["signed"]>0 for r in data)
    ops.update(fifth_axis_cap=sum(t["A"] for t in data),cofactor_row_exact=sum(t["A"] for t in data),
               fifth_pressure_balance=len(data),packet_decomposition=len(data),crossTotal=sum(t["T"] for t in data))
    ops.update(contrast_third_order=sum(t["A"] for t in data),contrast_energy_exact=len(data),
               double_zero_bound=len(data),double_zero_rows=sum(t["double_zero"] for t in data))
    scopes={"all":data,"consecutive":data[:-7],"from_10000":data[9970:]}
    summary={k:bounds(t) for k,t in scopes.items()}
    return dict(all_checks_ok=True,scaled_denominator=DEN,native_operator_receipts=ops,
            sources={s:sha256((HERE/s).read_bytes()).hexdigest() for s in ("packet_sweep.cpp","pulse_bank.hpp")},
            sweep_sha256=sha256(stream).hexdigest(),summary=summary,
            cases=[t for t in data if t["n"] in SAMPLES or t["n"]<=200 or t["no_mixed"]<=0
                   or t["n"] in (210,1161,1326,2310,10000,10388,20000)])


if __name__=="__main__":
    assert __debug__
    print(json.dumps(main(),sort_keys=True,separators=(",",":"),default=str))
