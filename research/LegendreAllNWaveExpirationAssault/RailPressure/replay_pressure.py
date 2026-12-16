"""Clipped chart pressure. Integer intervals enclose every rounded diagnostic."""
from collections import Counter
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
from hashlib import sha256
import json
import sys

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'GammaCrossing'))
import replay_gamma as cells
from replay_powers import pulse,towers,frozen,LARGE
cells.replay_fold.HERE=HERE
UNIT=1<<48
SPLIT={1:(0,1,2),5:(0,),7:(1,),11:(2,)}


def direct(n,starts,initial,live,bill,ops,example):
    src=frozen(n)
    marks={p:[0]*9 for p in src if 3<p<=n}
    assert set(marks)==set(starts)
    grid=cells.direct(n)
    origin=[0]*9
    clean=[0]*9
    real=[0]*9
    s=isqrt(n)
    L=n*n
    for x in range(L+1,L+2*n+1):
        if pulse(2,x) or pulse(3,x):continue
        t=towers(x,src)
        f=[(a,b) for a,b in grid[x] if Q(2*a*b,x).denominator==x]
        k=SPLIT[x%12][0]
        depth=sum(sum(int(pulse(p**h,v)) for h in range(1,v.bit_length()+1)) for p,v in t)
        p0=t[0][0]
        divisors=[p for p,e in t if p<=n]
        for j,w in enumerate([1,int(depth>1),2*int(depth%2==0)]):
            i=3*k+j
            origin[i]+=w*len(f)
            if p0<=s:
                marks[p0][i]+=w*len(f)
            else:
                clean[i]+=w*len(f)
                for p in divisors:
                    marks[p][i]+=w*len(f)
                    real[i]+=w*len(f)
        for p in divisors:
            for a,b in f:
                assert k in SPLIT[p%12] and pulse(p,x)
                assert not pulse(p,a) and not pulse(p,b)
                slope=next(j for j in range(1,p) if pulse(p,p*a+b*j-a))
                assert pulse(p,p*p+slope*slope+[1,3,-3][k])
                ops["split_slope"]+=1
                if not example and n==210 and p>s:
                    example.update(N=n,x=x,k=[1,3,-3][k],a=a,b=b,wave=x//30,slot=x%30,
                          offset=x-L,p=p,cofactor=x//p,residual=x%p,slope=slope)
    assert (marks,origin,clean,real)==(starts,initial,live,bill)
    ops["independent_charts"]+=1


def analyze(n,initial,live,bill,starts,keep):
    # Exact early product. Floor errors per late column are < live/UNIT.
    s=isqrt(n)
    rate=[0]*3
    lo=[0]*3
    num=[0]*3
    abs_price=[0]*9
    octaves=Counter()
    early=initial[:]
    factors=[Q(1)]*3
    absolute=[Q(0)]*9
    drift=[Q(0)]*9
    clipped=[0]*9
    for p,hits in starts.items():
        if p<=s:
            for k in SPLIT[p%12]:
                f=Q(p-1,p+1)
                factors[k]*=f
                for j in range(3*k,3*k+3):
                    loss=hits[j]-(1-f)*early[j]
                    drift[j]=f*drift[j]+loss
                    absolute[j]=f*absolute[j]+abs(loss)
                    early[j]-=hits[j]
        else:
            r=2*UNIT//(p+1)
            for k in SPLIT[p%12]:
                rate[k]+=r
                num[k]+=1
                if keep:lo[k]+=Q(2,p+1)
                j=3*k
                for c in range(j,j+3):clipped[c]+=UNIT*hits[c]-r*live[c]
                v=UNIT*hits[j]-r*live[j]
                abs_price[j]+=abs(v)
                octaves[k,p.bit_length()]+=v
    assert early==live
    if keep:
        for k in range(3):
            assert Q(rate[k],UNIT)<=lo[k]<=Q(rate[k]+num[k],UNIT)
    vals=[]
    for j in range(3):
        cols=list(range(j,9,3))
        A=sum(factors[k]*initial[i] for k,i in enumerate(cols))
        F=sum(live[i] for i in cols)
        B=sum(bill[i] for i in cols)
        E=sum(absolute[i] for i in cols)
        D=B-Q(sum(rate[k]*live[i] for k,i in enumerate(cols)),UNIT)
        err=Q(sum(num[k]*live[i] for k,i in enumerate(cols)),UNIT)
        assert err<Q(1,100)
        row=dict(initial=sum(initial[j::3]),live=F,contact=B,margin=F-B,
             nominal=str(A),late_hi=str(D),late_lo=str(D-err),early_abs=str(E),
             signed_ok=4*D<F,positive_floor=F>B)
        dlo=D-err
        slo=shi=Q(B-F)
        for k,i in enumerate(cols):
            ai=factors[k]*initial[i]
            slo+=(1-Q(rate[k]+num[k],UNIT))*ai
            shi+=(1-Q(rate[k],UNIT))*ai
            assert ai==live[i]+drift[i]
        assert D==Q(sum(clipped[i] for i in cols),UNIT)
        assert shi==D+sum((1-Q(rate[k],UNIT))*drift[i] for k,i in enumerate(cols))
        worst=max(rate[k]+num[k] for k in range(3))
        lower=(1-Q(worst,UNIT))*A
        upper=(1-Q(max(rate),UNIT))*A
        row.update(combined_ok=shi<lower,combined_fails=slo>=upper,combined_hi=str(shi),
             combined_lo=str(slo),combined_quarter=4*shi<A,combined_quarter_fails=4*slo>=A,
             reserve_lo=str(lower),reserve_hi=str(upper))
        assert shi>=slo and D>=dlo and worst<UNIT

        if j==0:
            ac=Q(sum(abs_price),UNIT)
            ay=Q(sum(map(abs,octaves.values())),UNIT)
            ab=Q(sum(abs(UNIT*bill[i]-rate[k]*live[i]) for k,i in enumerate(cols)),UNIT)
            ehi=sum((1-Q(rate[k],UNIT))*absolute[i] for k,i in enumerate(cols))
            elo=sum((1-Q(rate[k]+num[k],UNIT))*absolute[i] for k,i in enumerate(cols))
            row.update(column_off_pass=ac+err+ehi<lower,column_off_fail=ac-err+elo>=upper,
               octave_pass=ay+err+ehi<lower,octave_fail=ay-err+elo>=upper,
               pooled_pass=ab+err+ehi<lower,pooled_fail=ab-err+elo>=upper,
               column_off_hi=str(ac+err+ehi),column_off_lo=str(ac-err+elo),
               signed_worst=D<(1-Q(worst,UNIT))*F,early_loss=str(A-F),chart_abs=str(ab),dyadic_abs=str(ay),column_abs=str(ac),
               abs_ok=4*(ac+err)+E<A,abs_fails=4*(ac-err)+E>=A,
               dyadic_ok=4*(ay+err)+E<A,chart_ok=4*(ab+err)+E<A,
               late_only_ok=4*(ac+err)<F,late_only_fails=4*(ac-err)>=F,
               reference_ok=4*max(rate[k]+num[k] for k in range(3))<=3*UNIT)
        vals.append(row)
    return dict(charts=[dict(shift=d,initial=initial[3*k],live=live[3*k],contact=bill[3*k],
                     rate_lo=rate[k],rate_hi=rate[k]+num[k]) for k,d in enumerate((1,3,-3))],
                **dict(zip(["physical","deleted","even"],vals,strict=True)))


def run():
    raw=cells.replay_fold.sweep("pressure_scan.cpp")
    baseline=cells.replay_fold.sweep("../ConicPairs/pair_scan.cpp")
    old=json.loads((HERE.parent/"ConicPairs/receipt_pairs.json").read_text())
    assert sha256(baseline).hexdigest()==old["sha256"]
    samples={}
    ops=Counter()
    passed=Counter()
    runs=[]
    fallback=[]
    example={}
    for a,t in zip(raw.splitlines(),baseline.splitlines(),strict=True):
        n,*r=map(int,a.split())
        n0,P,F,B,deleted,even,*_=map(int,t.split())
        assert n==n0 and P>0
        runs.append(n)
        starts={r[i]:r[i+1:i+10] for i in range(27,len(r),10)}
        assert len(r)==27+10*len(starts)
        initial,live,bill=r[:9],r[9:18],r[18:27]
        if n<=99 or n in (210,291,540):
            direct(n,starts,initial,live,bill,ops,example)
        keep=n in (30,95,210,2310,3500,*LARGE)
        data=analyze(n,initial,live,bill,starts,keep and n<=3500)
        h=data["physical"]
        assert h["live"]==F and h["contact"]==B
        assert data["deleted"]["margin"]==deleted<=0 and data["even"]["margin"]==even==0
        if not h["signed_ok"] or not h["combined_quarter"]:
            fallback.append(n)
        ops["prime_column_read"]+=1
        for k,v in data.items():
            if k=='charts':continue
            for key,test in v.items():
                if type(test)==bool:passed[k+'_'+key]+=int(test)
        if keep or not h["signed_ok"] or not h["combined_quarter"]:samples[n]=data
    assert example and runs==list(range(30,3501))+LARGE
    assert passed['physical_combined_ok']==passed['deleted_combined_fails']==passed['even_combined_fails']==len(runs)
    for kind in ['column_off','pooled','octave']:
        assert passed['physical_'+kind+'_pass']+passed['physical_'+kind+'_fail']==len(runs)
    return dict(all_checks_ok=True,shells=len(runs),large=LARGE,samples=samples,
        native_operator_receipts=ops,counts=passed,quarter_fallback=fallback,unit=UNIT,example=example,
        ablation="ON keep both signs on the same chart carrier. OFF pay absolute discrepancy by source.",
        projection="One representative per orientation orbit. Complete primitive residue rates "
            "are reference values. The clipped displacement is charged separately.",
        sha256=sha256(raw).hexdigest(),baseline=sha256(baseline).hexdigest(),
        sources={s:sha256((HERE/s).read_bytes()).hexdigest() for s in
            ["pressure_scan.cpp","../CrescentGrid/pulse_bank.hpp","../ConicPairs/pair_scan.cpp",
             "../GammaCrossing/replay_gamma.py","../FoldedWindows/replay_fold.py","../CrescentGrid/replay_powers.py"]})


if __name__=="__main__":
    assert __debug__
    print(json.dumps(run(),sort_keys=True,separators=(',',':')))
