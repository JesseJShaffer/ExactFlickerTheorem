"""Outward rounding of conic Gram and projected tests on the sealed pulse stream."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'RailPressure'))
import replay_pressure as src
src.cells.replay_fold.HERE=HERE
from replay_powers import LARGE
U=1<<60
CASES=("physical","deleted","double_even")


def read(n,row,totals,ops):
    s=isqrt(n)
    F=row[9:18]
    bills=row[18:27]
    A=list(map(Q,row[:9]))
    early=row[:9]
    signs=[0]*9
    halves=[0]*9
    # All sums retain the chart, source, head, and sign at the point of contact.
    M=[0]*3
    num=[0]*3
    bins=defaultdict(lambda:[0,0,0,0])
    acc=[Counter() for _ in range(3)]
    for offset in range(27,len(row),10):
        p=row[offset]
        for k in src.SPLIT[p%12]:
            if p>s:
                M[k]+=2*U//(p+1)
                num[k]+=1
            for i in range(3):
                j=3*k+i
                h=row[offset+1+j]
                if p<=s:
                    signs[j]+=int(h*(p+1)>2*early[j])-int(h*(p+1)<2*early[j])
                    halves[j]+=abs(h*(p+1)-2*early[j])*U//(p+1)
                    A[j]*=Q(p-1,p+1)
                    early[j]-=h
                    continue
                a=acc[i]
                a["hits"]+=h
                e=h*(p+1)-2*F[j]
                if p+1>2*F[j]:
                    a["sparse"]+=h
                    a["tail"]+=U*e//(p+1)
                    a["nt"]+=1
                    continue
                ops["dense_terms"]+=1
                a["ph"]+=p*h
                a["gram"]+=p*e*e*U//((p+1)**2)
                a["upper"]+=p*max(e,0)**2*U//((p+1)**2)
                a["inv"]+=U//p
                a["num"]+=1
                a["dense"]+=U*e//(p+1)
                a["abs"]+=abs(U*e)//(p+1)
                a["raw"]+=h
                key=(i,k,p.bit_length())
                r=bins[key]
                r[0]+=U*e//(p+1)
                r[1]+=U//p
                r[2]+=1
                r[3]+=h
    assert F==early
    result={}
    for i,name in enumerate(CASES):
        a=acc[i]
        dense=a["dense"]
        count=a["num"]
        hits=sum(bills[i::3])
        assert hits==a["hits"]==a["raw"]+a["sparse"]
        cold=sum(A[i::3])
        live=sum(F[i::3])
        # Solve the dense inequality after freezing the true signed early and tail terms.
        # The full matched rate is used since all samples are below the asymptotic onset.
        # equivalent to F-B + Ddense - sum (rmax-r_t)A_t
        lo=hi=U*(live-hits)+dense
        hi+=count
        for k,j in enumerate(range(i,9,3)):
            lo-=(max(x+c for x,c in zip(M,num))-M[k])*A[j]
            hi-=(max(M)-M[k]-num[k])*A[j]
        assert lo<=hi
        rates=Q(sum((U-M[k])*(A[j]-F[j]) for k,j in enumerate(range(i,9,3))),U)
        radius=Q(sum(num[k]*abs(A[j]-F[j]) for k,j in enumerate(range(i,9,3))),U)
        e_low,e_high=rates-radius,rates+radius
        early_up=e_low>0
        early_down=e_high<0
        late_up=dense>0
        late_down=dense+count<0
        totals[name+"_oppose"]+=int((early_up and late_down) or (late_up and early_down))
        totals[name+"_reinforce"]+=int((early_up and late_up) or (early_down and late_down))
        totals[name+"_both_cost"]+=int(early_up and late_up)
        bandcost=poolcost=pcnt=0
        for (ii,k,o),(b,w,c,z) in bins.items():
            if ii!=i:continue
            bandcost+=max(abs(b),abs(b+c))
            poolcost+=(max(0,b+c)**2)//w+1
            pcnt+=c
        assert pcnt==count
        # Cauchy with weight 1/p. Use upper endpoints throughout.
        def test(label,hi_val,square=False):
            totals[name+"_"+label]+=int(lo>0 and hi_val<lo*lo if square else hi_val<lo)
            if i:assert not (lo>0 and hi_val<lo*lo if square else hi_val<lo)
        test('signed',dense+count)
        # The centered joint term is preserved before its positive part.
        test('joint_positive',max(0,dense+count+U*e_high)-U*e_low)
        test('separate_positive',max(0,dense+count)+U*(max(0,e_high)-e_low))
        test('raw',U*a["raw"])
        test('abs',a["abs"]+count)
        test('octave_abs',bandcost)
        test("fanocs",(a["inv"]+count)*(a["gram"]+count),True)
        test("directedcs",(a["inv"]+count)*(a["upper"]+count),True)
        test("pooledcs",(a["inv"]+count)*poolcost,True)
        def bounds(v,d,b):
            if not d:return None
            return [str(Q(v,U*d)),str(Q(v+b,U*d))]
        if a['ph']:
            totals[name+"_ratio_defined"]+=1
            for cap in (1,2,3,4,6,8,16):
                totals[name+"_fano_le_"+str(cap)]+=int(a["gram"]+count<=cap*U*a["ph"])
        result[name]=dict(F=live,B=hits,A=str(cold),early_mid=str(rates),
            early_radius=str(radius),
            B_dense=a['raw'],B_sparse=a['sparse'],ph=a['ph'],cols=count,
            fano=bounds(a['gram'],a['ph'],count),positive_ratio=bounds(a['upper'],a['ph'],count),
            dense_delta=bounds(dense,1,count),tail_delta=bounds(a["tail"],1,a["nt"]),
            per_prime_abs=bounds(a['abs'],1,count),octave_abs_upper=str(Q(bandcost,U)),
            inverse=bounds(a['inv'],1,count),energy=bounds(a['gram'],1,count),
            projected_positive_energy_upper=str(Q(poolcost,U)),budget=[str(lo/U),str(hi/U)],
            early_sign_counts=signs[i::3],raw_early_abs_lower=str(Q(sum(halves[i::3]),U)))
    return result


def main():
    raw=src.cells.replay_fold.sweep("../RailPressure/pressure_scan.cpp")
    sha=sha256(raw).hexdigest()
    assert sha==json.loads((HERE.parent/"RailPressure/receipt_pressure.json").read_text())['sha256']
    totals=Counter()
    ops=Counter()
    samples={}
    ns=[]
    for r in raw.splitlines():
        n,*row=map(int,r.split())
        ns.append(n)
        result=read(n,row,totals,ops)
        if n in LARGE or n in (30,60,210,2310,3500):samples[n]=result
    assert ns==list(range(30,3501))+LARGE
    return dict(all_checks_ok=True,source=sha,shells=len(ns),unit=U,
        counts=totals,native_operator_receipts=ops,operator="ProjectiveChart.comb_contact_exact on pressure_scan.cpp first and late pulse counts",samples=samples,control=CASES,
        test="Same signed early error and same signed subunit terms. Compare upper prices with the lower endpoint of the remaining dense budget on each control separately. Intervals enclose exact rationals.")
if __name__=="__main__":
    assert __debug__
    print(json.dumps(main(),sort_keys=True,separators=(",",":")))
