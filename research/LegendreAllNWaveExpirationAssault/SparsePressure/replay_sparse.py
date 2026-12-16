"""Every price uses the same signed first-hit propagation and physical shell."""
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
from replay_powers import pulse,towers,frozen,LARGE
U=1<<56


def scale_receipt():
    checks={}
    for j in (2,3,4,8,16,32,40,41,42,43,44,45,46,47,48,50,60,100,1000):
        g=2**j
        # Compare integer exponents. R=2^(2g), B=R^6, N>=R^64.
        assert 2*g>=7 and 2*j<=2*g
        assert 4+48*2*g+3*(1+2*j)<=64*2*g
        assert 2*2*g+j+(1+2*j)<=64*2*g
        assert 7+2*j<=4*g
        ratio=Q((40*j+25)*256*6291456,g)
        assert (ratio<=Q(1,16))==(j>=46)
        checks[j]=str(ratio)
    return checks


def direct(n,live,sparse,ops,example):
    grid=src.cells.direct(n)
    s=isqrt(n)
    bank=frozen(n)
    check=[0]*9
    count=[0]*9
    for x,C in grid.items():
        factors=towers(x,bank)
        if factors[0][0]<=s:continue
        h=sum(sum(pulse(p**i,e) for i in range(1,e.bit_length()+1)) for p,e in factors)
        m=sum(Q(2*a*b,x).denominator==x for a,b in C)
        assert m<=4 and len(factors)<=h<=3
        k=src.SPLIT[x%12][0]
        for j,w in enumerate((m,m*int(h>1),2*m*int(h%2==0)),3*k):
            count[j]+=w
            for p,V in factors:
                if p>n or p+1<=2*live[j]:continue
                u=x//p
                assert pulse(p,x) and not any(pulse(q,u) for q in bank if q<=s)
                check[j]+=w
                ops['checked_sparse_marks']+=1
                if j==3*k and w and n==210 and not example:
                    example.update(N=n,p=p,u=u,x=x,wave=x//30,slot=x%30,offset=x-n*n,
                                   cell_count=m,s=s,t=(5,7,11)[k],chart_mass=live[j])
        ops['coordinate_rows']+=1
    assert count==live and check==sparse


def one(n,x,counts,ops,example):
    s=isqrt(n)
    live=x[9:18]
    hits=x[18:27]
    mass=[Q(h) for h in x[:9]]
    sparse=[0]*9
    expected=[0]*9
    error=[0]*9
    rate=[0]*3
    num=[0]*3
    early=x[:9]
    for r in range(27,len(x),10):
        p=x[r]
        for k in src.SPLIT[p%12]:
            if p>s:
                rate[k]+=2*U//(p+1)
                num[k]+=1
            for j in range(3*k,3*k+3):
                h=x[r+1+j]
                if p<=s:
                    mass[j]*=Q(p-1,p+1)
                    early[j]-=h
                elif 2*live[j]<p+1:
                    sparse[j]+=h
                    ops["subunit"]+=1
                else:
                    expected[j]+=(2*U//(p+1))*live[j]
                    error[j]+=live[j]
                    ops["dense"]+=1
    assert early==live
    if n<=110 or n==210:direct(n,live,sparse,ops,example)
    data={}
    for i,label in enumerate(['physical','deleted','double_even']):
        A=sum(mass[i::3])
        F=sum(live[i::3])
        B=sum(hits[i::3])
        S=sum(sparse[i::3])
        assert S<=B<=3*F
        high=low=Q(U*(B-S)-sum(expected[i::3]))
        low-=sum(error[i::3])
        signed=Q(U*(B-F))
        for k,j in enumerate(range(i,9,3)):
            E=mass[j]-live[j]
            factor=U-rate[k]
            high+=factor*E+max(0,-num[k]*E)
            low+=factor*E-max(0,num[k]*E)
            signed+=factor*mass[j]
        assert low<=high and signed<=(high+U*S)
        def check(key,lower,upper,cut):
            if upper<cut:counts[label+"_"+key]+=1
            elif lower>=cut:counts[label+"_"+key]+=0
            else:raise AssertionError((n,key))
        check("dense",low,high,Q(15,64)*A*U)
        check("sparse",U*S,U*S,A*U/64)
        check("joint",low+U*S,high+U*S,A*U/4)
        count_err=sum(num[k]*mass[j] for k,j in enumerate(range(i,9,3)))
        check("signed_matched",signed-count_err,signed,(U-max(r+v for r,v in zip(rate,num)))*A)
        if i==0:
            assert signed<(U-max(r+v for r,v in zip(rate,num)))*A
        else:
            assert B>=F
        data[label]=dict(F=F,B=B,subunit=S,dense_contacts=B-S,A=str(A),
             dense_delta_lo=str(low/U),dense_delta_hi=str(high/U))
    return data


def main():
    raw=src.cells.replay_fold.sweep("../RailPressure/pressure_scan.cpp")
    old=json.loads((HERE.parent/"RailPressure/receipt_pressure.json").read_text())
    assert sha256(raw).hexdigest()==old["sha256"]
    counts=Counter()
    ops=Counter()
    examples={}
    shells=[]
    samples={}
    for a in raw.splitlines():
        n,*x=map(int,a.split())
        shells.append(n)
        data=one(n,x,counts,ops,examples)
        if n in LARGE or n in (30,210,2310):samples[n]=data
    assert shells==list(range(30,3501))+LARGE and examples
    return dict(all_checks_ok=True,source=old["sha256"],native_operator_receipts=ops,
        example=examples,samples=samples,passes=counts,shells=len(shells),unit=U,
        relative_upper=scale_receipt(),
        ablation="Signed matched keeps all cancellation. Joint pays every subunit contact and drops its reference. Dense and sparse test the two separate allocations below the actual onset.",
        horizon="Only n>=2^(2^53) is charged by the proved one-sixteenth rule. Sampled physical shells are smaller. The exponent checks use no fabricated cells.")


if __name__=="__main__":
    assert __debug__
    print(json.dumps(main(),sort_keys=True,separators=(",",":")))
