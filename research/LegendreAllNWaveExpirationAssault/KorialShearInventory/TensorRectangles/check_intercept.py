"""The two label means removed by differencing. Same shell, no prime detection input to the tests."""
from collections import Counter
from math import prod
from pathlib import Path
from fractions import Fraction as Q
import json
from check_rectangles import load, frozen, pulse, losses, V

HERE=Path(__file__).resolve().parent


def measure(n,lo,hi,rows,mixed,kind,tally):
    keep=[i for i,v in rows.items() if kind=="physical" or
          (v[4]>1 if kind=="delete" else v[4]%2==0)]
    mask=set(keep)
    A=len(mask)
    edges={(p,q) for i,p,q in mixed if i in mask}
    H=len(edges)
    L=sum(rows[i][1] for i in mask)
    U=sum(len(rows[i][0])-rows[i][1] for i in mask)
    P=sum(rows[i][4]==1 for i in mask)
    C=sum(rows[i][3] for i in mask)
    G=2*L+U
    K=sum((10*k-7)*(5*(len(ps)-k)-2) for ps,k,*_ in (rows[i] for i in mask))
    assert H==sum(rows[i][1]*(len(rows[i][0])-rows[i][1]) for i in mask)
    assert K==14*A-20*L-35*U+50*H
    assert 50*P==36*A-15*G+K+50*C
    # Recover the fixed centers on the original tensor by adding back their shifts.
    a=sum(V//p for p in lo)
    d=sum(V//q for q in hi)
    B=(V-a)*(V-d)*A
    F=(V-d)*(V*L-a*A)
    R=(V-a)*(V*U-d*A)
    X=H*V*V-a*V*U-d*V*L+a*d*A
    assert B-F-R+X+C*V*V==P*V*V
    if n<=120 or n==210:
        # Full common denominators, independent of the rounded directions.
        s,t=prod(lo),prod(hi)
        a0=sum(s//p for p in lo)
        b0=sum(t//p for p in hi)
        h=0
        for i in keep:
            w,r=divmod(n*n+i,30)
            X1=sum((p*pulse(p,30*w+r)-1)*(s//p) for p in lo)
            X2=sum((p*pulse(p,30*w+r)-1)*(t//p) for p in hi)
            h+=(10*X1+10*a0-7*s)*(5*X2+5*b0-2*t)
            tally["intercept_native_rows"]+=1
        assert h==s*t*K
    # The lower half of the error interval rules out projection-only successes.
    l,h,_,_=losses(lo,hi,edges)
    # The exact reciprocal sums are inside this box. Each signed term is
    # affine in either coordinate with the other held fixed, hence determined
    # by a convex combination of the four extreme readings.
    cs=[((V-j)*(V-i)*A,(V-j)*(V*L-i*A),(V-i)*(V*U-j*A),
         H*V*V-i*V*U-j*V*L+i*j*A)
        for i in (a,a+len(lo)) for j in (d,d+len(hi))]
    def amin(w):
        return max(0,min(w),-max(w))
    upper=sum(max(map(abs,column)) for column in list(zip(*cs))[1:])
    lower=sum(amin(column) for column in list(zip(*cs))[1:])
    assert lower<=abs(F)+abs(R)+abs(X)<=upper
    assert min(c[0] for c in cs)*256>=33*A*V*V
    valid=256*upper<33*A*V*V
    assert valid or 256*lower>=33*A*V*V
    assert G>2*A or K< -5*A or 50*P>=A+50*C
    tally["tensorCharge_box"]+=1
    hits=[G<=2*A,K>=-5*A,G<=2*A and K>=-5*A and A>0,
          B>abs(F)+abs(R)+abs(X),G<=2*A and K*V-50*h>=-5*A*V and A>0,
          36*A>15*G+abs(K),valid]
    assert (K*V-50*l>=-5*A*V)==(K*V-50*h>=-5*A*V)
    assert not any(hits[2:]) or 0<P
    if kind!="physical":
        assert P==0
    tally["signed_center"]+=1
    return dict(A=A,G=G,K=K,L=L,U=U,C=C,H=H,P=P,tests=[int(v) for v in hits],
                dyadic=[B,F,R,X],debit=[lower,upper])


def case(n,tally):
    b,z,T,rows,_,mixed,_=load(n,tally)
    bank=frozen(n)
    lo=[p for p in bank if b<p<=z]
    hi=[p for p in bank if z<p]
    r={k:measure(n,lo,hi,rows,mixed,k,tally) for k in ("physical","delete","even")}
    assert r["physical"]["P"]==T["P"]
    assert r["physical"]["G"]==r["delete"]["G"]
    assert r["physical"]["K"]-r["delete"]["K"]==14*T["P"]
    return dict(n=n,**r)


def digest(rows,mode):
    h=[(r["n"],r[mode]) for r in rows]
    def ratio(k,n):
        return Q(n[k],n["A"])
    def extreme(f,k):
        v,n=f((ratio(k,s),n) for n,s in h)
        return [n,v.numerator,v.denominator]
    ddebit=max((Q(r['debit'][1],r["A"]*V*V),n) for n,r in h)
    return dict(worst=[ddebit[1],(ddebit[0]*10**9).__ceil__()],passed=list(map(sum,zip(*(v["tests"] for _,v in h)))),
                G_max=extreme(max,"G"),K_min=extreme(min,"K"),K_max=extreme(max,"K"),
                first_miss=next((n for n,s in h if not s["tests"][2]),None))


if __name__=="__main__":
    assert __debug__
    seed=[r["n"] for r in json.loads((HERE/"receipt_rectangles.json").read_text())["rows"]]
    more=sorted((set(range(320,1025))|{p**3+i for p in (11,13,17,19,23,29,31,37)
                                  for i in (-1,0,1)})-set(seed))
    tally=Counter()
    rows=[case(n,tally) for n in seed+more]
    names=["G","K","joint","absolute_dyadic","projected_joint","absolute_K","below_33_256"]
    checks={k:{m:digest(v,m) for m in ("physical","delete","even")}
            for k,v in (("original",rows[:len(seed)]),("extra",rows[len(seed):]))}
    print(json.dumps(dict(native_operator_receipts=tally,all_checks_ok=True,summary=checks,
               rows=rows,initial=len(seed),tests=names,unit=V),sort_keys=True,separators=(",",":")))
