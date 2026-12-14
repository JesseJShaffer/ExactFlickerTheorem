"""Post-opening physical-smooth T2b comparison. Python standard library only."""
from pathlib import Path
from functools import cache
from fractions import Fraction as F
from math import gcd, isqrt, prod
from collections import Counter
import argparse,json,zlib

N=32768
Q=2*N
L=N*N
U=L+Q
S=1<<96

def ceil(a,b):
    return -((-a)//b)

@cache
def reduced_ln(a,b):
    # 2 atanh(z), 0 <= z=(a-b)/(a+b) <= 1/3. Keep outward integer powers.
    assert b<=a<=2*b
    z=F(a-b,a+b)
    zl=z.numerator*S//z.denominator;zh=ceil(z.numerator*S,z.denominator)
    sl=zl*zl//S;sh=ceil(zh*zh,S)
    tl,th=zl,zh;lo=hi=0
    for j in range(45):
        lo+=2*(tl//(2*j+1));hi+=2*ceil(th,2*j+1)
        tl=tl*sl//S;th=ceil(th*sh,S)
    # Tail = 2*(z^91/91+...) <= 2*z^91/91 /(1-z²) <= 9*z^91/364.
    return lo,hi+ceil(9*th,364)

@cache
def ln(t):
    b=t.bit_length()-1
    a,c=reduced_ln(t,1<<b);d,e=reduced_ln(2,1)
    return a+b*d,c+b*e

def sieve(n):
    alive=bytearray([1])*(n+1);alive[:2]=bytes(2)
    for i in range(2,isqrt(n)+1):
        if alive[i]:alive[i*i::i]=bytes(len(alive[i*i::i]))
    return [j for j,v in enumerate(alive)if v]

PRIMES=sieve(N)

@cache
def divisors(n):
    r=n;ds=[1]
    for p in PRIMES:
        if p*p>r:break
        if r%p==0:
            prior=ds.copy();v=1
            while r%p==0:
                r//=p;v*=p
                ds.extend(k*v for k in prior if k*v<=Q)
    if r>1:ds.extend(k*r for k in tuple(ds) if k*r<=Q)
    return ds

@cache
def shell():
    residue=list(range(L+1,U+1))
    vals=[[] for _ in residue]
    for p in PRIMES:
        for j in range((-L-1)%p,Q,p):
            e=0
            while residue[j]%p==0:
                residue[j]//=p;e+=1
            assert e
            vals[j].append((p,e))
    return residue,vals

@cache
def basis(w):
    remain,vals=shell();mix=Counter();smooth=set();count=Counter();K=Counter();pop=P=0
    for j,q in enumerate(remain):
        m=L+1+j
        if gcd(m,w)!=1:continue
        pop+=1
        K.update(dict(vals[j]))
        if q==1:smooth.add(m)
        elif q==m:P+=1
        else:
            d=m//q;assert 2<=d<=N and q>N;mix[d]+=1
    allrows=[d for d in range(1,Q+1) if gcd(d,w)==1 and (d<=N or len(divisors(d))!=2)]
    for d in allrows:
        count[d]=sum((U//(a*d)-L//(a*d))*sgn for a,sgn in ([(1,1),(2,-1)] if w==2 else [(1,1),(2,-1),(3,-1),(6,1)]))
    assert count[1]==pop and P==3115
    ll,lh=ln(L)
    B=(pop*ll -sum(e*ln(p)[1]for p,e in K.items()),
       pop*lh -sum(e*ln(p)[0]for p,e in K.items()))
    return count,mix,smooth,B,P

def check_law(data,model,allowed):
    freq,observed,smooth,B,P=model;rows=Counter();lo=hi=total_prime=0
    ids=set()
    for key,v in data:
        assert key not in ids and isinstance(v,int) and v>0
        ids.add(key)
        if key==1:
            total_prime=v
        elif key>1:assert key in allowed
        else:assert -key in smooth
        if key>=1:
            lo+=v*(ln(L)[0]-ln(key)[1]);hi+=v*(ln(L)[1]-ln(key)[0])
        if key<0:
            # All primes of the index of this physical atom are in the head.
            assert shell()[0][-key-L-1]==1
        rows.update({d:v for d in divisors(abs(key))})
    assert set(rows)<=set(freq)
    assert all(rows[d]==b for d,b in freq.items())
    return (total_prime,lo-B[1],hi-B[0])

def maximize_dual_price(y,inv,t,model,allowed):
    freq,mix,smooth,B,P=model
    def price(c):return sum(y.get(j,0) for j in divisors(abs(c)))
    def logrange(c):
        if c<0:return 0,0
        return ln(L)[0]-ln(c)[1],ln(L)[1]-ln(c)[0]
    assert set(y)<=set(freq) and all(isinstance(v,int)for v in y.values())
    # A zero incidence at d directly forces x_d=0, even with no explicit cap.
    spend=[1,*allowed,*(-m for m in smooth)];excess=0
    for c in spend:
        ll,lh=logrange(c)
        excess=max(excess,price(c)*S+max(t*ll,t*lh) - (S*inv if c==1 else 0))
    obj=sum(y.get(d,0)*v for d,v in freq.items())*S
    obj+=min(t*B[0],t*B[1])-freq[1]*excess
    return F(obj,inv*S),F(excess,inv*S)

def report(case,D):
    w=case['W'];model=basis(w);rows,observed,smooth,B,P=model
    allowed=sorted(observed) if case['observed_mixed'] else [d for d,b in rows.items() if 2<=d<=N and b]
    physical=[[1,P]]+[[d,c]for d,c in observed.items()]+[[-m,1] for m in smooth]
    phys=check_law(physical,model,set(allowed))
    a=sum(ln(m)[0]-ln(L)[1] for m in smooth);b=sum(ln(m)[1]-ln(L)[0] for m in smooth)
    assert 0<a<=b and max(a,phys[1])<=min(b,phys[2])
    I,big,small=[check_law(v,model,set(allowed)) for v in case['atoms']]
    bound,cost=maximize_dual_price(dict(case['incidence_dual']),1,0,model,allowed)
    assert cost==0 and bound==I[0]
    J,repair=maximize_dual_price(dict(case['budget_dual']),D,case['budget_price'],model,allowed)
    p,a1,a2=big;q,b1,b2=small
    assert p+1==q and b2<0<a1
    upper=p+F(a2,a2-b2)
    assert I[0]<J<=upper and upper-J<F(1,10**8)
    G=10**6
    return dict(W=w,observed_mixed_only=case['observed_mixed'],physical_primes=P,
       physical_smooth_addresses=len(smooth),distinct_physical_profiles=len({tuple(sorted(divisors(m))) for m in smooth}),
       legal_positive_mixed_columns=len(allowed),divisor_rows=len(rows),
       incidence_only_exact_target_min=I[0],incidence_dual_worst_violation=str(cost),
       directed_budget_min_target_lower_micro=J.numerator*G//J.denominator,
       directed_budget_min_target_upper_micro=ceil(upper.numerator*G,upper.denominator),
       dual_worst_violation_before_uniform_repair=str(repair),
       integer_primal_low_target=p,integer_primal_high_target=q,
       low_target_charge_minus_B_enclosure=[str(F(a1,S)),str(F(a2,S))],
       high_target_charge_minus_B_enclosure=[str(F(b1,S)),str(F(b2,S))],
       genuine_physical_residual_micro=[a*G//S,ceil(b*G,S)])

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('output')
    args=parser.parse_args();data=json.loads(zlib.decompress(Path(__file__).with_name('t2b_certificates.zlib').read_bytes()))
    results=[report(c,data['den']) for c in data['cases']]
    Path(args.output).write_text(json.dumps(dict(N=N,evidence_class='CERTIFIED_FINITE',phase='post_open',cap='uncapped',rows=results),sort_keys=True,indent=2)+'\n')
if __name__=='__main__':main()
