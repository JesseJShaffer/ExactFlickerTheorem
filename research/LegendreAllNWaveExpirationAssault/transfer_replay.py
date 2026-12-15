"""Vertical transfer of the full priced shell to #163 quotient columns.

The price is a logarithm bracket. floor(k log2 p) has numerator
bit_length(p multiplied k times)-1. No floating point or external prime test.
"""
from math import prod
from collections import Counter
from fractions import Fraction as Q
from rank_replay import collect

K=256


def price(x):
    # Two blocks of four square steps, exactly K copies.
    z=x
    for _ in range(8):
        z*=z
    return z.bit_length()-1


def rise(z,d):
    t,r=divmod(z,d)
    return d*(t*(t-1)//2)+r*t


def physical_area(X,H,L,d):
    # Sum of all L quotient shifts, endpoint convention (X+s, X+s+H].
    def read(z):
        return rise(z+L,d)-rise(z,d)
    held=read(X+H)-read(X)
    assert abs(d*held-L*H)*4<=d*d
    return held


def trial(n,frozen,pulse,registers,crest):
    X=n*n
    L=n//3
    H=2*n-L
    Y=X+2*n
    bank=frozen(n)
    sizes=[i for i in (3,4,5,6) if prod(bank[:i])<=n]
    cuts={1,2,3,4,5,6,7,9,10,11,13,15,25,30,n}
    heads={}
    for i in sizes:
        qset=bank[:i]
        w=prod(qset)
        divs={1:1}
        for p in qset:
            divs.update({p*d:-v for d,v in divs.items()})
        heads[w]=qset,divs,prod(p-1 for p in qset)
        cuts.update(divs)
    # Peel on the physical address once. All divisors are read on this one table.
    addresses=[]
    witness={}
    for x,P,f in collect(n,bank,pulse):
        r=x-X
        hold=min(r,L)-max(0,r-H)
        k,j,_,ell,_,s,B=registers(f)
        assert hold>=0 and k+2*B+3*ell==sum(f.values()) and k+j+ell-s==len(f)
        v=x//P
        assert P==1 or (P>n and v<=n and pulse(P,x))
        addresses.append((P,0 if P==1 else price(P),hold))
        if not witness and P>1 and pulse(30,v) and f[2]>1 and hold:
            witness=dict(x=x,wave=x//30,slot=x%30,P=P,j=v,hold=hold,rank=k+2*B+3*ell,
                         support=k+j+ell-s,hits=list(f.items()))
    values={}
    counters=Counter()
    for d in sorted(cuts):
        V=count=mass=all_price=0
        seen=Counter()
        for v in range(X//d+1,Y//d+1):
            x=v*d
            p,fee,hold=addresses[x-X-1]
            assert pulse(d,x) and (p==1 or pulse(p,v))
            V+=fee*hold
            count+=int(p>1)*hold
            mass+=hold
            all_price+=price(v)*hold
        assert mass==physical_area(X,H,L,d)
        small=tall=weights=hits=0
        for p in bank:
            u=p
            while u<=Y//d:
                a=physical_area(X,H,L,d*u)
                cost=price(p)*a
                weights+=a
                hits+=int(a>0)
                if u==p:
                    small+=cost
                else:
                    tall+=cost
                u*=p
        # Independent quotient read. All prime powers are necessary.
        lower=all_price-small-tall-weights
        upper=all_price+mass-small-tall
        assert lower<=V+count and V<=upper
        values[d]=dict(V=V,exterior=count,mass=mass,tall=tall,source_depth_hits=hits,
                       all_price=all_price,small=small,lower=lower,upper=upper)
        counters['external_intervals']+=1
        counters['stripped_power_failures']+=int(all_price-small-weights>V+count)
    for d,a in values.items():
        a['delta']=values[1]['V']-d*a['V']
        a['correction']=a['delta']-price(d)*L*H
        a['low']=a['correction']-d*a['exterior']-L*H
        a['high']=a['correction']+values[1]['exterior']
    def val(d):
        return values[d]['V']
    C=val(1)-val(2)-val(3)-val(5)+val(30)
    data={}
    for W,(primes,divs,phi) in heads.items():
        D=W-phi
        U=W*sum(sign*val(d) for d,sign in divs.items())-phi*val(1)
        on=U-D*C
        direct=0
        rows=Counter()
        for i,(p,fee,hold) in enumerate(addresses):
            if p==1 or hold==0:
                continue
            x=X+i+1
            j=x//p
            assert x==p*j
            unit=int(all(not pulse(q,j) for q in primes))
            a=crest(j)-crest(j-1)
            coeff=W*unit-phi-D*a
            if j==1:
                assert coeff==0
                continue
            direct+=coeff*fee*hold
            rows['plus_hold']+=max(coeff,0)*hold
            rows['minus_hold']+=max(-coeff,0)*hold
            rows['terms']+=int(coeff!=0)
            rows['unsigned']+=abs(coeff*fee*hold)
        assert on==direct
        target=Q(phi,D)*sum(Q(price(q),q-1) for q in primes)
        base=sum(Q(price(q),q) for q in (2,3,5))-Q(price(30),30)
        predict=target-base
        def encode(r):
            return [r.numerator,r.denominator]
        data[W]=dict(U=U,C=C,D=D,raw=on,price_per_cell=encode(Q(on,D*K*L*H)),
                     predicted_per_cell=encode(predict/K),
                     residual_per_cell=encode((Q(on,D*L*H)-predict)/K),counts=rows)
    return dict(K=K,n=n,L=L,H=H,stats=counters,trace=witness,columns=values,rulers=data)


def run(frozen,pulse,registers,crest):
    return dict(rows=[trial(n,frozen,pulse,registers,crest) for n in [210,1000,2310,10000,30030,60060]],
        scope="Full shell including j=1. EFT-ON compares the #088 exterior owner to the price on x/d minus the full #171 tower. EFT-OFF drops powers above the first. C uses the signed crest derivative at all addresses. The W correction cancels j=1 algebraically. Heights scaled by 256, lower and upper bracket true owner log-price. Predicted values use lower binary brackets, separate from the exact change.")
