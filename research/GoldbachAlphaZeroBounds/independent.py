"""Independent exact check via address polynomial multiplication and integer local factors."""
from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
import json
from math import factorial, isqrt, prod
from pathlib import Path

HOME = Path(__file__).resolve().parent


def abort(s):
    raise ValueError(s)


def read(path):
    return json.loads(path.read_bytes(), parse_float=abort, parse_constant=abort)


def key(v):
    return sha256(('%x/%x' % (v.numerator, v.denominator)).encode()).hexdigest()


def bank(limit):
    # Trial divisors only through the square frontier of the current address.
    primes = [2]
    for n in range(3,limit+1,2):
        for p in primes:
            if p*p>n:
                primes.append(n)
                break
            if n%p==0:
                break
    return primes


def convolution(P,stop):
    # Coefficient at (m-1)+j is the number of increasing pairs separated by 2j.
    # Three bytes per coefficient, hence no carries from lower coefficients.
    m = stop//2
    assert len(P)<1<<24
    a,b = bytearray(3*m),bytearray(3*m)
    for p in P:
        i = p//2
        a[3*i] = b[3*(m-1-i)] = 1
    c = (int.from_bytes(a,'little')*int.from_bytes(b,'little')).to_bytes(3*(2*m-1),'little')
    def count(j):
        i = 3*(m-1+j)
        return int.from_bytes(c[i:i+3],'little')
    assert count(0)==len(P)
    return count


def readings(n):
    j = n.bit_length()-1
    v = 1<<j
    lo = Q(j*842,1215) + Q(3*(n-v)*(n+v),n*n+4*n*v+v*v)
    hi = Q(j*23581,34020) + Q((n-v)*(n+5*v),2*v*(2*n+v))
    return lo,hi


def price(e,head,p0,size,steps,qs):
    # Multiply the literal per-prime numerators over a common denominator.
    active = [p for p in head if p!=2 and e%p]
    den = prod((p-2)*(p-2) for p in active)
    A,B = {},{}
    for k in range(2,p0+1,2):
        A[k] = prod((p-1)*((p-3) if k%p else (p-2)) for p in active)
        B[k] = prod((p-2)*(p-2) if k%p else (p-1)*(p-1) for p in active)
    base = readings(e)[0]
    tilt,raw,control,ratios = [],[],[],[]
    for q in qs:
        a = Q(q*sum(h*A[k] for k,h in steps[q]),q-1)
        b = Q(q*sum(h*B[k] for k,h in steps[q]),q-1)
        top = readings(q)[1]
        w = Q(1215,2057)*base/max(base/2,base-top)
        assert 0<w<=Q(2430,2057)
        ratios.append(w)
        tilt.append(a*w*w)
        raw.append(a)
        control.append(b)
    # Sum in a tree to avoid the quadratic cost of growing denominators.
    def add(seq):
        if len(seq)==1:
            return seq[0]
        j = len(seq)//2
        return add(seq[:j])+add(seq[j:])
    scale = Q(1,den*size*size)
    return add(tilt)*scale,add(raw)*scale,add(control)*scale,add(ratios),max(ratios)


def check(row,P,head,rungs,steps):
    e,c,b = (row[k] for k in ('E','C3','p0'))
    assert c*c*c<=e<(c+1)*(c+1)*(c+1) and head[-1]<=c<b
    assert len(P)==row['P_card'] and b*b==row['P2'] and isqrt(e)==row['sq']
    assert row['MUR']==['A1','A2','A3','A1','A3','A2'][e%12//2] and not e%2
    # Test every reflected address directly, then enumerate the upper cofactors.
    S = {x for x in P if all((e-x)%p for p in head)}
    s = len(S)
    assert s==row['s']>2
    qs = [q for q in P if q*q<=e and e%q]
    div = [q for q in P if q*q<=e and e%q==0]
    assert len(qs)==row['Q_card'] and div==row['Qdiv'] and len(div)<=2
    assert sorted(S.intersection(div))==row['hits']
    d = len(row['hits'])
    assert d==row['D']<=2
    n,slots = {},dict.fromkeys(S,0)
    for q in qs:
        low = (e-b*b)//q+1
        n[q] = 0
        for u in range(low+(1-low%2),(e-7)//q+1,2):
            x = e-q*u
            if x in S:
                n[q] += 1
                slots[x] += 1
    assert max(slots.values())<=2
    assert [Counter(slots.values())[j] for j in range(3)]==row['incidence']
    for t,r,x,q,u,rem in row['addresses']:
        assert x==30*t+r and 0<=r<30 and x in S and e-x==q*u and not rem
        assert q in n or q==x in row['hits']
    tot = sum(n.values())
    diag = sum(q*n[q] for q in qs)
    mass = sum(q*n[q]*n[q] for q in qs)
    assert (tot,diag,mass,mass-diag)==tuple(row[k] for k in ('sum_nr','sum_qnr','sum_qnr2','T'))
    def rung(q):
        j = (isqrt(1+4*q)-1)//2
        return max(j*(j+1),rungs[bisect_right(rungs,q)-1])
    H = sum(Q(1,q) for q in qs)
    h = sum(Q(cnt,k) for k,cnt in Counter(map(rung,qs)).items())
    assert 0<H<=h
    M,raw,off,tilt,top = price(e,head,b,len(P),steps,qs)
    const = Q(2430*len(qs),2057*s)
    assert str(top)==row['f28_max']
    ss = s*s
    values = dict(H=H,h_pronic=h,linear_zero=Q(diag,ss),pair_zero=Q(mass-diag,ss),
                  L2_F28_pade=tilt/s,L2_const=const,M3_cof_pade=M*ss,pair0_M3_raw=raw,
                  alpha0_actual_h=h*mass/((s-d)*(s-d)))
    assert {k:key(v) for k,v in values.items()}==row['sha'],e
    def fixed(v):
        return int(v*1000000000000000000)
    budget = (s-d-h*s)*(s-d-h*s)/h-ss*H+2*s*tot-diag
    assert budget>0 and row['off_m1_ratio']==fixed(off*ss/budget)
    assert row['off_m1_budget']==(off*ss<budget)
    assert row['off_raw_contains']==(raw*ss>=mass-diag)
    for keyname,a,p in (('C1',const,11*M/10),('all',11*const/10,5*M/4)):
        left = h*(a+p)*ss
        O1,O2,cost = diag<=a*ss,mass-diag<=p*ss,left<(s-2)*(s-2)
        v,w = left/((s-d)*(s-d)),left/((s-2)*(s-2))
        assert row[keyname]==dict(o1=O1,o2=O2,strict=cost,passes=O1 and O2 and cost,
            product=fixed(left/ss),actual_D=fixed(v),cap_D2=fixed(w),actual_sha=key(v),cap_sha=key(w))
        if keyname=='all' or e>223093290:
            assert O1 and O2 and cost
            assert v <= (Q(3685,10000) if keyname=='C1' else Q(5211,10000))
            assert v<=w<1
    return len(qs)


def main():
    assert __debug__
    path = HOME.parent/'v3_35B_Goldbach_Excess_Survey2_Lab/receipt_gb_excess_survey2.json'
    receipt = read(HOME/'receipt_alpha0.json')
    assert receipt['source_sha256']==sha256(path.read_bytes()).hexdigest()
    rows = receipt['rows']
    assert sorted(r['E'] for r in rows)==sorted(r['E'] for r in read(path)['rows'])
    assert len(rows)==len(set(r['E'] for r in rows))==72
    primes = bank(max(r['P2'] for r in rows))
    rungs = sorted({factorial(k) for k in range(10)}|{prod(primes[:k]) for k in range(10)})
    total = 0
    for b in sorted(set(r['p0'] for r in rows)):
        part = [r for r in rows if r['p0']==b]
        i = primes.index(b)
        P = primes[i:bisect_left(primes,b*b)]
        assert P[-1]>max(r['sq'] for r in part)
        count = convolution(P,b*b)
        steps = {q:[(2*j,2*count(q*j)) for j in range(1,(P[-1]-P[0])//(2*q)+1)]
                 for q in P if q<=max(r['sq'] for r in part)}
        for r in part:
            total += check(r,P,primes[:i],rungs,steps)
    assert total==157846
    print('Independent check PASS for 72 inputs,',total,'late cells, 648 rational fingerprints and both denominator tests')


if __name__=='__main__':
    main()
