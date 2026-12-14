"""Bilateral Extremis on the original physical addresses. All weights are rational."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt, lcm, prod


def pulse(x, p):
    return x//p - (x-1)//p


def extend_bank(limit):
    # #171 extendBankLead. The next block ends before the first possible unseen square.
    bank, lead = [2], 2
    while lead < limit:
        end = min((lead+1)*(lead+1)-1, limit)
        new = []
        for x in range(lead+1, end+1):
            for p in bank:
                if p*p > x:
                    new.append(x)
                    break
                if pulse(x,p):
                    break
            else:
                new.append(x)
        bank.extend(new)
        lead = end
    return bank


def root3(e):
    lo,hi = 0,e
    while hi-lo > 1:
        m = (hi+lo)//2
        if m*m*m <= e:
            lo = m
        else:
            hi = m
    return lo


def paired_sum(terms):
    a = list(terms)
    while len(a)>1:
        a = [a[i]+a[i+1] for i in range(0,len(a)-1,2)] + ([a[-1]] if len(a)%2 else [])
    return a[0] if a else F(0)


def marks(primes):
    anchors,fac,prim = {1},1,1
    for i,p in enumerate(primes,1):
        fac,prim = fac*i,prim*p
        if min(fac,prim)>primes[-1]:
            return sorted(anchors)
        anchors.update((fac,prim))
    raise ValueError('insufficient ruler')


def harmonic(qs, anchors):
    def rung(q):
        a = isqrt(q)
        if a*(a+1)>q:
            a -= 1
        assert a*(a+1) <= q < (a+1)*(a+2)
        return max(a*(a+1),max(r for r in anchors if r<=q))
    h = paired_sum(F(1,rung(q)) for q in qs)
    exact = paired_sum(F(1,q) for q in qs)
    assert 0 < exact <= h
    return exact,h


@lru_cache(None)
def ext03(x):
    m = x.bit_length()-1
    t = F(x,1 << m)
    assert 1 <= t < 2
    l = m*F(842,1215) + 3*(t*t-1)/(t*t+4*t+1)
    u = m*F(23581,34020) + (t-1)*(t+5)/(2*(2*t+1))
    assert 0 < l <= u
    return l,u


def f28(e,q):
    assert q*q <= e < q*q*q
    alpha = min(F(1,2),ext03(q)[1]/ext03(e)[0])
    value = 1/((1+F(842,1215))*(1-alpha))
    assert 0 <= alpha <= F(1,2) and 0 < value <= F(2430,2057)
    return value


@lru_cache(None)
def lower(head,p0):
    stop = p0*p0
    live = bytearray([1])*stop
    live[:7] = bytes(7)
    # Project the multiples into [7,p0²). A repeated strike cannot erase an address twice.
    for p in head:
        for x in range((6//p+1)*p,stop,p):
            live[x] = 0
    addresses = [x for x in range(7,stop,2) if live[x]]
    assert sum(live) == len(addresses) and min(addresses) == p0
    packed = bytearray((stop+15)//16)
    for x in addresses:
        packed[x//16] |= 1 << ((x//2)%8)
    return addresses,int.from_bytes(packed,'little')


def carrier(e,head,p0,late):
    addresses,_ = lower(head,p0)
    top = p0*p0
    assert 2*top<=e
    keep = bytearray([1])*top
    # Quotient shear x = E - q*u, u moving downwards on the reflected upper arm.
    for p in head:
        for x in range(e-p*((e-7)//p),top,p):
            keep[x] = 0
    slots = {x:0 for x in addresses if keep[x]}
    hits,counts,examples = [],{},[]
    for q in late:
        first = e-q*((e-7)//q)
        points = [x for x in range(first,top,q) if x in slots]
        if pulse(e,q):
            assert points == ([q] if q in slots else [])
            hits.extend(points)
        else:
            counts[q] = len(points)
            for x in points:
                assert pulse(e-x,q)
                slots[x] += 1
        if points and (pulse(e,q) or not examples):
            x = points[0]
            wave,slot = divmod(x,30)
            u,rem = divmod(e-x,q)
            assert 30*wave+slot+q*u+rem==e and rem==0
            examples.append([wave,slot,x,q,u,rem])
    assert hits == [p for p in late if pulse(e,p) and p in slots]
    assert len(hits) <= 2 and max(slots.values())<=2
    hist = [sum(v==i for v in slots.values()) for i in range(3)]
    assert hist[1]+2*hist[2] == sum(counts.values())
    return len(slots),hits,counts,hist,examples


@lru_cache(None)
def ordered_steps(head,p0,q):
    # A coincident pair in P_ext has distinct prime entries. Neither is zero mod q.
    _,bits = lower(head,p0)
    return tuple((k,2*(bits & (bits >> (k*q//2))).bit_count())
                 for k in range(2,(p0*p0-8)//q+1,2))


def pair_weights(e,head,p0):
    active = [p for p in head if p >= 5 and not pulse(e,p)]
    b = prod((F((p-1)*(p-3),(p-2)*(p-2)) for p in active),start=F(1))
    has3 = not pulse(e,3)
    m3,m1 = {},{}
    for k in range(2,p0+1,2):
        a,c = F(1),F(1)
        if has3:
            a,c = (F(2),F(4)) if pulse(k,3) else (F(0),F(1))
        for p in active:
            if pulse(k,p):
                a *= F(p-2,p-3)
                c *= F((p-1)*(p-1),(p-2)*(p-2))
        m3[k],m1[k] = a,c
    def lift(w):
        den = lcm(*(v.denominator for v in w.values()))
        return den,{k:v.numerator*(den//v.denominator) for k,v in w.items()}
    return b,lift(m3),lift(m1)


def models(e,head,p0,s,qs):
    p = len(lower(head,p0)[0])
    b,(d3,w3),(d1,w1) = pair_weights(e,head,p0)
    t3,t1,tilt,weights = [],[],[],[]
    for q in qs:
        steps = ordered_steps(head,p0,q)
        raw = F(q*sum(count*w3[k] for k,count in steps),q-1)
        r = f28(e,q)
        weights.append(r)
        t3.append(raw)
        tilt.append(raw*r*r)
        t1.append(F(q*sum(count*w1[k] for k,count in steps),q-1))
    rho2 = F(s*s,p*p)
    return (paired_sum(weights)/s,max(weights),rho2*b/d3*paired_sum(tilt),
            rho2*b/d3*paired_sum(t3),rho2/d1*paired_sum(t1))
