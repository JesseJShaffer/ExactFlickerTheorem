"""Integer spline windows and finite-difference progression sums."""
from fractions import Fraction
from math import comb, isqrt, prod

RAMPS = (Fraction(1,4), Fraction(1,3), Fraction(1,2), Fraction(2,3))
WINDOWS = ('W0', 'W1', 'W2') + tuple(f'{k}:{a}' for k in ('FT1','FT2') for a in RAMPS)

def primes_to(limit):
    mask = bytearray(limit+1)
    for p in range(2,isqrt(limit)+1):
        if not mask[p]:
            mask[p*p::p] = bytes([1])*((limit-p*p)//p+1)
    return [p for p in range(2,limit+1) if not mask[p]]

def pieces(n, name):
    length = 2*n
    if name=='W0': return [(1,length,0,lambda u:1)]
    if name.startswith('W'):
        k = int(name[1:]); return [(1,length,2*k,lambda u:(u*(length-u))**k)]
    kind, ratio = name.split(':'); ramp=int(Fraction(ratio)*n)
    assert ramp>0 and 2*ramp<=length
    if kind=='FT1':
        degree=3
        def shape(u): return 3*ramp*u*u-2*u**3
    else:
        assert kind=='FT2'; degree=5
        def shape(u): return 10*ramp*ramp*u**3-15*ramp*u**4+6*u**5
    return [(1,ramp,degree,shape),(ramp+1,length-ramp,0,lambda u:ramp**degree),
            (length-ramp+1,length,degree,lambda u:shape(length-u))]

def progression(blocks, mod, residue):
    """Exact Newton summation for a polynomial on each disjoint block."""
    total=0
    for start,end,deg,fn in blocks:
        first = start+(residue-start)%mod
        if first>end: continue
        count=(end-first)//mod+1
        degree=min(deg,count-1)
        row=[fn(first+i*mod) for i in range(degree+1)]
        for j in range(degree+1):
            total+=row[0]*comb(count,j+1)
            row=[b-a for a,b in zip(row,row[1:])]
    return total

def window(n,name):
    blocks=pieces(n,name); weights=[0]*(2*n+1)
    for lo,hi,deg,fn in blocks:
        for u in range(lo,hi+1): weights[u]=fn(u)
    assert min(weights)>=0
    return blocks,weights

def coordinates(m,d,A=6):
    t,r=divmod(m,A); j,rem=divmod(m,d); block,slot=divmod(t,d)
    assert A*t+r==d*j+rem==m and block*A*d+slot*A+r==m

def coeffs(pairs):
    d=2*len(pairs)+1
    row=[-(r-1)*prod((r-a)*(r-a-1) for a in pairs) for r in range(d+1)]
    cc=[]
    while row:
        cc.append(row[0]);row=[b-a for a,b in zip(row,row[1:])]
    return tuple(cc)

FACES={'G3':coeffs([3]),'G5':coeffs([2,5]),'G7':coeffs([2,4,7]),
       'A5':coeffs([3,7]),'A7':coeffs([3,6,11])}

def fracstr(a,b=1): return str(Fraction(a,b))
