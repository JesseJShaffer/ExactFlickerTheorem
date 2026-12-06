"""Exact finite head, physical address geometry and positive window definitions."""
from math import comb,prod
from pathlib import Path
from fractions import Fraction
import json
from functools import lru_cache

HERE=Path(__file__).resolve().parent
PRIMES=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53)
FACES={'G3':(3,),'G5':(2,5),'G7':(2,4,7),'G7_adapt':(3,7)}
MEASURE=('box','W1','tri_centered','bspline_cubic')
def encode(v):return (json.dumps(v,sort_keys=True,separators=(',',':'))+'\n').encode()
def face_value(roots,r):return (1-r)*prod((r-a)*(r-a-1) for a in roots)
def coefficients(roots):
    q=[face_value(roots,r) for r in range(2*len(roots)+2)]
    c=[]
    while q:
        c.append(q[0]);q=[b-a for a,b in zip(q,q[1:])]
    return c

def polybox(t,r):
    # Exact fourth convolution coefficient of 1+...+x^(r-1).
    return sum((-1)**i*comb(4,i)*comb(t-i*r+3,3) for i in range(5) if t>=i*r)

def windows(n,track):
    m=n if track=='A' else 2*n
    u=range(1,2*n,2) if track=='A' else range(1,2*n+1)
    step=m//4;B=[polybox(j-2,step) for j in range(m)]
    win={'box':[1]*m,'W1':[x*(2*n-x) for x in u],
         'tri_centered':[min(j+1,m-j) for j in range(m)],'bspline_cubic':B}
    assert B[0]==B[-1]==0 and sum(B)==step**4
    assert win['tri_centered'][0]==win['tri_centered'][-1]==1
    assert win['tri_centered']==win['tri_centered'][::-1]
    if n in (256,1024):
        r=m//3
        win['cyc_unshifted']=[max(0,r-j)+max(0,r-m+j) for j in range(m)]
        win['tri_literal_autocorrelation']=[max(0,m//2-abs(j-m//2)) for j in range(m)]
        win['bspline_half_shift']=[v+w for v,w in zip(B,B[1:]+B[:1])]
    return win

def transform(v,op):
    """Subset Möbius, subset sum, or superset sum over binary head masks."""
    a=v.copy();h=1
    while h<len(a):
        for start in range(0,len(a),2*h):
            for i in range(start,start+h):
                if op=='sub_mobius':a[i+h]-=a[i]
                elif op=='sub_zeta':a[i+h]+=a[i]
                else:a[i]+=a[i+h]
        h*=2
    return a

@lru_cache(maxsize=4)
def head(track,cutoff=53):
    ps=PRIMES[1:] if track=='A' else PRIMES
    ps=tuple(p for p in ps if p<=cutoff)
    size=1<<len(ps);divs=[1]*size
    for i,p in enumerate(ps):
        for j in range(1<<i):divs[(1<<i)+j]=p*divs[j]
    P=prod(ps)
    coeff={}
    for name,roots in FACES.items():
        c=coefficients(roots);raw=[(P//d)*c[s.bit_count()] if s.bit_count()<len(c) else 0 for s,d in enumerate(divs)]
        cen=transform(raw,'sup_zeta')
        coeff[name]=(c,raw,cen,[s for s in range(1,size) if s.bit_count()<len(c)])
    return divs,P,coeff

def source_slice(n,track,divs):
    m=n if track=='A' else n*2
    L=n*n;step=2 if track=='A' else 1
    out=[]
    for mask,d in enumerate(divs):
        if mask.bit_count()>7:out.append(m);continue
        j=(- (L+1)*((d+1)//2 if step==2 else 1))%d if d>1 else 0
        if j<m:
            phys=L+1+step*j;t,r=divmod(phys,n);a,b=divmod(t,d);q,rem=divmod(phys,d)
            assert rem==0 and phys==n*t+r==d*q==n*d*a+n*b+r
            assert phys-step*d<L+1 and phys<=L+2*n
        out.append(j)
    return out

def rational(n,d):return str(Fraction(n,d))
