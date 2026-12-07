"""Exact rational near-extremal directions and GRH14 prices on one common vector."""
from fractions import Fraction
from math import gcd

def adjugate_solve(a,b):
    """Return det(A) A^{-1} b by fraction-free elimination and back substitution."""
    n=len(b);m=[r[:]+[v] for r,v in zip(a,b)];prev=1
    for k in range(n-1):
        pivot=m[k][k]
        assert pivot>0
        for i in range(k+1,n):
            old=m[i][k]
            for j in range(k+1,n+1):
                m[i][j]=(pivot*m[i][j]-old*m[k][j])//prev
        prev=pivot
    det=m[n-1][n-1];assert det>0
    y=[0]*n
    for i in reversed(range(n)):
        numerator=det*m[i][-1]-sum(m[i][j]*y[j] for j in range(i+1,n))
        y[i],rem=divmod(numerator,m[i][i]);assert rem==0
    return y

def compress(v):
    top=max(abs(s) for s in v)
    if not top:return v
    v=[x*2**45//top for x in v]
    g=gcd(*v)
    return [x//g for x in v]

def box(col,x):
    lo=hi=0
    for d,(a,b) in enumerate(col[:len(x)]):
        v=sum(x[i]*x[i+d] for i in range(len(x)-d))
        if d:v*=2
        if v<0:a,b=b,a
        lo+=v*a;hi+=v*b
    return [lo,hi]

def sum_box(*pairs):
    return [sum(x[j] for x in pairs) for j in (0,1)]

def divide(num,den):
    a,b=num;c,d=den;assert c>0
    return min(Fraction(a,c),Fraction(a,d)),max(Fraction(b,c),Fraction(b,d))

def outward_interval(pair,q):
    a,b=pair
    return [a.numerator*q//a.denominator, -(-b.numerator*q//b.denominator)]

def direction(f):
    n=f['depth'];m=n//2
    hi=f['pencils'][-1]['tcrit_grid21'][1]
    d=f['D'];g=f['G'];rs=f['R_layers']
    # A is the exact midpoint of D-R + 2(t_upper+2^-21)G, up to a common scale.
    lag=[2**21*(sum(d[k])-sum(sum(r[k]) for r in rs))+2*(hi+1)*sum(g[k]) for k in range(n)]
    best=None
    for s in (1,-1):
        A=[[lag[abs(i-j)]+s*lag[n-1-i-j] for j in range(m)] for i in range(m)]
        gm=[[sum(g[abs(i-j)])+s*sum(g[n-1-i-j]) for j in range(m)] for i in range(m)]
        v=[(17+i*(i+29))%23-11 for i in range(m)]
        for step in range(2):
            rhs=[sum(a*b for a,b in zip(row,v)) for row in gm]
            v=compress(adjugate_solve(A,rhs))
        x=v+[s*t for t in reversed(v)]
        dd=box(d,x);prices=[[-dd[1],-dd[0]],*(box(r,x) for r in rs)]
        den=[2*t for t in box(g,x)]
        value=divide(sum_box(*prices),den)
        if best is None or value[0]>best[0]:
            best=(value[0],{'reversal':'even' if s==1 else 'odd','vector':x,
                    'decomposition_grid30':[outward_interval(divide(price,den),2**30) for price in prices],
                    'witness_t_grid30':outward_interval(value,2**30),
                    'gap_upper_grid30':hi*512-outward_interval(value,2**30)[0]})
    return best[1]
