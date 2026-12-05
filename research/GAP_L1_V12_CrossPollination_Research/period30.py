"""Period 30 with integer placements, proven log enclosures and rational certificates.

Run with Python 3, SciPy and SymPy. The optimizer only proposes strategies.
Finite primal and dual inequalities are recomputed over rational polytope vertices.
"""
from array import array
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path
import json
import numpy as np
from scipy.optimize import linprog
from sympy import Matrix

DIVS = (1, 2, 3, 5, 6, 10, 15, 30)
G = DIVS[1:]
PHI = (1, 2, 4, 2, 4, 8, 8)
SCALE = 10**13
TICKS = 10**9
CANON = (F(0), F(0), F(0), F(1,2), F(1,4), F(1,8), F(1,8))
STAR = tuple(F(-a,20*f) for a,f in zip((-1,-1,0,-17,-16,-16,-32),PHI))
MARKS = (26, 394, 1000, 1026, 4000, 14400, 48925, 100000, 250000)
CHECK = (2,3,5)

def ceil(a,b):
    return -((-a)//b)

def log_ratio(a,b):
    # log(a/b), b <= a <= 2b. atanh z truncated after 16 terms.
    num, den = a-b, a+b
    low, high = SCALE*num//den, ceil(SCALE*num,den)
    lo = hi = 0
    n2, d2 = num*num, den*den
    for k in range(1,32,2):
        lo += 2*low//k
        hi += ceil(2*high,k)
        low = low*n2//d2
        high = ceil(high*n2,d2)
    # z <= 1/3. 2*z^33 / (33*(1-z^2)) is below one tick.
    assert 18*SCALE < 33*8*(3**33)
    return lo, hi+1

LOG2 = log_ratio(2,1)

@lru_cache(maxsize=400000)
def log_bounds(q):
    e = q.bit_length()-1
    lo,hi = log_ratio(q,1<<e)
    return lo+e*LOG2[0],hi+e*LOG2[1]

def greatest_factors(limit):
    gpf = array('I',[0])*(limit+1)
    for p in range(2,limit+1):
        if gpf[p]==0:
            gpf[p::p] = array('I',[p])*(limit//p)
    return gpf

def factors(n,small):
    start, end = n*n+1, n*n+2*n
    if end < len(small):
        return small[start:end+1]
    rem = list(range(start,end+1))
    for p in range(2,isqrt(end)+1):
        if small[p]!=p:
            continue
        for i in range((-start)%p,len(rem),p):
            while rem[i]%p==0:
                rem[i]//=p
    return rem

def outward(low,high):
    return [int((low*TICKS).__floor__()),int((high*TICKS).__ceil__())]

def sample(n,small,verify=False):
    lower={g:0 for g in DIVS}
    upper=lower.copy()
    cutoff=isqrt(isqrt(isqrt(n**9)))
    plus,minus=[],[]
    assert cutoff>=isqrt(n*n+2*n) and cutoff>=5
    for m,q in enumerate(factors(n,small),n*n+1):
        if q<=cutoff or m==q:
            continue
        j=m//q
        assert j*q==m and gcd(j,30)==gcd(m,30)
        g=gcd(j,30)
        lo,hi=log_bounds(q)
        lower[g]+=lo
        upper[g]+=hi
        if verify and (g==1 or g in (6,10,15,30)):
            (plus if g==1 else minus).append(q)
    if verify:
        by_j=[[],[]]
        for j in range(2,(n*n+2*n)//(cutoff+1)+1):
            a=1-sum(j%p==0 for p in CHECK)+(j%30==0)
            if a:
                for q in range(max(n*n//j,cutoff)+1,(n*n+2*n)//j+1):
                    if small[q]==q:
                        by_j[a<0].append(q)
        assert sorted(plus)==sorted(by_j[0]) and sorted(minus)==sorted(by_j[1])
        assert prod(plus)>prod(minus)
    div=n*SCALE
    return tuple((F(lower[1]-f*upper[g],div), F(upper[1]-f*lower[g],div))
                 for g,f in zip(G,PHI))

def eval_bank(row,bank):
    return tuple(sum(x*ends[i] for x,ends in zip(bank,row)) for i in (0,1))

def vertices():
    mat=Matrix([[1]*len(G)]+[[int(g%p==0) for g in G] for p in CHECK])
    goal=mat*Matrix(CANON)
    assert mat*Matrix(STAR)==goal
    verts=set()
    for basis in combinations(range(len(G)),4):
        sub=mat[:,basis]
        if sub.det()==0:
            continue
        vals=list(map(F,sub.inv()*goal))
        if min(vals)<0:
            continue
        v=[F(0)]*len(G)
        for idx,x in zip(basis,vals):
            v[idx]=x
        verts.add(tuple(v))
    return sorted(verts)

def strategy(nums):
    # Floating output is only a proposal. This returns an exact probability vector.
    rounded=[max(0,int(x*10**9)) for x in nums]
    rounded[max(range(len(nums)),key=lambda i:nums[i])]+=10**9-sum(rounded)
    assert min(rounded)>=0 and sum(rounded)==10**9
    return [F(t,10**9) for t in rounded]

def optimize(data):
    ids=list(range(64,1024))
    vs=vertices()
    table=np.array([[float(eval_bank(data[n],v)[0]) for v in vs] for n in ids])
    m=len(vs)
    lp=linprog([0.]*m+[1.],A_ub=np.column_stack((table,-np.ones(len(ids)))),
               b_ub=np.zeros(len(ids)),A_eq=[[1.]*m+[0.]],b_eq=[1.],
               bounds=[(0,None)]*m+[(None,None)],method='highs')
    assert lp.success
    pi=strategy(lp.x[:m])
    gamma=strategy(-lp.ineqlin.marginals)
    pairs=[(ids[i],x) for i,x in enumerate(gamma) if x]
    bank=tuple(sum(v[g]*p for v,p in zip(vs,pi)) for g in range(len(G)))
    lower=min(sum(p*eval_bank(data[n],v)[0] for n,p in pairs) for v in vs)
    upper=max(eval_bank(data[n],bank)[1] for n in ids)
    assert 0 <= upper-lower < F(1,10**7)
    c={1:F(1),**{g:-f*x for g,f,x in zip(G,PHI,bank)}}
    b={}
    for d in DIVS:
        b[d]=c[d]-sum(v for g,v in b.items() if d%g==0)
    return bank,{'fit_range':[64,1023],'holdout_range':[1024,2048],
                 'gcd_nontrivial_order':G,'number_of_vertices':m,
                 'bank_lambda':list(map(str,bank)),'bank_b':{d:str(v) for d,v in b.items()},
                 'rational_shell_dual':{n:str(x) for n,x in pairs},
                 'minimax_enclosure_ticks':outward(lower,upper)}

def describe(data,bank,idx):
    vals=[(n,*eval_bank(data[n],bank)) for n in idx]
    highest=max(vals,key=lambda t:t[1])
    assert all(hi<highest[1] for n,lo,hi in vals if n!=highest[0])
    assert all(lo>0 or hi<0 for n,lo,hi in vals)
    return {'maximum_N':highest[0],'maximum_ticks':outward(*highest[1:]),
            'positive_shells':sum(lo>0 for n,lo,hi in vals),'number_of_shells':len(vals)}

def main():
    # Independent coefficientwise normalization and drift checks are supplied by the four moment equations.
    gp=greatest_factors(2049**2)
    data={n:sample(n,gp,n in (26,1026)) for n in sorted(set(range(64,2049))|set(MARKS))}
    opt,certificate=optimize(data)
    banks={'canonical':CANON,'jump_RMS':STAR,'finite_minimax':opt}
    out={'beta':'9/8','ticks_per_unit':TICKS,'log_internal_ticks':SCALE,
         'certificate_method':'Integer atanh series intervals. Exact optimization bounds after rational primal and dual reconstruction.',
         'finite_optimization':certificate,'summaries':{},'independent_integer_product_sign_checks':[26,1026],
         'selected_S_over_N_ticks':{}}
    for label,bank in banks.items():
        out['summaries'][label]={s:describe(data,bank,idx) for s,idx in
                                 [('training',range(64,1024)),('holdout',range(1024,2049)),('all',range(64,2049))]}
        out['selected_S_over_N_ticks'][label]={n:outward(*eval_bank(data[n],bank)) for n in MARKS}
    dest=Path(__file__).with_name('period30_results.json')
    dest.write_text(json.dumps(out,indent=2)+'\n')
    print(dest)
if __name__=='__main__':
    main()
