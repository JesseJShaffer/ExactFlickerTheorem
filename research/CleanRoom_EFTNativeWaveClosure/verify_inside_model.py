#!/usr/bin/env python3
"""Directed reference measure on the factor simplex, independent of the shell data."""
from fractions import Fraction as Q
from math import prod,comb,factorial
from collections import Counter
import json
from verify_inside_blocks import HERE

D=10_000_000_000_000_000_000
# Degree-five interpolation on a cell, using only samples in the same
# smooth unit interval. Each list integrates all six monomials exactly.
def weights(first):
    v=[]
    for j in range(first,first+6):
        a=[Q(1)]
        for t in range(first,first+6):
            if t==j:
                continue
            a=[(h-t*u)/(j-t) for h,u in zip([Q(0)]+a,a+[Q(0)])]
        v.append(sum(b/(m+1) for m,b in enumerate(a)))
    for k in range(6):
        assert sum(g*prod([first+i]*k) for i,g in enumerate(v))==Q(1,k+1)
    assert all((1440*g).denominator==1 for g in v)
    return [int(1440*g) for g in v]

RULES={a:weights(a) for a in range(-4,1)}
ERR=sum(comb(6,i)*factorial(i+1)*factorial(7-i) for i in range(7))
assert ERR<=100000

def up(a,b):
    return -(-a//b)

def integrate(lo,hi,M,order,cnt,save=False):
    size=len(lo)-1
    assert size%M==0 and M>=6
    # On this cell the absolute product of six node distances in
    # mesh units is at most 120. The derivative bound costs / 6!.
    eps=up(D*order,6*prod([M]*7))
    L=U=0
    A=[0]
    B=[0]
    for i in range(size):
        j=min(0,M-5-i%M)
        a=i+j
        l=h=0
        for t,g in enumerate(RULES[j]):
            l+=g*(lo if g>=0 else hi)[a+t]
            h+=g*(hi if g>=0 else lo)[a+t]
        L+=max(0,l//(1440*M)-eps)
        U+=up(h,1440*M)+eps
        assert 0<=L<=U
        if save:
            A.append(L)
            B.append(U)
    cnt['smooth_cells']+=size
    return (A,B) if save else (L,U)

def densities(r,M,cnt):
    size=2*r*M
    prev=([D]*(size+1),[D]*(size+1))
    table={}
    for j in range(1,14):
        start=j*M
        l=[(prev[0][i-M]*M)//i for i in range(start,size+1)]
        h=[up(prev[1][i-M]*M,i) for i in range(start,size+1)]
        table[j]=([0]*start+l,[0]*start+h)
        if j<13:
            A,B=integrate(l,h,M,factorial(7),cnt,True)
            prev=([0]*start+A,[0]*start+B)
    return table

def nominal(r,M,cnt):
    w=densities(r,M,cnt)
    end=2*r*M
    def layer(k,i):
        if i==0:
            return tuple(r*f[end] for f in w[k])
        l,h=w[i]
        a,b=w[k-i]
        z=range(i*M,r*M+1)
        lower=[l[t]*a[end-t]//D for t in z]
        upper=[up(h[t]*b[end-t],D) for t in z]
        x,y=integrate(lower,upper,M,ERR,cnt)
        return r*x,r*y
    parts={}
    for k in range(3,14,2):
        low=high=0
        for i in range(k):
            a,b=layer(k,i)
            if i%2:
                low+=a
                high+=b
            else:
                low-=b
                high-=a
        assert low<=high
        parts[k]=[low,high]
    # Maximal star. Each remaining source must exceed the complementary
    # exponent of the largest source as well as the inverse head.
    def star(j):
        lo=hi=0
        l,h=w[j-1]
        for a,b,m,offset,sgn in ((j-1,r+1,1,-2,1),(r,r+1,r,2*r,-1)):
            axis=range(a*M,b*M+1)
            L=[l[t]*m*M//(offset*M+sgn*t) for t in axis]
            U=[up(h[t]*m*M,offset*M+sgn*t) for t in axis]
            # j=3 has an apparent singularity at 2, so this evaluation
            # is used only for j>=5.
            v,u=integrate(L,U,M,ERR*2,cnt)
            lo+=2*v
            hi+=2*u
        return [lo,hi]
    plus=star(5)
    total=[sum(row[i] for row in parts.values()) for i in (0,1)]
    return dict(rank=parts,quintet_A3_4=plus,
        quintet_remaining=[parts[5][0]-plus[1],parts[5][1]-plus[0]],
        through_13=total,without_A3_4=[total[0]-plus[1],total[1]-plus[0]])

def main():
    c=Counter()
    prices={}
    for r in (14,16,18,19,20):
        p=nominal(r,400,c)
        q=nominal(r,200,c)
        for name in ('through_13','without_A3_4','quintet_remaining','quintet_A3_4'):
            assert max(q[name][0],p[name][0])<=min(q[name][1],p[name][1])
        for i in p['rank']:
            assert max(q['rank'][i][0],p['rank'][i][0])<=min(q['rank'][i][1],p['rank'][i][1])
        prices[r]=p
        print(r,p['through_13'],p['without_A3_4'])
    c['formula_checks']=len(RULES)*6
    out=dict(all_checks_ok=True,native_operator_receipts=c,unit=D,panels=prices,
        grids=[400,200],quadrature=RULES,product_derivative_bound=ERR,
        operator_map=dict(projection='short_layer_signs and inside_quintet_credit',
            EFT_ON='Signed short-subset reference measure.',EFT_OFF='Drop maximal quintet stars.',
            use='Model of label volumes only. No assertion about physical shell limits.'))
    (HERE/'inside_model_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n')
if __name__=='__main__':
    main()
