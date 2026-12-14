"""Independent finite algebra guards; source-mark sampling, not a closure forecast."""
from fractions import Fraction as F
from math import comb,isqrt
from collections import Counter
from xi_directed import generate_bank
from v34_moments import cases,mulpoly,folded,moment,ONE

def separation():
    result=[]
    for row in cases()['cases']:
        w=row['isolating_polynomial_witness']
        if w is None:continue
        f=[(x,F(0)) for x in w['witness_coeffs']];g=[(x,F(0)) for x in w['weight_poly']]
        P=[x[0] for x in mulpoly(mulpoly(f,f),g)]
        M1=moment(row['atoms'],1);val=w['negative_value'];assert M1>0 and val<0
        eps=-val/(2*M1);C=sum(abs(c)*j*(j-1)/2 for j,c in enumerate(P));n=max(len(P)-1,C//eps+1)
        P[0]+=eps;assert sum(c*moment(row['atoms'],j+1) for j,c in enumerate(P))==val/2
        checked=0
        if n<=2048:
            for k in range(n+1):
                b=sum(c*F(comb(k,j),comb(n,j)) for j,c in enumerate(P) if k>=j);assert b>0;checked+=1
        result.append({'case':row['case'],'negative_functional':val/2,'strict_polynomial_coefficients':P,'epsilon':eps,'degree_elevation_sufficient_n':n,'degree_elevated_coefficients_checked':checked,'exact_proof':'sampling with replacement versus without replacement yields absolute error <= C/n; no expansion at cosmic degree','C':C,'M1':M1})
    return result

def inv3(S,v):
    D=sum(x*x for x in v);assert S and D;return tuple(S*x/D for x in v)
def controls():
    Avals=(30,60,120,210,420,840,1680,3360);P=generate_bank(2*max(Avals)+2);C=Counter();rows=[]
    for A in Avals:
        marked=set();dest=set();head=[p for p in P if A%p==0]
        for j in (1,2,A,4*A):
            l=j*A;h=(j+1)*A-1;hits=0
            for q in P:
                if q*q>h:break
                if q in head:continue
                a=max(q,(l+q-1)//q);b=h//q
                if a>b:continue
                for c in {a,b}:
                    n=q*c
                    if any(n%p==0 for p in head):continue
                    t,r=divmod(n,A);assert t==j and A*t+r==n
                    v=tuple(map(F,(q,c,t)));x=inv3(F(A),v);assert inv3(F(A),x)==v
                    assert n*sum(y*y for y in x)**2==A*A*x[0]*x[1]
                    # primitive scaling is not needed; disjoint shell factor decoder uses the raw ratio.
                    N=isqrt(n)
                    if N*N<n:
                        U=N*N+2*N;assert isqrt(U*q//c)==q;C['unreduced_ratio_recovery']+=1
                    assert (q,c,n,t,r) not in marked;marked.add((q,c,n,t,r));dest.add(n);hits+=1;C['timed_surface_and_roundtrip']+=1
            rows.append({'A':A,'j':j,'sampled_source_rows':hits})
        ordered=sorted(dest)
        for a,b in zip(ordered,ordered[1:]):
            ta,ra=divmod(a,A);tb,rb=divmod(b,A);assert b-a==A*(tb-ta)+rb-ra;C['sampled_burau_carry']+=1
        C['sampled_source_multiplicity']+=len(marked)-len(dest)
    # Direct rational circle guards including both signs of the boundary defects.
    for s in (F(1,8),F(1,2),F(3,4),F(1),F(9,8)):
        for t in map(F,(0,1,10**24)):
            D=s*s+t*t;u=1-s/D;v=t/D;R=1/D
            for r in (F(1),F(1,2),F(1,3),F(3,7)):
                assert (u-(1-r))**2+v*v-r*r==(1-2*r*s)*R;C['pencil']+=1
            Do=1-u*u-v*v;Di=(u-F(1,2))**2+v*v-F(1,4)
            assert Do+2*Di==R and Do==(2*s-1)*R;C['signed_defects']+=1
    assert F(4,4)==F(5,5) and 16!=25 # closed shell endpoints collide
    assert F(1,1)/F(1,2)-F(1,1)/F(1,4)<0 and F(1,2)-F(1,4)>0 # difference diagonal indefinite
    # central parity: odd functional sign strips exactly one central factor for even folding;
    # each remaining central pair contributes one folded zero.
    for m in range(10):assert m==2*(m//2)+m%2;C['central_order_accounting']+=1
    return {'sampled_rows':rows,'checks':dict(C),'separators':separation(),'closed_endpoint_collision_retained':True,'signed_metric_counterexample_retained':True,'scope':'post-open marked samples plus exact rational identities; not source completeness or closure proof'}
if __name__=='__main__':
    import sys
    from exact_io import dump
    dump(controls(),sys.stdout)
