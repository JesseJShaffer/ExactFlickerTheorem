"""Independent continuous zero exclusion for the single inert stress field."""
import json,subprocess,sys,tempfile
from fractions import Fraction as F
from functools import cache
from math import isqrt
from pathlib import Path
HERE=Path(__file__).resolve().parent
Q=1<<64;K=128;H=20;D=100003;X=4*D
def up(n,d):return -((-n)//d)
@cache
def powers(n):
    # Work directly from the reciprocal. The C++ receiver inverts only after taking all roots.
    l,u=Q//n,up(Q,n)
    for _ in range(7):
        l=isqrt(l*Q);u=1+isqrt(u*Q-1)
    # Fixed-grid interval for every needed dyadic exponent.
    v=b=Q;out=[]
    for k in range(129):
        out.append((v,b));v=v*l//Q;b=up(b*u,Q)
    return out
def term(c,r):return (c*r[1],c*r[0]) if c<0 else (c*r[0],c*r[1])
def add(a,b):return a[0]+b[0],a[1]+b[1]
def coeff(a,n,d):return a[0]*n//d,up(a[1]*n,d)
def main(out):
    with tempfile.TemporaryDirectory()as t:
        exe=Path(t)/'bounds';subprocess.run(['c++','-std=c++17','-O3',str(HERE/'real_control.cpp'),'-o',str(exe)],check=True)
        native=[tuple(map(int,r.split()))for r in subprocess.check_output([str(exe)],text=True).splitlines()]
    residues={(j*j)%D for j in range(1,D)}
    ch=[0]+[1 if j in residues else -1 for j in range(1,D)]
    A=[0];a=0
    for j in range(1,D):a+=ch[j];A.append(a)
    assert len(residues)==(D-1)//2 and a==0
    bot,top=min(A),max(A);cells=[];i=H
    while i<X:
        j=min(X,max(i+1,51*i//50));v=[A[t%D] for t in range(i,j)]
        cells.append((i,j,sum(max(0,z)for z in v),sum(min(0,z)for z in v)));i=j
    rs=[];floor=None
    for k,nat in zip(range(64,128),native,strict=True):
        L=U=(0,0)
        for i in range(1,H+1):
            c=ch[i] if i<H else -A[i-1]
            L=add(L,term(c,powers(i)[k+(c>0)]));U=add(U,term(c,powers(i)[k+(c<0)]))
        for i,j,pos,neg in cells:
            low=coeff(powers(j)[k+1],k,K*j);high=coeff(powers(i)[k],k+1,K*i)
            L=add(add(L,term(pos,low)),term(neg,high));U=add(add(U,term(pos,high)),term(neg,low))
        L=add(L,term(bot,powers(X)[k]));U=add(U,term(top,powers(X)[k]))
        bl,bh,cl,cu=[F(v,1<<46) for v in nat]
        assert max(F(L[0],Q),bl)<=min(F(L[1],Q),bh) and max(F(U[0],Q),cl)<=min(F(U[1],Q),cu)
        # Pay entire independent numerical width of each bounding expression.
        lower=min(bl,F(L[0],Q))-(bh-bl);upper=max(cu,F(U[1],Q))+(cu-cl)
        assert lower>0;floor=lower if floor is None else min(floor,lower)
        rs.append(dict(s_numerator=k,domain_denominator=K,lower_ticks_1e9=(lower*10**9).__floor__(),upper_ticks_1e9=(upper*10**9).__ceil__(),
                       native_lower_expression_ticks_2p46=list(nat[:2]),native_upper_expression_ticks_2p46=list(nat[2:])))
    out.write_text(json.dumps(dict(evidence_class='CERTIFIED_FINITE',D=D,X=X,head=H,number_of_address_blocks=len(cells),character_excursion=[bot,top],all_s_uniform_lower_ticks_1e9=(floor*10**9).__floor__(),rows=rs),sort_keys=True,indent=2)+'\n')
if __name__=='__main__':main(Path(sys.argv[1])if len(sys.argv)>1 else HERE/'real_control.json')
