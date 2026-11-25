#!/usr/bin/env python3
"""Exact offset and squared-source orbit audit; checks finite identities, not closure."""
from pathlib import Path
from itertools import product
import csv, math, bisect
from native_v07_reference import wave_horizon_primes
from bomb import row_species
HERE=Path(__file__).parent

def signed_anchor(x,A):
    r=x%A
    return r if 2*r<=A else r-A

def nearest(x,seq):
    i=bisect.bisect_left(seq,x)
    a=seq[max(0,i-1):min(len(seq),i+1)]
    return min(a,key=lambda t:(abs(t-x),t))-x

def count_res(lo,hi,r,q):
    if hi<lo:return 0
    return (hi-r)//q-(lo-1-r)//q

def arc_bound(J,q,phases):
    phases=sorted(set(phases));k,s=divmod(J,q)
    if not phases:return 0
    if len(phases)==1:return k+int(s>0)
    assert len(phases)==2
    d=min(phases[1]-phases[0],q-(phases[1]-phases[0]))
    return 2*k+int(s>0)+int(s>d)

def main():
    ps=wave_horizon_primes(601);checks=0;orbits=0;gear=0
    # Root-phase pullback under a complete W-stride track; enumerate only
    # small moduli for identity tests. Quotient count retains both edges.
    for q in [5,7,11,13,17,19]:
        for D in range(1,2*q):
            for W in [2,12,30,210]:
                if W%q==0:continue
                b=1
                for v in range(q):
                    if D%q==0:
                        assert all((D*(W*j+b)**2-v)%q==0 for j in range(q))==(v==0)
                        checks+=1;continue
                    ph=[j for j in range(q) if (D*(W*j+b)**2-v)%q==0];assert len(ph)<=2
                    for J in [0,1,2,q-1,q,q+3]:
                        actual=[]
                        for j0 in range(q):
                            a=sum((D*(W*j+b)**2-v)%q==0 for j in range(j0,j0+J))
                            z=sum(count_res(j0,j0+J-1,r,q) for r in ph)
                            assert a==z and a<=arc_bound(J,q,ph);actual.append(a);checks+=1
                        assert max(actual)==arc_bound(J,q,ph)
        for p in [3,5,7,11,13,17,19]:
            if p==q:continue
            g=p*p%q;order=1;x=g
            while x!=1:x=x*g%q;order+=1
            assert (q-1)//2%order==0
            for c in [1,3,13,17]:
                for e in [1,2]:
                    x=p**e*c;E=420
                    u=[(E-x*pow(p,2*j,q))%q for j in range(order+2)]
                    assert len(set(u))==(1 if x%q==0 else order)
                    for i in range(len(u)-1):assert u[i+1]==(p*p*u[i]+(1-p*p)*E)%q;orbits+=1
    # Every source power chain, including odd/cube shared sources.
    for p,c in product([5,7,11,13],[17,19,23]):
        for e in range(1,13):
            s=row_species(((p,e),(c,1)));t=row_species(((p,e+2),(c,1)))
            assert t[3]==s[3] and t[4]==p*s[4] and t[10]==s[10]+1 and t[11]==s[11]+int(s[4]==1);gear+=1
    # Concrete ancestry + exact offset to distinct known pseudo tracks.
    rows=[];E=5040;A=120;W=210;N=10;graded=W*math.prod(p*p for p in ps if p*p<=N);full=W*W;cube=graded*math.prod(p**3 for p in ps if p**3<=N)
    prime_truth=set(wave_horizon_primes(E));sq=[j*j for j in range(1,math.isqrt(E)+2,2)];tracks={e:[p**e for p in ps if p>2 and p**e<=2*E] for e in [2,3,5]}
    for c in [1,13,17]:
        p=11;e=1
        while p**e*c<E-2:
            x=p**e*c;f=((p,e),) if c==1 else ((p,e),(c,1));r=row_species(f);a=E-x
            rows.append(dict(p=p,exponent=e,cofactor=c,x=x,wave=x//A,residual=x%A,rail=x%12,primary_prime=int(x in prime_truth),R=r[0],S=r[1],C=r[2],D=r[3],T=r[4],rankA=r[10],rankB=r[11],pseudoSpecies=r[12],header_offset=x-p**e,graded_sq_offset=signed_anchor(x,graded),full_sq_offset=signed_anchor(x,full),graded_cube_offset=signed_anchor(x,cube),nearest_whole_square_offset=nearest(x,sq),nearest_prime_square_offset=nearest(x,tracks[2]),nearest_prime_cube_offset=nearest(x,tracks[3]),nearest_prime_fifth_offset=nearest(x,tracks[5]),E=E,complement=a,complement_prime=int(a in prime_truth),q=13,future_bin=a%13))
            assert x in prime_truth if c==1 and e==1 else x not in prime_truth;e+=1
    with (HERE/'shadow_bomb_trace.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
    print('root/arc checks',checks,'squared orbit transitions',orbits,'rank checks',gear,'offset events',len(rows))
if __name__=='__main__':main()
