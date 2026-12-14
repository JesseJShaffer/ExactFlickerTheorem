"""Exact post-seal phase expansion, independent prime bank and unsigned chiral tests."""
from fractions import Fraction as F
from math import isqrt,prod
from hashlib import sha256
from post.guard import check,save
def sieve(n):
    b=bytearray([1])*(n+1);b[:2]=bytes(2)
    for k in range(2,isqrt(n)+1):
        if b[k]:b[k*k::k]=bytes((n-k*k)//k+1)
    return b
def head_terms(head,maximum):
    v=[(1,1)]
    for p in head:v.extend([(d*p,-m) for d,m in v if d*p<=maximum])
    return v
def main():
    seal=check();bank=sieve(1024*1026);rows=[];xs=[]
    for N in [*range(2,257),512,1024]:
        L=N*N;H=2*N;U=L+H
        z=1
        while (z+1)**3<=U:z+=1
        head=[r for r in range(2,z+1) if bank[r]];high=[p for p in range(z+1,N+1) if bank[p]]
        def rough(lo,hi):
            v=set(range(lo+1,hi+1))
            for r in head:v.difference_update(range((lo//r+1)*r,hi+1,r))
            return v
        def C(d):return U//d-L//d
        clear=rough(L,U);owned={};qm=[F(),F()];odd=wheel=conditioned=0
        positive=negative=raw=0;terms=head_terms(head, U//(z+1));byowner=[]
        for p in high:
            qs=rough(L//p,U//p);a=[F(),F()]
            for q in qs:
                m=p*q;assert m in clear and m not in owned and N<q<(z+1)**2 and bank[q];owned[m]=p
                a[(q%4)//2]+=F(1,q*q)
            same=(p%4)//2
            for i in range(2):qm[i]+=a[i^same]/(p*p)
            local=[0,0,0]
            for d,mu in terms:
                k=p*d
                if k>U:continue
                hits=C(k);u=(-L-1)%k+1
                assert (-L-(2*N+1))%k==(-(N+1)**2)%k
                if k>H:
                    assert L%k!=0 and hits==int(u<=H)
                    local[1 if mu>0 else 2]+=hits
                else:local[0]+=mu*hits
            assert local[0]+local[1]-local[2]==len(qs)
            raw+=local[0];positive+=local[1];negative+=local[2]
            if N==10:byowner.append([p,*local,len(qs)])
            oc=C(p)-C(2*p)
            # Quotient 6-wheel is an upper only if 3 belongs to the head or p=3 is handled separately.
            six=C(p)-C(2*p)-C(3*p)+C(6*p) if z>=3 else oc
            odd+=oc;wheel+=six if 6*p<=H else oc;conditioned+=six
        P=clear-set(owned)
        assert P=={m for m in range(L+1,U+1) if bank[m]}
        ct=lambda v:[sum(m%4==s for m in v) for s in (1,3)]
        def mass(v):return [sum((F(1,m*m) for m in v if m%4==s),F()) for s in (1,3)]
        Q=mass(clear);ps=mass(P);assert [Q[i]-qm[i] for i in range(2)]==ps
        rows.append({'N':N,'z':z,'clear':len(clear),'prime_lanes':ct(P),'P2_lanes':ct(owned),'raw_owner_signed_sum':raw,'beyond_width_positive_hits':positive,'beyond_width_negative_hits':negative,'odd_cap':odd,'strict_six_if_admissible_else_odd':wheel,'conditioned_six_cap':conditioned})
        if N==10:xs=byowner
    assert rows[8]['prime_lanes']==[3,2]
    save('w3_legendre_flicker.json',dict(seal=seal,evidence_class='RETROSPECTIVE_CONTROL',rows=rows,owner_columns=['p','signed_through_width','positive_beyond','negative_beyond','exact_owners'],N10_owners=xs,all_chiral_rational_equalities=True))
if __name__=='__main__':main()
