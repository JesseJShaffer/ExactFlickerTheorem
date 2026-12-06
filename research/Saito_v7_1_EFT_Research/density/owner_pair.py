"""Physical fixed-lower-arm one-step survival distribution on complete head waves."""
from math import prod
from itertools import product

def build():
    ps=(3,5,7,11,13,17,19,23)
    den=prod(ps)
    units=prod(p-1 for p in ps)
    count={}
    for states in product(range(3),repeat=len(ps)):
        # States 0,1,2 are M=0, M+1=0, neither mod p.
        multiplicity=prod(1 if t<2 else p-2 for p,t in zip(ps,states))
        v0=prod(p-1 if t==0 else p-2 for p,t in zip(ps,states))
        v1=prod(p-1 if t==1 else p-2 for p,t in zip(ps,states))
        v01=prod(p-2 if t<2 else p-3 for p,t in zip(ps,states))
        vals=(v01,v0-v01,v1-v01,units-v0-v1+v01)
        assert min(vals)>=0
        row=count.setdefault(states[0],[0]*5);row[0]+=multiplicity
        for j,x in enumerate(vals):row[j+1]+=multiplicity*x
    assert sum(x[0] for x in count.values())==den
    # Reattach the oriented mod-4 rail by CRT; a lifting of each unit residue
    # on the odd head has one a=1 and one a=3 (mod 4).
    rows=[]
    for M in range(6):
        st=0 if M%3==0 else 1 if M%3==2 else 2
        for a in (1,3):
            c=count[st]
            assert sum(c[1:])==c[0]*units
            rows.append(dict(M_mod6=M,even_frame_pair_mod12=[2*M,(2*M+2)%12],lower_chiral=a,
                upper_chiral=[(2*M-a)%4,(2*M+2-a)%4],common_denominator=c[0]*units,
                pass_both_oldonly_newonly_neither=c[1:]))
    # Independent direct CRT census at 3*5*7 for every class of M.
    head=105
    for M in range(head):
        survivors=[0]*4
        for a in range(head):
            if any(a%p==0 for p in (3,5,7)):continue
            old=all((2*M-a)%p for p in (3,5,7));new=all((2*M+2-a)%p for p in (3,5,7))
            survivors[0 if old and new else 1 if old else 2 if new else 3]+=1
        v0=prod(p-1 if M%p==0 else p-2 for p in (3,5,7))
        v1=prod(p-1 if (M+1)%p==0 else p-2 for p in (3,5,7))
        v01=prod(p-3+(M%p==0 or (M+1)%p==0) for p in (3,5,7))
        assert survivors==[v01,v0-v01,v1-v01,48-v0-v1+v01]
    return rows
