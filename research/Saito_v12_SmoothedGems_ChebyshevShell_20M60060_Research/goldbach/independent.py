"""Separate post-commitment bilateral census with binary prime labels and CRT head residues."""
from math import isqrt

HEAD=(2,3,5,7,11,13)
PERIOD=30030

def prime_labels(high):
    table=bytearray(b'\x01')*(high+1)
    table[0:2]=b'\x00\x00'
    for p in range(2,isqrt(high)+1):
        if table[p]:
            table[p*p::p]=bytes((high-p*p)//p+1)
    return table

def validate(frames):
    high=max(r['E'] for r in frames)+2
    labels=prime_labels(high)
    for row in frames:
        low,end=row['physical']
        e=row['E']
        twin=row['twins']
        def complement(a):return a+2 if twin else e-a
        residues=[a for a in range(1,PERIOD,2) if all(a%p and complement(a)%p for p in HEAD)]
        bins=[0]*4
        adjacency=[0]*4
        for r in residues:
            start=low+(r-low)%PERIOD
            for a in range(start,end,PERIOD):
                b=complement(a)
                x,y=labels[a],labels[b]
                bins[2*x+y]+=1
                if not twin:adjacency[2*(x*y)+x*labels[b+2]]+=1
        def omc(b):
            neither,upper,lower,both=b
            return [sum(b),lower+both,upper+both,lower,neither,both]
        assert omc(bins)==row['strict_OMC6']
        if not twin:assert adjacency==row['E_to_E_plus_2_join']
        seed=[0]*4
        candidates={x for p in HEAD for x in (p, p-2 if twin else e-p) if low<=x<end and x%2}
        for a in candidates:
            b=complement(a)
            if all((a==p or a%p) and (b==p or b%p) for p in HEAD):
                seed[2*labels[a]+labels[b]]+=1
        assert omc(seed)==row['seed_OMC6']
