#!/usr/bin/env python3
"""Price a short middle label together with a marked prime on its opposite side."""
from collections import Counter
from math import prod,comb
from itertools import combinations
from functools import lru_cache
from fractions import Fraction as Q
import json
from verify_interior_head import (HERE,WORDS,line,source_bank,proper_flicker_rows,profile_from_flicker,
    prefix_waves,grid,factorial_ruler,exact_species,pulse,envelope,R,TICK,ceildiv)
from verify_unlifted_pair_wave import log_ratio,SCALE

@lru_cache(maxsize=None)
def lohi(u,v):
    return log_ratio(u,v)

# Units of 1/1000 for the long factor exponent and attached support.
DEN=1000
LINES=[line(w) for w in WORDS]
def level(i,t):
    b=999-ceildiv(3*(i+1),4)
    if t and i>900:
        b=max(b,max(int(DEN*u+v*i) for u,v in LINES))
    return b

def mark_cost(r,j,i,b,base):
    # The attached cut B pays for a single source of exponent t. Its
    # remaining level is B-t. Upper masks have at least unit room.
    h=(2*DEN-i)
    out=(base,0,0)
    for c in sorted(set((b,min(b,4*DEN//r)))):
        if c<=0 or r*c<=DEN:
            continue
        # c0*(t+G(t)) on [1,r*c/1000-1], G decreasing and t+G(t)
        # bounded through 3 by 1+G(1). Use G(1)-2 beyond 3.
        top=max(3*DEN,r*c-DEN)
        factor=ceildiv(562*(TICK*top+G3*DEN),DEN*1000)
        for m in (1,3,6,12,20,35,50,75,100,150):
            z=c-m
            gap=(j+1)*z-h
            if gap<=0 or r*z<=DEN:
                continue
            # Integral of (z-u)/(c-u) du/u.
            val=z*lohi(z*r,DEN)[1]-m*lohi(r*c-DEN,r*m)[0]
            assert val>0
            cost=ceildiv(factor*DEN*val,gap*c*SCALE)
            out=min(out,(cost,z,c))
    return out

def paper(counts):
    global G3
    U,L,_=envelope(counts)
    G3=U[R]-2*TICK
    assert all(U[k]+(k-R)*TICK//R<=U[R] for k in range(R,3*R+1))
    assert G3<TICK
    upper=json.loads((HERE/'interior_head_receipt.json').read_text())['caps']
    results={}
    for r in (9,10,11,12,13,14,15,16,17,18,19,20):
        # t=log_y d, mesh r/1000. Instead use 1/1000 on t and
        # r cells per panel in a=log_N d.
        size=r*DEN
        prev=[TICK]*(size+1)
        by_rank={}
        for j in range(1,r):
            cur=[0]*(size+1)
            for i in range(j*DEN+1,size+1):
                cur[i]=cur[i-1]+ceildiv(prev[i-DEN],i-1)
            by_rank[j]=[cur[(i+1)*r]-cur[i*r] for i in range(DEN)]
            prev=cur
        data=[]
        for op in (0,1):
            cc=upper[str(r)][op]
            base=ceildiv(562*r*cc['upper_mask'],1000)
            debits={}
            for j in range(3,r):
                new=old=reduced=0
                example=None
                for i,w in enumerate(by_rank[j]):
                    if not w:
                        continue
                    start=level(i,op)
                    price,z,c=mark_cost(r,j,i,start,base)
                    if price<base:
                        reduced+=1
                        example=[i,j,r,start,c,z,price,base]
                    new+=w*price
                    old+=w*base
                    counts['tilt_cells']+=1
                assert new<=old
                ratio=Q(5,9) if j==4 else Q(1)
                debits[j]=dict(upper=ceildiv(new*ratio.numerator,TICK*ratio.denominator),
                    unmarked=ceildiv(old*ratio.numerator,TICK*ratio.denominator),plain=ceildiv(new,TICK),
                    reduced=reduced,example=example)
            totals={J:cc['radius']+sum(d['upper'] for j,d in debits.items() if j>=J) for J in range(3,min(r,10))}
            data.append(dict(debits=debits,combined=totals))
        results[r]=data
    return results

def test(n,bank,counts):
    W=max(w for w in prefix_waves() if w<=n)
    examples={}
    priced=Counter()
    # Exact bit-length budget. Includes all powers through the addressed profile.
    for x,labels in proper_flicker_rows(n,bank).items():
        f=profile_from_flicker(x,labels)
        if len(labels)%2!=1 or len(labels)<5 or f[-1][0]>n or len(f)!=sum(e for p,e in f):
            continue
        j=len(labels)//2
        if j==4:
            h=[sum(prod(t)<=n for t in combinations(labels,i)) for i in range(10)]
            assert all(h[i]+h[9-i]==comb(9,i) for i in range(5))
            assert h[1]==9 and h[2]<=36 and 4*h[4]<=6*h[3]
            value=sum((1-2*(i%2))*v for i,v in enumerate(h))
            assert value==2*(h[4]-h[3]+h[2])-86
            assert 9*value<=5*h[4]
            counts['nine_sources']+=1
        for t in combinations(labels,j):
            d=prod(t)
            if d>n:
                continue
            u=x//d
            v=[p for p in labels if p not in t]
            assert prod(v)==u and len(v)==j+1
            bits=sum(p.bit_length()-1 for p in v)
            assert bits<=u.bit_length()-1
            b=(u.bit_length()-1)//(j+1)+1
            required=(j+1)*b-(u.bit_length()-1)
            w=sum(max(0,b-(p.bit_length()-1)) for p in v)
            assert w>=required>0
            p=min(v)
            assert pulse(p,u) and pulse(p*d,x)
            if j not in examples:
                examples[j]=dict(x=x,d=d,p=p,u=u,labels=f,grid=grid(x,W,p*d),species=exact_species(f),
                                 floor=required,tilt=w,bits=b)
            priced[j]+=1
    counts['physical_marks']+=sum(priced.values())
    return dict(N=n,W=W,ruler=factorial_ruler(n),counts=priced,examples=examples)

def main():
    counts=Counter()
    for f in range(127):
        for t in range(85):
            if 4*f<=6*t:
                assert 9*(2*(f-t+36)-86)<=5*f
                counts['nine_layer_linear_checks']+=1
    a=paper(counts)
    for j in range(3,10):
        print(j,[min((row[i]['combined'][j],r) for r,row in a.items() if r>j) for i in (0,1)],flush=True)
    ns=(210,2310,20887,117091,510510)
    bank=source_bank(max(ns))
    frames=[test(n,bank,counts) for n in ns]
    rec=dict(all_checks_ok=True,native_operator_receipts=counts,prices=a,frames=frames,unit=TICK,mesh=DEN,
        operator_map=dict(on='Interior pivot bound with cofactor_depth_moment_floor at one marked label',
           off='Same panels and masks with no opposite-side prime marked',
           limits='Analytic carry hypotheses as in the head receipt. Physical examples use integer binary brackets.'))
    (HERE/'interior_mark_receipt.json').write_text(json.dumps(rec,sort_keys=True,indent=1)+'\n')
    print(counts)

if __name__=='__main__':
    main()
