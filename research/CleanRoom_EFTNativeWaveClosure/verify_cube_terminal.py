#!/usr/bin/env python3
"""Whole-address first-hit prices and four matched inverse-bank windows."""
from collections import Counter
from math import factorial,prod
import json
from verify_harmonic_pivots import (HERE,grid,source_bank,pulse,proper_flicker_rows,
        profile_from_flicker,factorial_ruler,prefix_waves,times)

def price_table(d,bank,stat):
    fam=[(1,1,())]
    for p in bank:
        if p>d:
            break
        fam.extend([(m*p,f*(p-1),s+(p,)) for m,f,s in fam if m*p<=d])
    z=factorial(d)
    g=sum(z//f for _,f,_ in fam)
    assert g>=sum(z//i for i in range(1,d+1)) and g<=z*d
    weights=[]
    for m,f,s in fam:
        subtotal=sum(z//v for l,v,_ in fam if pulse(m,l))
        label=m*subtotal
        assert label<=g
        assert label==sum(z//v for l,v,_ in fam if prod(set(s)-set(p for p in s if pulse(p,l)))*l<=d)
        weights.append((m,label if len(s)%2==0 else -label))
        stat['mask_cells']+=1
    assert weights[0][1]==g and len(fam)<=d
    for n in (1,7,31,180,9991):
        L=n*n
        H=n+1
        counts=quad=0
        for v in range(L+1,L+H+1):
            clear=not any(pulse(p,v) for p in bank if p<=d)
            a=sum(b for j,b in weights if pulse(j,v))
            counts+=int(clear)
            quad+=a*a
            assert clear*g*g<=a*a
        assert quad*g<=g*g*(H*z+g*d*d)
        stat['quadratic_windows']+=1
    return g,z

def prefixes(stat):
    rec=[]
    for n in (2,3,4,6,7,10,12):
        B=n*n
        z=factorial(B*B)
        h=[0]
        for i in range(1,B*B+1):
            h.append(h[-1]+z//i)
        c=lambda i: h[i*B]-h[B]
        bank=source_bank(B)
        total=0
        for x in range(1,B+1):
            v=0
            for p in bank:
                if p>x:
                    break
                a=p
                while a<=x:
                    v+=pulse(a,x)*c(p)
                    a*=p
            total+=v
            assert h[x]-z<=v and c(x)<=h[x]
            stat['prefix_slots']+=1
        for i in range(1,B.bit_length()):
            d=1<<i
            assert i*c(2)<=c(d)<=h[d]<=z+i*c(2)
            val=sum(c(p)*(z//p) for p in bank if p<=d)
            assert val>=z*(i*c(2)-4*z)
            assert sum(c(p)*(z//(p*(p-1))) for p in bank if p<=d) <= 2*z*z
            stat['lower_prefix_tests']+=1
        assert total==sum(c(p)*sum(B//a for a in [times(p,j) for j in range(1,B.bit_length())] if a<=B) for p in bank)
        rec.append([n,B,len(bank)])
    return rec

def stages(stat):
    cols=[]
    ds=[1099,999,899,799]
    z=prod(ds)
    for t in (2400,2401,3000,10000,250000,1000000):
        n=2399*t
        cost=0
        for i,d in enumerate(ds):
            u=200*i*t
            v=u+200*t
            b=d*t
            assert v+10<=n and n-v-2*b==t
            assert 1024*(v+10+2)+8*1023<=1023*(u+201*t)
            assert 201*d*t<=1<<t
            cost+=202*(z//d)
            cols.append(dict(t=t,range_bits=[u,v],support_bits=b,paid_ppm=cost*1000000//z))
            stat['symbolic_bands']+=1
        assert 1000*cost<864*z
        assert 4*201>799
    return cols

def physical(n,bank,ws,stat):
    W=max(w for w in ws if w<=n)
    L=n*n
    rays=proper_flicker_rows(n,bank)
    B=factorial(n) if n<=512 else times(n,3)
    Z=n*B
    def price(q):
        return sum(Z//j-B for j in range(1,n+1))-q*sum(Z//j-B for j in range(q,n+1,q))
    qset=[p for p in bank if p*p*p<=n]
    # Adapt support directly by q here. The symbolic bound groups q into four bands.
    prices={q:price(q) for q in qset}
    active=set(qset)
    rows=Counter()
    sample={}
    for x,S in rays.items():
        if S[0] not in active or len(S)>1:
            continue
        pf=profile_from_flicker(x,S)
        if len(pf)==2 and pf[0][1]==pf[1][1]==1:
            q,r=S[0],pf[1][0]
            assert q*r==x and n<r and pulse(q,x)
            rows[x]=q
            if not sample or sample['q']<q:
                sample=dict(x=x,q=q,grid=grid(x,W,q),r=r)
    stat['addresses']+=n+n
    stat['cube_terminals']+=len(rows)
    sizes=[]
    for q in qset:
        d=1
        while (d+d)*(d+d)*q*8<=n:
            d+=d
        sizes.append(d)
    small=min(sizes,default=1)
    evals=[]
    for q,d in zip(qset,sizes):
        v0=L//q+1
        v1=(L+2*n)//q
        widths=[]
        for D in (small,d):
            head=[p for p in bank if p<=D]
            hits=[0]
            for u in range(v0,v1+1):
                clear=all(not pulse(p,u) for p in head)
                assert clear or rows[q*u]!=q
                hits.append(hits[-1]+int(clear))
            g,z=PRICES[D]
            mx=max(hits[(L+k+n)//q+1-v0]-hits[(L+k)//q+1-v0] for k in range(n+1))
            assert mx*q*g<=n*z+q*D*D*g
            stat['shift_fibres']+=n+1
            widths.append(hits[-1])
        assert widths[1]<=widths[0]
        evals.append([q,d,widths[0],widths[1]])
    total=sum(min(x-L,L+2*n-x)*prices[q] for x,q in rows.items())
    direct=sum(min(q*u-L,L+2*n-q*u)*prices[q] for q in qset for u in range(L//q+1,(L+2*n)//q+1)
               if not pulse(q,u) and all(p==q for p in rays[q*u]))
    if n<=2310:
        assert total==sum(min(q*u-L,L+2*n-q*u)*prices[q] for q in qset for u in range(L//q+1,(L+2*n)//q+1)
               if not any(pulse(p,u) for p in bank if p*p<=u and p<=n))
    assert total==direct
    return dict(N=n,W=W,ruler=factorial_ruler(n),example=sample,terminal_ticks=total,
        scale=Z*L,OFF=sum(e[2] for e in evals),ON=sum(e[3] for e in evals),count=len(rows),masks=evals)

if __name__=='__main__':
    stats=Counter()
    stages_data=stages(stats)
    pref=prefixes(stats)
    ns=[6,30,91,210,512,999,2310,20887,117091,510510,531441]
    ws=prefix_waves()
    bank=source_bank(max(ns))
    PRICES={1<<k:price_table(1<<k,bank,stats) for k in range(9)}
    shells=[physical(n,bank,ws,stats) for n in ns]
    out=dict(all_checks_ok=True,native_operator_receipts=stats,shells=shells,prefixes=pref,analytic_boxes=stages_data,
        ON='adapt the inverse-pulse prefix on the cofactor to the first prime, keeping every eligible mark',
        OFF='single common inverse-pulse prefix through the smallest cutoff on the same fibres',
        independent='proper Flicker rays with recovered depth vs unique proper source and no re-strike. Direct quotient test through N=2310. Compare every shift of length N.',
        calibration='N! up to 512, then finite N cubed floor labels. Symbolic prices use exact harmonic units.')
    (HERE/'cube_terminal_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
    print(stats)

