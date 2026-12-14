#!/usr/bin/env python3
"""Two marked short factors, an unrestricted third rank and directed costs."""
from collections import Counter
from fractions import Fraction as Q
from math import comb, factorial
from functools import lru_cache
import json
from verify_interior_mark import HERE,R,TICK,level,envelope,ceildiv,DEN,LINES

def kernel(J,cap):
    # Apply a signed Pascal step in the second variable. The edge
    # coefficients solve only for odd ranks. Even rows cancel physically.
    w=[[Q(0)]*(cap+1) for _ in range(cap+1)]
    a=w[0]
    a[0]=Q(1)
    for k in range(1,cap+1,2):
        goal=int(1<k<2*J)
        a[k]=Q(goal-1,2)
        if k>1:
            a[k-1]=(1-goal-sum(comb(k,i)*a[i] for i in range(k-1)))/k
    for i in range(1,cap+1):
        for j in range(cap+1-i):
            w[i][j]=-w[i-1][j]-w[i-1][j+1]
    for i in range(cap+1):
        for j in range(cap+1-i):
            if i+j<cap:
                assert w[i][j]+w[i+1][j]+w[i][j+1]==0
                assert w[i][j]==w[j][i]
            if j%2 and not i:
                assert 1+w[0][j]+w[j][0]==int(1<j<2*J)
    if J>=3:
        assert [30*w[i][j] for i,j in ((1,1),(1,2),(1,3),(2,2))]==[10,-5,1,4]
    return w

@lru_cache(maxsize=None)
def boxes(r,depth=3,mesh=DEN):
    # Equal meshes on the t and exponent coordinates. A cell spans r steps in t.
    top=r*mesh
    out={}
    for upper in [False,True]:
        prev=[TICK]*(top+1)
        for h in range(1,depth+1):
            cur=[0]*(top+1)
            for i in range(h*mesh+1,top+1):
                tick=ceildiv(prev[i-mesh],i-1) if upper else prev[i-1-mesh]//i
                cur[i]=cur[i-1]+tick
            out[h,upper]=[cur[(i+1)*r]-cur[i*r] for i in range(mesh)]
            prev=cur
    for h in range(1,depth+1):
        assert all(0<=x<=y for x,y in zip(out[h,False],out[h,True]))
    return out

@lru_cache(maxsize=None)
def controls():
    checks=Counter()
    U,L,_=envelope(checks)
    return U,L,checks

def panels(r,avg):
    V=boxes(r)
    U,L,_=controls()
    sel={}
    # All four marked ranks are transferred on exactly the SAME cells.
    # Bound the whole grouped cell before choosing whether to include it.
    all_lo=positive=negative=all_pairs=0
    active={}
    for i in range(DEN//2+1,DEN-1):
        b=level(i,avg)
        for j in range(max(DEN-i,ceildiv(DEN,r)),i):
            z=min(10*R,r*(b-j-1)*R//DEN)
            if z<2*R:
                break
            lo=max(0,TICK-ceildiv(L[z]*R,z))
            hi=TICK+ceildiv(U[z]*R,z)
            a,c,d=[V[h,False][i] for h in (1,2,3)]
            e,f,g=[V[h,False][j] for h in (1,2,3)]
            pp=(10*a*e+4*c*f+a*g+d*e)*lo
            mm=5*(V[1,True][i]*V[2,True][j]+V[2,True][i]*V[1,True][j])*hi
            all_lo+=pp-mm
            all_pairs+=10*a*e*lo
            if pp>mm:
                sel[i,j]=z
                positive+=pp
                negative+=mm
                active.setdefault(i,[]).append(j)
    # Map the selected bins back to a compact list of disjoint ranges.
    bands=[]
    for i,js in active.items():
        start=last=js[0]
        for j in js[1:]:
            if j!=last+1:
                bands.append([i,start,last])
                start=j
            last=j
        bands.append([i,start,last])
    K=15*TICK*TICK
    net=positive-negative
    assert net>=max(0,all_lo)
    def bound(v):
        return v*r*(561 if v>=0 else 562)//(K*1000)
    return sel,dict(signed_floor=bound(net),all_feasible=bound(all_lo),
        paired_positive=bound(positive),paired_cost=ceildiv(negative*r*562,K*1000),
        isolated_pair_only=bound(all_pairs),cells=len(sel),bands=bands,
        level_min=min(sel.values(),default=0),level_max=max(sel.values(),default=0))

def thin_ray(avg,J=7):
    # Fixed rectangle with a diagonal cut. No rank selection on either
    # long arm. The entire thin factor is necessarily prime after clearing.
    r=19
    mesh=4000
    V=boxes(r,r-1,mesh)
    w=kernel(J,2*r+1)
    scale=factorial(2*r+1)
    U,L,_=controls()
    stats=Counter()
    neg=pos=0
    for i in range(9*mesh//10-1,999*mesh//1000):
        b=999*mesh//1000-ceildiv(3*(i+1),4)
        if avg and 10*i>9*mesh:
            b=max(b,max(int(mesh*u+v*i) for u,v in LINES))
        a=c=0
        for h in range(1,r):
            coefficient=w[h][1]+w[1][h]
            g=int(coefficient*scale)
            assert g==coefficient*scale
            if g>0:
                a+=g*V[h,False][i]
            else:
                c-=g*V[h,True][i]
        for j in range(max(53*mesh//1000,mesh-1-i),mesh//10):
            z=min(10*R,r*(b-j-1)*R//mesh)
            assert z>=2*R and 2*j<mesh
            lo=max(0,TICK-ceildiv(L[z]*R,z))
            hi=TICK+ceildiv(U[z]*R,z)
            if i+j>=mesh:
                pos+=a*V[1,False][j]*lo
                stats['interior']+=1
            else:
                stats['diagonal']+=1
            neg+=c*V[1,True][j]*hi
    t=scale*TICK*TICK*1000
    net=pos-neg
    return dict(cells=stats,signed_floor=net*r*(561 if net>=0 else 562)//t,
        credit=pos*r*561//t,cost=ceildiv(neg*r*562,t),mesh=mesh,
        long_rank_max=r-1,J=J)

def main():
    for j in range(2,11):
        kernel(j,79)
    prices={}
    for r in (14,15,16,17,18,19,20):
        prices[r]=[panels(r,i)[1] for i in (0,1)]
        print(r,[(v['signed_floor'],v['cells'],v['all_feasible']) for v in prices[r]])
    rays={J:[thin_ray(i,J) for i in (0,1)] for J in (3,7)}
    for avg in (0,1):
        sel,b=panels(19,avg)
        assert min(j for i,j in sel)>=100
        assert b==prices[19][avg]
        print(avg,'ray',rays[7][avg], 'combined',rays[7][avg]['signed_floor']+b['signed_floor'])
    checks=dict(controls()[2],checked_events=9*40,selected=sum(v['cells'] for row in prices.values() for v in row))
    out=dict(all_checks_ok=True,prices=prices,thin_ray=rays,unit=TICK,exponent_grid=DEN,mask_scale=R,
        native_operator_receipts=checks,
        operator_map=dict(lean=['interior_signed_transfer','short_layer_signs','full_shadow_low_neg_high','inside_rank_projection'],
            on='Common marked (1,1), (1,2), (2,2), (1,3) mask. Positive directed net cells only.',
            off='All feasible cells priced with the same mask. The isolated pair is shown separately.',
            limits='Rational enclosure of a partial main term. Analytic transport and the terminal inequality are separate.'))
    (HERE/'inside_blocks_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n')
if __name__=='__main__':
    main()
