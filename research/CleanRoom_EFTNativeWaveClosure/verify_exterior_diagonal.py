#!/usr/bin/env python3
"""Two adjacent factor diagonals on the physical prime-terminal rays."""
from collections import Counter
from fractions import Fraction as Q
from math import prod
import json
from verify_exterior_newton import (HERE, S, SHELLS, tick, source_bank, prefix_waves,
    proper_flicker_rows, pulse, profile, profile_from_flicker, grid, factorial_ruler,
    exact_species, power_cutoff)

# (cofactor cut exponent, terminal exponent minus one)
CHARTS=(((3,25),(1,250)),((2,25),(3,80)),((1,18),(1,18)),((0,1),(11,100)))


def terminal_cut(n,a,b):
    target=prod([n]*(a+b))
    lo,hi=n,n*n
    while lo+1<hi:
        mid=(lo+hi)//2
        if prod([mid]*b)<=target:
            lo=mid
        else:
            hi=mid
    assert prod([lo]*b)<=target<prod([lo+1]*b)
    return lo


def reserve(cnt):
    def losses(m,a,b):
        h=min(m,2-m)/4
        t=m+a-1
        return [t+Q(1,2)-3*m/4,t-(2-m-a)/2,t-h/2,
                t+(1+h+b)/4-(m+a)/2,t+(b-(2-m-a)-h)/4]
    rows=[]
    for f,g in CHARTS:
        z,c=Q(*f),Q(*g)
        margin=1-8*z-9*c
        assert margin>0
        # all losses increasing at the worst b and d endpoints
        maxima=losses(1+c,z,(1+c)/2)
        assert max(maxima)<0
        for i in range(201):
            m=Q(i,200)*(1+c)
            for a in (Q(0),z):
                for b in (m/4,m/2):
                    assert all(u<=v for u,v in zip(losses(m,a,b),maxima))
                    cnt['exponent_vertices']+=1
        rows.append([f,g,[max(maxima).numerator,max(maxima).denominator]])
    assert max(losses(Q(18,17),Q(1,17),Q(9,17)))==0
    return rows


def coefficients(Z,bank,cnt):
    coeff=Counter()
    for d in range(1,Z+1):
        fac=profile(d,bank)
        if any(e!=1 for p,e in fac):
            continue
        mu=1 if len(fac)%2==0 else -1
        K=(Z//d).bit_length()
        assert (1<<(K-1))*d<=Z<d*(1<<K)
        local=Counter({d:Q(1)})
        for i in range(K+1):
            for j,sign in [(K-i,-1)]+([(K+1-i,1)] if i else []):
                for a in range(1<<i,2<<i):
                    for b in range(1<<j,2<<j):
                        n=d*a*b
                        assert Z<n<16*Z
                        local[n]+=Q(sign*a*b,1<<(i+j))
                        cnt['diagonal_cells']+=1
        mass=0
        additive=Counter()
        for n,w in local.items():
            mass+=w/n
            for p,e in profile(n,bank):
                additive[p]+=e*w/n
            coeff[n]+=mu*w
        assert mass==0 and not any(additive.values())
        cnt['all_depth_moments']+=1
    denom=2<<Z.bit_length()
    c={m:int(w*denom) for m,w in coeff.items() if w}
    assert all(c[m]==w*denom for m,w in coeff.items() if w)
    for v in range(1,Z+1):
        assert sum(w*pulse(m,v) for m,w in c.items())==denom*int(v==1)
        cnt['deleted_rows']+=1
    return denom,c


def frame(n,bank,stages,cnt):
    L=n*n
    U=L+2*n
    W=max(w for w in stages if w<=n)
    H=W*(n//W)
    raw=proper_flicker_rows(n,bank)
    exterior=[]
    unit=[0]*(2*n)
    addr={}
    k=96
    for x in range(L+1,U+1):
        src=raw.get(x,())
        f=profile_from_flicker(x,src)
        b,e=f[-1]
        if b<=n:
            continue
        v=x//b
        assert pulse(b,x) and v<=n and e==1 and (v==1)==(not src)
        w=tick(b,k)
        exterior.append((x,b,v,w))
        if v==1:
            unit[x-L-1]=w
        elif len(addr)<4 and str(v) not in addr:
            assert profile(x,bank)==f
            addr[str(v)]=dict(x=x,b=b,profile=f,species=exact_species(f),grid=grid(x,W,b))
    cnt['physical_addresses']+=2*n
    cnt['exterior_rows']+=len(exterior)
    results=[]
    for f,g in CHARTS:
        Z=power_cutoff(n,*f)
        a,b=g
        R=terminal_cut(n,a,b)
        assert n<=R<L
        V=U//(R+1)
        den,c=coefficients(Z,bank,cnt)
        # Direct incidence expansion, with the long cofactor weights formed before
        # reading any physical terminal rows. The unit is deliberately excluded.
        wts=[0]*(n+1)
        wts[1]=den
        for m,s in c.items():
            for j in range(1,n//m+1):
                v=j*m
                assert pulse(m,v)
                wts[v]-=s
        assert not any(wts[:Z+1])
        outer=[0]*(n+1)
        projected=[0]*(2*n)
        removed=0
        for x,p,v,w in exterior:
            if p<=R:
                removed+=w*wts[v]
                continue
            assert v<=V
            outer[v]+=w
            if v>Z:
                assert x in raw
                projected[x-L-1]=w*wts[v]
                cnt['retained_terminal_rows']+=1
        rays={m:sum(outer[j*m] for j in range(1,n//m+1) if pulse(m,j*m)) for m in c}
        if n<=2310:
            # Exact independent prime read from pulses on the undivided address.
            for m in c:
                total=0
                for t in range(L//m+1,U//m+1):
                    x=m*t
                    labels=raw.get(x,())
                    fp=profile_from_flicker(x,labels)
                    total+=sum(e*tick(p,k) for p,e in fp if R<p and pulse(p,t))
                assert total==rays[m]
                cnt['divided_controls']+=1
        correction=sum(w*rays[m] for m,w in c.items())
        off=sum(abs(w)*rays[m] for m,w in c.items())
        assert abs(correction)<=off
        assert sum(projected)+correction==sum(unit)*den
        assert sum(w*t for w,t in zip(wts,outer))==sum(projected)
        assert all(v==1 or v>Z for v in range(1,V+1) if wts[v])
        first=sum(projected[:H])
        total=first
        peak=first
        floor=first
        best=0
        shifts=2*n-H+1
        pos=int(first>0)
        for j in range(1,shifts):
            total+=projected[j+H-1]-projected[j-1]
            if total>peak:
                peak,best=total,j
            floor=min(floor,total)
            pos+=int(total>0)
        cnt['shift_reads']+=shifts
        cnt['transposes']+=1
        def scaled(t):
            return t*S//(den*k*2*n)
        results.append(dict(Z=Z,R=R,V=V,max_m=max(c),denominator=den,
            unit=scaled(sum(unit)*den),long=scaled(sum(projected)),
            EFT_ON_correction=scaled(correction),EFT_OFF_absolute=scaled(off),
            removed_signed=scaled(removed),clips=shifts,positive=pos,
            min_clip=floor*S//(den*k*H),max_clip=peak*S//(den*k*H),
            start=L+1+best,wave_grid=grid(L+1+best,W,1)))
    return dict(N=n,W=W,H=H,ruler=factorial_ruler(n),addressed=addr,tests=results)


def main():
    cnt=Counter()
    corners=reserve(cnt)
    ns=(4,5,9,10,17,30,210,*SHELLS)
    bank=source_bank(max(ns))
    stages=prefix_waves()
    for z in (1,2,3,4,7,8,9,31,32,33,127,128,129,1024):
        coefficients(z,bank,cnt)
    rows=[]
    for n in ns:
        out=frame(n,bank,stages,cnt)
        rows.append(out)
        print(n,[(r['Z'],r['positive'],r['clips']) for r in out['tests']],flush=True)
    out=dict(all_checks_ok=True,charts=corners,frames=rows,ticks=S,k=96,
             native_operator_receipts=cnt,
             operator_map=dict(lean=['exterior_unit_recovery','exterior_ray_factorial',
                              'dyadic_pair_affine','dyadic_terminal_window','dyadic_shift_reserve'],
             on='Shared cofactor dilation diagonals before absolute value',
             off='Separate absolute costs on the identical combined dilation coefficients',
             unit='Binary upper ticks divided by k and full shell length or clip length'))
    (HERE/'exterior_diagonal_receipt.json').write_text(json.dumps(out,indent=1,sort_keys=True)+'\n')
    print(cnt)


if __name__=='__main__':
    main()

