#!/usr/bin/env python3
"""Reciprocal grid rotations and two simultaneous source masks. All intervals in integer ticks."""
from collections import Counter
from math import factorial, prod, isqrt
import json
from verify_harmonic_pivots import (source_bank,proper_flicker_rows,profile_from_flicker,
       prefix_waves,factorial_ruler,grid,pulse,times,HERE)

def rotate(n,z,d,e,y,J,T,stat):
    # f(v)=z/(de v). Choose the first rational return of the local quotient slope.
    V=y//d+1
    v=V
    upper=n//d
    tick=times(n,5)
    good=bad=tail=on=off=block_abs=0
    rigorous_total=0
    bins=Counter()
    while v<=upper:
        m=d*e*v*v
        for t in range(1,J+1):
            a=(t*z+m//2)//m
            if J*abs(t*z-a*m)<=m:
                break
        else:
            raise AssertionError((z,d,e,v,J))
        if v+t>upper+1:
            size=upper+1-v
            tail+=size
        elif t<T:
            size=1
            bins[t,a]+=1
            bad+=1
        else:
            size=t
            good+=t
            assert len({(i*a)%t for i in range(t)})==t
            stat['full_rotations']+=1
        block=0
        for i in range(size):
            j=v+i
            # Upper and lower approximants for the centered carry differ by two ticks.
            r=d*e*j
            h=2*((z%r)*tick//r)-tick
            block+=h
            off+=abs(h)
            if size==t:
                assert abs(z*v*t-z*j*t+a*i*j*v*d*e)*J*v*v <= (
                    z*J*J*J+v*v*v*d*e)*j*t
        if size==t:
            # Sum of centered phases <= 1/2 + 2t*(1/J+Z J^2/(de v^3)).
            assert (abs(block)+2*t)*J*m*v <= tick*(J*m*v+4*t*(m*v+z*J*J*J))
        rigorous_total+=abs(block)+2*t if size==t and t>=T else tick*size
        block_abs+=abs(block)
        on+=block
        v+=size
    for code,num in bins.items():
        assert (num-1)*J<=2*d*e*n
    assert good+bad+tail==upper+1-V and tail<J
    assert abs(on)<=block_abs<=off
    assert abs(on)<=rigorous_total
    assert rigorous_total*J*d*e*times(V,3)*T <= (
        tick*((J+T*4)*d*e*times(V,3)+4*times(J,3)*T*z)*good+
        tick*(bad+tail)*J*d*e*times(V,3)*T)
    stat['rotation_reads']+=upper+1-V
    return dict(good=good,single=bad,tail=tail,ON_abs_twice=abs(on),OFF_twice=off,
                block_abs_twice=block_abs,scale=tick,error_ticks_twice=2*(upper+1-V))

def weights(D,bank):
    fam=[(1,1,())]
    for p in bank:
        if p>D:
            break
        fam.extend([(m*p,h*(p-1),s+(p,)) for m,h,s in fam if m*p<=D])
    z=factorial(D)
    G=sum(z//h for m,h,s in fam)
    W=[]
    for m,h,s in fam:
        c=m*sum(z//j for b,j,v in fam if pulse(m,b))
        assert c<=G
        W.append((m,-c if len(s)%2 else c,s))
    assert W[0][1]==G
    b=Counter()
    for a,c,s in W:
        for k,f,t in W:
            b[prod(set(s)|set(t))]+=c*f
    big=factorial(D*D)
    assert sum(h*(big//v) for v,h in b.items())==z*big*G
    return G,z,W,b

def coupled(n,Y,D,bank,widths,stats):
    k,f,h=factorial_ruler(n)
    assert k>0 and f+h==n
    w=max(m for m in widths if m<=n)
    L=n*n
    U=L+n
    G,z,weights0,c=weights(D,bank)
    rows=proper_flicker_rows(n,bank)
    pair=0
    example=None
    for x,S in rows.items():
        if x>U or len(S)!=1 or S[0]<=Y or pulse(S[0],x//S[0]):
            continue
        p=S[0]
        ex=profile_from_flicker(x,S)
        assert ex==[(p,1),(x//p,1)] and x//p>n
        pair+=1
        if not example:
            example=dict(x=x,profile=ex,grid=grid(x,w,p))
    def mask(i):
        v=sum(k for b,k,s in weights0 if pulse(b,i))
        return v*v
    physical=0
    for p in range(Y+1,n+1):
        a=mask(p)
        for u in range(L//p+1,U//p+1):
            physical+=a*mask(u)
            assert pulse(p,p*u)
            stats['physical_q_u']+=1
    # Independent two-mask cell contraction. No destination prime lookup.
    projected=0
    off=0
    for d,cd in c.items():
        for e,ce in c.items():
            ncell=sum(U//(d*e*v)-L//(d*e*v) for v in range(Y//d+1,n//d+1))
            projected+=cd*ce*ncell
            off+=abs(cd*ce*ncell)
            stats['two_axis_cells']+=1
    assert times(G,4)*pair<=physical==projected<=off
    # H_N-H_Y in an outward interval. Each term rounded up at most one tick.
    tick=times(n,4)
    H=sum((tick+i-1)//i for i in range(Y+1,n+1))
    assert (physical*tick-n*H*z*z*G*G)*D<=60*n*tick*times(G,4)
    stats['terminal_rows']+=pair
    return dict(N=n,Y=Y,D=D,ruler=[k,f,h],W=w,terminals=pair,example=example,
           EFT_ON=physical,EFT_OFF=off,scale=times(G,4),main_upper_num=n*H*z*z*G*G,
           main_extra_den=tick)

def scales(stats):
    for t in (1,2,4,25,128,2400,10000,79999,80000,89962,99999,100000,200000):
        # N >= D^64. Divide the estimates by N before checking.
        d=1<<t
        assert times(d,9)*times(d,50)*times(d,5)==times(d,64)
        assert times(d,16)*times(d,4)*times(d,5)==times(d,25)
        if t>=10000:
            b=t//10000
            assert (65*t)*(4*(b+1)*d+60*t*t)*1000<54*t*t*d
        if t>=80000:
            for j in [1,5,t//10000,t//1000,t//100]:
                assert (64*(t+1)+2)<=65*t
                assert 65*t*60*2000<=d
                assert 65*(j+1)*2000*d+3900*t*t*2000<=d*(65*(j+1)*2000+t)
                if j==t//10000:
                    assert j*750000>=64*(t+1)
                    assert 65*(j+1)*2000+t<=16*t
                stats['price_scales']+=1
        stats['symbolic_cells']+=1

def main():
    ns=[6,30,91,210,999,2310,20887,117091,510510]
    bank=source_bank(max(ns))
    stats=Counter()
    scales(stats)
    res=[]
    for n in ns:
        D=min(7,n//2)
        Y=n//2
        row=coupled(n,Y,D,bank,prefix_waves(),stats)
        r=[]
        for d,e in [(1,1),(2,3),(5,7)]:
            J=max(2,isqrt(isqrt(n)))
            T=max(2,isqrt(J))
            for shift in [0,n,2*n]:
                rc=rotate(n,n*n+shift,d,e,Y,J,T,stats)
                r.append(dict(d=d,e=e,J=J,T=T,shift=shift,**rc))
        row['rotations']=r
        res.append(row)
        print(n,row['terminals'],row['EFT_ON']//row['scale'],row['EFT_OFF']//row['scale'],flush=True)
    # Translate all endpoints over the smaller test shells, including exact hits.
    for n in [12,30,91,210]:
        for j in range(2*n+1):
            for d,e in [(1,1),(2,3)]:
                rotate(n,n*n+j,d,e,n//2,4,2,stats)
                stats['all_shift_tests']+=1
    data=dict(all_checks_ok=True,shells=res,native_operator_receipts=stats,
       operators=dict(EFT_ON='paired signs in both mask axes and complete phase rotations',
       EFT_OFF='absolute mask coefficients on the identical cells and unsigned centered remainders',
       proof_scope='Finite D and rotation diagnostics below the power-law onset. Exact inequalities checked separately.',
       physical='nearSourcePhaseEnvelope on N*N < x <= N*N+N. Grid via grid(x,W,p), inverse pulse and Newtonian readout.'))
    (HERE/'rotation_band_receipt.json').write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')

if __name__=='__main__':
    main()
