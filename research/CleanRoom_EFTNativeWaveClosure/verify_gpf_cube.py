#!/usr/bin/env python3
"""Choose the future boundary at the first medium times a cube. No predicted counts."""
from collections import Counter,defaultdict
from bisect import bisect_right
from math import prod
import json
from verify_euler_head import (HERE,SHELLS,source_bank,prefix_waves,proper_flicker_rows,pulse,
    factorial_ruler,grid,root_floor,profile,profile_from_flicker,exact_species,log_ratio,
    R,TICK,ceildiv,envelope,SCALE as S)
from verify_gpf_transfer import coefficient


def triple(a,b):
    # Upper and lower for proper z-clear triprimes by the least exponent.
    B=8400
    i0=a*B//b
    lo=hi=0
    for i in range(i0,2*B//3):
        # log(2(1-x)/x) / (x(2-x)) is decreasing.
        if i>i0 or a*B==b*i0:
            lo+=log_ratio(2*(B-i-1),i+1)[0]*B//((i+1)*(2*B-i-1))
        hi+=ceildiv(log_ratio(2*(B-i),i)[1]*B,i*(2*B-i))
    return lo,hi


def prices(r,a,b,U,L,c0,stats):
    B=3000
    i0=a*B//b
    log0,log1=log_ratio(b,a)
    s=min(10*R,74*r*R//100)
    loss=ceildiv(L[s]*R*S,TICK*s)
    for i in range(i0+1,B+1):
        j=min(10*R,(r*R*(3*B-2*i)-1)//(4*B))
        assert j>=R and 4*B*j<r*R*(3*B-2*i)
        loss+=ceildiv(S*R*U[j],TICK*j*(i-1))
        stats['singleton_bins']+=1
    loss+=ceildiv(101*6*50000*50000*S,100*r*TICK)+1
    bound=S-log1-loss
    j=min(10*R,(r*R*(3*b-2*a)-1)//(4*b))
    assert j>=R
    mean_num=a*r-b
    mean_den=2*b*r
    g=ceildiv(mean_num*S*(TICK*j+U[j]*R),mean_den*TICK*j)
    tlo,thi=triple(a,b)
    # Independent integral from the FULLY clear carrier, then subtract.
    # Prime mass 1/2 and exactly two units per distinct proper triprime.
    cl,ch=c0
    err=ceildiv(S,10000000)
    lower=S-log1-2*err-ceildiv((S//2-2*tlo)*S,cl*r)
    upper=S-log0+2*err-(S//2-2*thi)*S//(ch*r)
    proj_upper=upper-mean_num*(S-err)//mean_den
    return dict(alpha=[a,b],r=r,bare=bound,price=g,target=bound-g,
                triprime=[tlo,thi],center=[lower,upper],projected_center_upper=proj_upper,
                room=bound-g-proj_upper)


def shell(n,r,bank,stages,price,stats):
    L=n*n
    U=L+2*n
    y=root_floor(n,r)
    z=root_floor(U//(y+1),3)
    q=z+1
    assert (y+1)*z*z*z<=U<(y+1)*q*q*q and n<q*q and 2*z<=n
    W=max(w for w in stages if w<=n)
    H=W*(n//W)
    a,k,d=factorial_ruler(n)
    ln=max(log_ratio(k,1)[0]+log_ratio(k+d,k)[0],log_ratio(n,1)[0])
    unit=1000000000
    M=2*unit
    logs={p:ceildiv(unit*log_ratio(p,1)[1],ln) for p in bank[:bisect_right(bank,z)]}
    head=bank[:bisect_right(bank,y)]
    num=prod(p-1 for p in head)
    den=prod(head)
    if n<=5000:
        for u in range(2,U//q+1):
            F=[p for p,_ in profile(u,bank)]
            g=F[-1]
            if not (y<F[0]<=z and u*g<=U and u*z<=L):
                continue
            assert F[bisect_right(F,z):]==([g] if z<g else [])
            assert coefficient(n,y,z,u,F)==int(u<=n and g<=z)-int(n<u and z<g and u*g<=L)
            stats['pre_terminal_test']+=1
    raw=proper_flicker_rows(n,bank)
    signed=[0]*(2*n)
    mark=[0]*(2*n)
    floor=[1]*(2*n)
    cases=Counter()
    byword=defaultdict(Counter)
    examples={}
    for x,Sx in raw.items():
        i=x-L-1
        floor[i]=0
        if Sx[0]<=y:
            continue
        h=len(Sx)-bisect_right(Sx,z)
        if Sx[0]>z:
            assert h>=1
            floor[i]=1-h
            continue
        f=profile_from_flicker(x,Sx)
        w=prod(p for p,j in f if p<=z for _ in range(j))
        vs=[p for p,j in f if z<p for _ in range(j)]
        b,e=f[-1]
        u=x//b
        F=[p for p,j in f if p!=b or j>1]
        assert len(vs)<=2 and w>y and w*prod(vs)==x
        t=sum(j*logs[p] for p,j in f if p<=z)
        mark[i]=min(t,M)
        if not vs:
            assert w==x and u*z>L and t>=M and h==0
            tag='smooth'
        else:
            assert b>z and u*q<=U and u*z<=L
            assert t<M
            if len(vs)==1:
                assert u==w
                tag='exterior' if b>n else 'proper'
            else:
                c=vs[0]
                assert w*c==u and c<=n and w*q*q<=U
                tag='pair' if c<b<=n else 'tie' if c==b else 'mixed'
            tick=0
            for p in F:
                if p>z:
                    break
                d0=p
                while pulse(d0,u):
                    tick+=logs[p]
                    d0*=p
            assert tick==t
            g=F[-1]
            scalar=int(u<=n and g<=z)-int(n<u and z<g and u*g<=L)
            assert scalar==coefficient(n,y,z,u,F)
            assert (h==2)==(n<u and z<g and u*g<=L)
            stats['scalar_columns']+=1
            signed[i]=M*scalar-tick
            assert (signed[i]>0)==(tag=='exterior')
        assert (h==2)==(tag=='pair') and (mark[i]+signed[i]==M*(1-h))
        stats['medium_columns']+=1
        byword[w][tag]+=1
        cases[tag]+=1
        if tag not in examples:
            assert f==profile(x,bank)
            examples[tag]=dict(x=x,w=w,f=f,b=b,grid=grid(x,W,b),species=exact_species(f),
                               charge=mark[i],signed=signed[i])
    matched=sum(min(m['exterior'],m['pair']) for m in byword.values())
    assert sum(mark)+sum(signed)==M*(cases['smooth']+cases['exterior']-cases['pair'])
    v=sum(signed[:H])
    p=sum(floor[:H])
    min_d=max_d=v
    pos=cnt=start=mass=0
    least=p
    count=2*n-H+1
    for j in range(count):
        if j:
            v+=signed[j+H-1]-signed[j-1]
            p+=floor[j+H-1]-floor[j-1]
        pos+=int(p>0)
        cnt+=int(v*den*S<M*H*num*price)
        if v<min_d:
            min_d,start=v,j
        least=min(least,p)
        max_d=max(max_d,v)
        mass+=v
    assert mass==sum(d*min(i+1,H,count,2*n-i) for i,d in enumerate(signed))
    assert least>0
    stats['projected_clip_shifts']+=count
    stats['positive_floors']+=pos
    def ticks(d):
        return d*den*S//(H*num*M)
    return dict(N=n,y=y,z=z,U=U,r=r,W=W,H=H,ruler=[a,k,d],rho=[num,den],max_u=U//q,
        records=examples,classes=cases,matched=matched,positive=pos,minimum_price=least,
        eft_off_no_credits=sum(v for v in signed if v>0),eft_on=sum(signed),scale=M,
        clips=count,below_paper_target=cnt,best=ticks(min_d),worst=ticks(max_d),
        mean=ticks(mass)//count,start=L+1+start,phase=(L+1+start)%W)


def main():
    counts=Counter()
    old=json.loads((HERE/'gpf_center_receipt.json').read_text())
    U,L,_=envelope(counts)
    rows=[]
    for r in range(10,19):
        row=prices(r,2*r-1,3*r,U,L,old['c0'],counts)
        rows.append(row)
        print(r,row['target'],row['projected_center_upper'],row['room'],flush=True)
    checks={}
    for r in (12,14,16):
        ref=old['prices']['100_'+str(r)]['center']
        new=prices(r,1,2,U,L,old['c0'],counts)['center']
        assert ref[0]<=new[0]<=new[1]<=ref[1]
        checks[r]=new
    stages=prefix_waves()
    best=max(rows,key=lambda v:v['room'])
    print('selected before replay',best,flush=True)
    # Exercise the first transition to a second head prime for the chosen r.
    charts=(*SHELLS,prod([3]*best['r']))
    bank=source_bank(max(charts))
    frames=[]
    for n in charts:
        t=shell(n,best['r'],bank,stages,best['target'],counts)
        frames.append(t)
        print(n,t['z'],t['best'],t['worst'],t['minimum_price'],flush=True)
    out=dict(all_checks_ok=True,native_operator_receipts=counts,ticks=S,prices=rows,
             half_center_check=checks,frames=frames,selected=best)
    (HERE/'gpf_cube_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n')
    print(counts)


if __name__=='__main__':
    main()
