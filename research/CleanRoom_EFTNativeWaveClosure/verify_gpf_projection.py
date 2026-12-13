#!/usr/bin/env python3
"""Remove all smooth terminals using the exact square of a head mark."""
from collections import Counter
from bisect import bisect_right
from math import prod
import json
from verify_euler_head import (SHELLS,HERE,source_bank,prefix_waves,proper_flicker_rows,pulse,
    factorial_ruler,grid,root_floor,profile,profile_from_flicker,exact_species,log_ratio,
    R,TICK,ceildiv,envelope,SCALE)
from verify_gpf_transfer import coefficient


def cost(counts):
    # Positive diagonal p and ordered distinct p,r faces of the head square.
    B=1400
    r=14
    a=B//r
    b=B//2
    U,L,_=envelope(counts)
    def rate(i):
        k=min(10*R,(r*R*(3*B-2*i)-1)//(4*B))
        assert k>2*R and 4*B*k<r*R*(3*B-2*i)
        return ceildiv(R*U[k]*SCALE,TICK*k)
    diagonal=(b*b-a*a)*SCALE//(2*B*B)
    pairs=(b-a)*(b-a)*SCALE//(B*B)
    diagerr=sum(ceildiv(rate(i)*(2*i-1),2*B*B) for i in range(a+1,b+1))
    cross=0
    for i in range(2*a+2,2*b+1):
        # Number of ordered cells with right end sum i/B.
        n=min(i-2*a-1,2*b+1-i)
        cross+=ceildiv(rate(i)*n,B*B)
        counts['ordered_mark_cells']+=n
    assert counts['ordered_mark_cells']==(b-a)*(b-a)
    # Late ordered products occur at most twice per large modulus, each weight <= 1/4.
    late=ceildiv(101*6*50000*50000*SCALE,100*r*TICK)
    base=ceildiv(diagonal+pairs+2,4)
    total=base+ceildiv(diagerr+cross+late,4)
    ref=json.loads((HERE/'gpf_center_receipt.json').read_text())['prices']['100_14']
    center=ref['center'][1]-(base-2)*(10000000-1)//10000000
    assert total<78*SCALE//1000 and ref['target']-total-center>39*SCALE//1000
    return dict(scale=SCALE,price_ceiling=total,bare_center_upper=base,diagonal_loss4=diagerr,
                ordered_loss4=cross,late_loss4=late,projected_target=ref['target']-total,
                projected_center_upper=center,room=ref['target']-total-center)


def run(n,bank,stages,prev,price,stats):
    W=max(w for w in stages if w<=n)
    y=root_floor(n,14)
    z=root_floor(n,2)
    L=n*n
    U=L+2*n
    rho=(prod(p-1 for p in bank[:bisect_right(bank,y)]),prod(bank[:bisect_right(bank,y)]))
    H=n//W*W
    assert prev['y']==y and prev['z']==z and prev['clips']['H']==H
    # The finite chart uses *upper* ticks from the factorial anchor and its remainder.
    k,A,rem=factorial_ruler(n)
    a,b=log_ratio(A,1)
    l,h=log_ratio(A+rem,A)
    nl=max(a+l,log_ratio(n,1)[0])
    nh=min(b+h,log_ratio(n,1)[1])
    assert 0<nl<=nh
    unit=1000000000
    target=2*unit
    M=target*target
    marked={}
    for p in bank[:bisect_right(bank,z)]:
        left,right=log_ratio(p,1)
        step=ceildiv(unit*right,nl)
        assert step*nl>=unit*right and (step-2)*nh<=unit*left
        marked[p]=step
    raw=proper_flicker_rows(n,bank)
    G=[0]*(2*n)
    residual=[0]*(2*n)
    reads=Counter()
    examples={}
    for x,S in raw.items():
        if not y<S[0]<=z:
            continue
        facts=profile_from_flicker(x,S)
        b,d=facts[-1]
        u=x//b
        i=x-L-1
        F=[p for p,j in facts if p!=b or j>1]
        h=len(S)-bisect_right(S,z)
        t=sum(j*marked[p] for p,j in facts if p<=z)
        G[i]=min(target,t)*min(target,t)
        if u*z>L:
            assert b<=z and G[i]==M and h==0
            tag='smooth'
            stats['smooth_eliminated']+=1
        else:
            assert z<b and u*(z+1)<=U and u*F[-1]<=U
            s=0
            for p in F:
                if p>z:
                    break
                depth=p
                while pulse(depth,u):
                    s+=marked[p]
                    depth*=p
            assert s==t and s<target
            residual[i]=M*coefficient(n,y,z,u,F)-s*s
            if u<=n and h==0:
                tag='exterior'
                assert residual[i]>0
            else:
                assert residual[i]<0
                tag='single_exterior' if u<=n else 'proper_'+str(h)
        assert G[i]+residual[i]==M*(1-h)
        if tag not in examples:
            assert profile(u,bank)==[(p,j-int(p==b)) for p,j in facts if p!=b or j>1]
            examples[tag]=dict(x=x,grid_at_b=grid(x,W,b),b=b,profile=facts,species=exact_species(facts),
                               t=t,charge=G[i],signed=residual[i],future=h)
        reads[tag]+=residual[i]
        stats['valuation_square_reads']+=1
    assert sum(G)+sum(residual)==M*prev['eft_on']['full_D']
    assert reads['smooth']==0
    # The fixed-w comparison uses the same address weights with all negative terms dropped.
    scale=M*H*rho[0]
    def ticks(v):
        return v*SCALE*rho[1]//scale
    v=sum(residual[:H])
    g=sum(G[:H])
    best=worst=v
    start=average=passed=0
    max_g=g
    for j in range(2*n-H+1):
        if j:
            v+=residual[j+H-1]-residual[j-1]
            g+=G[j+H-1]-G[j-1]
        if v<best:
            best,start=v,j
        worst=max(v,worst)
        max_g=max(g,max_g)
        average+=v
        passed+=int(v*SCALE*rho[1]<scale*price['projected_target'])
        stats['shifted_projection']+=1
    return dict(N=n,W=W,y=y,z=z,ruler=[k,A,rem],H=H,unit=unit,den=M,rho=rho,examples=examples,
                full_moment=sum(G),eft_off_positive_only=reads['exterior'],
                eft_on_full=sum(residual),by_terminal=reads,
                best=ticks(best),worst=ticks(worst),argmin=start,largest_charge=ticks(max_g),
                mean=ticks(average)//(2*n-H+1),below_paper_price=passed,shifts=2*n-H+1)


def main():
    counts=Counter()
    price=cost(counts)
    print(price,flush=True)
    data=json.loads((HERE/'gpf_transfer_receipt.json').read_text())
    bank=source_bank(max(SHELLS))
    stages=prefix_waves()
    frames=[]
    for f in data['frames']:
        prev=next(o for o in f['labels'] if '100_14' in o['prices'])
        t=run(f['N'],bank,stages,prev,price,counts)
        print(f['N'],t['best'],t['worst'],t['largest_charge'],flush=True)
        frames.append(t)
    rec=dict(all_checks_ok=True,native_operator_receipts=counts,prices=price,frames=frames)
    (HERE/'gpf_projection_receipt.json').write_text(json.dumps(rec,sort_keys=True,indent=1)+'\n')
    print(counts)


if __name__=='__main__':
    main()
