#!/usr/bin/env python3
"""Exact cross products of source rays, moving dyadic cuts and physical prime charges."""
from collections import Counter, defaultdict
from math import prod
from fractions import Fraction as Q
import json
from verify_exterior_diagonal import (HERE,S,tick,coefficients,source_bank,prefix_waves,
    proper_flicker_rows,pulse,profile,profile_from_flicker,grid,exact_species,factorial_ruler,
    power_cutoff)
from verify_exterior_signed import LOW,HIGH
from verify_exterior_pulse import proper_charges


def ray_energy(cnt):
    largest=0
    for B,T in [(1,1),(2,5),(9,3),(27,8),(32,16),(95,13),(17,44),(128,8)]:
        pairs=[(h,b) for h in range(1,T+1) for b in range(B,2*B)]
        freq=Counter(h*b for h,b in pairs)
        sq=sum(c*c for c in freq.values())
        actual=Counter(h*d-k*b for h,b in pairs for k,d in pairs)
        assert actual[0]==sq
        assert all(v<=sq and actual[-i]==v for i,v in actual.items())
        # Independent translation of the product counts, including missing products.
        for j in range(2*T*B):
            assert actual[j]==sum(c*freq[u+j] for u,c in freq.items())
            cnt['crossed_product_fibres']+=1
        for K in [1,2,3,5,9,29,T*B]:
            bins=defaultdict(list)
            for h,b in pairs:
                bins[(h*B*B)//(b*K)].append((h,b))
            assert max(bins)<=T*B//K
            hit=Counter(h*d-k*b for vals in bins.values() for h,b in vals for k,d in vals)
            assert all(abs(j)<4*K and v<=actual[j] for j,v in hit.items())
            assert sum(hit.values())<=(8*K-1)*sq
            cnt['within_cell_pairs']+=sum(hit.values())
            cnt['cells']+=len(bins)
        largest=max(largest,sq)
    return largest


def reserve(cnt):
    worst=Q(-1)
    for a0 in range(151):
        a=Q(a0,1000)
        for i in range(80):
            m=1-a+Q(i,79)*((Q(159,20)-6*a)/7-1+a)
            t=m+a-1
            r=(2-m)/6
            for b in (m/4,m/2):
                losses=(t+Q(1,2)-3*m/4,t-(2-m-a)/2,(t-r)/2,
                        t+(1+r-b)/4-(m+a-b)/2,t-(1+r-b)/4)
                assert 0<r<=b and max(losses)<0
                worst=max(worst,max(losses))
                cnt['exact_exponent_checks']+=1
    assert worst==Q(-1,240)
    m=Q(8,7)
    assert m-1==(2-m)/6
    assert Q(8*3,20)>1 and Q(6*3,20)<1
    return [worst.numerator,worst.denominator]


def jump_coefficients(z,bank,cnt):
    den=2<<z.bit_length()
    prev=Counter()
    out=[]
    for s in range(1,z+1):
        d,c=coefficients(s,bank,cnt)
        now=Counter({m:u*(den//d) for m,u in c.items()})
        diff={m:now[m]-prev[m] for m in set(now)|set(prev) if now[m]!=prev[m]}
        assert all(s<=m<16*s for m in diff)
        assert sum(Q(u,m) for m,u in diff.items())==0
        slopes=Counter()
        for m,u in diff.items():
            for p,e in profile(m,bank):
                slopes[p]+=Q(e*u,m)
        assert not any(slopes.values())
        out.append(diff)
        prev=now
        cnt['affine_jump_checks']+=1
    return den,out,prev


def cut(n,s):
    # R_s is the exact lower root of R_s^140 s^120 <= N^159.
    x=prod([n]*159)
    g=prod([s]*120)
    l,r=n,n*n
    while l+1<r:
        mid=(l+r)//2
        if prod([mid]*140)*g<=x:
            l=mid
        else:
            r=mid
    assert prod([l]*140)*g<=x<prod([l+1]*140)*g
    return l


def replay(n,bank,stages,cnt):
    L=n*n
    U=L+2*n
    W=max(w for w in stages if w<=n)
    H=n//W*W
    Z=power_cutoff(n,3,20)
    den,jumps,final=jump_coefficients(Z,bank,cnt)
    cuts=[cut(n,s) for s in range(1,Z+1)]
    assert cuts==sorted(cuts,reverse=True) and Z*cuts[0]<=L
    assert cuts[-1]>=n
    if n>=1024:
        for s,r in enumerate(cuts,1):
            assert prod([r]*7)*prod([s]*6) <= prod([n]*8)
            assert r>n
    V=U//(cuts[-1]+1)
    # Each signed level is formed from its own full positional pulse.
    steps=[]
    for terms in jumps:
        values=[0]*(V+1)
        for m,u in terms.items():
            for j in range(1,V//m+1):
                v=m*j
                assert pulse(m,v)
                values[v]+=u
        steps.append(values)
    assert all(sum(arr[v] for arr in steps)==den*(v==1) for v in range(1,Z+1))
    raw=proper_flicker_rows(n,bank)
    ticks={p:tick(p,3) for p in bank if p<=n}
    lo=[0]*(2*n)
    hi=[0]*(2*n)
    fixed=[0]*(2*n)
    unit=correction=detached=column=0
    samples={}
    changes=0
    for x in range(L+1,U+1):
        src=raw.get(x,())
        f=profile_from_flicker(x,src)
        b,e=f[-1]
        if b<=cuts[-1]:
            continue
        v=x//b
        assert pulse(v,x) and b>n and e==1 and v<=V and (v==1)==(not src)
        if v>1:
            depth,c,_=proper_charges(x,src,ticks)
            assert depth==sum(t for p,t in f[:-1])
            assert c==sum(t*ticks[p] for p,t in f[:-1])
        t=tick(b,96)
        i=x-L-1
        scores=[arr[v] if b>r else 0 for arr,r in zip(steps,cuts,strict=True)]
        cost=sum(scores)
        correction+=cost*t
        if v<=Z:
            assert cost==den*(v==1)
            unit+=cost*t
            continue
        fix=-sum(arr[v] for arr in steps)
        on=-cost
        fixed[i]=fix*t
        detached+=sum(abs(c) for c in scores)*t
        column+=on*t
        changed=on!=fix
        changes+=int(changed)
        cnt['cofactor_reads']+=1
        if changed or n<=2310 or v<=Z+16:
            # Independent quotient replay. The active levels always form a suffix.
            j=sum(1 for r in cuts if r>=b)
            assert b>cuts[j]
            direct=sum(u*pulse(m,v) for m,u in final.items())
            before=sum(u*pulse(m,v) for row in jumps[:j] for m,u in row.items())
            assert on==before-direct and fix==-direct
            for s,row in enumerate(jumps[j:],j+1):
                for m,u in row.items():
                    if pulse(m,v):
                        assert m>=s and x==m*(v//m)*b and (v//m)*s*(cuts[s-1]+1)<=U
                        cnt['attached_quotients']+=1
        key='changed' if changed else 'positive' if on>0 else 'negative' if on<0 else 'zero'
        if key not in samples:
            assert profile(x,bank)==f
            samples[key]=dict(x=x,b=b,v=v,grid=grid(x,W,v),profile=f,species=exact_species(f),
                             score=on,common_cut=fix,jump_scores=scores)
        lower,upper=(t-1)*LOW,t*HIGH
        if on<0:
            lower,upper=upper,lower
        lo[i]=on*lower
        hi[i]=on*upper
    assert column+correction==unit
    assert unit==den*sum(tick(x,96) for x in range(L+1,U+1) if x not in raw)
    assert abs(column)<=detached
    # The reference uses each clip's own terminal cutoff and dyadic level.
    pos=[Z]*Z
    clo=chi=0
    al=sum(lo[:H])
    au=sum(hi[:H])
    common=sum(fixed[:H])
    best=worst=top=cmin=None
    good=0
    for i in range(2*n-H+1):
        if i:
            al+=lo[i+H-1]-lo[i-1]
            au+=hi[i+H-1]-hi[i-1]
            common+=fixed[i+H-1]-fixed[i-1]
        B=L+H+i
        for j,r in enumerate(cuts):
            target=B//(r+1)
            assert target>=Z
            while pos[j]<target:
                pos[j]+=1
                t=steps[j][pos[j]]*S
                clo+=(-t)//(pos[j]*den)
                chi-=t//(pos[j]*den)
        p=al//(den*96*H)
        h=-(-au//(den*96*H))
        assert p<=h and clo<=chi
        if n<=512 and (i in (0,2*n-H) or i%97==0):
            value=sum(Q(-steps[j][v],den*v) for j in range(Z)
                      for v in range(Z+1,pos[j]+1))
            assert clo<=value*S<=chi
            cnt['exact_reference_checks']+=1
        if pos[0]>=192*Z*Z*Z*Z:
            assert clo>=S//2
            cnt['half_credit_shifts']+=1
        good+=int(p>0)
        low,high=p-chi,h-clo
        if best is None or low>best[0]:
            best=[low,i]
        if worst is None or low<worst[0]:
            worst=[low,i]
        top=high if top is None else max(top,high)
        cmin=common if cmin is None else min(cmin,common)
    cnt['shell_addresses']+=2*n
    cnt['all_shifts']+=2*n-H+1
    cnt['positive_lower']+=good
    def scaled(c):
        return c*S//(den*96*2*n)
    return dict(N=n,H=H,W=W,Z=Z,cuts=cuts,ruler=factorial_ruler(n),den=den,V=V,
        full_reference=[clo,chi],min_error=worst,max_lower=best,max_error=top,
        changed=changes,positive=good,shifts=2*n-H+1,examples=samples,
        unit=scaled(unit),correction=scaled(correction),EFT_ON=scaled(column),
        EFT_OFF_common=scaled(sum(fixed)),EFT_OFF_absolute=scaled(detached),
        fixed_min_binary=cmin*S//(den*96*H))


def main():
    counts=Counter()
    h=ray_energy(counts)
    margin=reserve(counts)
    ns=(6,9,10,30,210,512,2310,20887,117091,510510)
    bank=source_bank(max(ns))
    stages=prefix_waves()
    jump_coefficients(70,bank,counts)
    rows=[]
    for n in ns:
        row=replay(n,bank,stages,counts)
        print(n,row['Z'],row['positive'],row['min_error'],row['changed'],flush=True)
        rows.append(row)
    data=dict(all_checks_ok=True,ticks=S,frames=rows,energy_max=h,exponent_max=margin,
        native_operator_receipts=counts,operator_map=dict(
          lean=['dyadic_projection','proper_charge_terminal_iff','dyadic_shift_exact',
                'ray_terminal_transform','dyadic_harmonic_credit'],
          on='Difference of adjacent dyadic price columns with an individual cut per scale',
          off='Common lowest cut and separate unsigned jumps on the same physical reads',
          units='EFT and correction fields are binary ticks. Signed error fields use natural logs.'))
    (HERE/'exterior_rays_receipt.json').write_text(json.dumps(data,sort_keys=True,indent=1)+'\n')
    print(counts)


if __name__=='__main__':
    main()
