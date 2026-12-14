#!/usr/bin/env python3
"""Collapse every nonzero jump to its source product below 16Z."""
from collections import Counter
from math import prod
import json
from verify_exterior_rays import (HERE,S,tick,pulse,profile,grid,exact_species,
    source_bank,proper_flicker_rows,profile_from_flicker,jump_coefficients,cut,power_cutoff)


def small_product(f,y):
    a=u=1
    k=0
    for p,e in f:
        if p<=y:
            a*=prod([p]*e)
        else:
            k+=e
            u*=prod([p]*e)
    return a,u,k


def check(n,W,historical,bank,cnt):
    L=n*n
    U=L+2*n
    z=power_cutoff(n,3,20)
    R=[cut(n,s) for s in range(1,z+1)]
    den,jumps,_=jump_coefficients(z,bank,cnt)
    V=U//(R[-1]+1)
    values=[]
    for row in jumps:
        col=[0]*(V+1)
        for d,g in row.items():
            for m in range(d,V+1,d):
                assert pulse(d,m)
                col[m]+=g
        values.append(col)
    pre={}
    depth=Counter()
    for v in range(z+1,V+1):
        f=profile(v,bank)
        a,u,k=small_product(f,16*z)
        assert a*u==v
        a1,_,_=small_product([(p,1) for p,e in f],16*z)
        vs=tuple(col[v] for col in values)
        assert vs==tuple(col[a] for col in values)
        if a<=z:
            assert sum(vs)==den*int(a==1)
            assert not any(vs[a:])
        live=[j for j in range(z) if vs[j] and v*(R[j]+1)<=U]
        if live:
            assert k<=5 and u<(16*z)*(16*z)*(16*z)*(16*z)*(16*z)*(16*z)
            for j in live:
                assert a>=j+1
                assert (j+1)*u*(R[j]+1)<=U
                cnt['exact_quotient_tests']+=1
            depth[k]+=1
        pre[v]=(a,u,k,a1)
    raw=proper_flicker_rows(n,bank)
    signed=Counter()
    removed=0
    on=off=direct=0
    examples={}
    for x,src in raw.items():
        f=profile_from_flicker(x,src)
        b=f[-1][0]
        if b<=R[-1]:
            continue
        v=x//b
        if v<=z:
            continue
        a,u,k,rad=pre[v]
        assert (a,u,k)==small_product(f[:-1],16*z)
        t=sum(1 for r in R if b<=r)
        weight=-sum(row[a] for row in values[t:])
        stripped=-sum(row[rad] for row in values[t:])
        check=-sum(values[j][v] for j in range(z) if b>R[j])
        assert check==weight
        if a==1:
            assert weight==-den*int(t==0)
        elif a<=z and (t==0 or t>=a):
            assert weight==0
        if weight==0:
            removed+=1
        else:
            assert k<=5
        kind='bare' if a==1 else 'short' if a<=z else 'long'
        if weight!=stripped:
            cnt['distinct_source_mismatches']+=1
            kind2='lost_depth'
        else:
            kind2=kind
        if kind2 not in examples and weight!=0:
            assert profile(x,bank)==f
            examples[kind2]=dict(x=x,grid=grid(x,W,v),v=v,b=b,a=a,u=u,k=k,t=t,original=weight,
                                 distinct=stripped,profile=f,species=exact_species(f))
        value=tick(b,96)
        on+=weight*value
        off+=stripped*value
        direct+=check*value
        signed[(kind,k)]+=weight*value
        cnt['physical_terminal_cases']+=1
    def scaled(q):
        return q*S//(96*2*n*den)
    assert direct==on==sum(signed.values())
    assert scaled(on)==historical
    cnt['all_cofactors']+=len(pre)
    cnt['nonzero_support_cofactors']+=sum(depth.values())
    return dict(N=n,Z=z,W=W,ceiling=16*z,den=den,depth=dict(depth),examples=examples,
                removed=removed,EFT_ON=scaled(on),EFT_OFF=scaled(off),
                breakdown=[[a,k,scaled(c)] for (a,k),c in sorted(signed.items())])


def main():
    src=json.loads((HERE/'exterior_rays_receipt.json').read_text())
    bank=source_bank(max(f['N'] for f in src['frames']))
    cnt=Counter()
    rows=[check(f['N'],f['W'],f['EFT_ON'],bank,cnt) for f in src['frames']]
    for n in [2,3,6,1000,510510]+[1<<j for j in [21,60,119,150,401,1024,1536]]:
        z=power_cutoff(n,3,20)
        assert prod([n]*3)<prod([z+1]*20)
        assert prod([3]*140)*prod([n]*121)<prod([16*z]*840)
        cnt['power_frontiers']+=1
    out=dict(all_checks_ok=True,frames=rows,ticks=S,native_operator_receipts=cnt,
        operator_map=dict(lean=['proper_charge_terminal_iff','moving_jump_local',
                                'moving_quotient_power','primeFactorsList_length_le_of_lt_pow'],
          on='All prime powers of v through 16Z, checked against uncompressed v pulses',
          off='Keep distinct sources through 16Z and erase their multiplicity',
          scale='Binary ticks at precision 96 per full shell address'))
    (HERE/'exterior_depth_receipt.json').write_text(json.dumps(out,indent=1,sort_keys=True)+'\n')
    print(cnt,flush=True)
    print(rows[-1]['breakdown'],flush=True)


if __name__=='__main__':
    main()
