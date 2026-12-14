#!/usr/bin/env python3
"""Exterior quotient injection and repeated-square mask across a complete 2N-address shell."""
from collections import Counter
import json
from verify_lifted_exterior import divisor_total
from verify_lifted_shadow import (HERE,pulse,source_bank,grid,proper_flicker_rows,
    factorial_ruler,profile_from_flicker)

def divisors(pf):
    ds=[1]
    for p,e in pf:
        add=[]
        t=1
        for _ in range(e):
            t*=p
            add.extend(i*t for i in ds)
        ds.extend(add)
    return ds

def numeric():
    m=5757600
    a=1350000
    j=16
    # N >= 2^m, D=2^a. The two uses have D^4 or (D^2)^2 errors.
    assert 4*a+150<m
    assert 2*32+a<=m and j+1<m
    assert 2*2700000<=m
    assert (1<<64)>1300000*1350000//50000
    assert (1<<64)>330000*337500//7500
    assert (1<<32)>1300000
    # New uniform estimates with denominators 10^6
    scale=1000000
    # 2/M + (1.01) * 17 * 17 / 1300000 <= 256/10^6.
    M=1<<j
    assert scale*(2*100*1300000+101*17*17*M) <= 256*100*1300000*M
    # Small p^2 with punctured D, large p, clear D. Record slack separately.
    assert 8*2*scale<=50*320000
    assert scale*8*12*35<=1<<32
    assert scale<=2*600000
    assert 256*7+50+1+2<=1900
    return dict(log2_min=m,small_repeat_head=32,factorial_mask_bits=a,
      outer_cut=M,cross_product_prices_per_million=[7*256,50,1,2],ceiling=1900)

def replay(n,w,bank,stats):
    m=n.bit_length()-1
    a=m//5
    T=1<<(m//4)
    D=1<<a
    head=[t for t in bank if t<=D]
    assert T*T*D<=n
    Q=min(n//2,1<<((m+2)//2))
    k=max(1,m//3)
    M=1<<k
    L=n*n
    data=Counter()
    columns=Counter()
    samples={}
    groups=Counter()
    for x,S in proper_flicker_rows(n,bank).items():
        pf=profile_from_flicker(x,S)
        P=pf[-1][0]
        wt=min(x-L,L+2*n-x)
        v=x//P
        if P>n:
            assert v<=n
            U=divisors(pf[:-1])
            assert sum(U)==divisor_total(pf[:-1])
            short=sum(d for d in U if d<=n//M)
            stats['outer_support']+=1
            data['physical_divisor_sum']+=wt*sum(U)
            if v>n//M:
                j=((P-1)//n).bit_length()-1
                assert (n<<j)<P<=n<<(j+1) and 0<=j<=k
                H=[v//u for u in U if u>n//M]
                assert max(H)<=M and min(H)>=1 and len(set(H))==len(H)
                assert all(pulse(z,v) for z in H)
                assert sum(U)-short==sum(v//z for z in H)<=(k+1)*v
                assert (v<<j)*n<x and n*(n+2)>=x
                columns[j]+=wt
                if n>=200:
                    assert (v<<j)*100<=101*n
                stats['complement_injections']+=len(H)
                data['EFT_ON']+=wt*(short+(k+1)*v)
                data['EFT_OFF']+=wt*(short+M*n)
                groups['exterior_near']+=1
                if 'near' not in samples:
                    samples['near']=dict(x=x,grid=grid(x,w,P),profile=pf,v=v,dyad=j,
                                            short=short,large_complements=H)
            else:
                data['EFT_ON']+=wt*short
                data['EFT_OFF']+=wt*short
        depth=sum(e for p,e in pf)
        small=[p for p,e in pf if p<=D]
        repeated=[p for p,e in pf if e>=2]
        if P>n and len(S)>1:
            kind='outer_multiple'
        elif P>n and not repeated:
            kind='terminal_marked' if S[0]<=Q else 'terminal_open'
        elif P<=n and depth>4:
            kind='high_interior_open'
        elif repeated:
            p=repeated[0]
            if p>T:
                kind='repeat_high'
            else:
                assert all(p==z for z in small)
                assert pulse(p*p,x) and x//(p*p)*p*p==x
                assert all(t==p or not pulse(t,x//(p*p)) for t in head)
                kind='repeat_punctured'
                stats['punctured_clear']+=1
                if kind not in samples:
                    samples[kind]=dict(x=x,grid=grid(x,w,p*p),profile=pf)
        elif S[0]>Q:
            assert not small and depth==3
            kind='head_clear'
        else:
            assert depth in [3,4]
            kind='matched_'+str(depth)
        data['triangle_'+kind]+=wt
        groups[kind]+=1
        stats['composites']+=1
    assert data['physical_divisor_sum']<=data['EFT_ON']<=data['EFT_OFF']
    # A fixed exterior P cannot own two physical addresses in a length N clip.
    for j,z in columns.items():
        assert z<=n*(n<<j)
    stats['band_checks']+=len(columns)
    return dict(N=n,W=w,anchor=factorial_ruler(n),T=T,D=D,M=M,price_scale=L*n,
             triangle=data,rows=groups,examples=samples,dyad_weight=columns)

if __name__=='__main__':
    params=numeric()
    rows=json.loads((HERE/'rank_balance_receipt.json').read_text())['shells']
    bank=source_bank(max(row['N'] for row in rows))
    checks=Counter()
    out=[replay(row['N'],row['W'],bank,checks) for row in rows if row['N']>=30]
    report=dict(all_checks_ok=True,native_operator_receipts=checks,shells=out,onset=params,
        operators=dict(EFT_OFF='Old large divisor rectangle M*N on v>N/M plus the short labels',
        EFT_ON='Distinct complement injection into [1,M], charged by (1+floor_log2(M))*v plus short labels',
        source='Physical proper Flicker rows, Newtonian depths, common outer P, p-square quotient mask with p omitted',
        scope='Finite M,T,D chosen on the shorter binary rulers. Uniform constants checked separately by cross multiplication.'))
    (HERE/'matched_budget_receipt.json').write_text(json.dumps(report,sort_keys=True,indent=2)+'\n')
