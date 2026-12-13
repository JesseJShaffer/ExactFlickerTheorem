#!/usr/bin/env python3
"""Exchange squarefree Flicker labels and quotient copies in the triangular cost."""
from collections import Counter
from math import factorial
import json
from verify_tapered_shadow import (HERE,defect,pulse,grid,prefix_data,source_bank,
    signed_divisors,prefix_waves,factorial_ruler,times)

def kernel6(n,k):
    m=n//k
    t=n-k*m
    ans=k*(m*m*m-m)+3*t*m*(m+1)
    gap=n*n*n-ans*k*k
    assert gap==m*k*(3*t*t-3*t*k+k*k)+t*t*t
    assert 0<=gap<=n*k*k
    return ans

def test_rows(count):
    for n in range(1,300):
        for k in range(1,n+5):
            direct=6*sum(j*(n-k*j) for j in range(1,n//k+1))
            assert direct==kernel6(n,k)
            target=direct-4*kernel6(n,4*k)-9*kernel6(n,9*k)+36*kernel6(n,36*k)
            independent=6*sum(j*(n-k*j) for j in range(1,n//k+1)
                              if not pulse(4,j) and not pulse(9,j))
            assert target==independent
            assert 3*k*k*target<=2*n*n*n+39*n*k*k
            count['subwave_telescopes']+=1
    for d in range(1,51):
        for n in range(1,2*d+1):
            for L in range(d):
                direct=sum((L+n+i)//d-(L+i)//d for i in range(n))
                assert defect(d,L,n)==d*direct-n*n
                count['all_pulse_phases']+=1

def row(n,B,L,bank,first,mu,W,stat):
    z=B*n
    total=old=main=stencil=tick=merged=0
    eg=None
    for r in range(1,n+1):
        p=[]
        v=r
        while v>1:
            q=first[v]
            if not p or p[-1]!=q:
                p.append(q)
            v//=q
        terms=signed_divisors(p,r)
        w=z//r-B
        main+=w*int(r==1)*n*n
        total+=w*sum(s*defect(d,L,n) for d,s in terms)
        tick+=w*sum(d*d for d,s in terms)
        old+=w*2*r*r
    ref=0
    for d in range(1,n+1):
        weight=sum(z//j-B for j in range(d,n+1,d))
        if mu[d]:
            assert not pulse(4,d) and not pulse(9,d)
            ref+=weight*mu[d]*(n*n+defect(d,L,n))
            merged+=weight*d*d
        if not pulse(4,d) and not pulse(9,d):
            stencil+=weight*d*d
        if d==30:
            eg=dict(d=d,x=L+n,grid=grid(L+n,W,d),defect=defect(d,L,n),multiples_weight=weight,
                    struck=[k for k in (2,3,5) if pulse(k,L+n)])
    assert ref==main+total
    assert tick==merged and 4*abs(total)<=tick<=stencil
    assert tick<=old and 3*old<=B*n*(n*n-1)
    direct=0
    for k in range(1,n+1):
        T=kernel6(n,k)-4*kernel6(n,4*k)-9*kernel6(n,9*k)+36*kernel6(n,36*k)
        assert 3*k*k*T<=2*n*n*n+39*n*k*k
        direct+=B*T//k
    assert 6*stencil<=direct
    assert 36*direct<=B*(29*n*n*n+468*n*n)
    assert 864*abs(total)<=B*(29*n*n*n+468*n*n)
    if n>=4000:
        assert 1000*ref>966*z*n*n
    stat['weight_copies']+=n
    if L==n*n and B==times(n,3):
        rec=next((x for x in CACHE if x['N']==n),None)
        if rec is not None:
            assert ref==rec['weighted_total']
            stat['cross_read']+=1
    return dict(N=n,B=B,L=L,W=W,ruler=factorial_ruler(n),scale=z*n*n,main=main,
      signed_carry=total,EFT_OFF_4=old,EFT_ON_4=tick,screened_4=stencil,
      max_bound_864=B*(29*n*n*n+468*n*n),example=eg)

CACHE=json.loads((HERE/'tapered_shadow_receipt.json').read_text())['shells']
def main():
    stats=Counter()
    test_rows(stats)
    widths=prefix_waves()
    ns=[2,3,6,30,91,210,511,999,2310,4000,20887,117091,510510,531441]
    bank=source_bank(max(ns))
    first,mu=prefix_data(max(ns),bank)
    checks=[]
    for n in ns:
        W=max(w for w in widths if w<=n)
        for L in ([n*n,n*n+n,0] if n<=210 else [n*n]):
            for b in ([times(n,3),factorial(n)] if n<=511 else [times(n,3)]):
                checks.append(row(n,b,L,bank,first,mu,W,stats))
        entry=checks[-1]
        print(n, [entry[k]*250000//entry['scale'] for k in ('EFT_OFF_4','screened_4','EFT_ON_4')],flush=True)
    out=dict(all_checks_ok=True,native_operator_receipts=stats,rows=checks,
       operators=dict(EFT_ON='exact squarefree conductor amplitudes, charges retained together by physical address',
          EFT_OFF='unrestricted twice-square bound on identical conductors, before multiplicity compression',
          comparison='all _4 fields are four times the carry budget, max_bound_864 is 864 times the bound',
          native='placedRay and phase_triangle_pulse. Reversed product indexed by d and k vs power-set evaluation at r.',
          scope='Arbitrary scale B. Equality with the prime / composite split uses the physical shell L=N*N only.'))
    (HERE/'conductor_cost_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
if __name__=='__main__':
    main()
