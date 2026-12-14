#!/usr/bin/env python3
"""Independent price check against both whole-row and reversed label receipts."""
from collections import Counter
import json
from verify_harmonic_pivots import HERE,grid,pulse

def run():
    st=Counter()
    prices=[]
    data=json.loads((HERE/'rank_balance_receipt.json').read_text())
    cost=json.loads((HERE/'conductor_cost_receipt.json').read_text())
    assert data['all_checks_ok'] and cost['all_checks_ok']
    for s in data['shells']:
        n=s['N']
        B=s['Z']//n
        scale=s['scale']
        u=s['positive_by_mask']
        paid=sum(x for m,x in u.items() if int(m))
        old=72*B*n*(n*n-1)
        new=B*(29*n*n*n+468*n*n)
        best=min(old,new)
        main=B*(n-1)*n*n
        supply=s['actual_prime_mass']+s['EFT_ON']+paid
        assert 864*abs(supply-main)<=best
        assert s['finite_floor_864']==864*(main-paid-s['EFT_ON'])-new
        if n>=4000:
            assert 1000*(864*main-best)>864*966*scale
        for r in cost['rows']:
            if (n,B,n*n)==(r['N'],r['B'],r['L']):
                assert r['main']+r['signed_carry']==supply
                st['same_supply']+=1
        for e in s['examples'].values():
            assert pulse(e['q'],e['x']) and list(grid(e['x'],e['W'],e['q']))==e['grid']
            st['address_rechecks']+=1
        r=dict(N=n,old_864=old,new_864=new,scale=864*scale)
        for key in ('EFT_ON','EFT_OFF','positive_only'):
            r[key]=864*(main-paid-s[key])-best
            assert r[key]<=864*s['actual_prime_mass']
            st[key+'_positive']+=int(r[key]>0)
        assert r['EFT_ON']>=r['positive_only']>=r['EFT_OFF']
        assert r['EFT_ON']>0
        prices.append(r)
    rates=[]
    for late in (0,8):
        for c in (0,184,387,611,864):
            rates.append([late,c,966-10-late-c])
            st['optional_prices']+=1
    out=dict(all_checks_ok=True,native_operator_receipts=st,finite_floors=prices,
      asymptotic_per_1000=rates,operators=dict(
         inputs=['rank_balance_receipt.json','conductor_cost_receipt.json'],
         EFT_ON='joint signed prices on physical LPF rows. min of two unconditional carry bounds',
         EFT_OFF='same paid rows and carry bound, absolute partner expansion',
         scope='measured positive payments in the finite test. Symbolic costs checked separately.'))
    (HERE/'joint_floor_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
    print(st)
if __name__=='__main__':
    run()
