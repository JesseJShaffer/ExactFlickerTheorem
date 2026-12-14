#!/usr/bin/env python3
"""Reassemble the signed balance from physical full-source subsets, independently of the two-least fold."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
import hashlib
import json
from math import prod
from pathlib import Path

from probe_native_wave_turnover import pulse, profile
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_newton_prefix_transfer import grid
from verify_paired_frontier_progress import anchor_for_shell
from verify_prime_source_phase import SCALE
from verify_reciprocal_depth_moment import SHELLS
from verify_simplex_reuse import FIVE
from verify_smoothed_shadow_pairing import log_ratio
from verify_stationary_shift_frontier import shift_axes, convolve_shifts, address_weight
from verify_vaughan_factor_axes import cutoff, logarithms
from verify_vaughan_first_owner_sign import signed_divisors

HERE=Path(__file__).resolve().parent
Z=1_000_000_000_000_000_000


def add(*v):
    return [sum(a) for a in zip(*v,strict=True)]


def sub(a,b):
    return [a[0]-b[1],a[1]-b[0]]


def ratio(x,y):
    return [x[0]//y,-(-x[1]//y)]


def overlap(a,b):
    assert a[0]<=b[1] and b[0]<=a[1],(a,b)


def second_check(N,bank,actual,three,five,extra):
    W,H,_,ruler,_=anchor_for_shell(N)
    assert actual['N']==three['N']==five['N']==extra['N']==N and W==three['W']==extra['W']
    axes=shift_axes(N,H,ruler[0])
    pref=[0]
    for v in convolve_shifts(axes):
        pref.append(pref[-1]+v)
    den=H*prod(axes)
    assert den*SCALE==actual['denominator']
    _,ex=logarithms(N+1)
    b={t:cutoff(N,Q(t,1000)) for t in (54,80,200,215,380,480,560,860,995,1002,3952)}
    def charge(a,c):
        def step(t):
            z=((t+1)*10)//1
            return FIVE[z] if 0<=z<len(FIVE) else 0
        y,z=50*ex(a)[0]-20,50*ex(c)[0]-20
        assert y<z
        return max(Q(0),(1000-step(y)*(y+4*z)-step(z)*(z+4*y))/1000)
    stages=['retained','three','five','paid','outside']
    marks={k:Counter() for k in stages}
    kinds=Counter()
    sample={}
    rows=proper_flicker_rows(N,bank)
    for x,S in rows.items():
        # A single prime above N leaves all subsets of its nonempty complement short.
        if len(S)<3 or S[0]<=b[54] or len(S)%2==0 or prod(S)!=x:
            continue
        offset=x-N*N
        w=pref[min(len(pref)-1,offset)]-pref[min(len(pref)-1,max(0,offset-H))]
        if not w:
            continue
        kinds['subset_rows']+=1
        if kinds['subset_rows']%137==0:
            assert profile(x,bank)==[(p,1) for p in S]
            assert w==address_weight(x,N*N,H,axes)
            kinds['independent_trials']+=1
        F=sum(s for d,s in signed_divisors(S) if d<=N)
        if F==0:
            continue
        q,r=S[:2]
        if F>0 and (q>b[380] or r>b[480]):
            assert len(S)==5
            continue
        tag='outside'
        if len(S)==3 and q<=b[560] and q*r>N and q*r*r<=N*N and q*q*q*q*r*r*r<=b[3952]:
            tag='three'
        if len(S)==5 and b[80]<q<=b[200] and prod(S[1:4])<=b[995] and prod(S[:4])>b[1002]:
            tag='five'
        if tag!='outside':
            assert F==-2 and pulse(S[-1],x)
            kinds[tag]+=1
        paid=Q(0)
        if len(S)==5 and F>0:
            if q>b[215]:
                pay=sum(charge(a,c) for a,c in combinations(S,2) if b[380]<a and a*c<=b[860])
                paid=min(Q(F),Q(3,5)*pay)
            elif q<=b[80] and r>b[200]:
                # Count partitions using all six unordered pairs. Only the smaller product pays.
                for a,c in combinations(S[1:],2):
                    P=a*c
                    C=x//(q*P)
                    if b[480]<a and P<C<=N:
                        assert q*P>N and grid(x,W,q*P)[2:]==[C,0]
                        paid+=2
            assert 0<=paid<=F
        if paid:
            assert tag=='outside'
            kinds['extra_rows']+=1
        if tag not in sample:
            sample[tag]={'x':x,'W':W,'labels':S,'F':F,'grid':grid(x,W,prod(S[:-1]))}
        for p in S:
            if p>b[80]:
                marks['retained'][p]+=w*F
                if tag!='outside':
                    marks[tag][p]-=w*F
                else:
                    marks['outside'][p]+=w*(F-paid)
                    marks['paid'][p]+=w*paid
    for p in marks['retained']:
        assert marks['outside'][p]==(marks['retained'][p]+marks['three'][p]+marks['five'][p]-marks['paid'][p])
    def measure(ch):
        lo=hi=Q(0)
        for p,v in marks[ch].items():
            a,c=log_ratio(p,1)
            lo+=min(a*v,c*v)
            hi+=max(a*v,c*v)
        return ratio([lo,hi],den)
    values={k:measure(k) for k in stages}
    overlap(values['retained'],ratio(actual['J_ret_ticks'],den))
    overlap(values['three'],three['available_ticks'])
    overlap(values['five'],five['available_ticks'])
    overlap(values['paid'],extra['extra_ticks'])
    assert kinds['extra_rows']==sum(v for key,v in extra['stats'].items() if key.endswith('_extra'))
    assert kinds['three']==three['counts']['prime'] and kinds['five']==actual['rows']
    low=add(three['prefix_ticks'],five['successor_prefix_ticks'])
    high=add(three['residual_ticks'],five['successor_residual_ticks'])
    pay=add(three['prime_payment_ticks'],five['successor_prime_ticks'])
    remainder=sub(high,ratio(values['outside'],4))
    total=sub(pay,ratio(values['outside'],4))
    overlap(total,add(low,remainder))
    direct=ratio(sub(values['paid'],values['retained']),4)
    assert direct[0]>=total[1]
    return {'N':N,'W':W,'H':H,'direct_ticks':values,'factorial_ruler':ruler,
            'prefix_ticks':low,'remainder_less_outside_quarter_ticks':remainder,
            'joint_ticks':total,'direct_with_full_terminal_credits':direct,
            'checks':kinds,'sample':sample}


def main():
    sources={}
    def read(name):
        p=HERE/(name+'_receipt.json')
        blob=p.read_bytes()
        sources[p.name]=hashlib.sha256(blob).hexdigest()
        d=json.loads(blob)
        assert d['all_checks_ok'] and d.get('native_operator_receipts')
        return d
    old=read('joint_owner_budget')
    base=read('quintet_pair_reweight')
    five=read('successor_weight')
    three=read('triprime_transfer')
    five_labels=read('interval_label_panels')
    three_labels=read('triprime_interval')
    extra=read('simplex_reuse')
    assert all(v['scale']==SCALE for v in (old,base,five,three,extra))
    assert three_labels['units']==five_labels['scale']==Z
    bound=base['whole_band_min_ticks'].copy()
    bound[1]=min(e['upper'] for e in extra['ten'] if e['least']==380)
    bound[2]=min(e['upper'] for e in extra['matchings'] if e['second']==480)
    assert all(a<=b for a,b in zip(bound,base['whole_band_min_ticks'],strict=True))
    prefix3=three['integration'][-1]['with_discount'][0]
    prefix5=five['integrals'][-1]['successor_ticks'][0]
    gain5=five_labels['lower_panels'][-1]['sum'][-1]+int(Q(old['positive_subbank_lower'])*Z*1000/952)
    gain3=three_labels['lower_panels'][-1]['value_ticks']
    debit=sum(bound)
    budget=(prefix3+prefix5)*Z//SCALE+gain3+gain5-debit*Z//(4*SCALE)
    assert debit*Z%(4*SCALE)==0
    bank=source_bank(max(SHELLS))
    frames=[second_check(N,bank,*parts) for N,*parts in zip(SHELLS,old['measured'],three['frames'],
                                              five['measured'],extra['samples'],strict=True)]
    receipt={'all_checks_ok':True,'inputs':sources,'scale':SCALE,'frames':frames,
             'native_operator_receipts':sum((f['checks'] for f in frames),Counter()),
             'directed_paper_terms':{'prefix3':prefix3,'prefix5':prefix5,'three_debits':bound,
                       'debit':debit,'target_scale':Z,'credit5':gain5,'credit3':gain3,
                       'signed_test_threshold':-budget,'with_both_prefixes':debit*Z//(4*SCALE)}}
    (HERE/'joint_wave_budget_receipt.json').write_text(json.dumps(receipt,sort_keys=True,indent=2)+'\n')
    print(receipt['directed_paper_terms'],receipt['native_operator_receipts'])
    for f in frames:
        print(f['N'],f['direct_ticks'],f['prefix_ticks'],f['remainder_less_outside_quarter_ticks'],f['joint_ticks'])


if __name__=='__main__':
    main()
