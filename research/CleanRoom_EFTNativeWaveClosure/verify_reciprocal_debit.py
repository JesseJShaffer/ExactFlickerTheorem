#!/usr/bin/env python3
"""Integer lower bound on the entire priced expression and the worst contained shifts."""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from math import prod
import json
from verify_short_terminal_reflection import (
    HERE, SHELLS, SCALE, anchor_for_shell, clipped, convolve_shifts, cutoff,
    exact_species, grid, logs, pivot, profile, profile_from_flicker,
    proper_flicker_rows, pulse, read, shift_axes, source_bank, ticks)
from verify_ordered_prefix_frontier import integer_power

M=prod(range(1,1001))


def price_checks(N,th):
    # The fixed-ratio comparison giving the one-rung loss.
    assert N>=512 and 512*(N+1)<=513*N
    assert integer_power(N+1,512)<=3*integer_power(N,512)
    assert integer_power(N+1,2560)<N*N*integer_power(N,2560)
    assert integer_power(N+1,1000)<=integer_power(N,1001)
    assert integer_power(N+1,1280)>=integer_power(N,1280)
    assert len(th)==281
    for j in range(1001,1281):
        assert 360*(1999-j)>=359*(2001-j)
        assert M%(2001-j)==0
    assert 2872*375==3000*359
    assert 32*Q(69,100)>3000*Q(730759580175,100000000000000)
    assert logs(2)[0]*100>=69*SCALE


def pay(N,S,th,B):
    q,r=S[:2]
    K=prod(S[:-1])
    if len(S)==3:
        eligible=q<=B[560] and N<K and K*r<=N*N and K*K*K*q<=B[3952]
    else:
        assert len(S)==5
        eligible=B[80]<q<=B[200] and K//q<=B[995] and K>B[1002]
    if not eligible:
        return None
    i=1000+bisect_right(th,K)-1
    assert 1000<=i<1280
    return Q(1000,2000-i)*(Q(24,25) if q<=B[80] else 1)


def frame(N,bank):
    W,H,_,ruler,_=anchor_for_shell(N)
    k=N.bit_length()-1
    assert ruler[1]+ruler[2]==N and (1<<k)<=N<(1<<(k+1))
    pref=[0]
    for c in convolve_shifts(shift_axes(N,H,ruler[0])):
        pref.append(pref[-1]+c)
    den=H*pref[-1]
    B={a:cutoff(N,Q(a,1000)) for a in (54,80,200,380,480,560,995,1002,3952)}
    th=ticks(N)
    price_checks(N,th)
    hist=Counter()
    rows=Counter()
    examples={}
    full=[0]*(2*N)
    three=[0]*(2*N)
    total=0
    logN=logs(N)
    # Producer uses the two testable terminal ranks and the best reciprocal
    # debit, with no primality request at the unknown destination.
    for x,S in proper_flicker_rows(N,bank).items():
        if len(S)<3 or prod(S)!=x or S[0]<=B[54]:
            continue
        q,r=S[:2]
        h=x-N*N
        wt=pref[min(h,len(pref)-1)]-pref[min(max(0,h-H),len(pref)-1)]
        p=S[-1]
        credit=0
        if q*p>N:
            credit={3:2872,5:2640}.get(len(S),0)
        take=q<=B[380] and r<=B[480]
        loss=0
        if take and q*p<=N and S[-2]*S[-3]<=N:
            first=pivot(N,S,p)
            if first<0:
                seq=[first]
                for a in S[:-1]:
                    seq.append(pivot(N,S,a))
                    if seq[-1]!=first:
                        break
                if seq[-1]==first:
                    loss=-first
                else:
                    rows['disagreement_veto']+=1
        # Independent check by the full signed power set and actual bank assignment.
        F=clipped(S,N)
        assert 2*loss>=max(0,F)*int(take)
        if not credit and not loss:
            assert F<=0 or not take
            continue
        assert not (credit and loss)
        A=prod(a for a in S if a>B[80])
        if credit:
            assert F==-2 and p*q>N
            assert sum(a>B[80] for a in S)>=2
            assert integer_power(A,25)>integer_power(N,54-2*len(S))
            assert 1500*logs(A)[0]>=credit*logN[1]
            K=x//p
            assert K>N
            if integer_power(K,1000)<=integer_power(N,1280):
                # Compare the two conservative prices without raising to M.
                i=1000+bisect_right(th,K)-1
                t=M//(2000-i)
                assert t*(2000-i)==M
                assert 8*180*2000*t*logs(p)[0]>=credit*M*logN[1]
                rows['min_price_terms']+=1
            g=pay(N,S,th,B)
            if g is None:
                assert 1500*logs(A)[0]>=credit*logN[1]
            else:
                assert 3000*g*logs(p)[0]>=credit*logN[1]
                rows['eligible_rank_'+str(len(S))]+=1
                if len(examples)<32 and ('paid'+str(len(S))) not in examples:
                    i=1000+bisect_right(th,x//p)-1
                    assert integer_power(x,1998-i)<integer_power(p,2000)
                    assert integer_power(x//p,1000)<=integer_power(N,1280)
                    assert integer_power(N,359*(2000-i))<integer_power(p,360000)
                    examples['paid'+str(len(S))]=[x,p,i,grid(x,W,x//p)]
        else:
            assert F<=2*loss and take
            assert integer_power(A,500)<=integer_power(N,1001)
            assert 1500*logs(A)[1]<=3003*logN[0]
        tag=('credit' if credit else 'loss')+str(len(S))
        rows[tag]+=1
        hist[tag]+=wt*(1 if credit else loss)
        if tag not in examples:
            examples[tag]=dict(x=x,source=p,factors=S,grid=grid(x,W,p),
                species=exact_species(profile_from_flicker(x,S)),score=F,atoms=loss)
        if rows[tag]%257==1:
            assert pulse(p,x) and profile(x,bank)==[(l,1) for l in S]
            assert grid(x,W,p)==[x//W,x%W,x//p,0]
            rows['profile_checks']+=1
        full[h-1]=credit-3003*loss
        three[h-1]=credit*int(len(S)==3)-3003*loss
        total+=wt*full[h-1]
    out={}
    for key,raw in [('triples',three),('both',full)]:
        prefix=[0]
        for val in raw:
            prefix.append(prefix[-1]+val)
        slots=[prefix[h+H]-prefix[h] for h in range(2*N-H+1)]
        avg=sum(v*(pref[i+1]-pref[i]) for i,v in enumerate(slots[:len(pref)-1]))
        if key=='both':
            assert avg==total
        smallest=min(slots)
        slack=k*avg-32*den
        assert slack==(k*(2872*hist['credit3']+
            (2640*hist['credit5'] if key=='both' else 0)-
            3003*sum(v for a,v in hist.items() if a.startswith('loss')))-32*den)
        out[key]=dict(weighted_integer=avg,shift_mass=den//H,
            minimum=smallest,maximum=max(slots),phase_count=len(slots),
            min_shift=slots.index(smallest),passing_shifts=sum(k*y>=32*H for y in slots),
            weighted_slack=slack,weighted_pass=(slack>=0),
            floor_ticks=min(z*avg for z in logN)//(3000*den),
            worst_ticks=min(z*smallest for z in logN)//(3000*H))
    return dict(N=N,W=W,H=H,ruler=ruler,binary=k,rows=rows,mass=hist,example=examples,tests=out)


def main():
    counts=Counter()
    bank=source_bank(max(SHELLS))
    data=[]
    for N in sorted({512,999,2310,5000,30030,100000,*SHELLS}):
        f=frame(N,bank)
        if N in SHELLS:
            other=read('short_terminal_reflection')['frames'][SHELLS.index(N)]
            assert other['N']==N
            # Check against the earlier independently priced expression.
            old=read('prime_shadow_balance')['frames'][SHELLS.index(N)]
            assert f['tests']['both']['floor_ticks']<=old['joint_without_strikes']['terminal'][0]
        counts.update(f['rows'])
        counts['weighted_ok']+=int(f['tests']['both']['weighted_pass'])
        counts['shifts']+=f['tests']['both']['phase_count']
        print(N,[(k,t['floor_ticks'],t['worst_ticks'],t['passing_shifts'],t['phase_count'])
                 for k,t in f['tests'].items()],flush=True)
        data.append(f)
    receipt=dict(all_checks_ok=True,native_operator_receipts=counts,scale=SCALE,frames=data)
    (HERE/'reciprocal_debit_receipt.json').write_text(json.dumps(receipt,sort_keys=True,indent=2)+'\n')


if __name__=='__main__':
    main()
