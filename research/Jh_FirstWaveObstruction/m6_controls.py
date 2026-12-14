"""Independent #013 cofactor sweep and equal-cut nested ruler controls."""
from collections import Counter
from itertools import accumulate
from math import isqrt,prod
from probe_native_wave_turnover import (exact_species, depth_bit, prefix,
                                         pulse, unit_slots)
from wide_clocks import root3


def clock_bank(limit):
    # #171. The bank includes a sentinel above the final square horizon.
    bank=[]
    for x in range(2,limit+2000):
        for p in bank:
            if p*p>x:
                break
            if pulse(p,x):
                break
        if not bank or p*p>x:
            bank.append(x)
            if x>limit:
                return bank
    raise AssertionError('bank too short')


def amounts(W,h,t,z,y,bank,counts,control=False):
    head,q=prefix(W,bank)
    assert y>=head[-1] and y<=z
    slots=unit_slots(W,head)
    L=t*W
    U=L+h*W-1
    assert U<(z+1)*(z+1)*(z+1)
    rows={L+i*W+r:[] for i in range(h) for r in slots}
    # Contrast the transposed accelerator with all quotient windows.
    for p in bank:
        if p<q:
            continue
        if p*p>U:
            break
        for u in range(max(p,(L-1)//p+1),U//p+1):
            x=p*u
            if x in rows:
                e=1
                while pulse(p,u):
                    e+=1
                    u//=p
                rows[x].append((p,e))
    tally=Counter()
    sample=None
    for x,hits in rows.items():
        rest=x
        for p,e in hits:
            for _ in range(e):
                rest//=p
        if rest!=1:
            assert rest*rest>x
            hits.append((rest,1))
        key,digits,(R,S,C)=exact_species(hits)
        assert R*S*S*C*C*C==x
        tally['P']+=key=='P-1'
        if R*C>1:
            tally['S']+=1
            early=sum(p<=z and p*p<=x for p,_ in hits)
            tally['H']+=early
            tally['X']+=max(0,early-1)
        for p,_ in hits:
            u=x//p
            if p<=z or u<=p or any(a<=y for a,_ in hits):
                continue
            assert pulse(p,x) and u>=p+2
            spill=len(hits)!=2 or any(e>1 for _,e in hits)
            if u<2*p:
                cut=isqrt(2*p-1)
                passed=all(not pulse(a,u) for a in head_for(cut,bank))
                assert passed!=spill
                counts['near_head_checks']+=1
            tally['spill' if spill else 'B']+=1
            tally['nearSpill' if spill else 'nearB']+=u<2*p
            if not control and sample is None and spill:
                j,r=divmod(x,W)
                for d,e in hits:
                    if d*d<=x:
                        power=1
                        for _ in range(e):
                            power*=d
                        assert depth_bit(W,j,r,d,power) and not depth_bit(W,j,r,d,power*d)
                        counts["wavesetExactSelector"]+=1
                assert all(a in dict(hits) for a in bank if a*a<=x and pulse(a,x))
                sample=dict(x=x,t=j,slot=r,p=p,u=u,rem=x-p*u,LPF=hits[0][0],GPF=hits[-1][0],
                            factors=hits,index=digits,species=key)
    assert tally['P']+tally['H']+tally['B']==tally['S']+tally['X']
    counts['independent_indexed_rows']+=len(rows)
    return tally,sample


def matched(c,y,t,bank,counts):
    W,_,p,h,_,z,_,_=c
    a,sample=amounts(W,h,t,z,y,bank,counts)
    b,_=amounts(W//p,h*p,t*p,z,y,bank,counts,True)
    assert all(a[key]==b[key] for key in ('P','B','spill','nearB','nearSpill'))
    assert a['S']+a['X']-a['H']==b['S']+b['X']-b['H']
    counts['same_addresses_under_promotion']+=1
    return a,dict(finer_width=W//p,finer_t=t*p,finer_h=h*p,
                  same_margin=a['P']-a['spill'],finer_counts=b,example=sample)


def stack(N,h,at,y,base,levels):
    # at is one prefix integral of M_y on W_2=6. Never add across scales.
    old=None
    out=[]
    certifiers=allpass=0
    for W in levels:
        t=N*N//W+1
        end=(N+1)*(N+1)//W
        j=W//6
        a,b=t*j,end*j
        assert base<=a<=b<=base+len(at)-1
        candidates=range(t,end-h+1)
        low=high=None
        live=0
        for u in candidates:
            margin=at[(u+h)*j-base]-at[u*j-base]
            low=margin if low is None else min(margin,low)
            high=margin if high is None else max(margin,high)
            live+=margin>0
        certifiers+=int(live>0)
        allpass+=int(low is not None and low>0)
        row=dict(W=W,t=t,waves=end-t,blocks=len(candidates),positive=live,
                 min_M=low,max_M=high,certifying_so_far=certifiers,all_pass_so_far=allpass)
        if old:
            prev=old['W']
            left=(a*6-old['t']*prev)//prev
            right=((old['t']+old['waves'])*prev-b*6)//prev
            assert left>=0 and right>=0
            assert (left+right)*prev+(end-t)*W==old['waves']*prev
            row.update(overhang_prev_waves=[left,right],lost_fit=not candidates and old['blocks']>0,
                       lower_only_certificate=not live and old['positive']>0)
        old=row
        out.append(row)
    return dict(h=h,y=y,levels=out,simultaneous_any=certifiers,simultaneous_all=allpass)


def vertical(N,bank,counts):
    L=N*N+1
    U=(N+1)*(N+1)-1
    z=root3(U)
    heads=sorted({min(target,z) for target in (29,37,43)})
    levels=[]
    w=1
    for p in bank:
        w*=p
        if w>N:
            break
        if w>=6:
            levels.append(w)
    assert w>N>=levels[-1] and prod(prefix(levels[-1],bank)[0])==levels[-1]
    base=N*N//6+1
    stop=(U+1)//6
    lo,hi=6*base,6*stop
    early=bytearray(hi-lo)
    marked=bytearray(hi-lo)
    bills={y:[0]*(stop-base) for y in heads}
    small=list(head_for(heads[-1],bank))
    # The fully contained 6-waves are disjoint, have two unit addresses,
    # and contain no square. Lift their signed prefix to every coarser ruler.
    for p in bank:
        if p*p>=hi:
            break
        if p<5:
            continue
        for v in range(max(p,(lo-1)//p+1),(hi-1)//p+1):
            if v%6 not in (1,5):
                continue
            x=p*v
            assert lo<=x<hi and v>p
            marked[x-lo]=1
            if p<=z:
                early[x-lo]=1
            else:
                owner=next((a for a in small if pulse(a,v)),heads[-1]+1)
                for y in heads:
                    if owner>y:
                        bills[y][(x-lo)//6]+=1
    counts['disjoint_vertical_six_waves']+=stop-base
    result=[]
    for y,bill in bills.items():
        scores=[]
        for i,b in enumerate(bill):
            m=2-early[6*i+1]-early[6*i+5]-b
            assert m<=2-marked[6*i+1]-marked[6*i+5]
            scores.append(m)
        at=list(accumulate(scores,initial=0))
        result.extend(stack(N,h,at,y,base,levels) for h in (2,3))
    return dict(N=N,shell=[L,U],sqPlog=len(levels)+1,z=z,unique_covered_P1=2*(stop-base)-sum(marked),
                heights=result)


def head_for(y,bank):
    for p in bank:
        if p>y:
            break
        yield p
