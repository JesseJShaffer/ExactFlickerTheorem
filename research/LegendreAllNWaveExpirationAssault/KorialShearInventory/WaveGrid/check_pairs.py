"""Signed #051 interactions on ordered pairs of distinct physical addresses."""
from math import isqrt,prod
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
import json

from check_wave import prime_ex, registers
from check_tensor import Stage, labels, pulse, HERE


def signed(s,t,table,coeff,modes,replay,control):
    W=s.W
    C=sum(table.values())
    S=sum(k*k for k in table.values())
    mass=Counter()
    diagonal=Counter()
    for x,v in table.items():
        support=tuple(p for p in s.bank if pulse(p,x))
        for r in range(len(support)+1):
            for b in combinations(support,r):
                m=prod(b)
                mass[m]+=v
                diagonal[m]+=v*v
    assert mass[1]==C and diagonal[1]==S
    counts=Counter()
    measured=charged=absence=unsigned=base=large=Q()
    over=paid_over=Q()
    active=[]
    largest=(Q(),0)
    for m,a in coeff.items():
        if m==1:
            continue
        counts['nonunit']+=1
        D,R=mass[m],diagonal[m]
        T=m*D-C
        diag=S+m*(m-2)*R
        off=(m-1)**2*(D*D-R)-2*(m-1)*D*(C-D)+(C-D)**2-(S-R)
        assert T*T==diag+off
        if not control:
            assert R<=D*(1 if s.y<m else 2)
            assert diag<=2*C+m*m*D*(1 if s.y<m else 2)
            assert 30*m*D<=(1 if s.y<m else 2)*8*(2*W+60*m)
        if m==s.q or len(table)<=25 or m==max(coeff):
            # Independent prefix telescope over signed marks, with each address read once.
            acc=pairs=rep=0
            for x,k in sorted(table.items()):
                sign=k*(prod(1+(p*pulse(p,x)-1) for p in modes[m])-1)
                pairs+=2*sign*acc
                rep+=sign**2
                acc+=sign
            assert (acc,rep,pairs)==(T,diag,off)
            counts['telescope']+=1
        small=m<=s.y
        h=isqrt(W)*isqrt(m)
        h2=2*h
        weight=abs(a)/m
        measured+=weight*abs(T)
        unsigned+=weight*(C+(m-2)*D)
        absence+=weight*isqrt(max(0,off))
        base+=weight*max(0,abs(T)-h)
        largest=max(largest,(Q(diag,W*m),m))
        if off<0:
            counts['negative_pair']+=1
        if off>W*m:
            counts['pair_above_Wm']+=1
        if 4*off>W*m and not small:
            counts['large_pair_above_quarter']+=1
        if abs(T)>h:
            counts['h']+=1
            if 4*off<=W*m:
                counts['h_without_quarter']+=1
        if abs(T)>h2:
            counts['two_h']+=1
            if off<=W*m:
                counts['two_h_without_Wm']+=1
        if diag+W*m>h2*h2:
            counts['headroom_fail']+=1
        if not small and 4*diag+W*m>4*h*h:
            counts['headroom_large_fail']+=1
        # Retain all diagonal overflow for early stages and synthetic populations.
        # The finite comparison pays a deficit whenever the large-stage guard is false.
        floor=(W*m*(1 if small else 6)+19)//20
        surplus=off-floor
        deficit=max(0,diag+floor-h*h)
        root=isqrt(h*h+max(0,surplus)+deficit)-h
        assert root>=max(0,abs(T)-h)
        paid_over+=weight*root
        delta=20*off-(1 if small else 6)*W*m
        extra=isqrt(h*h+max(0,delta)//20)-h
        assert extra==isqrt(h*h+max(0,surplus))-h
        assert (extra>0)==(20*(2*h+1)<=delta)
        if extra>0:
            counts['active']+=1
        if surplus>0:
            active.append([m,D,T,diag,off,floor,extra])
            counts['strong_pair']+=1
        if deficit:
            counts['finite_deficit']+=1
        if abs(T)>h and surplus<=0:
            counts['diagonal_needed']+=1
        if abs(T)>h and not deficit:
            assert surplus>0
        over+=weight*extra
        paid=max(0,off-W*m)+max(0,diag+W*m-h2*h2)
        assert 4*h*max(0,abs(T)-h2)<=paid
        charged+=weight*Q(paid,4*h)
        if not small:
            paid1=max(0,4*off-W*m)+max(0,4*diag+W*m-4*h*h)
            assert 8*h*max(0,abs(T)-h)<=paid1
            large+=weight*Q(paid1,8*h)
    dc=Q(replay['main'])
    predicted=dc+measured
    assert predicted==Q(replay['tri']) and base==Q(replay['excess'])
    soft=2*Q(replay['exact_weight_cap'])-dc+charged
    assert soft>=predicted
    assert paid_over>=base and paid_over>=over
    price=Q(replay['exact_weight_cap'])+paid_over
    assert price>=predicted
    return dict(pair_candidates=active,pair_root=str(over),guarded_price=str(paid_over),
                guarded_total=str(price),C=C,square_count=S,addresses=len(table),max_diag=[str(largest[0]),largest[1]],
                counts=counts,paid=str(predicted),soft=str(soft),pair_bill=str(charged),
                large_bill=str(large),off_only_invalid=str(dc+absence),unsigned=str(dc+unsigned))


def run():
    source=json.loads((HERE/'receipt_rung.json').read_text())['trials']
    rows=[]
    s0=Stage(3)
    P0=prod(p for p in s0.ps if p<=251)
    assert 8*256**2*16**2>=7*257**2*17**2
    assert 20*(1000+812*256)+1000*256<=20*875*256
    assert 20*(1000+540*256)+6000*256<=20*875*256
    assert P0<=2**335 and 1000*prod(p-1 for p in s0.ps if p<=251)<=101*P0
    for n in [3,4,5]:
        s=Stage(n)
        masks={}
        for t in sorted({r['t'] for r in source if r['W']==s.W}):
            P,v,_,_=s.physical(t)
            assert s.fresh(t) and v==s.grid(t)
            f=prime_ex(s,t,t+2)
            reads=Counter()
            even=Counter()
            for a,d,b in v:
                x=a*d*b
                tag=registers(Counter(f[x]))
                depth=tag[0]+2*tag[6]+3*tag[3]
                assert all(pulse(p,x)==pulse(p,b) for p in s.bank)
                assert t*s.W<=x<(t+2)*s.W and x%s.W in s.units
                reads[x]+=1
                if depth%2==0:
                    even[x]+=2
            assert max(reads.values())<=2 and P==sum(len(z)==1 for z in f.values())
            for r in source:
                if (r['W'],r['t'])!=(s.W,t):
                    continue
                cut=r['cut']
                if cut not in masks:
                    masks[cut]=labels(s,cut)[3:]
                full=signed(s,t,reads,*masks[cut],r['signs'],False)
                twin=signed(s,t,even,*masks[cut],r['even'],True)
                assert r['room']-P==r['deleted_room']<=0 and r['even_room']==0
                for op in ['paid','soft','unsigned','guarded_total']:
                    assert Q(full[op])>=r['deleted_room'] and Q(twin[op])>=r['even_room']
                rows.append(dict(W=s.W,t=t,cut=cut,y=s.y,room=r['room'],live=full,
                                 even=twin,deleted_room=r['deleted_room'],even_room=r['even_room']))
                print(s.W,t,cut,full['counts'],full['max_diag'],flush=True)
    receipt=dict(trials=rows,all_checks_ok=True,native_operator_receipts=dict(
        physical=sum(r['live']['counts']['nonunit'] for r in rows),controls=2*len(rows),
        telescopes=sum(r['live']['counts']['telescope'] for r in rows)),operators=dict(
        transpose='Stage.grid against Stage.physical and #026 prime_ex',
        tensor='#051 product on physical x, exact self and distinct ordered address pairs',
        ablation='unsigned against signed, two prime-free controls, omit diagonal only as falsification'))
    (HERE/'receipt_pairs.json').write_text(json.dumps(receipt,sort_keys=True,indent=2)+'\n')


if __name__=='__main__':
    assert __debug__
    run()
