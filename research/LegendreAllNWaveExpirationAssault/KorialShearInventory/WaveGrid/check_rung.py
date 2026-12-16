"""Grouped square-root cost at every tested support. Use the same physical marks."""
from fractions import Fraction as Q
from math import isqrt, prod
from itertools import combinations
from collections import Counter
import json

from check_tensor import HERE, Stage, labels, pulse


def support(s,cut):
    D,G,w,L,P=labels(s,cut)
    q0=isqrt(s.q)
    def term(d,e):
        r=prod(p for p in D[d] if p in D[e])
        i,j=d//r,e//r
        m=r*i*j
        assert r in D and i in D and j in D and not set(D[i]).intersection(D[j])
        assert isqrt(m)*isqrt(r)*isqrt(i)*isqrt(j)<=m
        return Q(isqrt(m),m)
    ungrouped=sum(term(d,e) for d in D for e in D)
    for k in {cut//r for r in D}:
        bands=Counter(isqrt(i) for i in range(1,k+1) if i%s.W in s.units)
        assert all(v<=t for t,v in bands.items())
    mass=sum(abs(a)*isqrt(m)/m for m,a in L.items())
    common=sum(Q(1,r*isqrt(r)) for r in D)
    ceiling=cut*(1+Q(1,q0-1))
    assert mass<=ungrouped<=cut*common<=ceiling<=Q(3*cut,2)
    assert mass-1<=cut*(G**3-1)
    assert (isqrt(s.W)*s.y)**36<=2**149*s.W**35
    return (D,G,w,L,P),dict(mass=str(mass-1),ungrouped=str(ungrouped-1),
        grouped_bound=str(ceiling-1),old=str(cut*(G**3-1)),common=str(common))


def profile(s,cut,marked,info,measured):
    D,G,w,L,P=info
    C=sum(marked.values())
    square=sum(n*sum(w[d] for d in D if pulse(d,b))**2 for b,n in marked.items())
    # Read all combined label filters by advancing the physical support, once per b.
    counts=Counter()
    for b,n in marked.items():
        hits=tuple(p for p in s.bank if p<=cut and pulse(p,b))
        for k in range(len(hits)+1):
            for sub in combinations(hits,k):
                counts[prod(sub)]+=n
    assert square==sum(v*counts[m] for m,v in L.items())
    K=isqrt(s.W)
    dc=Q(C)/G
    grouped=high=large=small=late=Q()
    high_modes=0
    for m,a in L.items():
        if m==1:
            continue
        mag=abs(m*counts[m]-C)
        bill=abs(a)*mag/m
        grouped+=bill
        limit=K*isqrt(m)
        if mag>limit:
            high+=abs(a)*(mag-limit)/m
            high_modes+=1
        if m>s.y:
            large+=bill
            high_part=abs(a)*max(0,mag-limit)/m
            late+=high_part
        else:
            small+=bill
    assert high<=grouped<=K*Q(measured['mass'])+high
    assert grouped==large+small and late<=high
    assert 0<=square<=dc+grouped
    if cut**2<=s.y:
        assert large==0 and max(L)<=s.y
    return dict(main=str(dc),square=str(square),tri=str(dc+grouped),
        low_part=str(small),large_part=str(large),excess=str(high),large_excess=str(late),
        exact_weight_cap=str(dc+K*Q(measured['mass'])+high),
        uniform_cap=str(dc+K*Q(measured['grouped_bound'])+high),
        counts=[high_modes,len(L)-1])


def run():
    repo=json.loads((HERE/'receipt_wave.json').read_text())
    refs=json.loads((HERE/'receipt_tensor.json').read_text())
    cases={(r['W'],r['t'],r['cut']):r for r in refs['trials']}
    rows=[]
    for entry in repo['stages']:
        s=Stage(entry['n'])
        cuts=sorted({c for w,_,c in cases if w==s.W}|{isqrt(s.y)})
        parts={cut:support(s,cut) for cut in cuts}
        for t,X in entry['witnesses'].items():
            t=int(t)
            n,v,_,_=s.physical(t)
            assert n==X['P'] and v==s.grid(t)
            room=X['A']-X['E']
            hist=Counter(b for _,_,b in v)
            even=Counter()
            for a,d,b in v:
                x=a*d*b
                assert x==t*s.W+x%(s.W) or x==(t+1)*s.W+x%(s.W)
                assert all(pulse(p,x)==pulse(p,b) for p in s.bank)
                rest=b
                depth=2
                for p in s.ps:
                    if p*p>rest:
                        break
                    for _ in range(b.bit_length()):
                        if not pulse(p,rest):
                            break
                        depth+=1
                        rest//=p
                even[b]+=2*int((depth+int(rest>1))%2==0)
            for cut,(info,measure) in parts.items():
                full=profile(s,cut,hist,info,measure)
                twin=profile(s,cut,even,info,measure)
                ref=cases.get((s.W,t,cut))
                if ref:
                    assert full['tri']==ref['paid'] and full['square']==ref['square']
                    assert twin['tri']==ref['control_charges'][1]
                assert X['del']==room-n<=0 and X['even']==0
                for mod,credit in [(full,X['del']),(twin,X['even'])]:
                    assert credit<=Q(mod['square']) and credit<=Q(mod['tri'])
                rows.append(dict(W=s.W,cut=cut,t=t,room=room,y=s.y,charge=measure,
                    signs=full,deleted_room=X['del'],even_room=X['even'],even=twin))
                print(s.W,t,cut,full['counts'],*[Q(full[k])*1000//room for k in
                      ('main','square','tri','excess','large_excess','exact_weight_cap','uniform_cap')],flush=True)
    record=dict(all_checks_ok=True,trials=rows,native_operator_receipts=dict(
        grouped=sum(r['signs']['counts'][1] for r in rows),
        lifted=len(cases),pair_controls=2*len(rows),pulse_rows=len(rows)),
        operators=dict(full='#051 centered products grouped by lcm, #163 transport onto each b',
            cost='WaveSharedAxis.wave_gcd_strip and WaveStageMass.wave_stage_mass',
            off='unprojected absolute pair charge, cubic mass and no mixed clocks in receipt_tensor',
            controls='remove primes or retain twice each even-depth address'))
    (HERE/'receipt_rung.json').write_text(json.dumps(record,sort_keys=True,indent=2)+'\n')


if __name__=='__main__':
    assert __debug__
    run()
