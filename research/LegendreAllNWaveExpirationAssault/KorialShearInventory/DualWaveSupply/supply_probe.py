"""Whole-pair projection and the price of the spill on the same physical labels."""
from collections import Counter,defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
from math import prod,isqrt
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
GRID=HERE.parent/'WaveGrid'
BILL=HERE.parent/'SharedWavePrice'
sys.path.insert(0,str(GRID))
from check_tensor import labels,compare
from check_wave import Stage,prime_ex,pulse,registers


def tagsum(T,w):
    return w[1]+sum(w.get(prod(C),0) for i in range(1,len(T)+1) for C in combinations(T,i))


def unit_read(s,t,L,tiles,scale):
    # Flatten #171 promotions of the #132 clipped count into signed shifted moduli.
    start=t*s.W-1
    end=(t+2)*s.W-1
    coeff=[(1,1)]
    for p in s.head:
        coeff+= [(p*d,-e) for d,e in coeff]
    assert len(coeff)==2**len(s.head)
    carriers=Counter()
    for (T,h,m,prime,u),k in tiles.items():
        for j in range(len(T)+1):
            for C in combinations(T,j):
                carriers[prod(C)]+=k
    signed=0
    absolute=Q()
    for m,r in L.items():
        n=sum(sign*(end//(m*d)-start//(m*d)) for d,sign in coeff)
        assert n==carriers[m] and abs(m*n-2*s.phi)<=m*len(coeff)
        v=r*scale*scale
        assert v.denominator==1
        signed+=v.numerator*n
        absolute+=abs(r*Q(m*n-2*s.phi,m))
    return Q(signed,scale*scale),absolute


def explore(s,t,lab,case):
    D,G,weights,L,_=lab
    scale=G*prod(p-1 for p in s.bank)
    assert scale.denominator==1
    w={m:(v*scale).numerator for m,v in weights.items()}
    assert all(Q(w[m],1)==scale*v for m,v in weights.items()) and w[1]==scale
    ar=prime_ex(s,t,t+2)
    surface=defaultdict(set)
    physical_P,marks,spill,flow=s.physical(t)
    assert physical_P==case['physical']['P'] and len(spill)==case['physical']['spill']
    assert len(marks)==case['mark_count'] and sum(flow.values())==s.phi
    for a,d,b in marks:
        x=a*d*b
        assert (a,d) not in surface[x] and x in ar
        surface[x].add((a,d))
        top=(t+2)*s.W-1
        assert top-x==top%a+a*((top//a)%d) and b==top//(a*d)
    tiles=Counter()
    sample=None
    for x,F in ar.items():
        H=set(F)
        v=registers(Counter(F))
        prime=int(v[0]==1 and v[1]==v[3]==0)
        assert prime==(len(F)==1)
        T=tuple(p for p in sorted(H) if p<=s.y)
        Gp={p for p in H if p>s.y and p*p<=x}
        h=len(Gp)
        m=len(surface.get(x,()))
        assert m<=max(h-1,0)
        assert int(h==0)==prime+int(bool(T) and h==0)
        if m:
            for a,d in surface[x]:
                b=x//(a*d)
                assert a in Gp and d in Gp and s.y<a<=s.z<d
                assert all(pulse(p,b)==pulse(p,x) for p in s.bank)
                assert tagsum(T,w)==sum(v0 for i,v0 in w.items() if pulse(i,b))
            if m==2 and sample is None:
                sample=dict(x=x,coord=divmod(x,s.W),factors=F,marks=sorted(surface[x]),rsc=v)
        tiles[T,h,m,prime,len(F)%2]+=1
    out={}
    signature={}
    for mode in ('physical','delete','double'):
        c=Counter()
        for (T,h,m,prime,u),k in tiles.items():
            k*=1 if mode=='physical' else 1-prime if mode=='delete' else 2*(1-u)
            if T not in signature:
                signature[T]=tagsum(T,w)**2
            weight=k*signature[T]
            c['whole']+=weight
            c['large']+=h*weight
            c['zero']+=int(bool(T) and h==0)*weight
            c['small']+=len(T)*weight
            c['proj']+=m*weight
            c['extra']+=max(h-1-m,0)*weight
            c['P']+=prime*k
            c['multi']+=k*(m==2)
            c['clear_raw']+=k*(1-h)*(not T)
        for name in ('whole','large','zero','small','proj','extra'):
            c[name]=Q(c[name],w[1]**2)
        item=case[mode]
        assert c['P']==item['P'] and c['clear_raw']==item['raw']
        assert c['proj']==item['spill']+Q(item['struck'])
        c['rest']=c['whole']-c['large']-c['zero']
        assert c['rest']+c['extra']==c['P']-c['proj']
        c['adj']=Q(item['adjust'])
        assert c['proj']+c['adj']==Q(item['budget'])
        c['reserve']=c['rest']-c['adj']
        off=c['whole']-c['large']-c['small']-c['adj']
        blind=c['rest']-c['proj']-c['adj']
        if mode!='physical':
            assert c['reserve']<=0 and off<=0 and blind<=0
        out[mode]=dict(C={k:str(c[k]) for k in ('whole','large','zero','small','proj','extra','adj','reserve','P','clear_raw','multi')},
            on=c['reserve']>0,off=off>0,blind=blind>0,survive=c['rest']>0,exact=c['reserve']+c['extra']>0)
    D0=2*s.phi/G
    outer=Q(out['physical']['C']['whole'])
    # Check the proposed absolute rounding allowance on the total.
    loss=(2**len(s.head))*sum(abs(r) for r in L.values())
    signed,absolute=unit_read(s,t,L,tiles,w[1])
    assert outer==signed and abs(outer-D0)<=absolute<=loss<=2**(s.n+1)*s.y**2
    P=out['physical']['C']
    expense=Q(P['large'])+Q(P['zero'])+Q(P['adj'])
    return dict(n=s.n,t=t,example=sample,main=str(D0),loss=str(loss),modes=len(L),
        absolute=str(absolute),grouped=expense+absolute<D0,coarse=expense+loss<D0,**out)


def window_rates(s,items,scale):
    """Compute both directed enclosures of the exact moving source rate."""
    index=len(s.head)+len(s.bank)
    lo=hi=0
    for t in sorted(tr['t'] for tr in items):
        limit=isqrt(t*s.W)
        assert s.fresh(t) and limit==isqrt((t+2)*s.W-1)
        for j in range(index,len(s.ps)):
            p=s.ps[j]
            if p>limit:
                break
            assert s.y<p
            lo+=scale//p
            hi+=(scale+p-1)//p
            index+=1
        assert index==len(s.ps) or s.ps[index]>limit
        assert hi-lo<=index
        yield t,(Q(lo,scale),Q(hi,scale))


def price_screen(s,row,bounds):
    lo,hi=bounds
    assert hi<=Q(row['rate_upper'])
    row['window']=[str(lo),str(hi)]
    main=Q(row['main'])
    # In the controls this compares the same candidate main against the
    # synthetic load. No arithmetic progression identity is claimed there.
    for mode in ('physical','delete','double'):
        trial=row[mode]
        v={k:Q(a) for k,a in trial['C'].items()}
        debit=(v['large']-v['whole'])/main+1
        net=debit+(v['zero']+v['adj']-v['extra'])/main
        assert (net<1)==trial['exact']
        assert net-hi>=Q(47,250) or net-lo<Q(47,250)
        trial.update(drift_upper=str(debit-lo),pressure_upper=str(net-lo),
                     below_188=net-lo<Q(47,250),
                     no_extra_188=net-lo+v['extra']/main<Q(47,250))
        if mode!='physical':
            assert net-hi>=Q(47,250)
    if s.n==3:
        cut=s.q
        test=compare(s,row['t'],int(row['physical']['C']['P']),0,cut,labels(s,cut))
        assert not any(test['controls'])
        row['other_cut']=dict(c=cut,grouped_price=test['paid'],P=test['slots'],
                              margin=str(test['slots']-Q(test['paid'])),controls=test['controls'])
        assert Q(test['paid'])<test['slots'] or row['physical']['exact']


def run():
    for folder,file in [(GRID,'check_tensor.py'),(GRID,'check_wave.py'),(BILL,'receipt_cost.json')]:
        assert sha256((folder/file).read_bytes()).hexdigest()+'  '+file in (folder/'SHA256SUMS').read_text().splitlines()
    data=json.loads((BILL/'receipt_cost.json').read_bytes())['trials']
    tests=[]
    for n in (3,4,5,6):
        s=Stage(n)
        lab=labels(s,s.y)
        items=[r for r in data if r['n']==n]
        scale=2**50
        ps=[p for p in s.ps if s.y<p<=isqrt(s.top)]
        rate=Q(sum((scale+p-1)//p for p in ps),scale)
        intervals=dict(window_rates(s,items,scale))
        for tr in items:
            t=tr['t']
            assert s.fresh(t)
            row=explore(s,t,lab,tr)
            row['rate_upper']=str(rate)
            price_screen(s,row,intervals[t])
            tests.append(row)
            if n>=6: print('checked',t,flush=True)
        print(n,len(tests),flush=True)
    summary={mode:{k:sum(d[mode][k] for d in tests) for k in ('off','blind','on','survive','exact','below_188','no_extra_188')}
             for mode in ('physical','delete','double')}
    print(summary)
    out=dict(all_checks_ok=True,summary=summary,tests=tests,native_operator_receipts=dict(physical_pairs=len(tests),
        phase_labels=sum(d['modes'] for d in tests),square_windows=len(tests),
        alternate_prices=sum('other_cut' in d for d in tests),
        controls=2*len(tests),multiple_marks=sum(int(d['physical']['C']['multi']) for d in tests)),
        operators=dict(phase='unit_column_read from #132 signed RSC floor differences and #171 promotion',
        rows='PrimeEX #026 over both unit waves',charge='shared #163 address to cofactor at every mark',
        labels='verified signed grouped price over physical and synthetic populations'))
    return json.dumps(out,indent=2,sort_keys=True)+'\n'


if __name__=='__main__':
    assert __debug__
    (HERE/'receipt_supply.json').write_text(run())
