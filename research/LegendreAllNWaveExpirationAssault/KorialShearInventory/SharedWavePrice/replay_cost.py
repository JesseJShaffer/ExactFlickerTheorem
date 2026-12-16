"""Two independent #171 and #163 placements, with support chosen before placement."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
from math import prod,isqrt
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
GRID=HERE.parent/'WaveGrid'
sys.path.insert(0,str(GRID))
for dep in ('check_tensor.py','check_wave.py','receipt_divisor.json'):
    assert sha256((GRID/dep).read_bytes()).hexdigest()+'  '+dep in (GRID/'SHA256SUMS').read_text().splitlines()
from check_tensor import Stage,pulse,labels
from check_wave import prime_ex
from replay import registers


def direct(s,t,ar):
    rows=[]
    for x,F in ar.items():
        w,r=divmod(x,s.W)
        assert w in (t,t+1) and r in s.units
        assert F[0]>=s.q and prod(F)==x
        v=registers(Counter(F))
        pure=int(v[0]==1 and v[1]==v[3]==0)
        assert pure==(len(F)==1)
        U=(t+2)*s.W-1
        lo=[a for a in set(F) if s.y<a<=s.z]
        hi=[p for p in set(F) if s.z<p and p*p<=x]
        early=[p for p in set(F) if p<=s.z and p*p<=x]
        assert all(p* p<=x for p in lo)
        assert pure+int(bool(early or hi))==1
        free=int(F[0]>s.y)
        upper=wide=near=0
        for d in hi:
            u=x//d
            assert d*u==x and d<=u
            assert pulse(d,x) and (r+s.W*(w%d))%d==0
            assert U%(s.W*d)==U%s.W+s.W*((U//s.W)%d)
            if not free:
                continue
            upper+=1
            f=F.copy()
            f.remove(d)
            assert 1<=len(f)<=2
            if len(f)==2:
                assert f[0]<=s.z and F[0]==f[0]
                wide+=int(2*d<=u)
                near+=int(2*d>u)
            else:
                assert F[0]>s.z
        # Raw early incidences, first-owner credit and clipped upper contacts.
        split=len(early)+upper-near
        extra=max(0,len(early)-1)
        assert 1+extra-split==pure-wide
        a=free*(1-len(lo))-upper
        low=free*max(0,len(lo)-1)
        assert a+low+near==pure-wide
        rows.append((len(F),pure,wide,free,a,low,near,extra,split))
    return rows


def weights(s,t,grid,ar):
    kept=Counter()
    even=Counter()
    depth=Counter()
    for a,d,b in grid:
        x=a*d*b
        f=ar[x]
        assert s.y<a<=s.z<d and b>=a and a*b>=2*d
        quo,rem=divmod((t+2)*s.W-1,a)
        assert quo//d==b and rem+a*(quo%d)==(t+2)*s.W-1-x
        tag=tuple(p for p in s.bank if pulse(p,b))
        assert set(tag)==set(f).intersection(s.bank)
        assert bool(tag)==(len(f)>3)
        f0=f.copy()
        f0.remove(a)
        f0.remove(d)
        assert prod(f0)==b
        depth[tag,len(f0),len(set(f0))]+=1
        kept[tag]+=1
        even[tag]+=2*int(len(f)%2==0)
    return kept,even,depth


def large_gap(s,t,lab,ar):
    _,_,_,L,_=lab
    live=Counter()
    even=Counter()
    for m in L:
        if m<=s.y: continue
        assert m<(s.y+1)**2
        for j in range((t*s.W-1)//m+1,((t+2)*s.W-1)//m+1):
            x=m*j
            if x in ar:
                assert j%s.W in s.units and pulse(m,x) and len(ar[x])>1
                live[m]+=1
                even[m]+=2*(len(ar[x])%2==0)
    return live,even


def border_prices(s,lab,tag,amp):
    D,G,_,_,_=lab
    R={m:prod(Q(1-a if a in tag else 1,a-1) for a in f) for m,f in D.items()}
    assert sum(R.values())==G*amp
    for p in tag:
        pairs=[m for m in D if not pulse(p,m) and p*m<=s.y]
        edge=[m for m in D if not pulse(p,m) and p*m>s.y]
        assert len(pairs)*2+len(edge)==len(D)
        assert all(R[m]==-R[p*m] for m in pairs)
        assert sum(R[m] for m in edge)==G*amp
        if p==tag[0]:
            terms=Counter()
            for m in edge:
                e=prod(a for a in D[m] if a not in tag)
                terms[e]+=R[m]
            assert sum(terms.values())==G*amp
            full=sum(map(abs,R.values()))
            border=sum(abs(R[m]) for m in edge)
            net=sum(map(abs,terms.values()))
            j=next(i for i in range(p.bit_length()+1) if p<=s.q**i)
            K=j*2**(len(tag)-1)
            assert abs(amp*G)<=net<=border<=full and border<=3*K
            out=dict(raw_clock=(full/G)**2,border=(border/G)**2,net=(net/G)**2,
                     envelope=(3*K/G)**2,pair_terms=2*len(pairs),edge_terms=len(edge),K=K)
    return out


def weightfold(s,lab,hits,limit,depth=None):
    D,G,w,L,r=lab
    C=sum(hits.values())
    dc=Q(C)/G
    marks=Counter()
    marked=aligned=Q()
    amounts={}
    costs=Counter()
    maxK=0
    for tag,k in sorted(hits.items()):
        x=prod(tag)
        for j in range(1,len(tag)+1):
            for f in combinations(tag,j):
                marks[prod(f)]+=k
        amp=sum(v for d,v in w.items() if pulse(d,x))
        amounts[tag]=amp*amp
        if tag:
            marked+=k*amp*amp
            if tag not in s.clock_cache:
                s.clock_cache[tag]=(amp,border_prices(s,lab,tag,amp))
            orig,rates=s.clock_cache[tag]
            assert orig==amp
            bound=rates['K']
            if k>0:
                maxK=max(maxK,bound)
            for name,rate in rates.items():
                if name!='K':
                    costs[name]+=k*rate
        else:
            assert amp==1
        aligned+=k*amp*amp
    ranks={}
    if depth is not None:
        bins=Counter()
        for (tag,h,k),val in depth.items():
            if tag:
                idx='repeat' if h>k else 'simple'
                bins[idx]+=val*amounts[tag]
                bins['hits'+str(len(tag))]+=val*amounts[tag]
        assert bins['simple']+bins['repeat']==marked
        ranks={k:str(x) for k,x in bins.items()}
    tax=delta=drift=clip=directway=Q()
    big_up=big_down=0
    for m,v in L.items():
        if m==1:
            continue
        tensor=m*marks[m]-C
        value=v*tensor/m
        if m>s.y:
            assert limit[m]>=marks[m]
            clip+=max(Q(),v)*(limit[m]-marks[m])+max(Q(),-v)*marks[m]
            directway+=max(Q(),v)*limit[m]-v*Q(C,m)
        else:
            directway+=value
        delta+=abs(value)
        drift+=value
        tax+=2*max(Q(),-value)
        if abs(tensor)>isqrt(s.W)*isqrt(m):
            big_up+=int(value>0)
            big_down+=int(value<0)
    assert aligned==drift+dc==hits[()]+marked
    assert delta+dc==aligned+tax
    adjust=min(dc-drift,tax,clip)
    actual=dc+min(dc,delta,directway)
    assert actual==hits[()]+marked+adjust and actual>=0
    assert marked<=costs['net']<=costs['border']<=costs['raw_clock']
    return dict(maxK=maxK,clock={c:str(costs[c]) for c in ('border','net','raw_clock','envelope','pair_terms','edge_terms')},
                budget=str(actual),adjust=str(adjust),clip=str(clip),ranks=ranks,mass=str(dc),group=str(delta),struck=str(marked),one_side=str(tax),
                above=[big_up,big_down],clean=hits[()],price=str(dc+delta))


def read(rows,fold,mode):
    def wt(k):
        return int(mode=='physical' or (mode=='delete' and k!=1))+2*int(mode=='double' and k%2==0)
    def total(i):
        return sum(wt(r[0])*r[i] for r in rows)
    prime,wide,L,A,low,near,X,B=(total(i) for i in range(1,9))
    N=sum(wt(k[0]) for k in rows)
    assert N+X-B==A+low+near==prime-wide
    assert wide==fold['clean']
    premium=Q(fold['struck'])+Q(fold['one_side'])
    assert premium==Q(fold['price'])-wide
    assert (A+low+near>premium)==(prime>Q(fold['price']))
    if mode!='physical':
        assert prime==0 and A+low+near<=premium
    checks={k:A+low+near>Q(fold['clock'][k])+Q(fold['one_side']) for k in ('raw_clock','border','net','envelope')}
    if mode!='physical':
        assert not any(checks.values())
    return dict(**checks,N=N,extra=X,split=B,P=prime,spill=wide,head=L,raw=A,low=low,near=near,
                best=prime>Q(fold['budget']),bare=A>Q(fold['budget'])-wide,
                off=A>Q(fold['price']),paid=A>premium,restore_low=A+low>premium,
                joint=A+low+near>premium,passing=A+low+near>0,premium=str(premium),**fold)


def run():
    trials=[]
    prior=json.loads((GRID/'receipt_divisor.json').read_text())['tests']
    for n in (3,4,5,6):
        s=Stage(n)
        lab=labels(s,s.y)
        s.clock_cache={}
        for entry in (e for e in prior if e['stage']==n):
            t=entry['t']
            assert s.fresh(t)
            ar=prime_ex(s,t,t+2)
            rows=direct(s,t,ar)
            P,g,l,flow=s.physical(t)
            assert sum(flow.values())==s.phi and len(rows)==2*s.phi
            st,ev,depth=weights(s,t,g,ar)
            live,even=large_gap(s,t,lab,ar)
            f=weightfold(s,lab,st,live,depth)
            e=weightfold(s,lab,ev,even)
            d={k:read(rows,f if k!='double' else e,k) for k in ('physical','delete','double')}
            assert f['price']==entry['physical']['signed'] and e['price']==entry['twin']['signed']
            assert len(l)==d['physical']['spill'] and P==d['physical']['P']
            sample=None
            for a,p,b in sorted(g):
                tag=[i for i in s.bank if pulse(i,b)]
                if len(tag)>=1:
                    x=a*p*b
                    k,r=divmod(x,s.W)
                    sample=dict(address=x,wave=k,slot=r,mod4=x%4,early=a,upper=p,b=b,
                       strikes=tag,signature=registers(Counter(ar[x])),factors=ar[x])
                    break
            trials.append(dict(n=n,W=s.W,t=t,y=s.y,z=s.z,sample=sample,mark_count=len(g),modes=len(lab[3]),**d))
        print(n,len(trials),flush=True)
    summary={}
    for mode in ('physical','delete','double'):
        out=[v[mode] for v in trials]
        summary[mode]={k:sum(v[k] for v in out) for k in
                ('N','P','spill','head','raw','low','near','off','paid','restore_low','joint','passing','best','bare','net','border','raw_clock','envelope')}
        summary[mode]['above']=[sum(r['above'][i] for r in out) for i in (0,1)]
    print(summary)
    receipt=dict(all_checks_ok=True,summary=summary,trials=trials,
       native_operator_receipts=dict(physical_rows=summary['physical']['N'],controls=2*len(trials),
            turnover_pairs=summary['physical']['N']//2,clock_pairs=sum(
                int(t['physical']['clock']['pair_terms'])//2 for t in trials),
            boundary_terms=sum(int(t['physical']['clock']['edge_terms']) for t in trials),
            physical_marks=sum(t['mark_count'] for t in trials),
            signed_lcm_terms=sum(t['modes'] for t in trials)),
       operators=dict(shell='JhM6Split.split_balance at scanY vs PrimeEX addressed inventory',
            controls='two synthetic prime-free carriers. All incidences and marks reweighted',
            border='clock_border_projection for every bank prime on the physical and doubled marks',
            turnover='Stage.physical F47, indexed #026 read, diagonal #163 pulse at address and mark',
            tensor='#051 restored prime contacts and signed LCM weights of cap2_projection'))
    (HERE/'receipt_cost.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')


if __name__=='__main__':
    assert __debug__
    run()
