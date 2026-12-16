"""Signed per-address tensor on the promoted two-wave board."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
from math import isqrt,prod
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
W=HERE.parent/'WaveGrid'
BASE=HERE.parent/'DualWaveSupply'
BILL=HERE.parent/'SharedWavePrice'
sys.path.insert(0,str(W))
from check_wave import Stage,prime_ex,registers,pulse
from check_tensor import labels

MODES=('physical','delete','double')
def board(s,t):
    ar=prime_ex(s,t,t+2)
    count,marks,_,flow=s.physical(t)
    assert sum(flow.values())==s.phi
    hit=Counter()
    for a,d,b in marks:
        x=d*a*b
        assert pulse(a*d,x) and x in ar and (x-1)//(d*a)+1==b
        assert (s.W*(t+2)-1)//(a*d)==b
        hit[x]+=1
    tiles=Counter()
    ex=None
    for x,f in ar.items():
        reg=registers(Counter(f))
        h=len({p for p in f if s.y<p<=isqrt(t*s.W)})
        m=hit[x]
        assert h<=4 and m<=max(0,h-1) and abs(h-1-2*m)<=abs(h-1)
        assert h==len({p for p in f if p>s.y and p**2<=x})
        tag=tuple(p for p in sorted(set(f)) if p<=s.y)
        assert len(set(f))==reg[0]+reg[1]+reg[3]-reg[5]
        if m and tag and h>=2 and not ex:
            ex=dict(x=x,wave_slot=divmod(x,s.W),f=f,rsc=reg,small=tag,source=h,marks=m)
        tiles[tag,h,m,len(f)]+=1
    assert count==sum(k for (_,_,_,i),k in tiles.items() if i==1)
    return tiles,ex

def passes(s,lab,tiles,mode,prior,cost):
    D,G,w,L,factors=lab
    old=prior[mode]['C']
    bill=cost[mode]
    A=Counter()
    F=Counter()
    N=Counter()
    diagonal=Counter()
    counts=Counter()
    for (tag,h,m,j),k in tiles.items():
        k*=1 if mode=='physical' else int(j!=1) if mode=='delete' else 2*int(j%2==0)
        counts[h]+=k
        for l in range(len(tag)+1):
            for r in combinations(tag,l):
                u=prod(r)
                A[u]+=(h-1)*k
                F[u]+=m*k
                N[u]+=k
                diagonal[u]+=((h-1)**2)*k
    assert N[1]==bill['N'] and sum(h*k for h,k in counts.items())==A[1]+N[1]
    limit=-A[1]/G+Q(old['extra'])-Q(old['zero'])
    signed=off=joint=negative=coherent=Q()
    excess=[Q(),Q(),Q()]
    separate=[Q(),Q(),Q()]
    high=[0,0,0]
    miss=[0,0,0]
    worst=Q()
    sample=None
    for r,l in L.items():
        if r==1:
            continue
        a=r*A[r]-A[1]
        b=r*F[r]-F[1]
        # Same rotation on every physical address for this modulus.
        flip=l*b<0
        v=a-2*b if flip else a
        gross=l*Q(v,r)
        paid=abs(l*Q(a,r))+2*max(-l*Q(b,r),0)
        assert gross==l*Q(a,r)+2*max(-l*Q(b,r),0) and gross<=paid
        signed+=gross
        negative+=2*max(-l*Q(b,r),0)
        coherent+=l*Q(a,r)
        off+=paid
        joint+=max(gross,0)
        peak=Q(v*v,s.W*r)
        if peak>worst:
            worst=peak
            sample=dict(m=r,flip=flip,initial=a,surface=b,active=v)
        d=diagonal[1]+r*(r-2)*diagonal[r]
        assert d>=0
        if mode=='physical' and r>1:
            assert d<=9*(N[1]+r*r*N[r])
        for j in (1,2,3):
            height=j*isqrt(s.W)*isqrt(r)
            cap=abs(l)*Q(height,r)
            gap=max(gross-cap,0)
            excess[j-1]+=gap
            separate[j-1]+=max(paid-cap,0)
            high[j-1]+=int(gap>0)
            miss[j-1]+=int(d>height**2)
            # Every active modulus with a paid diagonal forces positive cross-address energy.
            if gap>0 and d<=height**2:
                assert v*v-d>=2*height+1
        if mode=='physical' and r in [s.q, max(L)]:
            # Direct #051 sum of all nonempty tensor strands on these same slots.
            val=diag=0
            for (tag,h,m,j),k in tiles.items():
                y=sum(prod(p*int(p in tag)-1 for p in R) for i in range(1,len(factors[r])+1)
                    for R in combinations(factors[r],i))
                assert y==r*pulse(r,prod(tag))-1
                read=(h-1-2*m*flip)*y
                val+=k*read
                diag+=k*read**2
            assert val==v and diag<=d
    assert negative==Q(bill['one_side']) and coherent==Q(old['large'])-Q(old['whole'])-A[1]/G
    assert limit-signed==Q(bill['P'])-Q(bill['price'])
    assert signed<=joint<=off and all(a<=b for a,b in zip(excess,separate))
    if mode!='physical':
        assert limit<=signed
    return dict(population=counts,plain=A[1],limit=str(limit),gross=str(signed),
        off_charge=str(off),joint_charge=str(joint),worst=str(worst),example=sample,
        active=high,over_diagonal=miss,excess=list(map(str,excess)),separate=list(map(str,separate)),
        exact=signed<limit,off=off<limit,joint=joint<limit)

def run():
    for base,file in [(BASE,'receipt_supply.json'),(BILL,'receipt_cost.json'),
                       (W,'check_wave.py'),(W,'check_tensor.py')]:
        assert sha256((base/file).read_bytes()).hexdigest()+'  '+file in (base/'SHA256SUMS').read_text().splitlines()
    old=json.loads((BASE/'receipt_supply.json').read_bytes())['tests']
    costs=json.loads((BILL/'receipt_cost.json').read_bytes())['trials']
    results=[]
    for n in (3,4,5,6):
        s=Stage(n)
        lab=labels(s,s.y)
        for a,b in zip(old,costs,strict=True):
            if a['n']!=n:
                continue
            t=a['t']
            assert b['n']==n and b['t']==t and s.fresh(t)
            tiles,ex=board(s,t)
            v=dict(n=n,t=t,example=ex,modes=len(lab[3])-1,unit=str(2*s.phi/lab[1]))
            for key in MODES:
                v[key]=passes(s,lab,tiles,key,a,b)
            results.append(v)
        print('stage',n,len(results),flush=True)
    assert len(results)==len(old)
    report={key:{test:sum(v[key][test] for v in results) for test in ('off','joint','exact')}
                  for key in MODES}
    print(report)
    out=dict(all_checks_ok=True,summary=report,rows=results,native_operator_receipts=dict(
          direct_tensor_checks=2*len(results),paired_controls=2*len(results),
          grouped_labels=sum(v['modes'] for v in results),blocks=len(results)),
          paths=dict(tensor='waveInteraction / #051 depth zero all strands vs one-shot multiple',
                     signatures='#171 physical PrimeEX / #026 distinct labels and vertical powers',
                     marks='#163 product floor and the permitted two-mark multiplicity'))
    (HERE/'receipt_tensor.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')

if __name__=='__main__':
    assert __debug__
    run()
