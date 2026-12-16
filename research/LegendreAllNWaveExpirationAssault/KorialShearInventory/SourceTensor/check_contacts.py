"""Two counts of the inner and outer proper labels on the same physical board."""
from bisect import bisect_right
from collections import defaultdict
from tensor_probe import Stage, MODES, prime_ex, isqrt, Q, HERE, BASE, json, pulse

SCALE=10**12

def compare(s,t,row,cost):
    left=t*s.W-1
    right=(t+2)*s.W-1
    V=isqrt(left+1)
    assert V==isqrt(right) and right<(s.y+1)**5
    ar=prime_ex(s,t,t+2)
    assert len(ar)==2*s.phi
    bins=defaultdict(int)
    for x,F in ar.items():
        near=far=0
        for p in set(F):
            if s.y<p<=V:
                if p<=s.y*s.y:
                    near+=1
                else:
                    far+=1
        assert near+far<=4
        assert far<=2
        if far==2:
            assert near==0
        bins[(len(F),near,far)]+=1
    a=b=0
    hits=0
    unit=set(s.slots)
    for p in s.ps[bisect_right(s.ps,s.y):bisect_right(s.ps,V)]:
        k=0
        for u in range(left//p+1,right//p+1):
            x=p*u
            if x%s.W not in unit:
                continue
            assert x in ar and p in ar[x] and pulse(p,x) and u>p
            k+=1
        assert abs(k*p-2*s.phi)<=2**(s.n+1)*p
        hits+=k
        if p<=s.y*s.y:
            a+=k
        else:
            b+=k
    out={}
    for mode in MODES:
        total=near=far=double=live=0
        for (r,h,k),num in bins.items():
            m=num*(1 if mode=='physical' else int(r!=1) if mode=='delete' else 2*int(r%2==0))
            total+=m
            near+=m*h
            far+=m*k
            double+=m*int(k==2)
            live+=m*int(k>0)
        assert live+double==far
        if mode=='physical':
            assert (a,b)==(near,far)
        assert row[mode]['plain']==near+far-total
        extra=Q(cost[mode]['C']['extra'])
        zero=Q(cost[mode]['C']['zero'])
        # Exact signed room with the grouped price and actual contact counts.
        G=2*s.phi/Q(row['unit'])
        assert Q(row[mode]['limit'])==(total-near-far)/G+extra-zero
        out[mode]=dict(inner=near,outer=far,both=double,N=total)
    return out,hits


def run():
    ref=json.load(open(HERE/'receipt_tensor.json'))['rows']
    costs=json.load(open(BASE/'receipt_supply.json'))['tests']
    out=[]
    total=0
    for n in (3,4,5,6):
        s=Stage(n)
        pp=s.ps[bisect_right(s.ps,s.y):bisect_right(s.ps,s.y*s.y)]
        lo=sum(SCALE//p for p in pp)
        hi=lo+len(pp)
        for a,b in zip(ref,costs,strict=True):
            if a['n']!=n:
                continue
            t=a['t']
            assert (n,t)==(b['n'],b['t'])
            rows,h=compare(s,t,a,b)
            total+=h
            out.append(dict(n=n,t=t,innerRate12=[lo,hi],**rows))
        selected=[i['physical'] for i in out if i['n']==n]
        print(n,'inner',min(i['inner'] for i in selected),max(i['inner'] for i in selected),
              'outer',min(i['outer'] for i in selected),max(i['outer'] for i in selected),
              'double',sum(i['both'] for i in selected),'of',2*s.phi,flush=True)
    data=dict(all_checks_ok=True,native_operator_receipts=dict(product_pulses=total,blocks=len(out)),
              rows=out)
    (HERE/'receipt_contacts.json').write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')


if __name__=='__main__':
    assert __debug__
    run()
