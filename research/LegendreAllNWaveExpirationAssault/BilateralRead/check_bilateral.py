"""Transposed pulse sum with independent physical-source and parity controls."""
from collections import Counter
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json
import sys

BASE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(BASE/'ContactReserve'))
from contact_replay import window, frozen, pulse
from replay import cube_root


def shell(n, tally):
    L, U = n*n, n*n+2*n
    b, z = cube_root(n), cube_root(U)
    stop = isqrt(U//(b+1))
    cuts = sorted({z, max(z,stop), max(z,n//2), n})
    bands=sorted({z,max(z,isqrt(U//(isqrt(n)+1))),max(z,stop)})
    bank = frozen(b)
    # Working side. Clear the shell using only the frozen head.
    rows = {x:[] for x in range(L+1,U+1) if all(not pulse(p,x) for p in bank)}
    low = dict.fromkeys(rows,1)
    for d in range(b+1,z+1):
        for u in range(L//d+1,U//d+1):
            x=d*u
            if x in rows:
                rows[x].append(d)
                v=x
                for _ in range(x.bit_length()):
                    if not pulse(d,v):
                        break
                    v//=d
                    low[x]*=d
    # Transpose over integer axes. Each coordinate is screened independently.
    clear = bytearray([1])*(max(n,U//(z+1))+1)
    for p in bank:
        for j in range(1,(len(clear)-1)//p+1):
            assert pulse(p,j*p)
            clear[j*p]=0
    hits = {}
    for d in range(z+1,n+1):
        if not clear[d]:
            continue
        for u in range(L//d+1,U//d+1):
            if clear[u]:
                hits.setdefault(d*u,[]).append(d)
    assert hits.keys()<=rows.keys()
    # Read the repeated and distinct lower pairs without querying late digits.
    pairs = {}
    for x,ds in rows.items():
        for i,p in enumerate(ds):
            for q in ds[i:]:
                if z<p*q<=n and (p!=q or pulse(p,x//p)):
                    pairs.setdefault(x,[]).append(p*q)
    # A third independent scan reads the smaller side of the quotient only.
    # Multiplicity at a repeated factor is one. The complementary side may miss c.
    probes={}
    for d in range(z+1,stop+1):
        for u in range(L//d+1,U//d+1):
            x=d*u
            q=low.get(x,0)
            if 1<q<=z and pulse(q,u) and d<=u//q:
                assert x not in probes
                probes[x]=(d,u//q)
    # Independent full labels and divisor-only count for the reference side.
    A,P,_,_,_,tags,trace=window(n,b,n,frozen(n))
    assert rows.keys()==A.keys()
    counters={c:Counter() for c in cuts}
    examples={}
    parity=Counter()
    for x,ps in A.items():
        k,j,_,ell,*_=tags[x]
        pure=(j==ell==0)
        assert (x in P)==(pure and k==1)
        twin_weight=(2 if k==2 else 0 if k in (1,3) else 1) if pure else 1
        parity['rows']+=twin_weight
        parity['P1']+=twin_weight*(x in P)
        a=low[x]
        assert rows[x]==[p for p in ps if p<=z]
        late=[p for p in ps if p>z]
        ds=hits.get(x,[])
        shifts=pairs.get(x,[])
        assert sorted(shifts+late)==ds
        assert all(pulse(d,x) for d in ds)
        assert all(pulse(d,a) for d in shifts)
        if 1<a<=z and late:
            p=late[0]
            r=x//(a*p)
            assert z<r<=n and sorted({p,r})==late and x==a*p*r
            assert p<=stop
        for c,h in counters.items():
            grid=sum(d<=c for d in ds)
            refund=sum(d<=c for d in shifts)
            single=int(n<a<x and x//a<=c)
            off=int(a==1)-grid
            on=off+refund+single
            marked=sum(d<=c for d in late)
            missed=int(a==1 and x not in P and marked==0)
            loss=marked*int(1<a<=z)
            assert grid==refund+marked and on==int(x in P)+missed-loss
            if loss or x in probes:
                p,r=probes[x]
                assert p<=r and p*r*a==x and z<p and r<=n
                assert sorted({p,r})==late
                for j,left in enumerate(bands):
                    value=(1+int(p<r<=c)) if p<=min(left,c) else 0
                    assert value<=loss
                    if left==bands[-1] or a*(left+1)*(left+1)>U:
                        assert value==loss
                    if value<loss:
                        assert a<=U//((left+1)*(left+1)) and left<p<=r
                    h['recovered_'+str(left)]+=value
            h['grid']+=grid
            h['unit']+=int(a==1)
            h['pair']+=refund
            h['single']+=single
            h['missed']+=missed
            h['loss']+=loss
            h['EFT_OFF']+=off
            h['EFT_ON']+=on
            if c==n:
                parity['base']+=twin_weight*on
                parity['full']+=twin_weight*(on+loss)
                parity['zero_prime_floor']+=on*(x not in P)
                if x in probes:
                    p,r=probes[x]
                    parity['P3_distinct']+=int(p<r)
                    parity['P3_diagonal']+=int(p==r)
                kind='loss' if loss else 'pair' if refund else 'single' if single else None
                if kind and kind not in examples:
                    d=ds[0]
                    examples[kind]=dict(x=x,offset=x-L,wave_slot=divmod(x,210),d=d,
                                        quotient_remainder=divmod(x,d),lower=a,
                                        digits=ds,low_pairs=shifts,proper=ps,RSC=tags[x])
    for c,h in counters.items():
        assert h['EFT_ON']+h['recovered_'+str(bands[-1])]==len(P)+h['missed']
        assert h['EFT_ON']==len(P)+h['missed']-h['loss']
        assert h['EFT_ON']==h['EFT_OFF']+h['pair']+h['single']
    assert counters[n]['missed']==0
    assert parity['P1']==parity['full']==0
    assert parity['base']==-parity['P3_diagonal']
    assert parity['zero_prime_floor']==-counters[n]['loss']
    assert counters[n]['loss']==2*parity['P3_distinct']+parity['P3_diagonal']
    tally.update(shells=1,rows=len(A),grid=counters[n]['grid'],cuts=len(cuts),
                 on_positive=int(counters[n]['EFT_ON']>0),off_positive=int(counters[n]['EFT_OFF']>0),
                 off_strictly_lower=int(counters[n]['EFT_OFF']<counters[n]['EFT_ON']))
    return dict(n=n,b=b,z=z,stop=stop,bands=bands,pairs_seen=len(probes),carried=len(A),truth=len(P),cuts=counters,parity=parity,
                examples=examples,rsc_sha256=trace['rsc_sha256'])


def run():
    tally=Counter()
    dense=[shell(n,tally) for n in range(8,1025)]
    records=[shell(n,tally) for n in (2310,10000,30030,100003,510510)]
    return dict(all_checks_ok=True,native_operator_receipts=dict(tally),
                dense=[8,1024],dense_sha256=sha256(json.dumps(dense,sort_keys=True).encode()).hexdigest(),
                samples=records,scope="Only the finite physical shell tests indicated here.")


if __name__=='__main__':
    assert __debug__
    print(json.dumps(run(),sort_keys=True,indent=2))
