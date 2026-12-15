"""Separate the two hands on physical rows, and keep the signed reference grid."""
from collections import Counter
from math import isqrt,prod
from bisect import bisect_right
from fractions import Fraction as Q


def collect(N,bank,pulse):
    """#171 frozen bank, #088 peel. A remaining prime above N is the unique GPF."""
    X=N*N
    for i in range(0,2*N,65536):
        a=X+i
        b=X+min(2*N,i+65536)
        rem=list(range(a+1,b+1))
        ff=[{} for _ in rem]
        for p in bank:
            if p>N:
                break
            for j in range(a//p+1,b//p+1):
                t=p*j-a-1
                v=rem[t]
                e=0
                while pulse(p,v):
                    e+=1
                    v//=p
                assert e
                rem[t]=v
                ff[t][p]=e
        for t,P in enumerate(rem):
            f=ff[t]
            if P>1:
                assert P>N
                f[P]=1
            yield a+t+1,P,f


def full(N,frozen,pulse,cube_root,registers,crest,verbose=False):
    X=N*N
    Y=X+2*N
    m=N//3
    H=2*N-m
    bank=frozen(max(200,N))
    cube=cube_root(Y)
    z=isqrt(N)
    Wvals=[(30,8,5),(210,48,7),(2310,480,11),(30030,5760,13)]
    for i,(W,phi,h) in enumerate(Wvals,3):
        assert W==prod(bank[:i]) and phi==prod(q-1 for q in bank[:i]) and bank[i-1]==h
    heads=sorted({5,7,11,13,17,23,31,47,71,101,z,cube})
    def depth(u,h):
        v=1
        for i in range(u+1):
            if v>u:
                return i
            v*=h+1
        raise AssertionError
    def birth(u,h):
        v=1
        a=bisect_right(bank,h)
        for i,p in enumerate(bank[a:]):
            if v*p>u:
                return i
            v*=p
        raise AssertionError
    head={h:dict(limit=depth(Y,h),pure=birth(Y,h),columns=depth(N,h),layers=Counter(),
                  mask=Counter(),pay=Counter(),repeats=0) for h in heads}
    records={W:{} for W,_,_ in Wvals}
    stats=Counter()
    charges=Counter()
    traces={}
    towers=Counter()
    two_hand=Counter()
    def price(p):
        return prod([p]*20).bit_length()-1
    for x,P,f in collect(N,bank,pulse):
        k,j0,_,ell,_,s,B=registers(f)
        n=k+2*B+3*ell
        w=k+j0+ell-s
        low=min(f)
        tier='P'+str(n) if n==w else 'M'+str(n)
        l=x-X
        hold=min(l,m)-max(0,l-H)
        assert 0<=hold<=m
        key='P1' if n==1 else tier
        stats[key]+=1
        if n==1:
            for h in heads:
                head[h]['layers'][key]+=1
            continue
        assert low<=N
        rate=price(P) if P>1 else 0
        co=x//P if rate else 0
        assert not rate or 2<=co<=N
        if rate:
            two_hand[n,w]+=1
            for q,e in f.items():
                if e>1:
                    assert prod([q]*e)<=co
                    for r in range(2,e+1):
                        towers[q,r]+=1
        for h in heads:
            if h>=low:
                break
            r=head[h]
            assert n<r['limit'] and w<=r['pure']
            r['layers'][key]+=1
            r['repeats']+=int(w<n)
            if rate:
                assert n-1<r['columns']
                r['mask'][key]+=1
                r['pay'][key]+=rate*hold
                assert h<z or n==2
                assert h<cube or n==2
        ds=[1]
        for p,e in f.items():
            start=ds[:]
            v=1
            for _ in range(e):
                v*=p
                ds.extend(d*v for d in start if d*v<=N)
        assert 2*len(ds)==prod(e+1 for e in f.values())
        js=ds[1:]
        assert not rate or co in js
        marks=[crest(j)-crest(j-1) for j in js]
        net=sum(marks)
        signal=hold*(rate*(crest(co)-crest(co-1)) if rate else 0)
        charges['baseline']+=signal-29*hold*net
        charges['cells']+=len(js)
        charges['charged']+=int(bool(rate))
        # First strikes on j and static anchor depth, keeping the generator and grid separate.
        killed=set()
        for W,phi,h in Wvals:
            D=W-phi
            primary=0
            for q in bank[:bisect_right(bank,h)]:
                for b in (q*q,q*q*q):
                    A=W*W if b==q*q else W*W*W
                    slot=x-(x//A)*A
                    assert pulse(b,x)==pulse(b,slot)
                if q in f:
                    killed.update(j for j in js if pulse(q,j))
            g=hold*(W*(len(js)-len(killed))-phi*len(js))
            b0=hold*net
            u=hold*rate*((W if co not in killed else 0)-phi)
            primary=u-D*signal
            grid=29*(g-D*b0)
            corr=primary-grid
            assert corr==(u-29*g)-D*(signal-29*b0)
            if W==30:
                assert all(mark==int(j not in killed)-int(sum(pulse(q,j) for q in (2,3,5))>=2)
                           for j,mark in zip(js,marks))
            if low>h:
                assert not killed and not corr and not primary and not grid
            if primary>0:
                assert n>=3 and sum(pulse(q,co) for q in (2,3,5))>=2
            if primary<0:
                assert co in killed
            if rate and n==2:
                assert primary<=0
            if rate and W==30030 and n>=3 and primary:
                label='positive' if primary>0 else 'negative'
                if label not in traces:
                    traces[label]=dict(x=x,wave=x//W,slot=x%W,j=co,p=P,rem=x-P*co,
                        hold=hold,rsc=list(registers(f)),factorization=list(f.items()),
                        mark=crest(co)-crest(co-1),raw_paid=primary,reference=grid)
            a=records[W].setdefault(key,Counter())
            a.update(primary=primary,grid=grid,signed=corr,physical_abs=abs(corr),
                     paid_abs=abs(primary),charged=int(bool(primary)),active=int(bool(corr)),
                     base=signal-29*b0,unit=u-29*g)
    comparisons={}
    for W,phi,h in Wvals:
        sums=Counter()
        for row in records[W].values():
            sums.update(row)
        assert sums['base']==charges['baseline']
        assert sums['signed']==sums['unit']-(W-phi)*sums['base']
        ranks=Counter()
        for key,row in records[W].items():
            if int(key[1:])>=3:
                ranks.update(row)
        comparisons[W]=dict(normalizer=(W-phi)*N*m,eft_on=sums['signed'],
            eft_off=sums['signed']-ranks['signed'],dropped=ranks['signed'],
            share=str(Q(ranks['paid_abs'],sums['paid_abs'])))
        if verbose:
            print(N,W,'count',ranks['charged'],sums['charged'],'paid_abs',ranks['paid_abs'],sums['paid_abs'],
                  'signed per Nm',*[str(Q(row['signed'],(W-phi)*N*m)) for row in [sums,ranks]],flush=True)
    if verbose:
        print('clear',N,[(h,dict(r['mask'])) for h,r in head.items() if h in (13,z,cube)],flush=True)
    assert sum(stats.values())==2*N
    bands={}
    for h in sorted({1,5,13,31,z}):
        for r in range(2,11):
            hits=sum(v for (q,e),v in towers.items() if r==e and q>h)
            early=0
            for q in bank:
                d=prod([q]*r)
                if d>N:
                    break
                if q>h:
                    early+=Y//d-X//d
            assert hits<=early
            assert (r-1)*prod([h]*(r-1))*early<=3*N
            assert (h.bit_length()-1)*prod([h]*(r-1))*early<=24*N
            bands[str(h)+'/'+str(r)]=[hits,early]
    if verbose:
        print('tower (q>13)',N,[bands['13/'+str(r)] for r in range(2,7)],flush=True)
    return dict(n=N,shell=stats,columns=charges,conditioned=head,by_W=records,comparisons=comparisons,example=traces,power_tails=bands,clocks={str(n)+'/'+str(w):v for (n,w),v in sorted(two_hand.items())})

def run(rulers,frozen,pulse,cube_root,registers,crest):
    rows={}
    checked=0
    for N in [210,1000,2310,8192,10000,30030,510510]:
        a=full(N,frozen,pulse,cube_root,registers,crest)
        rows[N]=a
        if N in rulers['rows']:
            row=rulers['rows'][N]
            base=Q(row['pay'][0])-Q(row['grid'][0])
            assert base==a['columns']['baseline']
            for i,W in enumerate(a['comparisons'],4):
                u=Q(row['pay'][i])-Q(row['grid'][i])
                checked+=1
                c=a['comparisons'][W]
                assert (u-base)*c['normalizer']==c['eft_on']*N*(N//3)
    assert checked==24
    return dict(rows=rows,scope="P is pure, M is mixed/repeated. Charges aggregate all cells at one physical address before absolute value. EFT-OFF discards total ranks >=3. Tower counts are prime-power incidences, one address may contribute several.",verified_earlier_bills=checked)
