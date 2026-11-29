from core16 import *
from collections import Counter

def frechet(lo,hi):
    first=lo+(5-lo)%6
    x=np.arange(first,hi+1,6,dtype=np.int64)
    arrays=[];ps=primes(math.isqrt(hi+2));z=root(hi,4)
    for arm in (0,2):
        field=np.zeros(len(x),np.int32)
        for p0 in ps[2:]:
            p=int(p0);on=max(0,(p*p-first-arm+5)//6)
            j=on+(-(first+6*on+arm)*pow(6,-1,p))%p
            cells=field[j::p];cells[cells==0]=p
        arrays.append(field)
    a,b=arrays
    head=((a==0)|(a>z))&((b==0)|(b>z));x=x[head];a=a[head];b=b[head]
    signed=(a>0).astype(np.int8)+(b>0).astype(np.int8)-1
    H=-int(signed.sum());wins=int(np.sum((a==0)&(b==0)));fs={};gains=[]
    for W in (30,210,2310):
        cells=x//W;ix=np.r_[0,np.flatnonzero(np.diff(cells))+1]
        sums=np.add.reduceat(signed,ix,dtype=np.int64);F=int(np.maximum(0,sums).sum())
        assert H+F<=wins
        if fs:
            prevkey=list(fs)[-1];parent=child//(W//int(prevkey))
            bi=np.r_[0,np.flatnonzero(np.diff(parent))+1]
            P=np.add.reduceat(np.maximum(0,sub),bi);N=np.add.reduceat(np.maximum(0,-sub),bi)
            credit=int(np.minimum(P,N).sum())
            assert fs[prevkey]-F==credit
            gains.append([int(prevkey),W,credit,bool(H+F<=0<H+F+credit)])
        child=cells[ix];sub=sums;fs[str(W)]=F
    return dict(H=H,frechet=fs,credits=gains,wins=wins,m=len(x))

def factor(n):
    f=[];rest=n
    for pv in primes(math.isqrt(n)+1):
        p=int(pv)
        if p*p>rest:break
        if rest%p==0:
            e=0
            while rest%p==0:rest//=p;e+=1
            f.append((p,e))
    if rest>1:f.append((rest,1))
    return f

@functools.lru_cache(None)
def character_intersection(D,offsets):
    # Product character constraints pass through CRT by expanding each
    # 2*1_{chi=-1} = chi^2 - chi. This keeps cross-prime signs coupled.
    from itertools import product
    loc=[]
    for p,_ in factor(D):
        v=np.arange(p,dtype=np.int64)
        c=-np.ones(p,np.int8);c[0]=0;c[v[1:]**2%p]=1
        loc.append([c[(v+a)%p] for a in offsets])
    total=0
    for ex in product((1,2),repeat=len(offsets)):
        term=(-1)**ex.count(1)
        for cols in loc:
            v=np.ones(len(cols[0]),np.int8)
            for a,e in zip(cols,ex):v*=a if e==1 else a*a
            term*=int(v.sum())
        total+=term
    den=2**len(offsets);assert total%den==0
    return total//den

def second_floor(X):
    d=len(X);s=int(X.sum());sq=int(np.dot(X.astype(np.int64),X.astype(np.int64)))
    rad=(d-1)*(d*sq-s*s)
    floor=max(0,-((math.isqrt(rad)-s)//d))
    assert floor<=int(X.min())
    return [s,sq,floor]

def gate(D,q):
    fac=factor(D);assert all(e==1 for _,e in fac)
    ar=np.arange(D,dtype=np.int64);ch=np.ones(D,np.int8)
    for p,_ in fac:
        leg=-np.ones(p,np.int8);leg[0]=0
        r=np.arange(1,p,dtype=np.int64);leg[r*r%p]=1;ch*=leg[ar%p]
    live=(ch==-1)&(np.roll(ch,-2)==-1)
    live_count=character_intersection(D,(0,2))
    joint=character_intersection(D,(0,2,210,212))
    assert live_count==int(live.sum()) and joint==int((live&np.roll(live,-210)).sum())
    hi=q**3-3;wheel=math.prod(int(p) for p in primes(q-1))
    total=np.zeros(D,np.int16);rows=[]
    for r in range(210):
        if math.gcd(r*(r+2),210)>1:continue
        C=range(q*q+(r-q*q)%210,hi+1,210)
        X=np.zeros(D,np.int16);ledger=Counter();copies=[]
        for n in C:
            if math.gcd(n*(n+2),wheel)>1:continue
            copies.append(n);X+=np.roll(live,-n)
            if not live[n%D]:continue
            ledger['S']+=1;deaths=[]
            for j,t in enumerate((n,n+2)):
                fs=factor(t);assert all(e==1 for _,e in fs)
                deaths.append(len(fs)>1)
                if deaths[-1]:
                    p=fs[0][0];ledger[f"{'split' if ch[p]==1 else 'inert'}{j}"]+=1
            ledger['both']+=all(deaths);ledger['wins']+=not any(deaths)
        total+=X
        assert int(X[0])==ledger['S']
        costs=sum(ledger[t] for t in ('split0','split1','inert0','inert1'))
        assert ledger['wins']==ledger['S']-costs+ledger['both']
        moments=second_floor(X);assert moments[0]==len(copies)*live_count
        if D==163:
            assert moments[1]==sum(character_intersection(D,(0,2,b-a,b-a+2)) for a in copies for b in copies)
        rows.append(dict(r=r,n=len(C),copies=copies,moments=moments,ledger=dict(ledger),lower=int(X.min()),argmin=int(X.argmin()),cert=int(X.min())-costs+ledger['both']))
    cert=int(total.min())+sum(a['ledger'].get('wins',0)-a['ledger'].get('S',0) for a in rows)
    return dict(D=D,factors=fac,q=q,global_moments=second_floor(total),crt_mask_and_lag210=[live_count,joint],min_global=int(total.min()),cert=cert,at=int(total.argmin()),
       split_available=[int(p) for p in primes(math.isqrt(hi+2)) if p>=q and ch[p]==1],rows=rows)

def run():
    b=baseline('t2');windows=[];old={}
    for r in b['windows']:
        key=(r['X'],r['alpha'],r['place']);old[key]=r
        f=frechet(r['lo'],r['hi'])
        assert f['wins']==r['PA_PA'] and all(f['frechet'][w]==r['frechet'][w] for w in ('210','2310'))
    for ix in range(6,13):
        X=10**ix;shift=X
        for alpha in range(60,66):
            width=root(X**alpha,100)
            if alpha in (60,65):
                for tag,start in [('common_origin',X),('disjoint',shift)]:
                    lo=start+1;hi=start+width;z=root(hi,4);key=(X,alpha,tag)
                    f=frechet(lo,hi);gr=sweep(lo,hi,6,z,primes(math.isqrt(hi)),list(range(44,49)),hi)
                    assert gr['m']==f['m']
                    cost=[v for v in gr['variants'] if v['levels']==2]
                    vals=[[v['gamma'],v['Q'],v['ratio'],v['cuts']] for v in cost]
                    if key in old:
                        check={v['gamma']:v['ratio'] for v in old[key]['grouped'] if v['levels']==2}
                        assert all(check[g]==val for g,_,val,_ in vals if g in check)
                    windows.append(dict(X=X,alpha=alpha,place=tag,interval=[lo,hi],energy=vals,**f))
            shift+=width
    transitions=[]
    for tag in ('common_origin','disjoint'):
        for a in (60,65):
            rr=[r for r in windows if r['place']==tag and r['alpha']==a]
            for prev,now in zip(rr,rr[1:]):
                valid=[g for (g,_,v,_),(_,_,u,_) in zip(now['energy'],prev['energy']) if Q(v)<=Q(u)]
                suffix=[g for g in valid if all(h in valid for h in range(g,49))]
                transitions.append(dict(X=now['X'],alpha=a,place=tag,valid=valid,first=min(valid,default=None),suffix=min(suffix,default=None)))
    conductors=[163,10343,77683,85507]
    for cand in (100003,200003,1080703,1442491):
        d=cand
        while not (d%4==3 and len(factor(d))>1 and all(e==1 for _,e in factor(d))):d+=4
        conductors.append(d)
    records=[gate(d,q) for d in conductors for q in (11,13,17)]
    for r,v in zip(records,b['gate']):
        assert (r['D'],r['q'],r['min_global'])==(v['D'],v['q'],v['global_bound']['L_mm'])
        for a,z in zip(r['rows'],v['classes']):
            assert a['r']==z['r'] and a['lower']==z['L_mm'] and a['ledger'].get('wins',0)==z['pa']
    from critical16 import trace
    return dict(continuous_cells=trace(),windows=windows,B15_windows_checked=len(old),transitions=transitions,gate=records)
