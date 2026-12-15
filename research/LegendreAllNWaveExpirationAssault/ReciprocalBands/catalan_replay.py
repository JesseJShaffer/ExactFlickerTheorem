"""Pronic tangent to the exact two-lane Catalan weight, on odd physical slots."""
from collections import Counter,defaultdict
from math import isqrt
from signed_shell import collect, frozen, pulse, registers, floor_root

def chi4(x):
    return 0 if pulse(2,x) else 1 if x%4==1 else -1

def catalan(n,W):
    c=n*(n+1)
    den=10_000_000_000_000_000
    cells=defaultdict(Counter)
    seen={}
    sample=[]
    bank=frozen(n)
    low=floor_root(n,5)
    small=[p for p in bank if p<=isqrt(n) and not pulse(p,W)]
    raw=Counter()
    for x,a,f in collect(n,bank,pulse):
        if not x&1:
            continue
        p=min(f)
        m=x//a
        if a>1:
            assert a>n and m<=n and a not in seen
            seen[a]=m
        sign=chi4(x)
        assert sign==chi4(m)*chi4(a)
        reg=registers(f)
        key=str((reg[0],reg[1],reg[3],reg[5],reg[6],sign))
        cell=cells[key]
        cell['count']+=1
        assert 2*c*x-c*c==x*x-(x-c)*(x-c)
        w,d=divmod(den*(2*c*x-c*c),x*x)
        cell['meter_lo']+=w
        cell['meter_hi']+=w+int(d!=0)
        cell['raw_chiral_lo']+=sign*w
        # Use independent fixed source clips for W-conditioned P-2 rows.
        if a>1 and m in small and m==p:
            raw[m]+=1
            if n==W==210 and p==11:
                sample.append(dict(x=x,wave_slot=divmod(x,W),p=p,a=a,rem=x-p*a,chi=sign,
                                   indexed=reg,factors=list(f.items())))
        if len(f)==sum(f.values()) and len(f)<=4:
            assert sum(p<=low for p in f)<4
    by_column=Counter()
    # A candidate u>N in a P-2 column has sqrt(u)<=n, so the frozen prefix suffices.
    for p in small:
        for a in range(n*n//p+1,(n*n+2*n)//p+1):
            assert a>n
            for b in bank:
                if b*b>a:
                    by_column[p]+=1
                    break
                if pulse(b,a):
                    break
            else:
                by_column[p]+=1
    assert raw==by_column
    if n==W==210:
        assert [s['a'] for s in sample if s['wave_slot'][0]==210]==[4013,4019,4021,4027]
    S=Counter()
    for h in cells.values():
        assert (h['count']-1)*den<h['meter_lo']<=h['meter_hi']<=h['count']*den
        S.update(h)
    assert S['count']==n and (n-1)*den<S['meter_lo']<=S['meter_hi']<=n*den
    return dict(n=n,W=W,den=den,cells=len(cells),ON_recovered=(S['meter_lo']+den-1)//den,
                count=S['count'],OFF_pooled_signed_floor=S['raw_chiral_lo']//den,
                total_defect_upper=n*den-S['meter_lo'],small_sources=len(small),
                small_P2=sum(raw.values()),unique_exterior=len(seen),sample=sample)

def catalan_batch():
    return [catalan(n,w) for n,w in [(3,2),(11,6),(30,30),(210,210),(2310,2310),
                                  (30030,30030),(100003,2310)]]

if __name__=='__main__':
    for d in catalan_batch():
        print(d)
