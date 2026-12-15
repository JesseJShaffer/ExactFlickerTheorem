"""Generated stages, conditioned slots, source valuations and independently clipped triples."""
from bisect import bisect_right
from collections import Counter
from hashlib import sha256
from math import isqrt, prod


def pulse(p, x):
    return x // p - (x-1) // p


def bank(top):
    """#171 extendBankLead. Extend a frozen prefix only to its square horizon."""
    if top < 2:
        return []
    m = isqrt(top)
    prior = bank(m)
    def live(x):
        for p in prior:
            if p*p > x:
                break
            if pulse(p, x):
                return False
        return True
    return prior + [x for x in range(m+1,top+1) if live(x)]


def root3(x):
    l, h = 0, 1
    while h*h*h <= x:
        l,h = h,h+h
    while h-l > 1:
        mid = (l+h)//2
        if mid*mid*mid <= x:
            l = mid
        else:
            h = mid
    assert l*l*l <= x < h*h*h
    return l


class Stage:
    def __init__(self,n,ps):
        self.n = n
        self.head = ps[:n+1]
        self.W = prod(self.head)
        self.end = (9*ps[n+1]*ps[n+1]*self.W+3)//4
        self.prev = max((9*ps[n]*ps[n]*prod(self.head[:-1])+3)//4,4483 if n==3 else 0)
        self.U = (self.end+2)*self.W-1
        self.z = root3(self.U)
        self.y = root3(self.U//(self.z+1))
        self.mid = ps[n+1:bisect_right(ps,self.y)]
        self.unit = [False]+[all(not pulse(p,x) for p in self.head)
                             for x in range(1,self.W)]
        self.phi = prod(p-1 for p in self.head)
        assert sum(self.unit)==self.phi
        assert (self.W,self.y,self.z)=={3:(210,37,228),4:(2310,117,1265),5:(30030,412,8370)}[n]

    def bounds(self):
        return dict(n=self.n,W=self.W,scanEnd=self.end,previous=self.prev,scanTop=self.U,
                    scanY=self.y,scanCut=self.z,phi=self.phi)

    def fresh(self,t):
        L = t*self.W
        u = isqrt(L)
        return (1<=t<=self.end and self.prev<t*self.head[-1] and
                u*u<L and L+2*self.W<=(u+1)*(u+1))


def triple_grid(s,t,ps):
    """At most one b at fixed a,p since a*p exceeds the two-wave width."""
    W = s.W
    U = (t+2)*W-1
    assert (s.y+1)*(s.z+1)>2*W
    rows = []
    for a in ps[bisect_right(ps,s.y):bisect_right(ps,isqrt(U//(s.z+1)))]:
        wave,slot = divmod(U,a)
        limit = min(isqrt(U//2),wave//a)
        for p in ps[bisect_right(ps,s.z):bisect_right(ps,limit)]:
            b,r = divmod(wave,p)
            if slot+a*r < 2*W and a*b>=2*p and s.unit[b%W]:
                rows.append((a,p,b))
    return rows


def placed(s,t,ps):
    """Horizontal source sets, complete power towers, vertical excess and recovered cofactor."""
    assert s.fresh(t)
    W,L,U = s.W,t*s.W,(t+2)*s.W-1
    assert U<=s.U and ps[-1]>=(s.y+1)*(s.y+1)
    rem = {x:x for x in range(L,U+1) if s.unit[x%W]}
    factors = {x:{} for x in rem}
    assert len(rem)==2*s.phi
    for p in ps[len(s.head):bisect_right(ps,isqrt(U))]:
        for u in range((L-1)//p+1,U//p+1):
            x = p*u
            if x not in rem:
                continue
            v,e,power = rem[x],0,1
            while pulse(p,v):
                v //= p
                e += 1
                power *= p
            assert e>0 and pulse(power,x) and not pulse(power*p,x)
            factors[x][p] = e
            rem[x] = v
    P = sum(x==v for x,v in rem.items())
    rows,spill = [],[]
    shapes = Counter()
    for x,v in rem.items():
        hits = factors[x]
        if v>1:
            assert v*v>U and v not in hits
            hits[v]=1
        assert prod(p for p,e in hits.items() for _ in range(e))==x
        shapes[','.join(map(str,hits.values()))]+=1
        for p in hits:
            u = x//p
            if p<=s.z or 2*p>u:
                continue
            cof = hits.copy()
            cof[p]-=1
            if not cof[p]:
                del cof[p]
            if min(cof)>s.y and sum(cof.values())>1:
                spill.append((p,u))
            for a in cof:
                if a>s.y and a*a<=u:
                    rows.append((a,p,u//a))
    assert shapes['1']==P
    rows.sort()
    assert rows==triple_grid(s,t,ps) and len(set(rows))==len(rows)
    mid_ranks=Counter()
    owned=[]
    for a,p,b in rows:
        assert s.y<b<(s.y+1)*(s.y+1)
        dep=sum(pulse(q,b) for q in s.mid)
        mid_ranks[dep]+=1
        assert dep<=3 and (dep==0)==(ps[bisect_right(ps,b)-1]==b)
        if dep==0:
            owned.append((p,a*b))
    assert sorted(owned)==sorted(spill)
    a,p,b=max(rows,key=lambda row:sum(pulse(q,row[2]) for q in s.mid))
    x=a*p*b
    w,r=divmod(U,a)
    example=dict(x=x,block_wave=x//W,block_slot=x%W,t_wave=w,r_slot=r,
                 source=p,cofactor=x//p,a=a,b=b,rem=U-x,powers=list(factors[x].items()),
                 mid_sources=[q for q in s.mid if pulse(q,b)])
    assert U==a*w+r and x==p*(a*b) and U-x==r+a*(w%p)
    if t==294800:
        assert (a,p,b)==(127,1277,4199)
    return rows,dict(stage=s.bounds(),t=t,L=L,U=U,N=isqrt(L),blockPure=P,
                cap2Card=len(rows),spill4=len(spill),rank_hist=dict(mid_ranks),
                exponents_in_source_order=dict(shapes),example=example,
                triples_sha256=sha256(str(rows).encode()).hexdigest())


def stage_three_waves(s,ps):
    """Two independent banks. P-1 by placed unit-slot masks, triples by the product grid."""
    W,top = s.W,s.U
    assert s.n==3 and ps[-1]*ps[-1]>=top
    starts=(s.prev//s.head[-1])+1
    # For x=p*u on a unit lane, u is also on a unit lane. Strike p only from p*p.
    live=sum(1<<r for r in range(W) if s.unit[r])
    waves=[live]*(s.end+2)
    hits=0
    for p in ps[len(s.head):bisect_right(ps,isqrt(top))]:
        for u in range(max(p,(starts*W-1)//p+1),top//p+1):
            if s.unit[u%W]:
                j,r=divmod(p*u,W)
                waves[j]&=~(1<<r)
                hits+=1
    # No clipping to a specific start. Push each labelled hit to its own wave.
    grid=[[] for _ in waves]
    for a in ps[bisect_right(ps,s.y):bisect_right(ps,isqrt(top//(s.z+1)))]:
        for p in ps[bisect_right(ps,s.z):bisect_right(ps,min(isqrt(top//2),top//(a*a)))]:
            lo=max(a,(2*p+a-1)//a,(starts*W-1)//(a*p)+1)
            for b in range(lo,top//(a*p)+1):
                if s.unit[b%W]:
                    assert s.y<b<(s.y+1)*(s.y+1)
                    grid[(a*p*b)//W].append((a,p,b))
    primes=set(ps[:bisect_right(ps,(s.y+1)*(s.y+1))])
    stats=[(waves[j].bit_count(),len(rs),sum(b in primes for a,p,b in rs),
            sum(pulse(s.mid[0],b) for a,p,b in rs)) for j,rs in enumerate(grid)]
    return stats,grid,hits
