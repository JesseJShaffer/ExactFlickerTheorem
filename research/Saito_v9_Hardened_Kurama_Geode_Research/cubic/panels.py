"""Certified full oriented hyperbola using BMOR Theorems 1.2 and 1.9."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from bounds import S, ceildiv, jacobi, log_lo, loglog_upper_ratio

def down(x):
    return x.numerator*S//x.denominator

def up(x):
    return ceildiv(x.numerator*S,x.denominator)

def panel_ends(y,end,ratio):
    l=y
    while l<end:
        l=min(end,ceildiv(l*ratio[0],ratio[1]))
        yield l


MESHES=((17,16),(9,8),(5,4),(2,1),(4,1),(8,1),(16,1))


def seam_mass(d, prefixes, front):
    """Return intersections of complete positive pair-sum enclosures on the selected meshes."""
    y,z=d*d,d**6
    assert 100<d<=10**4 and d%2
    phi=sum(jacobi(r,d)!=0 for r in range(d))
    sizes={k:sum(jacobi(r,d)==k[0] and (not k[1] or jacobi(r*r-1,d)>=0)
                 for r in range(d)) for k in prefixes[y]}
    assert sizes[1,True]==sizes[-1,True]
    def invlog(n):return F(S,log_lo(n))
    def invroot(n):return F(S,isqrt(n*S*S))

    @lru_cache(maxsize=None)
    def interval(lo,hi,k):
        if hi<=lo:return 0,0
        if hi<=front:
            lc,ll=prefixes[lo][k]
            hc,hl=prefixes[hi][k]
            return hl-ll,hl-ll+hc-lc
        if lo<front<hi:
            a,b=interval(lo,front,k)
            c,e=interval(front,hi,k)
            return a+c,b+e
        mid=10**12
        if lo<mid<hi:
            a,b=interval(lo,mid,k)
            c,e=interval(mid,hi,k)
            return a+c,b+e
        # Main term |S|/phi times log(log hi/log lo).
        lx,ly=log_lo(lo),log_lo(hi)
        main_lo=F(sizes[k]*(log_lo(ly)-log_lo(lx+2)-2),phi*S)
        main_hi=F(sizes[k]*(log_lo(ly+2)+2-log_lo(lx)),phi*S)
        errors=[]
        if hi<=mid:
            # 2.072 sqrt(t) per class. The integrand of the partial summation
            # error is bounded by (1/log l + 1/log² l) t^(-3/2).
            rootdiff=invroot(lo)-F(S,isqrt(hi*S*S)+1)
            e=invroot(lo)*invlog(lo)+invroot(hi)*invlog(hi)
            e+=2*rootdiff*(invlog(lo)+invlog(lo)**2)
            errors.append(F(2072,1000)*e)
        if lo>=8*10**9:
            # t/(840 log t) per class. Integrating the absolute error
            # gives 1/l - 1/h + (3/(2l²)) + (1/(2h²)), l,h logs.
            e=invlog(lo)-F(S,ly+2)+F(3,2)*invlog(lo)**2+F(1,2)*invlog(hi)**2
            errors.append(e/840)
        if not errors:
            raise ValueError('outside verified progression ranges')
        eps = sizes[k]*min(errors)
        return max(0,down(main_lo-eps)),min(up(main_hi+eps),up(loglog_upper_ratio(lo,hi)))

    # Price the full clipped GPF interval (a, Z/a] at each LPF panel.
    estimates=[]
    for ratio in MESHES:
        bounds={s:[0,0] for s in (-1,1)}
        nodes=list(panel_ends(y,isqrt(z),ratio))
        for s in (-1,1):
            left=y;lows=[];highs=[]
            for right in nodes:
                al,ah=interval(left,right,(s,True))
                t,r=divmod(z,30*d);cof,rem=divmod(z,right)
                assert t*(30*d)+r==z and right*cof+rem==z
                bl,_=interval(right,cof,(s,False))
                _,bh=interval(left,z//left,(s,False))
                bounds[s][0]+=al*bl//S
                bounds[s][1]+=ceildiv(ah*bh,S)
                lows.append(bl);highs.append(bh);left=right
            for i in range(len(nodes)-2,-1,-1):lows[i]=max(lows[i],lows[i+1])
            for i in range(1,len(nodes)):highs[i]=min(highs[i],highs[i-1])
            lows.append(0);highs.append(0);pl=ph=0
            for i,u in enumerate(nodes):
                al,ah=interval(y,u,(s,True))
                pl+=(lows[i]-lows[i+1])*al//S;ph+=ceildiv((highs[i]-highs[i+1])*ah,S)
            bounds[s]=[max(pl,bounds[s][0]),min(ph,bounds[s][1])]
        estimates.append(bounds)
    return {s:(F(max(row[s][0] for row in estimates),S),F(min(row[s][1] for row in estimates),S))
            for s in (-1,1)}
