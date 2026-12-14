"""Continuous signed-sector thresholds with rational matrix inversion bounds."""
from arch import F,S,Z,iv,add,sub,scale,times,sector
from math import factorial
def inverse(mat):
    n=len(mat)
    a=[[F(x) for x in row]+[F(i==j) for j in range(n)] for i,row in enumerate(mat)]
    for i in range(n):
        pivot=a[i][i]; assert pivot>0
        a[i]=[x/pivot for x in a[i]]
        for k,r in enumerate(a):
            if k!=i:
                v=r[i]; a[k]=[x-v*y for x,y in zip(r,a[i])]
    return [r[n:] for r in a]
def bracket_inverse(m):
    mid=[[(a+b)//2 for a,b in row] for row in m]
    err=[sum(max(v-a,b-v) for v,(a,b) in zip(row,ranges)) for row,ranges in zip(mid,m)]
    def side(s):
        return inverse([[v+(s*err[i] if i==j else 0) for j,v in enumerate(row)] for i,row in enumerate(mid)])
    lo=side(1); hi=side(-1)
    d=[hi[i][i]-lo[i][i] for i in range(len(lo))]
    assert min(d)>=0
    return [[(iv(S*(v-(d[i]+d[j])/2))[0],iv(S*(v+(d[i]+d[j])/2))[1]) for j,v in enumerate(row)] for i,row in enumerate(lo)]
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):r[i+j]+=x*y
    return r
def cheb(par):
    l=[[1],[1,1]] if par==1 else [[1],[2,2]]
    for _ in range(6 if par==1 else 5):
        out=mul([2,2],l[-1])
        for i,v in enumerate(l[-2]):out[i]-=v
        l.append(out)
    return [[x*(1 if par==1 and i==0 else 2) for x in row] for i,row in enumerate(l)]
def poly(m,par):
    inv=bracket_inverse(m); vs=cheb(par); p=[Z]*15
    for i,vi in enumerate(vs):
        for j,vj in enumerate(vs):
            z=mul(vi,vj)
            if par==-1:z=mul(z,[0,2,1])
            for k,a in enumerate(z):p[k]=add(p[k],scale(inv[i][j],a))
    return p
def horner(p,x):
    s=Z
    for a in reversed(p):s=add(times(s,x),a)
    return s
def cosht_sinhc(z,h):
    x=iv(h*z); a=times(x,x); b=scale(a,F(1,4)); t=Z;s=iv(1);ta=tb=iv(1)
    for i in range(1,13):
        ta=times(ta,a);tb=times(tb,b);t=add(t,scale(ta,F(1,factorial(2*i))));s=add(s,scale(tb,F(1,factorial(2*i+1))))
    return (t[0],t[1]+1),(s[0],s[1]+1)
def score(p,z,h):
    t,s=cosht_sinhc(z,h)
    for _ in range(3):s=times(s,s)
    return scale(times(s,horner(p,t)),2*h*h)
def receiver(lags,h,par):
    p=poly(sector(lags,par),par); deriv=[scale(v,i) for i,v in enumerate(p) if i]
    tmax=cosht_sinhc(F(1,2),h)[0][1]; segments=1
    while True:
        if all(horner(deriv,(tmax*i//segments,tmax*(i+1)//segments+1))[0]>0 for i in range(segments)):break
        segments*=2
        if segments>16384:raise ArithmeticError(('no derivative certificate',par,h,p))
    a,b=score(p,F(),h),score(p,F(1,2),h)
    if a[0]>S:kind='all';root=None
    elif b[1]<S:kind='empty';root=None
    else:
        assert a[1]<S<b[0]
        boxes=[]
        for endpoint in (1,0):
            l,r=0,1<<23
            while r-l>1:
                m=(l+r)//2
                sc=score(p,F(m,1<<24),h)
                if sc[endpoint]<S:l=m
                else:r=m
            boxes.append(l if endpoint else r)
        root=[(1<<23)+x for x in boxes];kind='unique crossing'
    return {'beta_band':kind,'beta_root_bracket_over_2^24':root,'score_center':a,'score_edge':b,'derivative_subintervals':segments}
