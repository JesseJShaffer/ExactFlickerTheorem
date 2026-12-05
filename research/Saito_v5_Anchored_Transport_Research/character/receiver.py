"""Explicit harmonic-mass implications and finite real-character checks."""
from bisect import bisect_right
from fractions import Fraction as F
from math import isqrt
from common import S, ceildiv, interval, jacobi, log_lo

def logs(n,d):
    return log_lo(n)-log_lo(d)-2,log_lo(n)-log_lo(d)+2

def gated(t,den):
    # f(t/den)=log(t/(2 den)) - 1/2 log((t-den)/den).
    a,b=logs(t,2*den);c,d=logs(t-den,den)
    return a-ceildiv(d,2),b-c//2

def thresholds():
    den=256
    # Entries are lower tick bounds on the LPF prefix price and GPF mass.
    rows={}
    for key,l,u in [('lower',2,4),('cross',4,6)]:
        pairs=sorted((gated(i if key=='lower' else 8*den-i-1,den)[0],max(0,logs(i+1,i)[0]))
                     for i in range(l*den,u*den))
        costs=[x for x,_ in pairs]
        suffix_weight=[0]*(len(pairs)+1)
        suffix_cost=[0]*(len(pairs)+1)
        for j in range(len(pairs)-1,-1,-1):
            x,w=pairs[j]
            suffix_weight[j]=suffix_weight[j+1]+w
            suffix_cost[j]=suffix_cost[j+1]+w*x
        rows[key]=(costs,suffix_weight,suffix_cost)
    fmax=gated(4,1)[1]
    def integral(key,x):
        costs,weight,cost=rows[key]
        i=bisect_right(costs,x)
        return cost[i]-x*weight[i]
    def slack(key,H):
        # H, u, v are ticks. Each cell bounds h1 in [u,v], h2<=H-u.
        lowest=None
        for i in range(512):
            u=H*i//512; v=ceildiv(H*(i+1),512)
            h2=H-u
            top=max(0,fmax-v)
            low=max(0,integral('lower',v)-v*top)
            cr=max(0,integral('cross',v)-h2*top)
            # Twice (I-3A), where A_lo<=h1²/2, A_cross<=h1*h2.
            double={'lower':2*low-3*v*v,'cross':2*cr-6*v*h2,
                    'full':2*(low+cr)-3*v*v-6*v*h2}[key]
            lowest=double if lowest is None else min(lowest,double)
        return lowest
    output={}
    for key in ('lower','cross','full'):
        lo,hi=0,20000
        while hi-lo>1:
            m=(lo+hi)//2
            if slack(key,m*S//100000)>0:lo=m
            else:hi=m
        H=lo*S//100000
        v=slack(key,H)
        assert v>0
        output[key]=dict(mass_strict_lower=str(F(H,S)),
                         twice_I_minus_6A_margin=interval(F(v,S*S),F(v,S*S))[0],
                         all_inert_I_liminf=interval(F(integral(key,0) if key!='full'
                              else integral('lower',0)+integral('cross',0),S*S),F(1))[0])
    return dict(mesh_per_exponent=den,h1_grid_cells=512,receivers=output)


def zero_free(d):
    """On real s in [1/2,1], enclose L(s,chi)/s via the first-period prefix integral."""
    prec=10**16
    total=0
    prefix=[0]
    for n in range(1,d+1):
        total+=jacobi(n,d)
        prefix.append(total)
    assert total==0
    low_value=min(prefix)
    if low_value==0:
        return dict(D=d,region='all real s>0',reason='nonnegative periodic prefix and first prefix positive')
    mean=F(sum(prefix[:d]),d)
    assert mean>0
    local=F(0); low_centered=F(0)
    for step in prefix[:d]:
        local+=step-mean
        low_centered=min(low_centered,local)
    assert local==0
    den=128
    left=den//2
    def powers(n):
        # Outward root bounds for n^(-1/den), then outward multiplication
        # from n^(-1/2) to n^(-1) at all grid points.
        b,c=prec//n,ceildiv(prec,n)
        for _ in range(den.bit_length()-1):
            b=isqrt(b*prec)
            c=isqrt(c*prec)+1
        first=isqrt(prec**2//n)
        lo=[first];hi=[first+1]
        for _ in range(left,den):
            lo.append(lo[-1]*b//prec)
            hi.append(ceildiv(hi[-1]*c,prec))
        return lo,hi
    def certify(periods):
        end=periods*d
        vals=[0]*(den-left)
        oldlo,oldhi=powers(1)
        for n in range(1,end):
            newlo,newhi=powers(n+1)
            sign=prefix[n%d]
            for i in range(den-left):
                k=left+i
                if sign>0: vals[i]+=sign*(oldlo[i+1]-newhi[i+1])*den*k
                elif sign<0: vals[i]+=sign*(oldhi[i]-newlo[i])*den*(k+1)
            oldlo,oldhi=newlo,newhi
        lows=[]
        for i,v in enumerate(vals):
            k=left+i
            m=mean*F(oldlo[i+1]*den,prec*(k+1))
            m+=low_centered*F(oldhi[i],prec*end)
            lows.append(F(v,prec*k*(k+1))+m)
        return lows
    for periods in (1,2,4,8):
        cells=certify(periods)
        if min(cells)>0:break
    first=len(cells)
    while first>0 and cells[first-1]>0:first-=1
    assert first<len(cells)
    return dict(D=d,region_lower=str(F(left+first,den)),region_upper='1',
                L_over_s_lower_ticks=interval(min(cells[first:]),min(cells[first:]))[0],
                periods=periods,grid_denominator=den)
