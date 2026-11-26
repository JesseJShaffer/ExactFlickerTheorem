"""Oracle-free head-block and period-only certificates."""
from b13_common import *
from b12_budget import bands,gap_gain

def optimize(stages,m):
    dp=[(0,[])]
    for j in range(1,len(stages)+1):
        K=0;opts=[]
        for i in range(j-1,-1,-1):
            K+=stages[i]['raw']
            cost=min(m,K)*gap_gain(stages[j-1]['D'])
            opts.append((dp[i][0]+cost,dp[i][1]+[stages[j-1]['hi']]))
        dp.append(min(opts))
    return {'optimal':dp[-1][0],'cuts':dp[-1][1],'ratio':ratio(dp[-1][0],m*(m+1))}

def period_sum(length,ps,left,right):
    """Sum floor((length-1)/p)+1 by quotient groups at large p."""
    n=length-1
    split=min(right,max(left,int(ps.searchsorted(isqrt(n),'right'))))
    v=right-left+int((n//ps[left:split].astype(np.int64)).sum())
    if split<right:
        divs=np.arange(1,n//int(ps[split])+1,dtype=np.int64)
        top=np.minimum(right,np.searchsorted(ps,n//divs,'right'))
        v+=int((top-split).sum())
    return v
def symbolic(n,m,ps,z,limits):
    depth=m.bit_length()
    ix=ps.searchsorted([z,*limits],'right').tolist()
    @functools.lru_cache(None)
    def tally(length,i):return period_sum(length,ps,ix[i],ix[i+1])
    raw=[tally(n,i) for i in range(len(limits))]
    prev=0;rows=[]
    for i,end in enumerate(limits):
        prev+=raw[i]
        rows.append(dict(lo=([z]+limits)[i],hi=end,raw=raw[i],D=min(m,prev)+1,
                         depth=None,certified=0))
    for d in range(depth+1):
        blocks=1<<d;h=m//blocks
        if not h or ix[1]-ix[0]>=h:break
        width=(m+blocks-1)//blocks;length=n-m+width;inc=0
        for i,r in enumerate(rows):
            if ix[i+1]-ix[0]>=h:break
            inc+=tally(length,i)
            if inc>=h:break
            # Every block is occupied. Either an internal gap spans at most
            # two neighboring blocks, or a sentinel gap spans a single block.
            D=min(m+1,2*width-1 if blocks>1 else width)
            if D<r['D']:r.update(D=D,depth=d,certified=blocks)
    return dict(stages=rows,**optimize(rows,m))

def sweep(lo,hi,step,z,ps,powers,base):
    first,n=lattice(lo,hi,step);lim=bands(z,isqrt(hi));end=np.array(lim,np.int64)
    qs=np.array([max(z,root(base**g,100)) for g in powers],np.int64)
    out=np.empty((len(qs)*(2 if step==6 else 1),len(end),5),np.int64)
    f=native('b13_caps').profiles;f.argtypes=[i64,i64,i64,U,i64,i64,I,i64,I,i64,I];f.restype=i64
    m=int(f(first,n,step,ps,len(ps),z,qs,len(qs),end,len(end),out))
    assert m>0
    variants=[]
    for v,grid in enumerate(out.tolist()):
        rows=[]
        for i,(raw,D,d,qualified,capacity) in enumerate(grid):
            blocks=1<<d
            rows.append(dict(lo=([z]+lim)[i],hi=lim[i],conductor_width=lim[i]-([z]+lim)[i],
                         raw=raw,D=D,depth=d,certified=qualified,blocks=blocks,
                         head_widths=[m//blocks,(m+blocks-1)//blocks],capacity=capacity))
        variants.append(dict(gamma=powers[v%len(qs)],Q=int(qs[v%len(qs)]),levels=1+v//len(qs),
                             stages=rows,**optimize(rows,m)))
    result=dict(lo=lo,hi=hi,m=m,collapse=m*(m+1),n=n,z=z,variants=variants)
    if step==2:result['symbolic']=symbolic(n,m,ps,z,lim)
    return result
