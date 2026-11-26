"""Deterministic head-occupancy gap ceilings and a sealed exact audit."""
from b12_common import *
from b10_gap import lattice
from b8_t1 import primes,setup

def bands(z,last):
    out=[]
    while z<last:
        z=min(2*z,last);out.append(z)
    return out
def gap_gain(D):return 2*(D//2)*(D-D//2)
def weighted(blocks,cap,mode):
    return sum(min(cap,r['raw']) * gap_gain(r['D_'+mode]) for r in blocks)
def envelope(lo,hi,step,z,ps):
    first,n=lattice(lo,hi,step);last=isqrt(hi)
    lim=np.asarray(bands(z,last),np.int64);output=np.zeros((len(lim),7),np.int64)
    f=native('b12_caps').envelopes
    f.argtypes=[i64,i64,i64,U,i64,i64,i64,I,i64,I];f.restype=i64
    Q=max(z,root(hi**2,5))
    head=int(f(first,n,step,ps,len(ps),z,Q,lim,len(lim),output))
    assert head>0
    cuts=[z]+lim.tolist()
    data=[]
    for index,r in enumerate(output.tolist()):
        a,b=cuts[index:index+2]
        data.append(dict(lo=a,hi=b,raw=r[0],D_raw=r[1],depth_raw=r[2],certified_raw=r[3],
            D_grouped=r[4],depth_grouped=r[5],certified_grouped=r[6],
            C_raw=gap_gain(r[1]),C_grouped=gap_gain(r[4])))
    collapse=head*(head+1)
    results={}
    for tag in ('raw','grouped'):
        difference=[collapse-weighted(data,head,tag)]
        pair=[]
        for j,b in enumerate(data[:-1]):
            left,right=data[:j+1],data[j+1:]
            cost=sum(min(head,sum(a['raw'] for a in g))*gap_gain(g[-1]['D_'+tag]) for g in (left,right))
            pair.append([b['hi'],cost])
        # Select the least of all partitions of the base dyadic prime bands.
        dp=[(0,[])]
        for end in range(1,len(data)+1):
            opts=[]
            for start in range(end):
                g=data[start:end];price=min(head,sum(r['raw'] for r in g))*gap_gain(g[-1]['D_'+tag])
                opts.append((dp[start][0]+price,dp[start][1]+[g[-1]['hi']]))
            dp.append(min(opts))
        results[tag]=dict(dyadic=collapse-difference[0],bisections=pair,optimal=dp[-1][0],cuts=dp[-1][1])
    return dict(lo=lo,hi=hi,step=step,z=z,Q=Q,head=head,collapse=collapse,bands=data,budgets=results)
def exact_stages(state,order,ps,hdr):
    f=native('b12_caps').staged
    f.argtypes=[i64,B,U,i64,W];f.restype=i64
    out=np.zeros((len(ps),3),np.uint64)
    assert f(len(state),state,order,len(ps),out)==hdr['head']
    exact=[]
    for r in hdr['bands']:
        a,b=[int(ps.searchsorted(r[k],'right')) for k in ('lo','hi')]
        k=int(out[a:b,0].sum());C=int(out[a:b,1].max()) if b>a else 0;G=int(out[a:b,2].sum())
        assert C<=min(r['C_raw'],r['C_grouped']) and k<=r['raw']
        exact.append(dict(lo=r['lo'],hi=r['hi'],kill=k,exact_C=C,exact_budget=k*C,spend=G))
    gain=sum(b['spend'] for b in exact);budget=sum(b['exact_budget'] for b in exact)
    assert gain<=budget and sum(g['kill'] for g in exact)+int((state==1).sum())==hdr['head']
    return dict(actual_W=int((state==1).sum()),gain=gain,exact_budget=budget,stages=exact)

