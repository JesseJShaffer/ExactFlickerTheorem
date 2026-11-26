"""Resolve the fixed-depth ceiling using the same guarded shell and four cutoffs."""
from b13_budget import *
def build():
    original=sealed(D,'t1');ps=primes(10**9+4,'native',setup());output=[]
    f=native('b13_caps').depth_trace
    f.argtypes=[i64,i64,i64,U,i64,i64,I,i64,I,i64,I];f.restype=i64
    for r in original:
        if r['scale']!=10**9:continue
        s=r['s'];z=r['z'];p=ps[:ps.searchsorted(s,'right')]
        first,n=lattice(r['lo'],r['hi'],2);variants=r['variants'];m=r['m']
        qs=np.array([v['Q'] for v in variants],np.int64)
        lim=np.array([j['hi'] for j in variants[0]['stages']],np.int64)
        assert 16*(1<<22)<=m
        arr=np.zeros((4,4,len(lim),5),np.int64)
        assert f(first,n,2,p,len(p),z,qs,len(qs),lim,len(lim),arr)==m
        levels=[]
        for d,bycut in enumerate(arr.tolist(),19):
            vs=[]
            for v,stage in zip(variants,bycut,strict=True):
                st=[]
                for old,(k,gap,depth,cert,cap) in zip(v['stages'],stage,strict=True):
                    b=1<<depth
                    st.append(dict(lo=old['lo'],hi=old['hi'],conductor_width=old['conductor_width'],
                        raw=k,D=gap,depth=depth,certified=cert,blocks=b,head_widths=[m//b,(m+b-1)//b],capacity=cap))
                if d==19:assert st==v['stages']
                vs.append(dict(Q=v['Q'],gamma=v['gamma'],levels=1,stages=st,**optimize(st,m)))
            levels.append(dict(depth_limit=d,variants=vs))
        output.append(dict(s=s,m=m,scale=r['scale'],levels=levels))
        print('depth extension',s,flush=True)
    return output
