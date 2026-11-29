"""Whole open square shell: full guarded incidence moments and five physical Burau charts."""
from common19 import *
def pincer(v):
    q,l,b,s=map(int,v)
    if not q:return [0,0]
    lo=max(-(-q*q//l),-(-q//b),q-(l-q)//2);hi=q-((l-q+b-1)//b)
    assert lo<=s<=hi
    return [lo,hi]
def run():
    archive=read(B14/'t1_prospective.json');out=[]
    lib=kernel('b19_shell');fn=lib.full_shell;u=ctypes.c_uint64;p=ctypes.c_void_p
    fn.argtypes=[u,u,u,p,ctypes.c_int,u,p,p,p];fn.restype=None
    for S in (10**7,10**8,10**9,10**10):
        n=(S+1)**2-1;c=root(n,3);z=math.isqrt(math.isqrt((c+1)**3-1))
        cuts=sorted(set([c,S]+[z*2**j for j in range(1,40) if z*2**j<S]));st=len(cuts)
        ends=np.asarray(cuts,np.uint64);values=np.zeros(24+st,np.uint64);costs=np.zeros((6,st),np.uint64);w=np.zeros(1,np.uint64)
        width=8192 if S>=10**10 else 256
        fn(S,z,c,ends.ctypes.data,st,width,values.ctypes.data,costs.ctypes.data,w.ctypes.data)
        T=int(values[0]);pi=int(values[23]);hist=[list(map(int,values[1+4*i:5+4*i])) for i in range(4)]
        b=[pincer(v) for v in hist];a,h,x,allc=hist
        assert T-a[0]-h[0]+x[0]==pi==T-allc[3]==T-a[3]-h[3]+x[3]
        low=T-b[0][1]-b[1][1]+b[2][0];assert low<=pi
        A=[]
        for anchor,ds in zip((210,2310,4620,30030,60060),costs):
            rows=[dict(hi=int(y),raw=int(v),D=int(k)) for y,v,k in zip(cuts,values[24:],ds)]
            dp=optimize(rows,T);A.append(dict(anchor=anchor,stages=rows,optimal=dp['optimal'],cuts=dp['cuts']))
        single=[dict(hi=int(y),raw=int(v),D=int(k)) for y,v,k in zip(cuts,values[24:],costs[5])]
        actual=optimize(single,T)
        assert np.all(costs[5]<=costs[:5]) and actual['optimal']<=min(a['optimal'] for a in A)
        ref=next((v for v in archive if v['s']==S),None)
        if ref:assert ref['survivors']==pi and ref['m']==T
        assert 0<int(w[0])<2*S+1 and pi>0
        out.append(dict(S=S,T=T,z=z,c=c,primes=pi,offset=int(w[0]),moments=hist,pincers=b,prime_floor=low,anchors=A,tile_width_odd=width,singleton=dict(stages=single,optimal=actual["optimal"],cuts=actual["cuts"]),coarse_one_block=(T-pi)*2*(T//2)*(T-T//2)))
        print('Verified shell',S,pi,low,flush=True)
    return out
if __name__=='__main__':run_mode('t1',run)

