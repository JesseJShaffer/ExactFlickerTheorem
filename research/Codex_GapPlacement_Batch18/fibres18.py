"""Preserve the complete ordered factor columns behind every old and destination read."""
from core18 import *
import zlib,base64,time
from b18_batch import cpu

def segment(first,last,ps):
    n=(last-first)//2+1
    f=np.ones((n,12),np.int64);e=np.zeros(f.shape,np.uint8)
    pn=ctypes.c_void_p;i=ctypes.c_int;fn=kernel('b18_factors').segment
    fn.argtypes=[ctypes.c_int64,i,pn,i,pn,pn,i];fn.restype=i
    used=fn(first,n,ps.ctypes.data,len(ps),f.ctypes.data,e.ctypes.data,12)
    assert 0<used<=12
    f=f[:,:used];e=e[:,:used]
    addresses=first+2*np.arange(n,dtype=np.int64)
    assert np.array_equal((f**e).prod(axis=1),addresses)
    assert np.all((f[:,1:]==1)|(f[:,1:]>f[:,:-1]))
    # The primorial lower bound is checked against the number of distinct sources.
    prime_products=np.array([math.prod(map(int,ps[:k])) for k in range(used+1)],np.int64)
    sizes=(e>0).sum(axis=1);assert np.all(prime_products[sizes]<=addresses)
    code=np.where(e.max(axis=1)>1,0,sizes)
    def packed(arr,kind):
        return base64.b64encode(zlib.compress(arr.astype(kind).tobytes(),1)).decode('ascii')
    meta=dict(first=first,n=n,columns=used,p_le_i64_zlib64=packed(f,'<i8'),depth_u8_zlib64=packed(e,'u1'))
    return (f,e,code),meta

@functools.lru_cache(None)
def inv_table(m):
    return np.array([pow(v,-1,m) if math.gcd(v,m)==1 else 0 for v in range(m)],np.int64)

def phases(addr,A,off,f,e):
    # For the lower arm addr = a. For the upper arm addr is also the donor a.
    tl,r=np.divmod(addr,A);ticks=compatible=0
    for i in range(f.shape[1]):
        powp=np.ones(len(addr),np.int64)
        for j in range(1,int(e[:,i].max())+1):
            keep=e[:,i]>=j
            powp[keep]*=f[keep,i];v=powp[keep];g=np.gcd(A,v);step=v//g
            phase=off-r[keep];assert np.all(phase%g==0)
            assert np.all(((A//g)*tl[keep]-phase//g)%step==0)
            ticks+=len(v)
            # Solve (A/g)*shift = 6/g (mod v/g) using the small modulus A/g.
            for div in np.unique(g):
                if 6%div:continue
                m=A//int(div);b=6//int(div);T=step[g==div]
                k=(-b*inv_table(m)[T%m])%m if m>1 else 0
                ds=(b+k*T)//m
                assert np.all((m*ds-b)%T==0)
                compatible+=len(T)
    return ticks,compatible

def run():
    t=read(D/'t4.json');data={};out=[]
    groups={}
    for n,A,q in t['old_sheets']:
        donor=10081
        width=next(z['width'] for z in t['rows'] if z['n']==n and z['A']==A)
        groups.setdefault((n,0),[]).append((q['E'],A,donor,width,q))
    for z in t['rows']:
        n=z['n'];d=z['d'];donor=10081+(n-1)*(n-2)
        groups.setdefault((n,d),[]).append((z['E']+d,z['A'],donor,z['width'],z['next_read']))
    ps=primes(math.isqrt(max(E-a for group in groups.values() for E,A,a,w,q in group)))
    top=max(a+w-2 for group in groups.values() for E,A,a,w,q in group)
    lower,lmeta=segment(10081,top,ps);data['lower']=lmeta
    for (n,d),group in groups.items():
        low=min(E-a-w+2 for E,A,a,w,q in group);high=max(E-a for E,A,a,w,q in group)
        upper,meta=segment(low,high,ps);key=f'{n}-{d}';data[key]=meta
        for E,A,first,width,q in group:
            a=np.arange(first,first+width,2,dtype=np.int64);i=(a-10081)//2;j=(E-a-low)//2
            l=lower[2][i];u=upper[2][j];w=(l==1)&(u==1)
            L=int((l==1).sum());U=int((u==1).sum());W=int(w.sum());N=len(a)
            assert q['OMC']==[N,L,U,L-W,N-L-U+W,W]
            # Ordered species, physical mod-12 and mod-30 address and both chiral signs.
            chiL=(a%4==1).astype(np.int64);chiU=((E-a)%4==1).astype(np.int64)
            keys=((((a%12*30+a%30)*16+l)*16+u)*2+chiL)*2+chiU
            vals,counts=np.unique(keys,return_counts=True)
            tick=[phases(a,A,o,fac[0][ix],fac[1][ix]) for o,fac,ix in ((0,lower,i),(E,upper,j))]
            assert np.array_equal((E//A-a//A-(a%A>E%A))*A+(E%A-a%A)%A,E-a)
            out.append(dict(segment=key,E=E,A=A,first=first,width=width,tensor=list(zip(map(int,vals),map(int,counts))),ticks=tick))
    return dict(segments=data,windows=out,encoding='zlib + base64, row-major little-endian signed i64 primes and u8 depths; padding (1,0); x=first+2*i. Tensor key ((((a%12*30+a%30)*16+lower)*16+upper)*2+[chiL=+1])*2+[chiU=+1]. Species 0=SQ-A, 1=PA, j>=2=pure P-j.')
if __name__=='__main__':
    mode=sys.argv[1];assert mode in ('first','replay');start=time.time();c=cpu()
    result=enc(run());dst=D/'t4_fibres.json'
    if mode=='first':dst.write_bytes(result)
    else:assert dst.read_bytes()==result
    end=time.time()
    (D/f't4_fibres_{mode}.json').write_bytes(enc(dict(sha256=sha(result),cpu=cpu()-c,wall=end-start,start=start,end=end)))

