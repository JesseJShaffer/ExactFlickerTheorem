from common20 import *
from verify_cert import classnumber,fundamental,primes,minimal,ray,S,X,PL,PU
import gmpy2 as gp
def run():
    reports=[];ids=set()
    for lo,hi,cut in ((170000000,300000000,43),(300000001,500000000,43),(10**9,10**9+2000000,31),(10**10,10**10+2000000,31)):
        fn=kernel('desert').deserts;fn.argtypes=[ctypes.c_int64,ctypes.c_int64,ctypes.c_int,ctypes.c_void_p,ctypes.c_int];fn.restype=ctypes.c_int
        out=np.empty(32768,np.int64);n=fn(lo,hi,cut,out.ctypes.data,len(out));assert n>=0
        cases=[];ps=primes(2003)
        for v in out[:n]:
            d=int(v)
            if not fundamental(d):continue
            P=next(p for p in ps if gp.kronecker(-d,p)!=-1);assert P>cut
            h=classnumber(d);cases.append([d,h,P])
        champions=sorted(cases,key=lambda v:(F(v[1]**2,v[0]),v[0]))[:3];ids.update(v[0] for v in champions)
        reports.append(dict(interval=[lo,hi],cut=cut,all_rows=cases,best=champions))
    records=[minimal(d) for d in sorted(ids)]
    save('t3_deep_desert_cert.json',dict(kind='deep_desert',blocks=[],scale=S,x_scale=X,pi=[PL,PL+1,PU],orders=[0,2,4],ray=ray(),records=records))
    return reports
if __name__=='__main__':save('t3_deep_desert.json',run())
