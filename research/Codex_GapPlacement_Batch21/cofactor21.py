from shared import *
import ctypes
import subprocess
import numpy as np
from legendre import pin
from fractions import Fraction as F

def run():
    src=HERE/'cofactor.cpp';so=HERE/'cofactor.so'
    subprocess.run(['g++','-O3','-std=c++17','-shared','-fPIC',str(src),'-o',str(so)],check=True)
    fn=ctypes.CDLL(str(so)).cap;fn.argtypes=[ctypes.c_uint64]*3+[ctypes.c_void_p];fn.restype=None
    labs=[]
    for r in read(B20/'t1.json')['rows']:
        s,z,c=(r[k] for k in ('S','z','c'));base=s*s+1
        rows=np.zeros((78,2,24),np.uint64);fn(s,z,c,rows.ctypes.data)
        # Reconstruct just the head; there is no tail array or primality lookup.
        head=np.zeros((78,2),int);small=list(map(int,common20.history.primes(z)))[1:]
        for i in range(1155):
            n=base+2*i
            if all(n%p for p in small):head[(base%30+2*i)//30,i%2]+=1
        assert head.sum()==r['predictive'][2]['T']
        assert (rows[:,:,8:16]<=rows[:,:,:8]).all()
        # The two proper-owner marginals are disjoint; the truncated screen is an upper offer.
        owned=rows[:,:,8:16].sum(axis=2).astype(int)
        assert (owned<=head).all()
        charts={}
        for A in (210,840,2310,4620,30030,60060):
            groups={}
            for i in range(78):
                t=(base//30*30+30*i)//A
                for lane in range(2):
                    key=t,lane;v=groups.setdefault(key,[0,0,0,0,F(),F(),[0]*4])
                    T=int(head[i,lane]);row=list(map(int,rows[i,lane]));w=sum(row[8:16])
                    lo=max(base,base//30*30+30*i);hi=min(base+2308,base//30*30+30*i+29)
                    if hi<lo:continue
                    v[0]+=T;v[1]+=sum(row[:4]);v[2]+=sum(row[4:8]);v[3]+=w
                    v[4]+=F(T,hi**2);v[5]+=F(sum(row[:8]),lo**2)
                    for ch in range(4):v[6][ch]+=row[8+ch]+row[12+ch]
            vals=[0,0];exact=[0,0];parts=[]
            for (t,l),(T,a,b,w,all_lo,comp_hi,ch) in sorted(groups.items()):
                # Distinct sources within each partial band still have multiplicity <=2.
                h=max(pin(T,a,b)['lower'],math.ceil(max(F(),all_lo-comp_hi)*max(base,t*A)**2))
                vals[l]+=h;exact[l]+=T-w
                assert h<=T-w
                parts.append([t,l,T,a,b,ch,T-w,h])
            charts[A]=dict(capped=vals,owner=exact,parts=parts)
        pairs=[int(x) for x in (head-owned).sum(axis=0)]
        assert all(v['owner']==pairs for v in charts.values())
        labs.append(dict(S=s,charts=charts,head_count=int(head.sum()),owner_floor=sum(pairs),
            partial=max(sum(v['capped']) for v in charts.values()),
            repeat_square_factor=rows[:,:,16:20].sum(axis=(0,2)).tolist(),
            pure_prime_square=rows[:,:,20:].sum(axis=(0,2)).tolist()))
    return labs
if __name__=='__main__':emit('cofactor',run())

