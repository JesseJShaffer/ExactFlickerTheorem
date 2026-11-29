from common20 import *
from verify_cert import polynomial_factors,classnumber,primes
import gmpy2 as gp
from collections import Counter
def run():
    src=read(B18/'t3.json')['screen']['records']
    cases={z['D']:z['h'] for z in src}
    for d in (7,11,23,31,47,300000007):cases[d]=classnumber(d)
    fn=kernel('dipole').dipole;fn.argtypes=[ctypes.c_int64,ctypes.c_void_p,ctypes.c_void_p];fn.restype=None
    rows=[]
    for d,h in sorted(cases.items()):
        n=math.isqrt(d-1);delta=np.zeros(n+1,np.int64);a=np.zeros(6,np.int64);fn(d,delta.ctypes.data,a.ctypes.data)
        total,dy,comp,head,odd,fixed=map(int,a)
        owners=[[p,int(gp.kronecker(-d,p)),int(delta[p])] for p in primes(n)]
        assert total+1==-d*h==1+dy+comp+head and dy==(1-int(gp.kronecker(-d,2)))*(-d*h)
        assert sum(p*c*k for p,c,k in owners if p>2)==comp
        assert odd==comp+head
        lim=min(4095,max(32,n));vals,fs=polynomial_factors(d,lim)
        powers=Counter();roots={};counts=Counter()
        for k,factors in enumerate(fs):
            assert vals[k]==math.prod(p**e for p,e in factors)
            for p,e in factors:
                chi=int(gp.kronecker(-d,p));assert chi>=0
                label='dyadic' if p==2 else 'ramified' if not chi else 'odd_split'
                counts[label]+=e
                if label=='ramified':assert e==1
                for j in range(1,e+1):
                    m=p**j;roots[m]=sorted({k%m,(-1-k)%m});powers[m]+=1
        for m,rr in roots.items():
            assert powers[m]==sum((lim-r)//m+1 for r in rr if r<=lim)
        assert (counts['dyadic']>0)==(d%8==7)
        P=next(p for p in primes(2003) if gp.kronecker(-d,p)!=-1)
        if d==85507:assert P==37
        scale=abs(comp)+abs(head)
        rows.append(dict(D=d,h=h,P=P,owners=owners,even=dy,compressed=comp,head=head,odd=odd,fixed13_tail=fixed,
          cancellation=rat(scale-abs(comp+head),scale),residual_over_UNIT_fourth=rat(4*(comp+head)**4,d),
          qdk_last=lim,multiplicities=dict(counts),qdk_prime_powers=len(powers)))
    return rows
if __name__=='__main__':save('t3_dipoles.json',run())
