"""Optional proposal in an exactly equivalent incidence-row basis."""
import gear_optimum as go
from gear_optimum import *
from affine_gear import projected
def make(n,w):
    rr=list(rows(n,w));rid={d:i for i,d in enumerate(rr)};I=[];J=[];V=[]
    primes=[]
    mu=np.ones(2*n+1,dtype=np.int64);mark=bytearray(2*n+1)
    for p in range(2,2*n+1):
        if mark[p]:continue
        mu[p::p]*=-1
        if p*p<=2*n:mu[p*p::p*p]=0;mark[p*p::p]=b'\1'*((2*n-p*p)//p+1)
    for j,d in enumerate(rr):
        for u in divisors(d):
            if mu[d//u]:I.append(rid[u]);J.append(j);V.append(mu[d//u])
    Tmat=sparse.csc_matrix((V,(I,J)),shape=(len(rr),len(rr)),dtype=np.int64)
    orig=go.proposal
    def prop(a,b,keys,g,hs,pr,B):
        aa=(Tmat@a).tocsc();aa.eliminate_zeros();rhs=Tmat@b
        res=orig(aa,rhs,keys,g,hs,pr,B)
        x,y,eta,z,c=res
        print('transformed basis',n,w,c,flush=True)
        return x,Tmat.T@y,eta,z,c
    return prop
if __name__=='__main__':
    n,w,p,f=sys.argv[1:];n=int(n);w=int(w);go.proposal=make(n,w);go.get_primal=projected
    go.solve(n,w,'BUF',int(p),f)
