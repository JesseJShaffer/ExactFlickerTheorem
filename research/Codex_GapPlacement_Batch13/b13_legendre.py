from b13_budget import *
from b10_t2b import jobs
from b8_t1 import plan
def build():
    configs=list(jobs())+[(10**9,s,plan(10**9,8)) for s in range(10**9-4,10**9+4)]
    p=primes(10**9+4,'native',setup())
    result=[]
    for S,s,b in configs:
        r=sweep(s*s+1,(s+1)**2-1,2,b['z'],p[:p.searchsorted(s,'right')],[35,40,43,45],s*s)
        result.append(dict(scale=S,s=s,**r))
        if s==S:print('legendre profiles',s,flush=True)
    return result
def audit(rows):
    from b13_verify import legendre_audit
    return legendre_audit(rows)
