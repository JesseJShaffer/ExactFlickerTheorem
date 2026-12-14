"""Prospective cap proposal using the raw-period budget enclosure midpoint."""
import sys
sys.set_int_max_str_digits(0)
from heron_forecast import *
from scipy import sparse
from math import isqrt
from groups16 import partition
from scipy.optimize import linprog
n,w=32768,6
def proposal(kind,B,certify=False):
    if kind=='BUF':
        a,b,rr,keys,base=matrix(n,w,kind,4)
    else:
        a,b,rr,keys,base=matrix(n,w,kind,0,(1,4*n,3))
        a2,b2,r2,k2,_=matrix(n,w,kind,0,(n*n-16*n,n*n+2*n,3))
        a=sparse.hstack((a,a2[:,base:]),format='csc');keys=np.concatenate((keys,k2[base:]))
    groups=partition(n,w,'Heron3')
    groupids={d:i for i,l in enumerate(groups.values()) for d in l}
    harms=[sum(2*n/d for d in g) for g in groups.values()]
    q=[];p=[];prices=[]
    for j,d in enumerate(keys[1:base]):
        d=int(-d);z=log_interval(n*n,d)[0]/SCALE;q.append(j);p.append(groupids[d]);prices.append(z)
    cap=sparse.coo_matrix((prices,(p,q)),shape=(len(harms),len(keys)-1)).tocsc()
    aub=sparse.hstack((cap,np.array([-v for v in harms])[:,None]),format='csc')
    cost=np.zeros(len(keys)-1);cost[:base-1]=prices
    ae=sparse.vstack((a[:,1:],sparse.csr_matrix(cost[None,:])),format='csc')
    ae=sparse.hstack((ae,sparse.csc_matrix((ae.shape[0],1))),format='csc')
    c=np.zeros(len(keys));c[-1]=1
    r=linprog(c,A_eq=ae,b_eq=np.append(b,B),A_ub=aub,b_ub=np.zeros(len(harms)),method='highs-ipm',options={'time_limit':60,'threads':1})
    print(kind,r.status,r.fun,flush=True)
    if not r.success or not certify:return
    vals=np.zeros(len(keys));vals[1:]=r.x[:-1]
    law=exact_active(a,b,vals)
    if law is None or not exact_check(a,b,law,{}):
        print('exact law reconstruction unsuccessful',kind,B,flush=True);return
    pools={g:Fraction() for g in groups}
    H={g:sum((Fraction(2*n,d) for d in ds),Fraction()) for g,ds in groups.items()}
    left=right=Fraction()
    for j,v in law.items():
        if j==0:assert v==0
        if j>=base or not v:continue
        d=int(-keys[j]);l,h=log_interval(n*n,d)
        left+=v*Fraction(l,SCALE);right+=v*Fraction(h,SCALE)
        g=list(groups)[groupids[d]]
        pools[g]+=v*Fraction(h,SCALE)
    cap=max(pools[g]/H[g] for g in groups)
    print('exact',kind,B,'CAP',float(cap),'B',float(left),float(right),flush=True)
    # The whole rational law, rather than any floating proposal, is the certificate.
    out={'N':n,'W':w,'universe':kind,'proxy':B,'law':{str(int(keys[j])):str(v) for j,v in law.items() if v},
         'charge_interval':[str(left),str(right)],'cap_upper':str(cap)}
    (BASE/f'{"heron" if n==32768 else "smallheron"}_{kind}_{B}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')

if __name__=='__main__':
    for kind in sys.argv[2:]:proposal(kind,int(sys.argv[1]),True)
