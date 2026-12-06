"""Post-only supported mixed law from the opened rail and incidence-pattern supplies."""
from run import *
from collections import defaultdict
from budget import np,pack
from mixed import csr_matrix,MS
from scipy.optimize._highspy._core import _Highs
from residual_atoms import verify
def coordinates(n):
    base=n*n;rem=list(range(base+1,base+2*n+1));h=[1]*(2*n)
    for p in primes(n):
        for i in range((-base-1)%p,2*n,p):
            while rem[i]%p==0:rem[i]//=p;h[i]*=p
    assert Counter(h)==inventory(n)[0]
    return h
def search(n,b):
    verify_seal();j=Mixed(n,b);es=j.es;head=coordinates(n);R=HERE/'seeds';q=len(j.dr);SCALE=1<<42
    base=n*n;inc={h:sum(1<<i for i,e in enumerate(es)if h%e==0)for h in set(head)|set(d for d,r in j.dr) if gcd(h,b)==1}
    supply=Counter();rep={};charge=Counter();feature=defaultdict(dict);group=defaultdict(dict);cost=[]
    for i,h in enumerate(head):
        if h not in inc:continue
        k=((base+i+1)%j.top,inc[h]);supply[k]+=1;rep[k]=h;charge[inc[h]]+=ln(base)[1]-ln(h)[0]
    for i,(d,r)in enumerate(j.dr):
        t=inc[d];group[r,t][i]=1;fee=ln(base)[0]-ln(d)[1];feature[t][i]=-fee/S;cost.append(fee)
    bank=[(c,u,a)for c,u,a in j.raw]
    for k,co in group.items():bank.append((supply[k],1,co))
    for k,v in charge.items():
        if v>0:
            co=feature[k].copy();co[q]=v/S;bank.append((0,1,co))
    def solve(cap):
        ind=[];val=[];ptr=[0];rhs=[]
        for v,u,co in bank:
            ind.extend(co);val.extend(k/u for k in co.values());ptr.append(len(ind));rhs.append(v/u)
        A=csr_matrix((val,ind,ptr),shape=(len(bank),q+1)).tocsc();op=_Highs();op.setOptionValue('threads',1);op.setOptionValue('output_flag',False)
        m=len(rhs);op.addRows(m,np.full(m,-np.inf),np.array(rhs),0,np.zeros(m+1,'i'),np.zeros(0,'i'),np.zeros(0))
        op.addCols(q+1,np.array([0]*q+[-1.]),np.zeros(q+1),np.array(cap+[3],float),A.nnz,A.indptr,A.indices,A.data);op.run()
        if op.getModelStatus()!=MS.kOptimal:raise ArithmeticError(op.getModelStatus())
        return op.getSolution().col_value
    def certify(num):
        x={i:int(max(0,min(v,j.cap[i]))*SCALE)for i,v in enumerate(num[:-1]) if v*SCALE>=1 and supply[j.dr[i][1],inc[j.dr[i][0]]]>0};eta=F(1);sums=defaultdict(int)
        for i,v in x.items():d,r=j.dr[i];sums[r,inc[d]]+=v
        for v,u,co in j.raw:
            used=sum(c*x.get(i,0)for i,c in co.items())
            if used:eta=min(eta,F(v*SCALE,used))
        for k,used in sums.items():
            if used:eta=min(eta,F(supply[k]*SCALE,used))
        x={i:v*eta.numerator//eta.denominator for i,v in x.items()if v*eta>=1};sums=defaultdict(int)
        for i,v in x.items():d,r=j.dr[i];sums[r,inc[d]]+=v
        res=[[rep[k],k[0],format(balance,'x')]for k,c in supply.items()if (balance:=c*SCALE-sums[k])>0]
        temp=R/f'KR{n}_{b}.trial';pack(temp,[format(SCALE,'x'),[[i,format(v,'x')]for i,v in x.items()],res]);_,xx,count=verify(j,j.stdv,temp)
        B=matrix(n,b,es)[1];u=generalized_upper(B,mixed_matrix(j,xx));dest=R/f'KR{n}_{b}.bin';temp.replace(dest);return u,count
    # A cap on the public pattern supply makes zero-supply slices disappear at startup.
    cap=[min(c,supply[r,inc[d]])for c,(d,r)in zip(j.cap,j.dr)]
    print('start',n,b,len(j.dr),sum(bool(z) for z in cap),flush=True)
    numer=solve(cap);u,count=certify(numer);print('verified',n,b,numer[-1],float(u)if u else None,count,flush=True)
if __name__=='__main__':
    for s in sys.argv[1:]:
        n,b=map(int,s.split('/'));search(n,b)
