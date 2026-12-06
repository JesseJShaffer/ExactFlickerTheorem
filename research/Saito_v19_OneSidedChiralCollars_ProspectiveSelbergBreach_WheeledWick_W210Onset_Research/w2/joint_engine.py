"""Directed-pricing receiver for shared quotient resources and explicit integral Gram cuts."""
from exact import *
from caps import caps,squarefree
from scipy.sparse import csr_matrix,vstack
from scipy.linalg import eigh
from scipy.optimize._highspy._core import _Highs, HighsBasisStatus as BS,HighsModelStatus as MS
import numpy as np, subprocess,tempfile,hashlib
from functools import cached_property

@cache
def bank(n):
    s=Support(n);cap,sc=caps(n);rows=[]
    for t in range(1,min(isqrt(2*n),128)+1):
        z=isqrt(2*n//t);den,lam=fit(z,1);_,co=expanded(z,1)
        resource=sum(k*s.row(t*j) for j,k in co.items())
        amp=[0]*(n//t+1)
        for e,val in lam.items():
            for j in range(e,len(amp),e):amp[j]+=val
        rows.append((den**2,resource,{t*d:v*v for d,v in enumerate(amp) if t*d>=2 and cap[t*d] and v}))
    return cap,rows

@cache
def gmp():
    src=Path(__file__).with_name('dense_gmp.cpp')
    path=Path(tempfile.gettempdir())/('saito18_lp_'+hashlib.sha256(src.read_bytes()).hexdigest()[:14])
    if not path.exists():
        with tempfile.TemporaryDirectory() as d:
            b=Path(d)/'dense';subprocess.run(['g++','-O3',str(src),'-lgmpxx','-lgmp','-o',str(b)],check=True);b.replace(path)
    return str(path)

def lin(a,b):
    if not a:return []
    raw=str(len(a))+'\n'+'\n'.join(' '.join(map(str,[*r,v]))for r,v in zip(a,b))+'\n'
    out=subprocess.run([gmp()],input=raw,capture_output=True,text=True)
    if out.returncode:return None
    return [F(v) for v in out.stdout.split()]

def comp(v):
    if max(abs(q) for q in v)==0:return tuple(v)
    u=gcd(*map(abs,v)); v=[int(x)//u for x in v]
    if next(x for x in v if x)<0:v=[-x for x in v]
    return tuple(v)

class Joint:
    def __init__(self,n,b):
        self.n,self.b=n,b;self.s=Support(n);q=2*n
        self.den,self.std=fit(isqrt(q//b),b);self.es=list(self.std);self.stdv=list(self.std.values())
        cap,base=bank(n);self.ds=[d for d in range(2,n+1) if gcd(d,b)==1 and cap[d]];self.cap=[cap[d]for d in self.ds]
        self.ix={d:i for i,d in enumerate(self.ds)}
        self.raw=[];self.cuts=[]; self.squares=[]
        self.lens=[(ln(n*n)[0]-ln(d)[1],ln(n*n)[1]-ln(d)[0]) for d in self.ds]
        for den,r,co in base:self.raw.append((den,r,{self.ix[d]:v for d,v in co.items() if d in self.ix}))
        we=mobwheel(b)
        self.M=[[sum(sg*self.s.row(t*lcm(e,f)) for t,sg in we) for f in self.es] for e in self.es]
        self.V=[[i for i,e in enumerate(self.es) if d%e==0]for d in self.ds]
        self.add_square(self.stdv,True)
    @cached_property
    def J(self):
        out=np.zeros((len(self.ds),len(self.es)))
        for j,idx in enumerate(self.V):out[j,idx]=1
        return out
    def add_square(self,v,normed=False):
        v=comp(v)
        if v in self.squares:return False
        self.squares.append(v)
        if not normed:self.cuts.append(v)
        den=max(abs(x) for x in v)**2
        r=sum(u*x*y for u,row in zip(v,self.M)for x,y in zip(row,v))
        co={j:c*c for j,ix in enumerate(self.V) if (c:=sum(v[t] for t in ix))}
        assert r>=0 and den>0
        self.raw.append((den,r,co))
        return True
    def numeric(self,v):
        if not v[0]:raise ValueError('normalization')
        ptr=[0];ind=[];dat=[];rhs=[]
        for den,r,co in self.raw:
            rhs.append(r/den)
            for j,cc in co.items():ind.append(j);dat.append(cc/den)
            ptr.append(len(ind))
        A=csr_matrix((dat,ind,ptr),shape=(len(rhs),len(self.ds))).tocsc();m,num=A.shape
        amp=self.J@np.asarray([c/v[0] for c in v]);cost=[aa*aa*(v1/S) for aa,(_,v1)in zip(amp,self.lens)]
        hh=_Highs();hh.setOptionValue('threads',1);hh.setOptionValue('output_flag',False);hh.setOptionValue('primal_feasibility_tolerance',1e-9);hh.setOptionValue('dual_feasibility_tolerance',1e-9)
        hh.addRows(m,np.full(m,-np.inf),np.asarray(rhs),0,np.zeros(m+1,'i'),np.zeros(0,'i'),np.zeros(0))
        hh.addCols(num,-np.array(cost),np.zeros(num),np.asarray(self.cap,dtype=float),A.nnz,A.indptr,A.indices,A.data)
        hh.run()
        if hh.getModelStatus()!=MS.kOptimal:raise ArithmeticError(hh.getModelStatus())
        sol=hh.getSolution();bs=hh.getBasis()
        return np.array(sol.col_value),[i for i,s in enumerate(bs.row_status)if s!=BS.kBasic],[j for j,s in enumerate(bs.col_status)if s==BS.kBasic],[j for j,s in enumerate(bs.col_status)if s==BS.kUpper],sol.row_dual
    def train(self,v,rounds):
        for _ in range(rounds):
            x=self.numeric(v)[0];R=np.array(self.M,dtype=float)-self.J.T@(self.J*x[:,None]);ev,U=eigh(R,subset_by_index=(0,min(2,len(self.es)-1)))
            count=0
            for i,e in enumerate(ev):
                if e< -1e-7:count+=self.add_square([int(round(val*4096))for val in U[:,i]])
            if not count:break
    def solve(self,v):
        prop,rows,cols,upp,yp=self.numeric(v)
        assert len(rows)==len(cols)
        out={'cuts':[list(x)for x in self.cuts], 'R':rows,'F':cols,'U':upp}
        return self.price(v,out),out
    def price(self,v,w):
        # Both bounds are valid even for a suboptimal but nonsingular basis.
        assert len(v)==len(self.es) and v[0]>0
        assert [list(x) for x in self.cuts]==w['cuts']
        rr,cs,uu=w['R'],w['F'],w['U'];us=set(uu)
        assert len(set(rr))==len(rr)==len(cs)==len(set(cs)) and not us.intersection(cs)
        assert all(0<=i<len(self.raw)for i in rr)and all(0<=j<len(self.ds)for j in cs+uu)
        A=[[self.raw[i][2].get(j,0) for j in cs]for i in rr]
        rhs=[self.raw[i][1]-sum(val*self.cap[j]for j,val in self.raw[i][2].items()if j in us)for i in rr]
        a=[sum(v[i]for i in ix)**2 for ix in self.V];u0=[c*lo for c,(lo,hi)in zip(a,self.lens)];u1=[c*hi for c,(lo,hi)in zip(a,self.lens)]
        x=lin(A,rhs);dual=lin(list(map(list,zip(*A))),[u1[j]for j in cs])
        if x is None or dual is None:raise ValueError('singular selected basis')
        xx={j:F(self.cap[j]) for j in uu};xx.update({j:max(F(0),min(F(self.cap[j]),z)) for j,z in zip(cs,x) if z>0})
        # Nonnegative prices pay a leftover cost at its supported per-slice cap.
        # An exact common denominator keeps the large finite summations cheap.
        dy=1
        for p in dual:dy=lcm(dy,p.denominator)
        y=[max(0,int(p*dy))for p in dual];charge=[0]*len(a);total=0
        for i,p in zip(rr,y):
            _,r,coeff=self.raw[i];total+=p*r
            for j,k in coeff.items():charge[j]+=p*k
        total+=sum(c*max(0,dy*t-vv)for c,t,vv in zip(self.cap,u1,charge))
        dx=1
        for p in xx.values():dx=lcm(dx,p.denominator)
        xi={j:int(p*dx) for j,p in xx.items()};eta=F(1)
        for _,r,coeff in self.raw:
            used=sum(k*xi.get(j,0)for j,k in coeff.items())
            if used:eta=min(eta,F(r*dx,used))
        den=S*v[0]**2
        low=eta*F(sum(v*u0[j]for j,v in xi.items()),dx*den);high=F(total,dy*den)
        assert 0<low<=high
        return low,high
    def floor_for_F4(self):
        # A single prime slice larger than every shared t is sufficient for
        # a common denominator floor on every vector normalized by lambda_1=1.
        i=next(i for i,d in enumerate(self.ds) if d>isqrt(2*self.n) and d in set(primes(self.n)) and self.V[i]==[0])
        m=len(self.es);x=lin(self.M,[1]+[0]*(m-1));assert x and x[0]>0
        # M is the raw Gram of divisor indicators (hence PSD); nonsingular => PD.
        mass=min([F(self.cap[i]),1/x[0]]+[F(r,co[i]) for _,r,co in self.raw if co.get(i,0)])
        assert mass>0
        return mass*F(self.lens[i][0],S),self.ds[i]
