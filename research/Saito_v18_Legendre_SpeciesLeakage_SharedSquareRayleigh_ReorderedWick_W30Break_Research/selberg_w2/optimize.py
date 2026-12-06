"""Optimize a supported selector against its active head and mixed allocations."""
from joint_engine import *
from majorant import assemble
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
import zlib
class Heads:
    def __init__(self,n,b,J):
        self.n=n;self.b=b;self.J=J
        low,self.high,ids,logs,self.A=assemble(n,'buf1');self.ids=ids;self.logs=logs
        self.Z=np.array([[int(h%e==0 and gcd(h,b)==1) for e in J.es] for h in ids])
        self.mask=np.diff(self.A.tocsr().indptr)>0
        self.rhs=np.array([J.s.row(i+1) if m else 0 for i,m in enumerate(self.mask)])
        self.ldata=np.array([(ln(n*n)[0]-hi)/S for _,hi in logs])
    def b_numeric(self,v):
        amp=self.Z@v
        res=linprog(amp*amp*self.ldata,A_eq=self.A[self.mask,:],b_eq=self.rhs[self.mask],bounds=(0,None),method='highs',options={'threads':1})
        if not res.success:raise RuntimeError(res.message)
        return float(res.fun), self.Z.T@(self.Z*(res.x*self.ldata)[:,None]),res.eqlin.marginals
    def cert(self,v,prop=None):
        # Direct price of W(h) log(L/h), so the signed costs on the top of BUF1
        # can be tested without exchanging a directionwise lower for a matrix.
        fine=1<<132;den=S*v[0]**2
        if prop is None:
            _,_,y=self.b_numeric(np.array(v,dtype=float)/v[0])
            full=[0]*len(self.rhs)
            for i,w in zip(np.flatnonzero(self.mask),y):full[int(i)]=int(round(w*fine))
            prop=full
        assert len(prop)==len(self.rhs)
        lo=ln(self.n*self.n)[0];repair=0
        for j,(h,lg) in enumerate(zip(self.ids,self.logs)):
            col=self.A.indices[self.A.indptr[j]:self.A.indptr[j+1]]
            amp=sum(v[i] for i,e in enumerate(self.J.es) if h%e==0) if gcd(h,self.b)==1 else 0
            cost=amp*amp*(lo-lg[1])
            repair=max(repair,ceildiv(sum(prop[i]for i in col)*den-cost*fine,den))
        valid=prop.copy();valid[0]-=repair
        return F(sum(int(y)*int(z) for y,z in zip(valid,self.rhs)),fine),prop

def gradient_search(J,head,physical=None,steps=8):
    # Smooth directional derivatives along the current LP extremizers serve
    # only as proposals. Every accepted final certificate is repriced below.
    v=np.array([w/J.stdv[0]for w in J.stdv]);v[0]=1
    def eval(w):
        p=np.array([int(round(a*(1<<22))) for a in w]);x=J.numeric(p)[0];wg=np.array([y/S for _,y in J.lens]);G=J.J.T@(J.J*(x*wg)[:,None])
        if physical is None: bv,B,_=head.b_numeric(w)
        else:B=physical;bv=w@B@w
        gv=w@G@w
        return bv/gv,B,G
    J.train(J.stdv,3)
    best,B,G=eval(v)
    history=[float(best)]
    for step in range(steps):
        vals,vec=eigh(B,G+1e-8*np.eye(len(v)))
        w=vec[:,-1]
        if abs(w[0])<1e-6:break
        w=w/w[0];direction=w-v
        grad=(B@v-best*G@v)[1:]
        if np.dot(grad,direction[1:])<1e-10:
            direction=np.r_[0.,grad/max(np.linalg.norm(grad),1e-28)]
        changed=False
        for lam in (1.,.5,.25,.125,.0625,.03125,.015625,.0078125):
            vv=v+lam*direction
            ratio,B1,G1=eval(vv)
            if ratio>best+1e-7:
                v=vv;best,B,G=ratio,B1,G1;changed=True;break
        history.append(float(best))
        if not changed:break
    out=[int(round(w*(1<<26))) for w in v]
    assert out[0]==1<<26
    J.train(out,5)
    return list(comp(out)),history
def write_wit(path,obj):
    path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(zlib.compress(json.dumps(obj,sort_keys=True,separators=(',',':')).encode(),6))
def read_wit(path):return json.loads(zlib.decompress(path.read_bytes()))
def numeric_design(n,b):
    j=Joint(n,b);head=Heads(n,b,j)
    v,h=gradient_search(j,head,steps=4 if n<=256 else 2)
    B,yp=head.cert(v);(lo,hi),basis=j.solve(v)
    return v,B,lo,hi,dict(v=v,yp=yp,g=basis)
if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('N',type=int,nargs='+');ar=p.parse_args()
    for n in ar.N:
        for b in (1,2,6,30):
            v,B,l,h,wt=numeric_design(n,b)
            write_wit(ROOT/'selberg_w2/witness'/f'opt_{n}_{b}.dat',wt)
            print(n,b,float(B/h),'G width',-ticks(-h)-ticks(l),flush=True)
