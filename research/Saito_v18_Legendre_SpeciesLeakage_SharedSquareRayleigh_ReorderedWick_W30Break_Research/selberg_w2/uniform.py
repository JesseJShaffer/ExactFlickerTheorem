"""A single PSD numerator minorant for the complete BUF(1) population polytope."""
from optimize import Heads,Joint,ROOT,S,T,F,ticks,ceildiv,ln,write_wit,read_wit
from scipy.optimize import linprog,minimize
from scipy.linalg import eigh
import numpy as np
from math import gcd,lcm
from pathlib import Path
import sys,json,itertools
P=1<<132
def pd(a):
    n=len(a);den=1
    for row in a:
        for v in row:den=lcm(den,F(v).denominator)
    u=[[int(x*den) for x in row]for row in a]
    old=1
    for k in range(n):
        t=u[k][k]
        if t<=0:return False
        for i in range(k+1,n):
            for j in range(k+1,n):
                num=t*u[i][j]-u[i][k]*u[k][j];assert num%old==0;u[i][j]=num//old
        old=t
    return True
def groupwise(j,head,ys=None):
    z=head.Z;groups=sorted(set(tuple(row.tolist()) for row in z if row[0]))
    M=[[0]*len(j.es) for _ in j.es];raw=[];active=np.flatnonzero(head.mask)
    ledger=[]
    for k,patt in enumerate(groups):
        mask=np.all(z==patt,axis=1)
        if ys is None:
            cost=mask*head.ldata
            r=linprog(cost,A_eq=head.A[head.mask,:],b_eq=head.rhs[head.mask],bounds=(0,None),method='highs',options={'threads':1})
            assert r.success
            y=[0]*len(head.rhs)
            for i,t in zip(active,r.eqlin.marginals):y[int(i)]=int(round(t*P))
        else:y=list(ys[k])
        raw.append(y.copy())
        worst=0;lo=ln(j.n*j.n)[0]
        for i in range(len(head.ids)):
            charge=(lo-head.logs[i][1])*int(mask[i])
            col=head.A.indices[head.A.indptr[i]:head.A.indptr[i+1]]
            worst=max(worst,ceildiv(S*sum(y[d]for d in col)-P*charge,S))
        y[0]-=worst
        value=sum(int(m)*v for m,v in zip(head.rhs,y))
        ledger.append(dict(pattern=list(patt),group_charge_lower_numerator=str(value),normalization_repair=str(worst)))
        for a,x in enumerate(patt):
            if x:
                for b,v in enumerate(patt):M[a][b]+=int(v)*value
    assert pd(M)
    return M,raw,ledger
def add_diag(J,x,charge):
    n=len(J.es);g=[[F(0)for _ in range(n)]for _ in range(n)]
    for j,v in enumerate(x):
        if v:
            val=v*charge[j]
            for k in J.V[j]:
                for l in J.V[j]:g[k][l]+=val
    return g
def upper(J,matrix,integer,denom):
    x=[F(v,denom)for v in integer];assert min(x)>=0
    eta=F(1)
    for v,cap in zip(x,J.cap):
        if v:eta=min(eta,cap/v)
    for _,rhs,coef in J.raw:
        used=sum((c*x[i]for i,c in coef.items()),F())
        if used:eta=min(eta,rhs/used)
    x=[t*eta for t in x];left=add_diag(J,x,[1]*len(x))
    fine=1<<90
    def full(s):
        return pd([[fine*r-s*l for r,l in zip(row,rr)]for row,rr in zip(J.M,left)])
    if full(fine):z=fine
    else:
        l=0;h=fine;assert full(0)
        while l+1<h:
            mid=(l+h)//2
            if full(mid):l=mid
            else:h=mid
        z=l
    assert z>0 and full(z)
    x=[v*F(z,fine)for v in x];g=add_diag(J,x,[F(lo,S) for lo,hi in J.lens])
    assert pd(g)
    def greater(t):
        return pd([[t*r-T*F(v,P)for r,v in zip(row,mm)]for row,mm in zip(g,matrix)])
    high=T
    while not greater(high):high*=2
    low=0
    while high-low>1:
        mid=(low+high)//2
        if greater(mid):high=mid
        else:low=mid
    assert greater(high)
    return high,x,z
def outer_discover(J,M):
    m=len(J.es);d=len(J.ds);I=J.J;raw=np.array(J.M,dtype=float)
    rates=np.array([lo/S for lo,hi in J.lens]);bound=np.array(M,dtype=float)/float(P)
    aub=[];rhs=[]
    for den,total,c in J.raw:
        u=np.zeros(d+1)
        for i,v in c.items():u[i]=v/den
        u[-1]=-total/den;aub.append(u);rhs.append(0.)
    for i,cap in enumerate(J.cap):
        u=np.zeros(d+1);u[i]=1;u[-1]=-cap;aub.append(u);rhs.append(0.)
    def cut(v,typ):
        g=(I@v)**2
        if typ=='Gram':a=np.r_[g,-(v@raw@v)];b=0.
        else:a=np.r_[-g*rates,0.];b=-(v@bound@v)
        aub.append(a);rhs.append(b)
    for e in np.eye(m):cut(e,'Gram');cut(e,'upper')
    for j in range(120):
        sol=linprog(np.r_[np.zeros(d),1.],A_ub=np.array(aub),b_ub=np.array(rhs),bounds=(0,None),method='highs',
                    options={'threads':1,'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
        if not sol.success:
            if j:break
            raise ArithmeticError(sol.message)
        y=sol.x[:-1];t=sol.x[-1];xx=y/t;vals=[]
        for name,mat in [('Gram',t*raw-I.T@(I*y[:,None])),('upper',I.T@(I*(y*rates)[:,None])-bound)]:
            ev,V=eigh(mat)
            for val,v in zip(ev,V.T):
                if val< -1e-8:cut(v,name);vals.append(val)
        if not vals:break
    x=np.maximum(xx,0)
    # A tiny strictly positive allocation on every slice keeps the denominator PD
    # after exact matrix and raw-cap feasibility scaling.
    z=[max(1,int(u*(1<<40))) for u in x]
    G=I.T@(I*(x*rates)[:,None]);_,vv=eigh(bound,G+1e-14*np.eye(m))
    w=vv[:,-1];w=w/w[0] if abs(w[0])>1e-12 else np.array(J.stdv)/J.stdv[0]
    return z,w
def direction(J,M,starts):
    mat=np.array(M,dtype=float)/float(P);wgt=np.array([hi/S for lo,hi in J.lens])
    def objective(v):
        x=np.r_[1.,v]
        xx=J.numeric([int(round(y*(1<<32)))for y in x])[0]
        den=float(np.dot(xx,(J.J@x)**2*wgt))
        return -float(x@mat@x)/den
    best=None
    for w in starts:
        if len(w)>1:
            r=minimize(objective,w[1:],method='Nelder-Mead',options={'maxiter':500,'fatol':1e-11,'xatol':1e-9})
            v=np.r_[1.,r.x]
        else:v=np.array([1.])
        val=objective(v[1:])
        if best is None or val<best[0]:best=(val,v)
    return [int(round(t*2**34))for t in best[1]]
def counterproof(j,head,discover):
    file=ROOT/'selberg_w2/witness'/f'uniform_obstruction_{j.n}_{j.b}.dat'
    if discover:
        sys.path.insert(0,str(Path(__file__).resolve().parent/'primal_extra'))
        from tight import proposal,linear
        rows,cols=proposal(head.A,head.rhs,head.ldata*head.Z[:,-1],np.flatnonzero(head.mask))
        xx=linear(head.A[rows,:][:,cols],head.rhs[rows])
        assert min(xx)>=0
        write_wit(file,dict(masses=[[int(head.ids[c]),str(v)] for c,v in zip(cols,xx) if v]))
    weights=read_wit(file)['masses'];where={h:i for i,h in enumerate(head.ids)}
    allrows=[F(0)]*len(head.rhs); logs=[F(0),F(0)]
    vv=[1]+[0]*(len(j.es)-2)+[10**6]
    for h,wt in weights:
        i=where[h];x=F(wt);assert x>0
        for d in head.A.indices[head.A.indptr[i]:head.A.indptr[i+1]]:allrows[d]+=x
        arm=int(head.Z[i,-1]);amp=int(sum(int(a)*b for a,b in zip(head.Z[i],vv)))
        lim=F(ln(j.n*j.n)[1]-head.logs[i][0],S)
        logs[0]+=x*lim*arm;logs[1]+=x*lim*amp**2
    assert all(a==int(b) for a,b in zip(allrows,head.rhs)), 'invalid raw moment'
    assert max(logs)<0
    return dict(N=j.n,base=j.b,basis=j.es,evidence_class='FALSIFIED_OR_REFUTED',strictly_positive_definite=False,
        uniform_PSD_minorant_exists=False,head_witness_file=file.name,positive_head_atoms=len(weights),
        affine_selector=vv,affine_charge_upper_tick66=str(-ticks(-logs[1])),
        homogeneous_selector=[0]*(len(vv)-1)+[1],homogeneous_charge_upper_tick66=str(-ticks(-logs[0])),
        target_label_queries=0)
def work(n,b,discover):
    j=Joint(n,b);head=Heads(n,b,j)
    if (n,b)==(512,6):return counterproof(j,head,discover)
    ff=json.loads((ROOT/'forecasts/F3.json').read_bytes())['rows'];ref=next(r for r in ff if (r['N'],r['base'])==(n,b))
    fw=read_wit(ROOT/'selberg_w2/witness'/ref['weight_witness'])
    for c in fw['g']['cuts']:j.add_square(c)
    path=ROOT/'selberg_w2/witness'/f'uniform_{n}_{b}.dat'
    if discover:
        M,ys,ledger=groupwise(j,head)
        xx,w=outer_discover(j,M)
        v=direction(j,M,[w,np.asarray(ref['selector_numerators'],dtype=float)/int(ref['selector_den'])])
        _,wtn=j.solve(v)
        write_wit(path,dict(y=ys,v=v,g=wtn,x=xx))
    ww=read_wit(path);M,ys,ledger=groupwise(j,head,ww['y'])
    v=ww['v']; assert v[0]>0
    budget=F(sum(a*c*b1 for a,row in zip(v,M)for c,b1 in zip(row,v)),P*v[0]*v[0])
    gl,gh=j.price(v,ww['g']);lb=ticks(budget/gh)
    ub,x,shrink=upper(j,M,ww['x'],1<<40)
    if len(v)==1:
        # In dimension one the frozen standard square already exhausts every
        # PSD Gram direction. There is a unique normalized selector.
        ub=min(ub,-ticks(-budget/gl))
    assert lb<=ub
    return dict(N=n,base=b,basis=j.es,pattern_charge_denominator=str(P),patterns=ledger,
        matrix_numerators=[[str(t)for t in row]for row in M],strictly_positive_definite=True,uniform_PSD_minorant_exists=True,
        achievable_selector_numerators=[str(t)for t in v],selector_denominator=str(v[0]),
        global_uniform_ratio_interval_tick66=[str(lb),str(ub)],F3_achievable_lower_tick66=ref['ratio_lower_tick66'],
        mixed_full_gram_shrink_numerator=str(shrink),mixed_full_gram_shrink_denominator=str(1<<90),target_label_queries=0)
def main():
    rows=[work(n,b,'--discover' in sys.argv)for n in (128,256,512)for b in (6,30)]
    out=dict(evidence_class='CERTIFIED_FINITE',target_label_queries=0,rows=rows,
        scope='Fixed common quadratic minorant for all admissible BUF(1) populations. Lower ratio uses frozen F3 finite cuts. Global upper uses one mixed allocation feasible even for every PSD Gram cut.')
    (ROOT/'receipts/selberg_uniform.json').write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
