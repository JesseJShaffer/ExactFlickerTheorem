"""Post-opening discovery only. The replay independently verifies the saved rational prices."""
from run import *
from post_price import charge
from direction_search import rawmixed
from scipy.linalg import eigh
from scipy.optimize import minimize
from budget import np,MS
def explore(n,b,iterations):
    verify_seal();_,sign,old=input_data();j=Mixed(n,b);r=next(rr for rr in blob(ROOT/'forecasts/F3.json')['rows']if rr['N']==n and rr['base']==b);R=ROOT/'w2'/'seeds';B0,B1=matrix(n,b,j.es)
    B=np.array([[q/S for q in row]for row in B0]);es=j.es;dr=j.dr;V=np.array([[int(d%e==0)for e in es]for d,rr in dr],float);log=np.array([(ln(n*n)[0]-ln(d)[1])/S for d,rr in dr]);units=np.arange(len(dr),dtype='int32')
    seed=R/f'R{n}_{b}.bin'
    if not seed.exists():seed=R/f'G{n}_{b}.bin'
    from budget import unpack
    for m,rr,aa,c in unpack(seed)[0]:j.square(m,rr,c,aa)
    def direction(v):
        q=np.asarray(v,float);return q/q[0]
    starts=[direction(old[n,b]['selector']),direction(j.stdv)]
    if r.get('candidate'):starts.append(direction(r['candidate']['direction']))
    best_mat=[]
    for name,de,A in quadratics(r):
        G=np.array([[z/(S*de) for z in line]for line in A]);k=len(G)
        try:ev,U=eigh(B,G)
        except Exception:continue
        if abs(U[0,-1])>1e-8:best_mat.append((ev[-1],direction(U[:,-1])))
    starts +=[v for _,v in sorted(best_mat,key=lambda z:z[0])[:4]]
    dest=HERE/'seeds'/f'direction_{n}_{b}.json';best=0
    if dest.exists():
        from post_price import check
        prev,val=check(n,b,dest);best=float(evaluate(prev,B0)/val);starts.insert(0,direction(prev))
        for m,rr,axes,dv in blob(dest)['cuts']:j.square(m,rr,dv,axes)
    den=1<<135
    for it in range(iterations):
        h=rawmixed(j);local=[0,None,None];idxs=np.arange(len(dr),dtype='int32')
        def obj(z):
            v=np.r_[1.,z];a=V@v;c=a*a*log
            for mult in (1,64,.125,256):
                h.changeColsCost(len(c),idxs,-mult*c);h.run()
                if h.getModelStatus()==MS.kOptimal:break
            else:raise ArithmeticError('no proposed resource price')
            sol=h.getSolution();x=np.array(sol.col_value);g=c@x;ratio=v@B@v/g
            if ratio>local[0]:local[:]=[ratio,v.copy(),list(sol.row_dual)]
            grad=2*(B@v-ratio*V.T@(x*log*a))/g
            return -ratio,-grad[1:]
        if it:
            starts=[chosen]
        for init in starts:
            if max(abs(init))>100:continue
            try:obj(init[1:])
            except ArithmeticError:continue
        if local[1] is None:return
        chosen=local[1]
        if it<2 or it%7==0:
            try:minimize(obj,chosen[1:],jac=True,method='L-BFGS-B',options={'maxiter':min(32,max(4,512000//(n*len(dr)//128))),'maxls':9,'ftol':1.e-10})
            except ArithmeticError:pass
        chosen=local[1].copy();v=[int(round(t*(1<<32)))for t in chosen];v[0]=1<<32
        # Re-solve at exactly the archived integer direction to collect row multipliers.
        vals=(V@(np.array(v)/v[0]))**2*log
        for mult in (1,64,.125,256):
            h.changeColsCost(len(vals),units,-mult*vals);h.run()
            if h.getModelStatus()==MS.kOptimal:break
        else:return
        sol=h.getSolution();rows=[[i,max(0,int(-z*den/(j.raw[i][1]*mult)))]for i,z in enumerate(sol.row_dual)if z<0]
        up=charge(j,v,den,rows);ratio=evaluate(v,B0)/up;print('post',n,b,it,len(j.extra),float(ratio),flush=True)
        if ratio>best:
            # Store the active cuts, in precisely the order in which the exact prices address them.
            obj0=dict(selector=v,cuts=j.extra,denominator=den,row_prices=rows)
            tmp=dest.with_suffix('.tmp');write(tmp,obj0);tmp.replace(dest);best=float(ratio)
        if ratio>1:return
        x={i:F(int(t*(1<<40)),1<<40)for i,t in enumerate(sol.col_value)if t>1e-9};bad=j.badblocks(x)
        if not bad:return
        for _,m,rr,es0,dv in bad[:24]:j.square(m,rr,dv,es0)
if __name__=='__main__':
   for arg in sys.argv[1:]:
      n,b,r=map(int,arg.split('/'));explore(n,b,r)
