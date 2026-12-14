"""Finite-direction lower and uniform-ratio upper verification, separated from search."""
from physical import *
import argparse
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
WIT=Path(__file__).resolve().parent/'witness'

def design(j,bl,bh,prior,spd,rounds):
    n=j.n;b=j.b;k=len(j.es);J=j.J;M=np.asarray(j.M,dtype=float)
    B=np.asarray([[x/S for x in row]for row in bl]);fees=np.array([l/S for l,_ in j.lens])
    cap=np.array(j.cap,dtype=float);d=len(cap);v0=np.array(j.stdv,dtype=float)/j.stdv[0]
    lower_guesses=[v0]
    if prior is not None:
        old=dict(zip(prior['e'],map(int,prior['v'])));lower_guesses.append(np.array([old[e]/old[1] for e in j.es]))
    unit=lambda v: np.asarray(v)/max(abs(v))
    with np.errstate(all='raise'):
        j.train(j.stdv,2)
    dom=[unit(v) for v in lower_guesses]
    # Every normalized v yields theta * v'Bv <= v'G(x)v. Enforcing
    # additional violated directions approaches the supporting Gram matrix.
    bestx=None;bestbound=1e30;candidates=list(lower_guesses)
    def rows():
        js=[];vs=[];ptr=[0];y=[]
        for den,r,co in j.raw:
            for col,z in co.items():js.append(col);vs.append(z/den)
            ptr.append(len(js));y.append(r/den)
        for v in dom:
            cost=(J@v)**2*fees; nz=np.flatnonzero(cost);js.extend(nz);vs.extend(-cost[nz]);js.append(d);vs.append(v@B@v);ptr.append(len(js));y.append(0)
        return csr_matrix((vs,js,ptr),shape=(len(y),d+1)),y
    for it in range(rounds):
        A,rhs=rows();res=linprog(np.r_[np.zeros(d),-1],A_ub=A,b_ub=rhs,bounds=[(0,x) for x in cap]+[(0,100)],method='highs',options={'threads':1})
        if not res.success:break
        x=res.x[:-1];theta=res.x[-1];G=J.T@(J*(x*fees)[:,None]);X=J.T@(J*x[:,None])
        ev,vec=eigh(M-X,subset_by_index=(0,min(2,k-1)))
        for t,lam in enumerate(ev):
            if lam< -1e-7:j.add_square([int(round(z*100000)) for z in vec[:,t]])
        ev,vec=eigh(G-theta*B,subset_by_index=(0,min(2,k-1)))
        for t,lam in enumerate(ev):
            if lam< -1e-9:
                u=unit(vec[:,t]);dom.append(u)
                if abs(u[0])>.035:candidates.append(u/u[0])
        # Independent small interior allocation ensures full-rank denominator.
        # PSD scaling and supported resource scaling are checked exactly at replay.
        rr=np.linalg.eigvalsh(M-X)
        try:
            smax=eigh(X,M,eigvals_only=True)[-1];lmax=eigh(B,G+1e-7*np.eye(k),eigvals_only=True)[-1]
        except np.linalg.LinAlgError:continue
        est=lmax*max(1.,smax)
        if est<bestbound:bestbound=est;bestx=x.copy()
        if max(-rr[0],-ev[0])<1e-8:break
    # Evaluate a finite family against the actual feasible mixed allocations.
    # No sampled optimum is certified until its individual pair is exactly repriced.
    best=-1.;winner=None
    for w in candidates:
        v=normalized([round(t*(1<<28)) for t in w]);w=np.array(v,dtype=float)/v[0]
        try:x=j.numeric(v)[0]
        except ArithmeticError:continue
        g=np.dot((J@w)**2*fees,x);ratio=(w@B@w)/g
        if ratio>best:best=ratio;winner=v
    if winner is None:winner=j.stdv
    v=winner;j.train(v,3)
    # Further proximal improvements against active competing allocations.
    w=np.array(v,dtype=float)/v[0]
    for _ in range(3 if n<=4096 else 1):
        x=j.numeric(v)[0];G=J.T@(J*(x*fees)[:,None]);den=w@G@w;ratio=(w@B@w)/den
        grad=(B@w-ratio*(G@w))[1:];norm=np.linalg.norm(grad)
        if norm<1e-10:break
        delta=np.r_[0.,grad/norm];attempt=(ratio,v,w)
        for step in (.125,.05,.015625,.004):
            trial=w+step*delta;tv=normalized([round(t*(1<<28))for t in trial])
            try:xx=j.numeric(tv)[0]
            except ArithmeticError:continue
            trial=np.array(tv,dtype=float)/tv[0];rat=(trial@B@trial)/np.dot((J@trial)**2*fees,xx)
            if rat>attempt[0]:attempt=(rat,tv,trial)
        if attempt[0]<=ratio+1e-10:break
        _,v,w=attempt
    (lo,hi),basis=j.solve(v)
    if bestx is None:bestx=j.numeric(v)[0]
    # Mix a legal multiplicative population with the SDP proposal for better rank.
    # All rational checks below use raw periods, capacities, and full positive definiteness.
    _,mixed=heads(n);phys=np.array([mixed.get(d,0)for d in j.ds]);seed=.998*bestx+.002*phys
    dd=1<<45;xt=[min(c*dd,max(0,int(round(x*dd))))for c,x in zip(j.cap,seed)]
    eta=F(1)
    for _,r,co in j.raw:
        total=sum(c*xt[d]for d,c in co.items())
        if total:eta=min(eta,F(r*dd,total))
    X=matrix_sum(j,xt,[1]*len(xt));xx=np.asarray([[v/dd for v in r]for r in X])
    sp=eigh(xx,np.array(j.M,dtype=float),eigvals_only=True)[-1];scale=min(float(eta),1/max(1e-20,sp),1)*(1-1e-8)
    # All coordinates are rounded downward, which preserves each PSD resource.
    xt=[int(u*scale)for u in xt]
    while not admissible(j,xt,dd,spd):xt=[u*999//1000 for u in xt]
    return dict(v=v,g=basis,global_x=xt,global_den=dd,explored=len(candidates))
def evaluate(n,b,old,disc,spd):
    j=Joint(n,b);lo,hi=matrix(n,b,j.es);path=WIT/f'case_{n}_{b}.dat'
    if disc:wt=design(j,lo,hi,old,spd,22 if n<=512 else 15 if n<=4096 else 5);write_wit(path,wt)
    else:
        wt=read_wit(path)
        for c in wt['g']['cuts']:j.add_square(c)
    v=wt['v'];gl,gh=j.price(v,wt['g'])
    bl=F(bil(v,lo),v[0]**2*S);bh=F(bil(v,hi),v[0]**2*S)
    cap=certify_upper(j,wt['global_x'],wt['global_den'],hi,spd)
    e=F(wt['global_den']);physical=mix=heads(n)[1];nonzero=sum(physical.get(z,0) for z in j.ds)
    assert cap is None or cap>=bl/gh
    # In a one-dimensional selector basis lambda_1 fixes the entire objective.
    # The remaining linear optimization is exactly the repriced fixed resource LP.
    if len(v)==1:cap=bh/gl
    return dict(N=n,base=b,dom_dim=len(v),B_physical_ticks=[ticks(bl),-ticks(-bh)],G_ticks=[ticks(gl),-ticks(-gh)],ratio_ticks=[ticks(bl/gh),-ticks(-bh/gl)],global_ratio_ticks=[ticks(bl/gh),None if cap is None else -ticks(-cap)],global_upper_uses_feasible_full_PSD_allocation=cap is not None,
                candidate_directions=wt['explored'],gram_cuts=len(j.cuts),target_label_queries_in_cap=0,evidence_class='RETROSPECTIVE_CONTROL',selector=v)
def main(disc,ns):
    seal();rows=[];warm_rows=[];spd=Inertia();olds={(r['N'],r['b']):r for r in json.loads(Path(__file__).with_name('v17_selectors.json').read_bytes())}
    try:
        for n in ns:
            for b in ((1,2,6,30) if n<=8192 else (6,30)):
                old=olds.get((n,b))
                if old is not None:
                    j=Joint(n,b);p=WIT/f'warm_{n}_{b}.dat'
                    r,ww=warm(j,old,disc,None if disc else read_wit(p))
                    if disc:write_wit(p,ww)
                    warm_rows.append(r)
                row=evaluate(n,b,old,disc,spd);rows.append(row)
                print(n,b,'selected',row['ratio_ticks'][0]/T,'global upper',row['global_ratio_ticks'][1]/T if row['global_ratio_ticks'][1] else None,'G width',row['G_ticks'][1]-row['G_ticks'][0],flush=True)
    finally:spd.close()
    if len(ns)==9:
        dump(ROOT/'receipts/selberg_minimax.json',dict(evidence_class='RETROSPECTIVE_CONTROL',rows=rows,warm=warm_rows))
if __name__=='__main__':
    pp=argparse.ArgumentParser();pp.add_argument('--discover',action='store_true');pp.add_argument('n',type=int,nargs='*');o=pp.parse_args();main(o.discover,o.n or [128,256,512,1024,2048,4096,8192,16384,32768])
