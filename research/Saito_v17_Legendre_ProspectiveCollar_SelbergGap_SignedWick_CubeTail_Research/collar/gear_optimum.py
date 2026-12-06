"""Verified high-precision cap brackets from a float-selected LP basis."""
from post_budget import *
from precision import executable
from groups16 import partition
from fractions import Fraction as F
from scipy import sparse
T=1<<140

def eliminate(eqs,free,timeout=60):
    lines=[f'{len(eqs)} {len(free)}']
    for vals,b in eqs:
        lines.append(f'{len(vals)} {b} '+' '.join(f'{j} {v}' for j,v in vals))
    lines.append(' '.join(map(str,free)))
    r=subprocess.run([str(executable())],input='\n'.join(lines),capture_output=True,text=True,timeout=timeout)
    if r.returncode:return None
    return list(map(F,r.stdout.splitlines()))

def geometry(n,w,k,p,family):
    a,b,rr,keys,base=matrix(n,w,k,p);a=a[:,1:];keys=keys[1:]
    groups=partition(n,w,family);parts=list(groups.values())
    hs=[sum((F(2*n,d) for d in g),F()) for g in parts]
    gids={d:i for i,g in enumerate(parts) for d in g}
    gg=[gids[-int(s)] if s<0 else -1 for s in keys]
    pr=[logprice(n,int(s)) for s in keys]
    lo,hi=Bint(n,w)
    return a,b,keys,gg,hs,pr,lo,hi

def proposal(a,b,keys,g,hs,pr,B):
    nf=len(hs);xcols=len(keys)
    q=[j for j in range(xcols) if g[j]>=0];v=[pr[j][0]/SCALE for j in q]
    cap=sparse.coo_matrix((v,([g[j] for j in q],q)),shape=(nf,xcols)).tocsc()
    aub=sparse.hstack((cap,-np.array([float(h) for h in hs])[:,None]),format='csc')
    ae=sparse.vstack((a,sparse.csr_matrix(([pr[j][0]/SCALE for j in q],([0]*len(q),q)),shape=(1,xcols))),format='csc')
    ae=sparse.hstack((ae,sparse.csc_matrix((ae.shape[0],1))),format='csc')
    c=np.zeros(xcols+1);objective_scale=1_000_000;c[-1]=objective_scale
    r=linprog(c,A_eq=ae,b_eq=np.append(b,B),A_ub=aub,b_ub=np.zeros(nf),method='highs-ipm',options={'time_limit':150,'threads':1,'dual_feasibility_tolerance':1e-8,'primal_feasibility_tolerance':1e-8,'ipm_optimality_tolerance':1e-11})
    if not r.success:raise ValueError(r.message)
    return np.asarray(r.x[:-1]),np.asarray(r.eqlin.marginals[:-1])/objective_scale,r.eqlin.marginals[-1]/objective_scale,-np.asarray(r.ineqlin.marginals)/objective_scale,r.fun/objective_scale

def get_primal(a,b,g,hs,pr,Bticks,at,xx,cc,relax=None):
    lt=[l*T//SCALE for l,h in pr];ht=[h*T//1 for h in hs]
    keep=[];frozen={}
    for j in np.where(xx>1e-10)[0]:
        z=F(float(xx[j])).limit_denominator(32)
        if abs(float(z)-xx[j])<1e-12:frozen[j]=z
        else:keep.append(int(j))
    rhs=list(map(F,map(int,b)));cb=F(Bticks);caprhs={u:F((relax or {}).get(u,0)) for u in at}
    for j,v in frozen.items():
        for i in a.indices[a.indptr[j]:a.indptr[j+1]]:rhs[i]-=v
        cb-=lt[j]*v
        if g[j] in caprhs:caprhs[g[j]]-=lt[j]*v
    ar=a[:,keep].tocsr()
    eqs=[([(int(j),1) for j in ar.indices[ar.indptr[i]:ar.indptr[i+1]]],v) for i,v in enumerate(rhs)]
    eqs.append(([(i,lt[j]) for i,j in enumerate(keep) if lt[j]],cb))
    for u in at:
        eqs.append(([(i,lt[j]) for i,j in enumerate(keep) if g[j]==u]+[(len(keep),-ht[u])],caprhs[u]))
    free=[F(float(xx[j])).limit_denominator(1<<28) for j in keep]+[F(float(cc))]
    sol=eliminate(eqs,free)
    if sol is None:return
    law=frozen|dict(zip(keep,sol))
    if not incidence(a,b,law):return
    return law,sol[-1]

def metrics(a,b,g,hs,pr,law):
    assert incidence(a,b,law)
    lo=hi=F();pools=[F() for h in hs]
    for j,v in law.items():
        l,h=pr[j];lo+=v*l;hi+=v*h
        if g[j]>=0:pools[g[j]]+=v*h
    return lo,hi,[q/(SCALE*h) for q,h in zip(pools,hs)]

def build_dual(a,b,g,hs,pr,yy,eta,zz):
    # Merge equal proposed charge/cap multipliers to avoid synthetic pivots
    # associated with rounding an identically vanishing mixed coefficient.
    positive=[i for i,t in enumerate(zz) if t>1e-11]
    inds=[int(i) for i in np.where(abs(yy)>1e-11)[0]];row={i:j for j,i in enumerate(inds)}
    vals=[eta];m={}
    for u in positive:
        j=next((j for j,t in enumerate(vals) if abs(t-zz[u])<1e-12),None)
        if j is None:j=len(vals);vals.append(zz[u])
        m[u]=j
    nrows=len(inds);lt=[l*T//SCALE for l,h in pr];ht=[h*T//1 for h in hs];eqs=[]
    for j in range(len(g)):
        ds=a.indices[a.indptr[j]:a.indptr[j+1]];logp=lt[j]/T
        gap=sum(yy[i] for i in ds)+(eta-(zz[g[j]] if g[j]>=0 else 0))*logp
        if abs(gap)>1e-13:continue
        coeff={row[i]:1 for i in ds if i in row}
        if lt[j]:
            coeff[nrows]=lt[j]
            if g[j] in m:
                q=nrows+m[g[j]];coeff[q]=coeff.get(q,0)-lt[j]
        eqs.append(([(i,v) for i,v in coeff.items() if v],0))
    norm={}
    for u,j in m.items():norm[nrows+j]=norm.get(nrows+j,0)+ht[u]
    eqs.append((list(norm.items()),1))
    free=[F(float(yy[i])) for i in inds]+[F(float(t))/T for t in vals]
    v=eliminate(eqs,free)
    if v is None:return
    y={i:v[j]*T//1 for j,i in enumerate(inds)};rho=v[nrows]*T*T//1
    mult=[v[nrows+m[u]]*T*T//1 if u in m else 0 for u in range(len(zz))]
    return y,rho,mult

def dual_bd(a,b,g,hs,pr,bl,bh,dual,adjust):
    y,rho,mult=dual
    if adjust:
        # Preserve dual nonnegativity. Rescale all prices together if needed.
        mult[:]=[max(0,k) for k in mult];norm=sum(h*t for h,t in zip(hs,mult))
        if norm>T:
            scale=T/norm
            y={i:t*scale//1 for i,t in y.items()};rho=rho*scale//1;mult[:]=[t*scale//1 for t in mult]
    assert min(mult)>=0 and sum(h*t for h,t in zip(hs,mult))<=T
    viol=0
    for j,u in enumerate(g):
        p=rho-(mult[u] if u>=0 else 0);l,h=pr[j]
        v=sum(y.get(i,0) for i in a.indices[a.indptr[j]:a.indptr[j+1]])*SCALE+p*(h if p>=0 else l)
        viol=max(viol,v)
    if adjust:y[0]=y.get(0,0)-(viol+SCALE-1)//SCALE
    else:assert viol==0
    val=F(sum(int(v)*y.get(i,0) for i,v in enumerate(b)),T)+F(rho*(bl if rho>=0 else bh),T*SCALE)
    return val,(y,rho,mult)

def solve(n=32768,w=6,kind='BUF',p=4,family='Heron3'):
    a,b,keys,g,hs,pr,bl,bh=geometry(n,w,kind,p,family)
    xx,yy,eta,zz,cap=proposal(a,b,keys,g,hs,pr,(bl+bh)/(2*SCALE))
    at=[u for u,t in enumerate(zz) if t>1e-11]
    states=[]
    for tick in [bl*T//SCALE-(1<<37),bh*T//SCALE+(1<<37)]:
        record=get_primal(a,b,g,hs,pr,tick,at,xx,cap)
        if record is None:raise ValueError('infeasible active primal')
        law,C=record;states.append((law,metrics(a,b,g,hs,pr,law),C,tick))
    (x0,(al,ah,c0),C0,tick0),(x1,(hl,hh,c1),C1,tick1)=states
    assert ah<bl<=bh<hl
    theta=[F(bl-ah,hh-ah),F(bh-al,hl-al)]
    ub=max(t+(s-t)*v for t,s in zip(c0,c1) for v in theta)
    cands=[({i:F(float(v))*T//1 for i,v in enumerate(yy) if v},F(float(eta))*T//1,[F(float(v))*T//1 for v in zz])]
    refined=build_dual(a,b,g,hs,pr,yy,eta,zz)
    if refined:cands.append(refined)
    # Use exact charge and individual band perturbations on the selected
    # incidence basis to reconstruct a supporting slope for each dense row.
    exact_eta=(C1-C0)*T/(tick1-tick0)
    exact_mult=[F() for h in hs];jlast=at[-1]
    for u in at[:-1]:
        dx=1<<38
        record=get_primal(a,b,g,hs,pr,tick0,at,xx,cap,{u:dx})
        if record is None:break
        exact_mult[u]=(C0-record[1])*T/dx
    else:
        Htilde=[F(h*T//1,T) for h in hs]
        exact_mult[jlast]=(1-sum(h*z for h,z in zip(Htilde,exact_mult)))/Htilde[jlast]
        enabled=[i for i in range(len(yy)) if abs(yy[i])>1e-13];ids={i:j for j,i in enumerate(enabled)}
        eqs=[]
        for j,u in enumerate(g):
            ds=a.indices[a.indptr[j]:a.indptr[j+1]];kk=pr[j][0]*T//SCALE
            slack=sum(yy[i] for i in ds)+(eta-(zz[u] if u>=0 else 0))*kk/T
            if abs(slack)>1e-13:continue
            eqs.append(([(ids[i],1) for i in ds if i in ids],-F(kk,T)*(exact_eta-(exact_mult[u] if u>=0 else 0))))
        yv=eliminate(eqs,[F(float(yy[i])) for i in enabled])
        if yv is not None:
            cands.append(({i:yv[j]*T//1 for j,i in enumerate(enabled)},exact_eta*T//1,[v*T//1 for v in exact_mult]))
    lb,du=max((dual_bd(a,b,g,hs,pr,bl,bh,r,True) for r in cands),key=lambda q:q[0])
    y,rho,mult=du;assert lb<=ub
    out={'N':n,'W':w,'universe':kind,'parameter':p,'family':family,'lower_ticks66':str(lb*QLOG//1),'upper_ticks66':str(-(-ub*QLOG//1)),
        'law_lo':{str(int(keys[j])):str(t) for j,t in x0.items() if t},'law_hi':{str(int(keys[j])):str(t) for j,t in x1.items() if t},
        'y_ticks140':{str(i):str(t) for i,t in y.items() if t},'rho_ticks140':str(rho),'band_ticks140':list(map(str,mult))}
    d=BASE/'gear_optimum_witnesses';d.mkdir(exist_ok=True);f=d/f'{n}_{w}_{kind}_{p}_{family}.json'
    if f.exists():
        old=json.loads(f.read_text())
        if int(old['upper_ticks66'])-int(old['lower_ticks66']) <= int(out['upper_ticks66'])-int(out['lower_ticks66']):return
    tmp=f.with_suffix('.'+str(os.getpid()));tmp.write_text(json.dumps(out,separators=(',',':'))+'\n');os.replace(tmp,f)
    print(f.name,float(lb),float(ub),'ticks',int(out['upper_ticks66'])-int(out['lower_ticks66']),flush=True)
if __name__=='__main__':solve()
