"""Post-opening directional separation for a common chiral law."""
from steer_law import *
from scipy.optimize._highspy._core import _Highs
def search_direct(n,b,loops):
    verify_seal();j=Mixed(n,b);R=ROOT/'w2'/'seeds';seed=R/f'R{n}_{b}.bin'
    if not seed.exists():seed=R/f'G{n}_{b}.bin'
    from budget import unpack
    for m,r,es,w in unpack(seed)[0]:j.square(m,r,w,es)
    es=j.es;B=matrix(n,b,es)[1];dec=np.array([[z/S for z in line]for line in B]);ev,Y=eigh(dec);Y=Y/np.sqrt(np.maximum(1.e-9,ev))
    f={d:tuple(k for k,e in enumerate(es)if d%e==0) for d in j.by};features=sorted(set(f.values()));ix={v:i for i,v in enumerate(features)};P=np.array([[int(k in v)for k in range(len(es))]for v in features],float)
    log={d:(ln(n*n)[0]-ln(d)[1])/S for d in j.by};q=len(j.dr);p=len(features);ti=q+p;nc=ti+1;dat=[];col=[];ptr=[0];lo=[];hi=[]
    def add(a,l,u):col.extend(a);dat.extend(a.values());ptr.append(len(col));lo.append(l);hi.append(u)
    for rhs,z,co in j.raw:add({i:v/z for i,v in co.items()},-np.inf,rhs/z)
    groups=defaultdict(dict)
    for i,(d,r)in enumerate(j.dr):groups[f[d]][i]=log[d]
    for k,cs in groups.items():cs[q+ix[k]]=-1;add(cs,0,0)
    A=csr_matrix((dat,col,ptr),shape=(len(lo),nc)).tocsc();op=_Highs();op.setOptionValue('threads',1);op.setOptionValue('output_flag',False);op.setOptionValue('dual_feasibility_tolerance',1e-8);op.setOptionValue('primal_feasibility_tolerance',1e-8);m=len(lo)
    op.addRows(m,np.array(lo),np.array(hi),0,np.zeros(m+1,'i'),np.zeros(0,'i'),np.zeros(0))
    op.addCols(nc,np.array([0]*(nc-1)+[-1.]),np.zeros(nc),np.array(j.cap+[np.inf]*p+[3],float),A.nnz,A.indptr,A.indices,A.data)
    W=[]
    for m,r,ss in j.blocklist:
        ee,G=j.matrices[m,r];M=np.array([[G[i][k]for k in ss]for i in ss],float);v,U=eigh(M);keep=v>max(1,v[-1])*1e-12;W.append((U[:,keep]/np.sqrt(v[keep]),M))
    best=10.;out=HERE/'seeds'/f'NS{n}_{b}.bin'
    rays=list(Y.T)
    for it in range(loops):
        for v in rays:
            a=(P@v)**2;I=np.flatnonzero(a>1e-18);idx=np.r_[q+I,ti].astype('int32');op.addRow(-np.inf,0,len(idx),idx,np.r_[-a[I],v@dec@v])
        op.run()
        if op.getModelStatus()!=MS.kOptimal:print('status',op.getModelStatus(),flush=True);break
        xs=op.getSolution().col_value;t=xs[ti];G=(P.T*np.array(xs[q:ti]))@P;ev,V=eigh(Y.T@G@Y);lofeo=ev[0]
        rays=[Y@V[:,i]for i in range(min(8,len(es)))if ev[i]<t-1e-8]
        grid=1<<36;xx={i:F(int(z*grid),grid)for i,z in enumerate(xs[:q])if z*grid>=1}
        de,acc=j.residuals(xx);strong=[];top=1.
        for idx,(m,r,ss)in enumerate(j.blocklist):
            Tm,M=W[idx];gr=acc[m,r];es0,_=j.matrices[m,r];Rj=np.array([[gr[i][k]/de for k in ss]for i in ss]);prices,UU=eigh(Tm.T@(M-Rj)@Tm)
            top=max(top,prices[-1])
            if prices[-1]>1+1e-7:
                for k in np.flatnonzero(prices>1+1e-6)[-2:]:
                    dir=Tm@UU[:,k];dir/=max(abs(dir));strong.append((prices[k],m,r,[es0[i]for i in ss],[round(z*(1<<19))for z in dir]))
        est=top/max(1.e-7,lofeo);print('direct',n,b,it,t,lofeo,top,est,flush=True)
        if est+1e-7<best and est<2 and (it%3==0 or est<1 or it==loops-1):
            num={i:int(z*grid)for i,z in xx.items()};scale=F(1)
            for rhs,_,co in j.raw:
                used=sum(c*num.get(i,0)for i,c in co.items())
                if used:scale=min(scale,F(rhs*grid,used))
            scale=min(scale,F(int((1-1e-7)*grid/top),grid));den=1<<46
            for pwr in [1, .999, .99]:
                nums={i:int(den*z*scale*F(str(pwr)))for i,z in xx.items()};pt=out.with_suffix('.trial');pack(pt,[den,[[i,format(v,'x')]for i,v in nums.items() if v]])
                try:_,use,_=rounded(j,j.stdv,pt);break
                except ValueError:continue
            else:use={}
            if use:
                u=generalized_upper(B,mixed_matrix(j,use))
                if u and u<best:
                    pt.replace(out);best=float(u);print('verified direct',n,b,best,flush=True)
            if best<1:break
        if not strong and not rays:break
        for _,m,r,axes,d in sorted(strong,reverse=True)[:32]:
            sz=len(j.raw);j.square(m,r,d,axes)
            if len(j.raw)==sz:continue
            rhs,unit,co=j.raw[-1];op.addRow(-np.inf,rhs/unit,len(co),np.array(list(co),'int32'),np.array([w/unit for w in co.values()]))
if __name__=='__main__':
    for arg in sys.argv[1:]:
        n,b,k=map(int,arg.split('/'));search_direct(n,b,k)
