"""Separate the final binary residue split as bounded feasibility subproblems."""
from discover import *
from collections import defaultdict
def solve(case):
    if sealed_file(case).exists():return
    n,w,g,l,o,k,_=case;d=geom(case);A,b,c,keys,rr,rows,meta=d;top=meta[0];M=16 if w==2 else 24
    t=time.monotonic();npairs=top//2
    left=np.flatnonzero((keys< -1)&(rr<npairs))
    mates={(int(keys[j]),int(rr[j])):j for j in np.flatnonzero(keys< -1)}
    right=np.array([mates[int(keys[j]),int(rr[j]+npairs)] for j in left]);ys=np.flatnonzero(keys>0)
    mu=len(left);smooth=len(ys);ids=np.r_[left,ys];Fmask=rows[:,1]==M;fl=np.flatnonzero(Fmask)
    idx={(int(d),int(r)):i for i,(d,m,r)in enumerate(rows)if m==M}
    keep=np.flatnonzero(~Fmask);lower=np.flatnonzero(Fmask&(rows[:,2]<M//2))
    upper=np.array([idx[int(rows[i,0]),int(rows[i,2])+M//2] for i in lower])
    # Summing the two binary children retains the coarse physical moment exactly.
    low=sparse.vstack([A[keep,:][:,ids],(A[lower,:]+A[upper,:])[:,ids]],format='csc');rhs=np.r_[b[keep],b[lower]+b[upper]]
    Smat=A[fl,:][:,ys].tocsr()
    cuts=sparse.hstack([sparse.csr_matrix((len(fl),mu)),Smat],format='csr');limits=b[fl].astype(float)
    gset=[]
    for r in range(M//2):
        ix=np.flatnonzero(Fmask&(rows[:,2]==r))
        if not len(ix):continue
        mix=np.flatnonzero(rr[left]%(M//2)==r)
        useleft=rr[left[mix]]%M==r;pick=np.where(useleft,left[mix],right[mix])
        H=A[ix,:][:,pick].tocsc();S=A[ix,:][:,ys].tocsc()
        gset.append((r,ix,mix,useleft,H,S))
    rng=np.random.default_rng(19);cost=np.zeros(len(ids));cache=None
    for it in range(72):
        if sealed_file(case).exists():return
        master=linprog(cost,A_eq=low,b_eq=rhs,A_ub=cuts,b_ub=limits,bounds=(0,None),method='highs-ipm',options={'threads':1,'time_limit':120})
        print('decomposed master',case,it,master.status,round(time.monotonic()-t,1),flush=True)
        if not master.success:return
        x=master.x;fine=np.zeros(len(c));fine[ys]=x[mu:];newcuts=[];newlim=[]
        for r,ix,mix,useleft,H,S in gset:
            cap=x[mix].clip(0);z=b[ix]-S@x[mu:];nc=len(ix)
            # Unit L1 slack supplies a bounded separating row-price vector.
            sub=sparse.hstack([H,sparse.eye(nc),-sparse.eye(nc)],format='csc')
            ub=np.r_[cap,np.full(2*nc,np.inf)]
            lp=linprog(np.r_[np.zeros(len(mix)),np.ones(2*nc)],A_eq=sub,b_eq=z,bounds=np.column_stack((np.zeros(len(ub)),ub)),method='highs',options={'threads':1})
            if not lp.success:raise ValueError(lp.message)
            if lp.fun<1e-7:
                part=np.clip(lp.x[:len(mix)],0,cap);fine[left[mix]]=np.where(useleft,part,cap-part);fine[right[mix]]=np.where(useleft,cap-part,part)
            else:
                q=lp.eqlin.marginals;co=np.zeros(len(ids));co[mix]=-np.maximum(H.T@q,0);co[mu:]=-S.T@q
                newcuts.append(sparse.csr_matrix(co));newlim.append(-b[ix]@q)
        if not newcuts:
            X,Y=reconstruct(case,d,fine,np.zeros(len(b)));packcert(case,X,Y);print('decomposed exact zero',case,round(time.monotonic()-t,1),flush=True);return
        cuts=sparse.vstack([cuts,*newcuts],format='csr');limits=np.r_[limits,newlim]
        print('separating cuts',len(newcuts),round(time.monotonic()-t,1),flush=True)
if __name__=='__main__':
    for line in Path(sys.argv[1]).read_text().splitlines():
        try:solve(tuple(map(int,line.split())))
        except Exception as e:print('decomposition error',repr(e),flush=True)
