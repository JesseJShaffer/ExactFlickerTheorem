"""Adaptive joint common-law cone separation at a ratio of one."""
from converse_search import *
def search(n,b,rounds=18):
    j=Mixed(n,b);es=j.es;p=len(es);data=design(n,'p2',(4,8));R=HERE/'seeds'
    Bnames=sorted({f.name for f in R.glob(f'{n}_*_p2_4-8*.bin')if '4-8-9'not in f.name}|{f.name for f in R.glob(f'T{n}_{b}_*.bin')})
    Bs=[head_matrix(n,b,es,data[3],head_proof_verified(data,R/name))for name in Bnames]
    Gs={}
    for f in [R/f'K{n}_{b}.bin',*sorted(R.glob(f'V{n}_{b}_*.bin'))]:
        if f.exists():Gs[f.name]=mixed_matrix(j,rv(j,j.stdv,f)[1])
    for t,w in [('saturated',j.stdv),('saturated_alternate',unpack(R/f'D{n}_{b}.bin')if(R/f'D{n}_{b}.bin').exists()else j.stdv)]:
        s=saturated(j,w)
        if s:Gs[t]=mixed_matrix(j,s[1])
    arr=lambda x:np.array([[v/S for v in row]for row in x])
    gp=next(k for k,g in Gs.items()if pdt(g));_,W=eigh(np.eye(p),arr(Gs[gp]))
    vv=list(np.eye(p));geoids=data[3]
    head=np.array([[int(h%e==0)for e in es]if gcd(h,b)==1 else [0]*p for h in geoids],float)
    mix=np.array([[int(d%e==0)for e in es]for d,r in j.dr],float)
    hlog=np.array([(ln(n*n)[0]-ln(h)[1])/S for h in geoids]);glog=np.array([(ln(n*n)[0]-ln(h)[1])/S for h,r in j.dr])
    for it in range(rounds+1):
        Gnames=list(Gs);GB=np.array([W.T@arr(g)@W for g in Gs.values()]);HB=np.array([W.T@arr(g)@W for g in Bs])
        h,g=len(Bnames),len(Gnames);eq=np.zeros((2,h+g+1));eq[0,:h]=1;eq[1,h:h+g]=1
        for sep in range(90):
            co=np.array([list(np.einsum('i,aij,j->a',r,HB,r))+list(-np.einsum('i,aij,j->a',r,GB,r))+[1]for r in vv])
            opt=linprog([0]*(h+g)+[-1],A_ub=co,b_ub=np.zeros(len(co)),A_eq=eq,b_eq=[1,1],bounds=[(0,1)]*(h+g)+[(None,None)],method='highs',options={'threads':1})
            if not opt.success:raise ArithmeticError(opt.message)
            a=opt.x[:h];out=opt.x[h:h+g];B=np.einsum('i,ijk->jk',a,HB);G=np.einsum('i,ijk->jk',out,GB)
            ev,U=eigh(G-B)
            if opt.x[-1]-ev[0]<2e-7:break
            vv.extend([U[:,k]for k in range(min(4,p))if ev[k]<opt.x[-1]-1e-9])
        try:ratio=eigh(B,G,eigvals_only=True)[-1]
        except Exception:ratio=10.
        print('joint',n,b,it,ratio,ev[0],flush=True)
        if ratio<1 or it==rounds:break
        rays=[(wt,W@v)for v,wt in zip(vv,-opt.ineqlin.marginals)if wt>1e-8]
        if not rays:break
        def prices(SA,log):
            z=sum(wt*(SA@v)**2 for wt,v in rays)*log;sl=max(1e-12,max(abs(z)));return [int(v/sl*QPRICE)for v in z]
        hname=f'T{n}_{b}_joint{it}.bin';hp=R/hname
        if not hp.exists():witness(data[2],data[1],prices(head,hlog),hp,True)
        m=head_matrix(n,b,es,data[3],head_proof_verified(data,hp));hnew=m not in Bs
        if hnew:Bnames.append(hname);Bs.append(m)
        gname=f'V{n}_{b}_joint{it}.bin';gp=R/gname
        if not gp.exists():atom_proposal(j,j.stdv,gp,prices=prices(mix,glog))
        m=mixed_matrix(j,rv(j,j.stdv,gp)[1]);gnew=m not in Gs.values()
        if gnew:Gs[gname]=m
        if not hnew and not gnew:break
        if len(vv)>600:vv=vv[:p]+vv[-400:]
    def quant(w):
        z=[max(0,round(v*(1<<28)))for v in w];z[np.argmax(z)]+=(1<<28)-sum(z);return z
    A,GG=quant(a),quant(out);ha=[i for i,x in enumerate(A)if x];ga=[i for i,x in enumerate(GG)if x]
    tmp=R/f'UV{n}_{b}.trial';dest=tmp.with_suffix('.bin')
    pack(tmp,[[Bnames[i]for i in ha],[Gnames[i]for i in ga],[A[i]for i in ha],[GG[i]for i in ga]])
    bound=rep(n,b,data,Gs,tmp)
    if dest.exists():
        old=rep(n,b,data,Gs,dest)
        if old<bound:tmp.unlink();print('kept',float(old),flush=True);return
    tmp.replace(dest);print('verified joint',n,b,float(bound),flush=True)
if __name__=='__main__':
    for arg in __import__('sys').argv[1:]:
        n,b=map(int,arg.split('/'));search(n,b)
