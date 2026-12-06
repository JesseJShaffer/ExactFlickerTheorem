"""Search additional common mixed laws along a violating generalized direction."""
from targeted import *
from cone_plugin import saturated
from residual_atoms import atom_proposal
def search(j,data,rounds):
    n,b=j.n,j.b;R=HERE/'seeds';prefix=f'V{n}_{b}_'
    bp=R/f'U{n}_{b}.bin'
    if bp.exists():names,_,hc,_=unpack(bp)
    else:names=[f'{n}_{b}_p2_4-8.bin'];hc=[1]
    BB=[head_matrix(n,b,j.es,data[3],head_proof_verified(data,R/k))for k in names]
    B=exact_mix(BB,hc);B=np.array([[v/(S*sum(hc))for v in row]for row in B]);gs=[];raw=[];M=[];p=len(j.es)
    def add(name,x):
        gs.append(name);g=mixed_matrix(j,x);raw.append(g);M.append(np.array([[v/S for v in rr]for rr in g]))
    K=R/f'K{n}_{b}.bin'
    if K.exists():add(K.name,rv(j,j.stdv,K)[1])
    for t,w in [('saturated',j.stdv),('saturated_alternate',unpack(R/f'D{n}_{b}.bin')if(R/f'D{n}_{b}.bin').exists()else j.stdv)]:
        s=saturated(j,w)
        if s:add(t,s[1])
    if not M:return
    try:_,W=eigh(np.eye(p),M[0])
    except Exception:return
    Bt=W.T@B@W
    for iteration in range(rounds+1):
        G=[W.T@m@W for m in M];rays=list(np.eye(p));count=len(G)
        for sep in range(45):
            co=np.array([[v@g@v for g in G]+[-1.]for v in rays]);rhs=[v@Bt@v for v in rays]
            opt=linprog([0]*count+[-1],A_ub=-co,b_ub=-np.array(rhs),A_eq=[[1]*count+[0]],b_eq=[1],bounds=[(0,1)]*count+[(None,None)],method='highs',options={'threads':1})
            if not opt.success:raise ArithmeticError(opt.message)
            weights=opt.x[:count];gm=sum(w*g for w,g in zip(weights,G));ev,U=eigh(gm-Bt)
            if opt.x[-1]-ev[0]<2e-8:break
            rays.extend([U[:,k]for k in range(min(4,p))if ev[k]<opt.x[-1]-1e-10])
        estimate=eigh(Bt,gm,eigvals_only=True)[-1]
        print('cone mixture',n,b,iteration,estimate,ev[0],flush=True)
        if estimate<1 or iteration==rounds:break
        ray=W@U[:,0];maxv=max(abs(ray))
        if ray[0]<0:ray=-ray
        v=[int(round(u/maxv*(1<<25)))for u in ray];v[0]=max(1,v[0])
        k=R/f'{prefix}{iteration}.bin'
        if not k.exists():atom_proposal(j,v,k)
        add(k.name,rv(j,v,k)[1])
    den=1<<27;ww=[max(0,int(round(w*den)))for w in weights];ww[np.argmax(ww)]+=den-sum(ww)
    ix=[i for i,w in enumerate(ww)if w]
    out=R/f'UV{n}_{b}.bin';mult=sum(hc)
    pack(out,[names,[gs[i]for i in ix],[z*den for z in hc],[ww[k]*mult for k in ix]])
    result=rep(n,b,data,dict(zip(gs,raw)),out)
    print('verified global',n,b,float(result),flush=True)
if __name__=='__main__':
    for token in __import__('sys').argv[1:]:
        n,b=map(int,token.split('/'));j=Mixed(n,b);search(j,design(n,'p2',(4,8)),8)
