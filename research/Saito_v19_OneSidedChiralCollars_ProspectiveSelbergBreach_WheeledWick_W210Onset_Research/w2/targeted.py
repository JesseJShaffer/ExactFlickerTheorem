"""Selector-independent converse proposals by column generation over feasible head laws."""
from law_mix import *
from residual_atoms import verify as rv
from cone_plugin import saturated
def fit_hull(grams,G):
    p=len(G);count=len(grams)
    # Whiten only for proposing separating directions. Exact positivity is
    # checked on the original integer matrices in the separate rep receiver.
    _,chol=eigh(np.eye(p),G)
    forms=np.array([chol.T@B@chol for B in grams])
    rays=list(np.eye(p));w=None
    for _ in range(110):
        matrix=np.array([[v@B@v for B in forms]+[-1]for v in rays])
        opt=linprog([0]*count+[1],A_ub=matrix,b_ub=np.zeros(len(rays)),A_eq=[[1]*count+[0]],b_eq=[1],bounds=[(0,None)]*count+[(None,None)],method='highs',options={'threads':1})
        if not opt.success:raise ArithmeticError(opt.message)
        w=opt.x[:count];bb=sum(k*B for k,B in zip(w,forms));val,V=eigh(bb)
        if val[-1]-opt.x[-1]<1e-8:break
        rays.extend([V[:,k]for k in range(max(0,p-3),p)if val[k]>opt.x[-1]+1e-10])
    normals=[(a,chol@r)for a,r in zip(-opt.ineqlin.marginals,rays)if a>1e-7]
    return w,val[-1],normals
def search_cell(j,data,gname,gm,path,rounds=10,kind='p2'):
    R=HERE/'seeds';n,b=j.n,j.b;es=j.es;p=len(es)
    names=[s.name for s in sorted(R.glob(f'{n}_*_{kind}_4-8*.bin'))if '4-8-9'not in s.name]
    G=np.array([[v/S for v in row]for row in gm])
    if not pdt(gm):raise ArithmeticError('singular common mixed law')
    mats=[head_matrix(n,b,es,data[3],head_proof_verified(data,R/name))for name in names]
    BB=[np.array([[v/S for v in row]for row in B])for B in mats]
    ids=data[3];geo=np.array([[int(h%e==0)for e in es]if gcd(h,b)==1 else [0]*p for h in ids],float)
    logs=np.array([(ln(n*n)[0]-ln(h)[1])/S for h in ids])
    for it in range(rounds+1):
        w,top,rays=fit_hull(BB,G)
        print('candidate',n,b,it,top,flush=True)
        if it==rounds or top<1 or not rays:break
        cost=np.zeros(len(ids))
        for q,v in rays:cost+=q*(geo@v)**2
        cost*=logs;scale=max(1e-10,max(abs(cost)))
        price=[int(x/scale*QPRICE)for x in cost]
        name=f'T{n}_{b}_{it}.bin' if kind=='p2' else f'TB{n}_{b}_{kind}_{it}.bin';file=R/name
        if not file.exists():witness(data[2],data[1],price,file,True)
        mat=head_matrix(n,b,es,ids,head_proof_verified(data,file))
        if mat in mats:break
        names.append(name);mats.append(mat);BB.append(np.array([[v/S for v in row]for row in mat]))
    if len(w)!=len(names):raise ArithmeticError('inconsistent hull')
    iv=[max(0,round(z*(1<<27)))for z in w];iv[np.argmax(iv)]+=(1<<27)-sum(iv)
    ix=[i for i,t in enumerate(iv)if t]
    pack(path,[[names[i]for i in ix],[gname],[iv[i]for i in ix],[1<<27]])
    return rep(n,b,data,{gname:gm},path)
if __name__=='__main__':
    for s in __import__('sys').argv[1:]:
        n,b=map(int,s.split('/'));j=Mixed(n,b);R=HERE/'seeds';data=design(n,'p2',(4,8))
        path=R/f'K{n}_{b}.bin';res=rv(j,j.stdv,path) if path.exists() else saturated(j,j.stdv)
        if not res:continue
        gname=path.name if path.exists()else 'saturated'
        try:rr=search_cell(j,data,gname,mixed_matrix(j,res[1]),R/f'U{n}_{b}.bin');print('verified',n,b,float(rr),flush=True)
        except ArithmeticError as e:print(n,b,e,flush=True)
