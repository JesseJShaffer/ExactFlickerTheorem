"""Favorable common mixed populations from divisor-pattern charge quotas."""
from borrowed_law import *
from scipy.optimize._highspy._core import _Highs
def search(n,b,source):
    R=HERE/'seeds';j=Mixed(n,b);data=design(n,'p2',(4,8));den,sup,rep,keys=pattern_groups(j,data,source);_,pop,_=head_proof_verified(data,source)
    h,r=data[3:5];Bgroup=defaultdict(int);ht={}
    for i,z in pop:
        d=h[i]
        if gcd(d,b)>1:continue
        if d not in ht:ht[d]=sum(1<<k for k,e in enumerate(j.es)if d%e==0)
        Bgroup[ht[d]]+=z*(ln(n*n)[1]-ln(d)[0])
    gs=defaultdict(dict);features=defaultdict(dict);q=len(j.dr);cost=[0]*q
    for i,(d,r)in enumerate(j.dr):
        k=keys[i];gs[k][i]=1;z=(ln(n*n)[0]-ln(d)[1])/S;features[k[1]][i]=-z;cost[i]=z
    raw=[(rhs/scale,{i:c/scale for i,c in co.items()})for rhs,scale,co in j.raw if co]
    for k,co in gs.items():raw.append((sup.get(k,0)/den,co))
    for k,c in Bgroup.items():
        if c<=0:continue
        co=dict(features[k]);co[q]=c/(den*S);raw.append((0,co))
    ptr=[0];ind=[];vals=[];rhs=[]
    for a,co in raw:
        rhs.append(a);ind.extend(co);vals.extend(co.values());ptr.append(len(ind))
    mat=csr_matrix((vals,ind,ptr),shape=(len(rhs),q+1)).tocsc()
    op=_Highs();op.setOptionValue('output_flag',False);op.setOptionValue('threads',1);m=len(rhs)
    op.addRows(m,np.full(m,-np.inf),np.array(rhs),0,np.zeros(m+1,'i'),np.zeros(0,'i'),np.zeros(0))
    op.addCols(q+1,np.array([0]*q+[-1.]),np.zeros(q+1),np.array(j.cap+[2],float),mat.nnz,mat.indptr,mat.indices,mat.data);op.run()
    if op.getModelStatus()!=MS.kOptimal:raise ArithmeticError(op.getModelStatus())
    sol=op.getSolution();print('t',n,b,sol.col_value[-1],flush=True)
    if sol.col_value[-1]<1e-4:return
    scale=1<<40;xs={i:max(0,min(j.cap[i]*scale,int(v*scale)))for i,v in enumerate(sol.col_value[:q])if v>0 and sup.get(keys[i],0)>0}
    fac=F(1)
    for rhs,_,co in j.raw:
        used=sum(w*xs.get(i,0)for i,w in co.items())
        if used:fac=min(fac,F(rhs*scale,used))
    tally=defaultdict(int)
    for i,z in xs.items():tally[keys[i]]+=z
    for k,v in tally.items():
        if v:fac=min(fac,F(sup[k]*scale,den*v))
    xs={i:z*fac.numerator//fac.denominator for i,z in xs.items()if z*fac>=1}
    D=lcm(scale,den);tally=defaultdict(int)
    for i,z in xs.items():tally[keys[i]]+=z
    mix=[[i,format(z*(D//scale),'x')]for i,z in xs.items()];res=[]
    for k,v in sup.items():
        total=v*(D//den)-tally[k]*(D//scale);assert total>=0
        if total:res.append([rep[k],k[0],format(total,'x')])
    p=R/f'H{n}_{b}.bin';pt=p.with_suffix('.trial');pack(pt,[format(D,'x'),mix,res]);l,x,count=verify(j,j.stdv,pt)
    mat=mixed_matrix(j,x);B=head_matrix(n,b,j.es,data[3],head_proof_verified(data,source))
    bound=generalized_upper(B,mat);pt.replace(p);print('bound',n,b,str(bound),float(bound)if bound else None,flush=True)
if __name__=='__main__':
    for token in __import__('sys').argv[1:]:
        n,b=map(int,token.split('/'));search(n,b,HERE/'seeds'/f'{n}_{b}_p2_4-8.bin')
