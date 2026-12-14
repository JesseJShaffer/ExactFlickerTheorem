"""Exact rational convex combination of full-cone lower Gram matrices."""
from run import *
from residual_atoms import verify as atoms,rounded
from scipy.linalg import eigh
from scipy.optimize import linprog
from budget import np
def banks(n,b,row,j=None):
    out={k:(den,A)for k,den,A in quadratics(row)}
    paths=[*sorted((HERE/'seeds').glob(f'N*{n}_{b}.bin')),*sorted((HERE/'seeds').glob(f'KR{n}_{b}.bin'))]
    if paths:
        j=j or Mixed(n,b)
        for path in paths:
            check=atoms if path.name.startswith('KR')else rounded
            _,x,_=check(j,j.stdv,path);out[path.name]=(1,mixed_matrix(j,x))
    return out
def exact(row,B,names,counts,mats):
    from math import lcm
    if min(counts)<=0 or len(set(names))!=len(names)or sum(counts)<=0:raise ValueError('convex mixture')
    den=lcm(*(mats[key][0]for key in names));length=len(B)
    G=[[sum(c*(den//mats[name][0])*mats[name][1][i][j]for c,name in zip(counts,names))for j in range(length)]for i in range(length)]
    return generalized_upper([[sum(counts)*den*x for x in line]for line in B],G)
def propose(n,b):
    verify_seal();row=next(r for r in blob(ROOT/'forecasts/F3.json')['rows']if r['N']==n and r['base']==b);es=row['head_basis'];raw=banks(n,b,row);names=list(raw);B=matrix(n,b,es)[1];arr=np.array([[x/S for x in line]for line in B]);ev,U=eigh(arr)
    if ev[0]<=0:raise ValueError('physical matrix is indefinite')
    W=U/np.sqrt(ev);G=np.array([W.T@np.array([[v/(S*raw[k][0])for v in rr]for rr in raw[k][1]])@W for k in names]);rays=list(np.eye(len(es)));count=len(names)
    for it in range(60):
        A=np.array([list(-np.einsum('i,aij,j->a',r,G,r))+[1]for r in rays]);res=linprog([0]*count+[-1],A_ub=A,b_ub=np.zeros(len(rays)),A_eq=[[1]*count+[0]],b_eq=[1],bounds=[(0,1)]*count+[(None,None)],method='highs',options={'threads':1})
        if not res.success:raise ValueError(res.message)
        w=res.x[:-1];mat=np.einsum('i,ijk->jk',w,G);val,V=eigh(mat)
        if w.size==1 or res.x[-1]-val[0]<1.e-7:break
        rays.extend([V[:,i]for i in range(min(6,len(es)))if val[i]<res.x[-1]-1e-8])
    count=[max(0,round(v*(1<<31)))for v in w];count[np.argmax(count)]+=(1<<31)-sum(count);names=[v for v,c in zip(names,count)if c];count=[v for v in count if v]
    u=exact(row,B,names,count,raw)
    if u is not None:write(HERE/'seeds'/f'mixture_{n}_{b}.json',{'names':names,'counts':count});print('mixture',n,b,float(u),names,flush=True)
if __name__=='__main__':
    for arg in sys.argv[1:]:
        n,b=map(int,arg.split('/'));propose(n,b)
