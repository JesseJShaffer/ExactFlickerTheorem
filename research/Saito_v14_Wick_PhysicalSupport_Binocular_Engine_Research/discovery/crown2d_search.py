"""Optional numerical proposal search. The released bivariate verifier uses integers only."""
import json,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'crown2d'))
from bivariate import *
import numpy as np
from scipy.optimize import linprog
from scipy.linalg import qr

def exact_square(a,b):
    n=len(a)
    a=[list(map(F,r))+[F(v)] for r,v in zip(a,b)]
    for i in range(n):
        j=next(j for j in range(i,n) if a[j][i])
        a[i],a[j]=a[j],a[i];scale=a[i][i]
        a[i]=[x/scale for x in a[i]]
        for j in range(n):
            if j!=i and a[j][i]:
                scale=a[j][i];a[j]=[x-scale*y for x,y in zip(a[j],a[i])]
    return [r[-1] for r in a]


def recover_dual(rows,cs,book,physical):
    K=len(cs)
    def isactive(v):return dot(v,cs)==0
    tight=[v for v in rows if isactive(v)]
    signs={};mu=[F() for _ in cs];zero=[]
    for v,(m,e) in book.items():
        q=dot(v,cs)
        sg=1 if q>0 else -1
        if q==0 and e and physical:zero.append((v,2*e))
        for j,z in enumerate(v):mu[j]+=(m-(e*sg if physical else 0))*z
    col=tight+[v for v,_ in zero]
    limits=[None]*len(tight)+[y for _,y in zero]
    A=np.asarray(col).T[1:]
    b=np.array([float(v) for v in mu[1:]])
    for weight in (0,1,2):
        res=linprog(np.zeros(len(col)) if weight==0 else np.random.default_rng(weight).uniform(0,1,len(col)),
          A_eq=A,b_eq=b,bounds=[(0,float(v) if v else None) for v in limits],
          method='highs-ds',options={'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10})
        if not res.success:continue
        for eps in [1e-10,1e-12,1e-14,1e-8,1e-11]:
            free=[];rr=mu[1:].copy();ys=[F() for _ in col]
            for i,z in enumerate(res.x):
                if z<eps:continue
                if limits[i] and (float(limits[i])-z)<eps:
                    ys[i]=limits[i]
                    for j,v in enumerate(col[i][1:]):rr[j]-=v*ys[i]
                else:free.append(i)
            try:
                sol=[]
                if free:
                    B=A[:,free];_,rv,idx=qr(B.T,pivoting=True,mode='economic')
                    eq=idx[:len(free)]
                    if len(eq)<len(free):continue
                    sol=exact_square(B[eq,:].tolist(),[rr[i] for i in eq])
                for i,v in zip(free,sol):ys[i]=v
                if any(z<0 or (h is not None and z>h) for z,h in zip(ys,limits)):continue
                if any(dot([v[j] for v in col],ys)!=mu[j] for j in range(1,K)):continue
                dual=[[list(v),str(z)] for v,z in zip(tight,ys) if z]
                sub={','.join(map(str,v)):str(-1+2*y/bound) for (v,bound),y in zip(zero,ys[len(tight):]) if y}
                return dual,sub
            except (ValueError,ZeroDivisionError,StopIteration):pass
    raise ValueError(('dual',K,len(tight),len(zero)))


def solve_case(n,degree,dims,scope,goal,atoms,mat,formal=True):
    ii=coordinates(degree,dims);physical=goal=='physical';K=len(ii)
    base=sorted(set(tuple(v[i] for i in ii) for (r,s),v in lattice(n) if r or formal))
    more=sorted(set(tuple(v[i+1] for i in ii) for v in atoms)) if scope=='supported' else []
    allrows=np.array(more,dtype=np.int64) if more else None
    active=list(base)
    if not physical and scope=='full' and dims==2:pass
    book=view(mat,ii);mu=[sum(m*v[i] for v,(m,e) in book.items()) for i in range(K)]
    g=[(v,e) for v,(m,e) in book.items() if physical and e]
    # group the masks by their projected sign instead of linearizing every divisor
    for trial in range(70):
        A=[];bb=[]
        for v in active:A.append(list(v[1:])+[0]*len(g));bb.append(-v[0])
        for j,(v,e) in enumerate(g):
            for signum in [-1,1]:
                row=[signum*a for a in v[1:]]+[0]*len(g)
                row[K+j-1]=-1
                A.append(row);bb.append(-signum*v[0])
        res=linprog([-float(v) for v in mu[1:]]+[float(e) for v,e in g],A_ub=A,b_ub=bb,
          bounds=(None,None),method='highs-ds',options={'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-10})
        if res.status==3 and more and len(active)<len(base)+len(more):
            add=more[::max(1,len(more)//300)]
            if set(add)<=set(active):add=more
            active=sorted(set(active)|set(add));continue
        if res.status==3:raise ValueError('unbounded')
        if not res.success:raise ValueError(res.message)
        coef=[F(1)]+[F(float(x)).limit_denominator(300000) for x in res.x[:K-1]]
        numer,den=cover(coef)
        if den>1000000:
            xx=np.r_[1.,res.x[:K-1]]
            rows=active+([v for v,e in g] if physical else [])
            cand=np.asarray([r for r in rows if abs(np.dot(r,xx))<=1e-8*max(1,max(map(abs,r)))])
            eq=list(cand) if cand.size else []
            eq.extend(np.eye(K,dtype=int)[i] for i in range(1,K) if abs(xx[i])<=1e-10)
            mat_eq=np.asarray(eq)
            _,rr,idx=qr(mat_eq[:,1:].T,pivoting=True,mode='economic')
            if len(idx)>=K-1 and abs(rr[K-2,K-2])>1e-8:
                selected=mat_eq[idx[:K-1]]
                coef=[F(1)]+exact_square(selected[:,1:].tolist(),(-selected[:,0]).tolist())
                numer,den=cover(coef)
        dtype=object if max(abs(v) for v in numer)*100000*K>=2**62 else np.int64
        if allrows is not None:
            score=allrows@np.asarray(numer,dtype=dtype);bad=np.flatnonzero(score>0)
            if len(bad):
                top=bad[np.argsort(score[bad])[-12:]]
                add={more[i] for i in top}|{more[i] for i in bad[::max(1,len(bad)//12)][:12]}
                if add<=set(active):raise ValueError(('primal reconstruction',coef))
                active=sorted(set(active)|add);continue
        assert all(dot(v,numer)<=0 for v in active)
        try:dual,z=recover_dual(active,coef,book,physical)
        except ValueError:
            if allrows is None:raise
            ii_tight=np.flatnonzero(allrows@np.asarray(numer,dtype=dtype)==0)
            dual,z=recover_dual(sorted(set(active)|{more[i] for i in ii_tight}),coef,book,physical)
        out={'N':n,'formal_lattice':formal,'degree':degree,'dimensions':dims,'scope':scope,'goal':goal,'c':list(map(str,coef)),'constraints':dual,'zero_subgradient':z}
        return out


def search(n):
    path=Path('/tmp')/f'crown14_{n}.bin'
    atoms=read_rows(path)
    mat=prices(n)
    out_path=HERE/f'lp_{n}.txt'
    done=json.loads(out_path.read_bytes()) if out_path.exists() else {}
    for scope in ('supported','full'):
        for degree,dims,formal in [(3,2,True),(5,2,True),(3,1,False),(5,1,False),(7,1,False),(3,2,False),(5,2,False)]:
            for goal in ('canonical','physical'):
                key=f'{scope}/{degree}/{dims}/{goal}'+('/realizable' if dims==2 and not formal else '')
                if key in done:continue
                try:
                    row=solve_case(n,degree,dims,scope,goal,atoms,mat[scope],formal)
                    result=candidate_check(n,row,atoms,mat[scope])
                    print(n,key,result['exact_optimum'],flush=True)
                    done[key]=row
                    out_path.write_text(json.dumps(done,separators=(',',':'),sort_keys=True)+'\n')
                except Exception as err:print(n,key,'ERROR',str(err)[:600],flush=True)
if __name__=='__main__':
    search(int(sys.argv[1]))
