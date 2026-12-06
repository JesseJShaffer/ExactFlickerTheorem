"""Check whether reoptimizing the budget in each direction defines a quadratic form."""
from pathlib import Path
from fractions import Fraction as F
import sys
import numpy as np
from scipy.optimize import linprog
from majorant import assemble
from exact import Support,ROOT,S,ln,dump
sys.path.insert(0,str(ROOT/'collar'))
from receiver import exact_active
def main():
    n=128;w=2
    low,H,ids,logs,A=assemble(n,'buf1'); A=A.tocsc()
    active=np.flatnonzero(np.diff(A.tocsr().indptr))
    aa=A[active,:].tocsc()
    s=Support(n);rhs=np.array([s.row(int(d)+1) for d in active])
    results=[]
    for other in (3,5,7):
        bounds=[]
        for u,v in [(1,0),(0,1),(1,1),(1,-1)]:
            weight=[(u+v*(h%other==0))**2*(h%2) for h in ids]
            # M log(L) is fixed by the same moments in every law.
            M=(s.row(1)-s.row(2))*u*u+(s.row(other)-s.row(2*other))*(2*u*v+v*v)
            hlog=ln(H); llog=ln(n*n)
            lo=[wgt*(hlog[0]-lh[1]) for wgt,lh in zip(weight,logs)]
            hi=[wgt*(hlog[1]-lh[0]) for wgt,lh in zip(weight,logs)]
            objective=np.array([x/S for x in lo])
            r=linprog(objective,A_eq=aa,b_eq=rhs,bounds=(0,None),method='highs',options={'threads':1})
            assert r.success
            law=exact_active(aa,rhs,r.x)
            assert law is not None and all(z>=0 for z in law.values())
            check=[F(0)]*len(rhs)
            for j,z in law.items():
                for i in aa.indices[aa.indptr[j]:aa.indptr[j+1]]:check[i]+=z
            assert all(t==int(b) for t,b in zip(check,rhs))
            scale=2**66
            prices=[int(F(float(z))*scale//1) for z in r.eqlin.marginals]
            repair=max(0,max(sum(prices[i] for i in aa.indices[aa.indptr[j]:aa.indptr[j+1]])-lo[j]*scale//S for j in range(len(ids))))
            assert active[0]==0
            prices[0]-=repair
            primal=F(M*(llog[1]-hlog[0]),S)+sum(z*hi[j]/S for j,z in law.items())
            dual=F(M*(llog[0]-hlog[1]),S)+F(sum(q*int(b) for q,b in zip(prices,rhs)),scale)
            assert dual<=primal
            bounds.append((dual,primal))
            results.append(dict(v=[u,v],e=other,primal={str(ids[j]):str(z) for j,z in law.items() if z},dual_ticks={str(int(d)+1):str(z) for d,z in zip(active,prices) if z},B=[str(dual),str(primal)]))
        lo=bounds[2][0]+bounds[3][0]-2*(bounds[0][1]+bounds[1][1])
        hi=bounds[2][1]+bounds[3][1]-2*(bounds[0][0]+bounds[1][0])
        if lo>0 or hi<0:
            dump(ROOT/'receipts'/'selberg_parallelogram.json',dict(N=n,base=w,collar='BUF(1)',support=[1,other],cases=results,defect=[str(lo),str(hi)],target_label_queries=0,evidence_class='CERTIFIED_FINITE'))
            return
    raise RuntimeError('No separation on chosen tests')
if __name__=='__main__':main()
