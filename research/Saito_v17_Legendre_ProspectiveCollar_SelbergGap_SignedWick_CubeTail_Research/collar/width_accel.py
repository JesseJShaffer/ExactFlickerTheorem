"""Search fractional events with a warm LP. An integer certificate decides each endpoint."""
from fractions import Fraction as F
import json
import sys
import warnings
import numpy as np
from scipy.optimize import linprog
from scipy.optimize._highspy._core import _Highs,HighsLp,MatrixFormat,HighsModelStatus
from receiver import BASE,matrix,exact_active,exact_check,rational_vector

def solve(n,w,extended=False,buffer=False):
    L=n*n;U=L+2*n
    lo=L if extended else 1; hi=2*(L-n) if extended else L
    if buffer:
        lo,hi=32,(n-1)//2
        frac=BASE/'widths'/f'{n}_{w}.json'
        if frac.exists():
            record=json.loads(frac.read_bytes())
            if record['status']=='exact':
                t=record['first_zero']['twice_radius']
                # A symmetric radius r fits in BUF(ceil(r/Q)).
                # BUF(k) itself fits inside radius (k+1)Q.
                hi=min(hi,(t+4*n-1)//(4*n))
                lo=max(lo,t//(4*n)-1)
    def limits(t):
        if buffer:return (L-2*n*t,U+2*n*t,0)
        return ((2*L-t)//2,max(U,(2*L+t)//2),0)
    for p in (() if extended else (BASE/'witnesses').glob(f'{n}_{w}_*.json')):
        o=json.loads(p.read_bytes());r=o['receipt']
        if r['minimum']!='0':continue
        while 'zero_from' in o:o=json.loads((p.parent/o['zero_from']).read_bytes())
        ss=[int(k) for k in o['x'] if int(k)>0]
        if ss:hi=min(hi,max(2,2*(L-min(ss))+1,2*(max(ss)-L) if max(ss)>U else 0))
    a,b,rr,keys,_=matrix(n,w,'SYM',2,limits(hi))
    # The activation events distinguish the open left and closed right endpoints.
    def permitted(t):
        assert t>=1
        left,right,_=limits(t)
        return (keys<0)|((keys>left)&(keys<=right))
    nr,nc=a.shape
    cur=np.ones(nc,dtype=bool)
    obj=np.zeros(nc);obj[0]=1
    mdl=HighsLp();mdl.num_col_=nc;mdl.num_row_=nr
    mdl.col_cost_=obj;mdl.col_lower_=np.zeros(nc);mdl.col_upper_=np.full(nc,np.inf)
    mdl.row_lower_=b;mdl.row_upper_=b
    mdl.a_matrix_.format_=MatrixFormat.kColwise
    mdl.a_matrix_.start_=a.indptr;mdl.a_matrix_.index_=a.indices;mdl.a_matrix_.value_=a.data
    h=_Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1);h.passModel(mdl)
    def evaluate(t):
        nonlocal cur
        allowed=permitted(t)
        ch=np.flatnonzero(cur!=allowed).astype('i')
        if len(ch):h.changeColsBounds(len(ch),ch,np.zeros(len(ch)),np.where(allowed[ch],np.inf,0.))
        cur=allowed
        h.run()
        assert h.getModelStatus()==HighsModelStatus.kOptimal
        sol=h.getSolution()
        return h.getObjectiveValue(),np.array(sol.col_value),np.array(sol.row_dual)
    def cert(t,zero):
        score,x,y=evaluate(t)
        ok=permitted(t);sub=a[:,ok].tocsc();kk=keys[ok]
        if zero:
            for attempt in range(3):
                v=x[ok]
                if attempt:
                    c=np.zeros(len(kk));c[0]=1
                    if attempt==2:c[1:]=(np.arange(len(kk)-1)%29)/29
                    r=linprog(c,A_eq=sub,b_eq=b,bounds=[(0,0)]+[(0,None)]*(len(kk)-1),method='highs-ipm' if attempt==1 else 'highs-ds',options={'threads':1})
                    if not r.success:continue
                    v=r.x
                for xx in (lambda:rational_vector(v,1000000), lambda:exact_active(sub,b,v)):
                    primal=xx()
                    if primal is not None and exact_check(sub,b,primal,{}):
                        return dict(twice_radius=t,minimum='0',columns=len(kk),y={},x={str(kk[j]):str(z) for j,z in primal.items() if z})
            return None
        scale=1<<66
        vals=[int(F(float(z))*scale//1) for z in y]
        err=max(0,max(sum(vals[i] for i in sub.indices[sub.indptr[j]:sub.indptr[j+1]])-(scale if j==0 else 0) for j in range(len(kk))))
        vals[0]-=err;v=F(sum(t*int(u) for t,u in zip(vals,b)),scale)
        if v>0:return dict(twice_radius=t,certified_lower=str(v),columns=len(kk),y={str(d):str(F(z,scale)) for d,z in zip(rr,vals) if z})
    if extended:
        dest=BASE/('extended_buffers' if buffer else 'extended_widths');dest.mkdir(exist_ok=True)
        value,_,_=evaluate(hi)
        if value>1e-9:
            law=cert(hi,False)
            assert law is not None
            out=dest/f'{n}_{w}.json'
            out.write_text(json.dumps(dict(N=n,W=w,status='positive_through_no_tiny_limit',geometry='buffer' if buffer else 'symmetric',endpoint=law),sort_keys=True,separators=(',',':'))+'\n')
            return
    while hi-lo>1:
        t=(hi+lo)//2;s,x,y=evaluate(t)
        if s<1e-8:
            pos=x>1e-10
            l,r=lo,t
            while r-l>1:
                mid=(l+r)//2
                if np.all(permitted(mid)[pos]):r=mid
                else:l=mid
            hi=r
        else:
            viol=(a.T@y>1e-8)&(~permitted(t))
            l,r=t,hi
            while r-l>1:
                mid=(l+r)//2
                if np.any(permitted(mid)[viol]):r=mid
                else:l=mid
            lo=l
    left=cert(lo,False);right=cert(hi,True)
    if left and right:
        result=dict(N=n,W=w,status='exact',epsilon=str(F(hi//2,L)),zero_at_endpoint=(hi%2==0),last_positive=left,first_zero=right)
    else:
        result=dict(N=n,W=w,status='unverified',candidate_twice_radius=hi)
    if buffer and result['status']=='exact':result.update(first_zero_buffer=hi,geometry='buffer');result.pop('epsilon');result.pop('zero_at_endpoint')
    out=BASE/('extended_buffers' if buffer else 'extended_widths' if extended else 'widths')/f'{n}_{w}.json'
    if result['status']=='exact' or not out.exists() or json.loads(out.read_bytes())['status']=='unverified':
        out.write_text(json.dumps(result,sort_keys=True,separators=(',',':'))+'\n')
    print(n,w,result['status'],hi,flush=True)
if __name__=='__main__':
    warnings.filterwarnings('ignore')
    buffer='--buffer' in sys.argv
    extended='--extended' in sys.argv or buffer
    for cell in (v for v in sys.argv[1:] if not v.startswith('--')):
        solve(*map(int,cell.split(',')),extended=extended,buffer=buffer)
