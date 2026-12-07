"""Find objective-specific rational optima using the target-aware transportation quotient."""
import itertools,json,gzip,sys,os,time,traceback
from pathlib import Path
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from w1.lift import exe,reconstruct
from w1.reduce import mobius
from w1.transport import compress,approximate_lift
from w1.model import matrix,objectives,validate,make_vector

def solve(data,c,params):
    A,b,rows,keys,rails,meta=data
    d=(A,b,c.astype('i'),keys,rails,rows,meta)
    K,rhs,cost,tc=compress(d)
    nr=A.shape[0]
    T=mobius(rows,params[0],params[1])
    from scipy.sparse import block_diag,eye
    M=block_diag((T,eye(K.shape[0]-nr,format='csc',dtype=int)),format='csc')
    B=M@K;B.eliminate_zeros();right=M@rhs.astype('i8')
    r=linprog(cost,A_eq=B,b_eq=right,method='highs-ipm',options={'threads':1,'time_limit':20.})
    if not r.success:return None
    xv=approximate_lift(r.x,tc)
    yv=(M.T@r.eqlin.marginals)[:nr]
    x,y=reconstruct(params,d,xv,yv)
    arrays=[[[int(i),t.numerator,t.denominator] for i,t in sorted(v.items()) if t] for v in (x,y)]
    validate(data,c,*arrays)
    return arrays

if __name__=='__main__':
    out=Path(sys.argv[1])
    ns=list(map(int,sys.argv[2:]))
    for n in ns:
        for w,lev,side in itertools.product((2,6),(3,1,2),(1,0)):
            for k in ((2,4,3,5) if side else (1,2,3,4)):
                params=(n,w,0,lev,side,k)
                f=out/('_'.join(map(str,params))+'.json')
                g=out/('_'.join(map(str,params))+'.improved')
                if g.exists():continue
                old=json.loads(f.read_text()) if f.exists() else [None]*3
                if all(old):continue
                data=matrix(exe('geometry'),*params)
                for idx,c in list(enumerate(objectives(data[3],data[4])))[1:]:
                    if old[idx] is not None:continue
                    try:old[idx]=solve(data,c,params)
                    except Exception as e:print('ERR',params,idx,repr(e),flush=True)
                g.write_text(json.dumps(old,separators=(',',':')))
                print(params,[e is not None for e in old],flush=True)
