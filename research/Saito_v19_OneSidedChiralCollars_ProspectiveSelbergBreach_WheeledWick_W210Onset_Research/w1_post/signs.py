"""Exact dual sign on an unsealed calibration geometry, independent of its optimum."""
from pathlib import Path
import json,gzip,os
from fractions import Fraction as F
from solver import np,apply,geom
HERE=Path(__file__).resolve().parent
def spath(c):return HERE/('signs' if c[6]==0 else 'tau_lowers')/('_'.join(map(str,c))+'.gz')
def exact(c):
    D=geom(c);A,b,cost,*_=D
    y={j:F(z) for j,z in json.loads(gzip.decompress(spath(c).read_bytes()))}
    a,q=apply(A,y,True);assert np.all(a<=cost.astype(object if q>2**58 else 'i8')*q)
    v=sum(z*int(b[j]) for j,z in y.items());assert v>0
    return v
def proposal(c,D,yv):
    A,b,cc,keys,rails,rows,_=D
    scale=1<<32;Y=np.rint(yv*scale).astype('i8')
    if sum(abs(int(z)) for z in Y)>=2**62:return False
    excess=int(max(0,max(A.T@Y-cc.astype('i8')*scale)))
    if excess:
        d1=np.flatnonzero(rows[:,0]==1);m=rows[d1[0],1]
        for i in d1:
            if rows[i,1]==m:Y[i]-=excess
    y={j:F(int(Y[j]),scale) for j in np.flatnonzero(Y)}
    a,unit=apply(A,y,True)
    if not np.all(a<=cc.astype('i8')*unit) or sum(v*int(b[j]) for j,v in y.items())<=0:return False
    p=spath(c);p.parent.mkdir(exist_ok=True)
    tmp=p.with_suffix('.tmp'+str(os.getpid()));tmp.write_bytes(gzip.compress(json.dumps([[int(j),str(z)] for j,z in sorted(y.items())],separators=(',',':')).encode(),mtime=0))
    try:os.link(tmp,p)
    except FileExistsError:pass
    finally:tmp.unlink()
    return True
