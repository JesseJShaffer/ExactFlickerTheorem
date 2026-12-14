"""LP proposals and exact rational pricing. The collar builder has no target-label API."""
import os,sys,json,subprocess,tempfile,hashlib,math,warnings,fcntl
from pathlib import Path
from fractions import Fraction as F
from functools import cache
from math import lcm,isqrt
import numpy as np
from scipy import sparse
from scipy.optimize import linprog,OptimizeWarning
warnings.filterwarnings('ignore',category=OptimizeWarning)
# Rational certificates can have long exact decimal coordinates on broad faces.
# Archive hash and finite matrix size are checked independently.
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
HERE=Path(__file__).resolve().parent
@cache
def exe(name):
    src=HERE/(name+'.cpp')
    run=Path(tempfile.gettempdir())/('v19collar_'+name+'_'+hashlib.sha256(src.read_bytes()).hexdigest()[:15])
    if not run.exists():
        tmp=str(run)+'.'+str(os.getpid())
        flags=['-lgmpxx','-lgmp'] if name in ('exact_solve','modular_solve') else []
        subprocess.run(['g++','-O3','-std=c++17',str(src),*flags,'-o',tmp],check=True);os.replace(tmp,run)
    return str(run)
def geom(case):
    n,w,g,l,o,k,mode=case
    buf=subprocess.check_output([exe('geometry'),*map(str,case)])
    hdr=np.frombuffer(buf,'<i4',7);nr,nc,nz,top,p2,matching,total=map(int,hdr)
    ptr=28
    def get(t,n):
        nonlocal ptr
        v=np.frombuffer(buf,t,n,ptr);ptr+=v.itemsize*n;return v
    b=get('<i4',nr);rows=get('<i4',3*nr).reshape((-1,3));cp=get('<i4',nc+1);ri=get('<i4',nz)
    keys=get('<i8',nc);rails=get('<i4',nc);assert ptr==len(buf)
    a=sparse.csc_matrix((np.ones(nz,dtype='b'),ri,cp),(nr,nc))
    if not mode:c=(keys==-1).astype('i')
    else:
        z=n if mode==2 else isqrt(2*n);pr=np.ones(z+1,dtype=bool);pr[:2]=False
        for p in range(2,isqrt(z)+1):
            if pr[p]:pr[p*p::p]=False
        c=((keys<0)&(keys>=-z)&pr[np.clip(-keys,0,z)]).astype('i')
    return a,b,c,keys,rails,rows,(top,p2,matching,total)

def rational(v,den):
    return {int(j):F(float(v[j])).limit_denominator(den) for j in np.flatnonzero(abs(v)>1e-9)}
def sparse_exact(A,b,v,tol=1e-12,small_den=32):
    A=A.tocsc();small={};rest=[]
    for j in np.flatnonzero(abs(v)>1e-9):
        f=F(float(v[j])).limit_denominator(small_den)
        if abs(float(f)-v[j])<tol:small[int(j)]=f
        else:rest.append(int(j))
    rhs=list(map(F,map(int,b)))
    for j,z in small.items():
        for i in A.indices[A.indptr[j]:A.indptr[j+1]]:rhs[i]-=z
    if not rest:return small if not any(rhs) else None
    T=A[:,rest].tocsr();lines=[f'{len(b)} {len(rest)}']
    for i,z in enumerate(rhs):
        a=T.indices[T.indptr[i]:T.indptr[i+1]]
        lines.append(' '.join(map(str,[len(a),z,*a])))
    lines.append(' '.join(str(F(float(v[j])).limit_denominator(2**24)) for j in rest))
    # Large rectangular rational factorizations compete for resident memory.
    # Serialize only such reconstructions; this does not alter their arithmetic.
    if len(rest)>=1200:
        lock=Path(tempfile.gettempdir())/'saito_v19_sparse_exact_memory.lock'
        with lock.open('a') as gate:
            fcntl.flock(gate,fcntl.LOCK_EX)
            p=subprocess.run([exe('modular_solve')],input='\n'.join(lines),text=True,capture_output=True)
    else:
        p=subprocess.run([exe('exact_solve')],input='\n'.join(lines),text=True,capture_output=True)
    if p.returncode:return None
    small.update(zip(rest,map(F,p.stdout.splitlines())));return small

def apply(A,vs,transpose=False):
    den=lcm(*(z.denominator for z in vs.values()))
    coef={i:int(z*den) for i,z in vs.items()};T=A.T.tocsc() if transpose else A
    if den<2**60 and sum(map(abs,coef.values()))<2**60:
        arr=np.zeros(T.shape[1],dtype='i8')
        for i,z in coef.items():arr[i]=z
        return T@arr,den
    arr=np.zeros(T.shape[0],dtype=object)
    for j,z in coef.items():
        for i in T.indices[T.indptr[j]:T.indptr[j+1]]:arr[i]+=z
    return arr,den
def check(data,x,y):
    A,b,c,*_=data
    if x is None or y is None or any(z<0 for z in x.values()):return False
    lhs,den=apply(A,x);rhs=b.astype(object if den*int(max(b))>=2**61 else 'i8')*den
    if not np.array_equal(lhs,rhs):return False
    prices,unit=apply(A,y,True)
    if not np.all(prices<=c.astype(object if unit>=2**61 else 'i8')*unit):return False
    return sum(z*int(c[j]) for j,z in x.items())==sum(z*int(b[i]) for i,z in y.items())
def propose(case,data=None):
    data=data or geom(case);a,b,c,*_=data
    if case[0]>=4096:
        from reduce import mobius
        T=mobius(data[5],*case[:2])
        eq=T@a;eq.eliminate_zeros()
        r=linprog(c,A_eq=eq,b_eq=T@b.astype("i8"),bounds=(0,None),method='highs-ipm',options={'threads':1})
        assert r.success,(case,r.message)
        return reconstruct(case,data,r.x,T.T@r.eqlin.marginals)
    r=linprog(c,A_eq=a,b_eq=b,bounds=(0,None),method='highs',options={'threads':1})
    assert r.success,(case,r.message)
    return reconstruct(case,data,r.x,r.eqlin.marginals)
def reconstruct(case,data,xv,yv):
    a,b,c,*_=data
    # Proposal checkpoints are outside archived sources. A saved numerical basis
    # still has to pass the full exact original-column pricing before publication.
    if os.environ.get('SAITO_W1_PROPOSAL_DIR'):
        dest=Path(os.environ['SAITO_W1_PROPOSAL_DIR']);dest.mkdir(exist_ok=True,parents=True)
        name='_'.join(map(str,case));tmp=dest/(name+'.'+str(os.getpid())+'.npz')
        np.savez_compressed(tmp,x=xv,y=yv);os.replace(tmp,dest/(name+'.npz'))
    for den in (120,100000,2**24):
        x=rational(xv,den);y=rational(yv,den)
        if check(data,x,y):break
    else:
        # Try the smaller core from obvious short fractions first. Any
        # incorrectly fixed mass is rejected by the original exact moments.
        x=sparse_exact(a,b,xv,tol=1e-8,small_den=128)
        if x is None or any(z<0 for z in x.values()):
            x=sparse_exact(a,b,xv)
        for den in (120,100000,2**24):
            y=rational(yv,den)
            if check(data,x,y):break
        else:
            near=np.flatnonzero(abs(a.T@yv-c)<1e-8)
            y=sparse_exact(a[:,near].T,c[near],yv);assert check(data,x,y),(case,'reconstruct',case)
    return x,y
if __name__=='__main__':
    import time
    args=tuple(map(int,sys.argv[1:]));t=time.monotonic();data=geom(args);print(data[0].shape,time.monotonic()-t,flush=True)
    x,y=propose(args,data);print('result',sum(z*int(data[2][i])for i,z in x.items()),time.monotonic()-t,len(x),len(y),flush=True)
