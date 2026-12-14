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
    if any(type(j) is not int or not 0<=j<A.shape[1] for j in x) or any(type(i) is not int or not 0<=i<A.shape[0] for i in y):return False
    lhs,den=apply(A,x);rhs=b.astype(object if den*int(max(b))>=2**61 else 'i8')*den
    if not np.array_equal(lhs,rhs):return False
    prices,unit=apply(A,y,True)
    if not np.all(prices<=c.astype(object if unit>=2**61 else 'i8')*unit):return False
    return sum(z*int(c[j]) for j,z in x.items())==sum(z*int(b[i]) for i,z in y.items())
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
