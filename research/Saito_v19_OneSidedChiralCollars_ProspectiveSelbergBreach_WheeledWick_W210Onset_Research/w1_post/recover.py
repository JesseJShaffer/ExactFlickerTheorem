"""Recover an unsealed LP proposal with exact sparse modular or GMP elimination."""
from solver import F,np,exe,rational,apply,check
import subprocess
def square(A,b,v,tol=1e-12,small_den=32):
    A=A.tocsc();small={};rest=[]
    for j in np.flatnonzero(abs(v)>1e-10):
        z=F(float(v[j])).limit_denominator(small_den)
        if abs(float(z)-v[j])<tol:small[int(j)]=z
        else:rest.append(int(j))
    rhs=list(map(F,map(int,b)))
    for j,z in small.items():
        for i in A.indices[A.indptr[j]:A.indptr[j+1]]:rhs[i]-=z
    if not rest:return small if not any(rhs) else None
    mat=A[:,rest].tocsr();lines=[f'{len(b)} {len(rest)}']
    for i,z in enumerate(rhs):
        ids=mat.indices[mat.indptr[i]:mat.indptr[i+1]]
        lines.append(' '.join(map(str,[len(ids),z,*ids])))
    lines.append(' '.join(str(F(float(v[j])).limit_denominator(2**24)) for j in rest))
    payload='\n'.join(lines)
    methods=('exact_solve','modular_solve') if len(rest)<1100 else ('modular_solve','exact_solve')
    for name in methods:
        try:p=subprocess.run([exe(name)],input=payload,text=True,capture_output=True,timeout=200)
        except subprocess.TimeoutExpired:continue
        if not p.returncode:
            small.update(zip(rest,map(F,p.stdout.splitlines())));return small
    return None
def reconstruct(case,data,xv,yv):
    A,b,c,*_=data
    for den in (120,100000,2**24):
        x=rational(xv,den);y=rational(yv,den)
        if check(data,x,y):return x,y
    x=square(A,b,xv,tol=1e-10,small_den=128)
    if x is None or any(z<0 for z in x.values()):x=square(A,b,xv,tol=1e-13)
    if x is None or any(z<0 for z in x.values()):raise ValueError('no valid reconstructed primal')
    for den in (120,100000,2**24):
        y=rational(yv,den)
        if check(data,x,y):return x,y
    for eps in (1e-9,1e-8,1e-7):
        near=np.flatnonzero(abs(A.T@yv-c)<eps)
        y=square(A[:,near].T,c[near],yv,tol=1e-13)
        if check(data,x,y):return x,y
    raise ValueError('no matching reconstructed dual')
