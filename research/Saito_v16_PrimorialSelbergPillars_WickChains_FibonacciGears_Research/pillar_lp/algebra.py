"""Sparse rational elimination and outward interval arithmetic for LP certificates."""
from fractions import Fraction as F
from functools import cache
from logs import log_interval,SCALE,primes_to
TICK=1<<66

def combine(a,b,factor=1):
    if not factor:return
    for k,v in b.items():
        t=a.get(k,0)+v*factor
        if t:a[k]=t
        elif k in a:del a[k]

def norm(a,c):
    return {k:v/c if isinstance(v,F) else F(v,c) for k,v in a.items()} if c!=1 else a

def solve(rows,rhs):
    """Square full-rank basis, with formal sparse right sides. Pure rational arithmetic."""
    rows=[dict(a) for a in rows];rhs=[dict(a) for a in rhs]
    n=len(rows);eq=set(range(n)); piv=[]
    # Choose the sparsest original row, then its lowest-frequency surviving variable.
    incid=[set() for _ in rows]
    for i,row in enumerate(rows):
        for j in row:incid[j].add(i)
    while eq:
        i=min(eq,key=lambda x:(len(rows[x]),x));row=rows[i]
        assert row,'singular candidate basis'
        j=min(row,key=lambda x:(len(incid[x]),x))
        c=row.pop(j);row=norm(row,c);rhs[i]=norm(rhs[i],c)
        for h in tuple(incid[j]):
            if h==i:continue
            assert h in eq
            s=rows[h].pop(j)
            for k,v in row.items():
                t=rows[h].get(k,0)-s*v
                if t:
                    rows[h][k]=t;incid[k].add(h)
                elif k in rows[h]:
                    del rows[h][k];incid[k].discard(h)
            combine(rhs[h],rhs[i],-s)
        for k in row:incid[k].discard(i)
        incid[j].clear();eq.remove(i);piv.append((i,j,row))
    out=[None]*n
    for i,j,row in reversed(piv):
        z=rhs[i]
        for k,v in row.items():combine(z,out[k],-v)
        out[j]=z
    return out

def plus(a,b):return (a[0]+b[0],a[1]+b[1])
def sub(a,b):return (a[0]-b[1],a[1]-b[0])
def times(a,b):
    vals=[x*y for x in a for y in b];return min(vals),max(vals)
def divide(a,b):
    assert b[0]>0
    return times(a,(F(1)/b[1],F(1)/b[0]))
def scale(a,s):
    x,y=a[0]*s,a[1]*s
    return (x,y) if s>=0 else (y,x)
def grid(a):
    return a[0].numerator*TICK//a[0].denominator,-(-a[1].numerator*TICK//a[1].denominator)
def rounded(a):
    x,y=grid(a);return F(x,TICK),F(y,TICK)
ZERO=(F(0),F(0))
@cache
def log_bounds(p):
    if p==0:return F(1),F(1)
    a,b=log_interval(p);return F(a,SCALE),F(b,SCALE)
def evaluate(v,bounds=log_bounds):
    ans=ZERO
    for k,c in v.items():ans=plus(ans,scale(bounds(k),c))
    return ans
def sign(v):
    if not v:return 0
    a,b=evaluate(v)
    if a>0:return 1
    if b<0:return -1
    raise AssertionError(('indeterminate logarithmic sign',v))

def factors(d,primes):
    v={}
    for p in primes:
        while d%p==0:d//=p;v[p]=v.get(p,0)+1
        if d==1:break
    assert d==1
    return v

# The native branch implements the same exact operations as the reference solver.
# Each returned vector is reconstructed in the native process before serialization.
reference_solve=solve
@cache
def native():
    import tempfile,subprocess
    from pathlib import Path
    folder=tempfile.TemporaryDirectory(prefix='pillar16_gmp_');exe=Path(folder.name)/'eliminate'
    subprocess.run(['c++','-O3','-std=c++17',str(Path(__file__).with_name('eliminate.cpp')),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
    return folder,exe
def solve(rows,rhs):
    if len(rows)<160 or any(set(row)-{0} for row in rhs):
        return reference_solve(rows,rhs)
    import subprocess
    def enc(v):return format(v.numerator,'x')+'/'+format(v.denominator,'x')
    def dec(v):
        n,sep,d=v.partition('/');return F(int(n,16),int(d,16) if sep else 1)
    lines=[str(len(rows))]
    for row,v in zip(rows,rhs):
        lines.append(' '.join([str(len(row))]+[str(k)+' '+enc(b)for k,b in row.items()]+[enc(v.get(0,0))]))
    exe=native()[1];out=subprocess.run([str(exe)],input='\n'.join(lines),capture_output=True,text=True,check=True)
    return [{0:dec(v)}if v!='0'else {} for v in out.stdout.splitlines()]
