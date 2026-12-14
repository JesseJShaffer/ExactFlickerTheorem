"""Post-seal physical head matrices and admissible common Gram certificates."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from optimize import *
from collections import Counter

def seal():
    p=ROOT/'FORECAST_COMMITMENTS.txt'
    # The mandatory global seal is checked by content, independently of file age.
    rows=p.read_text().splitlines();assert len(rows)==8
    for line in rows:
        h,f=line.split(); assert hashlib.sha256((ROOT/f).read_bytes()).hexdigest()==h
    assert len({line.split()[1]for line in rows})==8

@cache
def heads(n):
    seal();L=n*n;u=L+2*n;r=list(range(L+1,u+1));h=[1]*(2*n)
    for p in primes(n):
        for j in range((-L-1)%p,2*n,p):
            while r[j]%p==0:r[j]//=p;h[j]*=p
    assert all(a*b==L+j+1 for j,(a,b) in enumerate(zip(r,h)))
    return Counter(h),Counter(b for a,b in zip(r,h)if a>1 and b>1)

def matrix(n,b,es):
    hit,mix=heads(n);k=len(es);dlo={};dhi={}
    # An incidence outer product is positive semidefinite, so rounding each
    # scalar head charge outward gives a Loewner interval, even for negative weights.
    for h,m in hit.items():
        if gcd(h,b)>1:continue
        lo,hi=ln(h);l,u=ln(n*n)
        ix=tuple(i for i,e in enumerate(es)if h%e==0)
        dlo[ix]=dlo.get(ix,0)+m*(l-hi);dhi[ix]=dhi.get(ix,0)+m*(u-lo)
    def build(d):
        a=[[0]*k for _ in es]
        for ix,q in d.items():
            for i in ix:
                for j in ix:a[i][j]+=q
        return a
    return build(dlo),build(dhi)
def bil(v,M):
    return sum(x*y*c for x,r in zip(v,M) for y,c in zip(v,r))
def normalized(v):
    return list(comp(v)) if v[0]>0 else list(comp([-x for x in v]))
def set_price_geometry(j,es):
    j.V=[[i for i,e in enumerate(es) if d%e==0] for d in j.ds]
    j.J=np.zeros((len(j.ds),len(es)))
    for jc,ix in enumerate(j.V):j.J[jc,ix]=1
def warm(j,old,disc,witness=None):
    # Preserve every archived selector coordinate. Raw shared constraints
    # and PSD cuts use their supported reduced basis; only the objective widens.
    orig=j.es.copy();v=normalized(list(map(int,old['v'])));es=old['e']
    tr=[v[es.index(e)] for e in orig]
    if disc:j.train(tr,5)
    else:
        for c in witness['cuts']:j.add_square(c)
    j.es=es;set_price_geometry(j,es)
    if disc:(lo,hi),wit=j.solve(v)
    else:lo,hi=j.price(v,witness);wit=witness
    a,b=matrix(j.n,j.b,es);B=F(bil(v,a),S*v[0]**2)
    initial=F(bil(v,b),S*v[0]**2);row=dict(N=j.n,base=j.b,selector_length=len(es),resource_basis_length=len(orig),G_ticks=[ticks(lo),-ticks(-hi)],physical_ratio_ticks=[ticks(B/hi),-ticks(-initial/lo)],target_label_queries_in_cap=0)
    return row,wit
class Inertia:
    def __init__(self):
        src=Path(__file__).with_name('posdef.cpp');p=Path(tempfile.gettempdir())/('saito18_spd_'+hashlib.sha256(src.read_bytes()).hexdigest()[:14])
        if not p.exists():
            with tempfile.TemporaryDirectory() as t:
                exe=Path(t)/'spd';subprocess.run(['g++','-O3',str(src),'-lgmpxx','-lgmp','-o',str(exe)],check=True);exe.replace(p)
        self.proc=subprocess.Popen([str(p)],text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    def check(self,a,semidefinite=False):
        self.proc.stdin.write(str(-len(a) if semidefinite else len(a))+'\n'+' '.join(str(v) for i,r in enumerate(a) for v in r[:i+1])+'\n');self.proc.stdin.flush()
        return self.proc.stdout.readline().strip()=='1'
    def close(self):self.proc.stdin.close();self.proc.wait()

def matrix_sum(j,xt,logs):
    k=len(j.es);m=[[0]*k for _ in range(k)]
    for ix,x,c in zip(j.V,xt,logs):
        if x:
            y=x*c
            for q in ix:
                for r in ix:m[q][r]+=y
    return m

def admissible(j,xt,xd,spd):
    assert all(0<=x<=c*xd for x,c in zip(xt,j.cap))
    assert all(sum(x*xt[d]for d,x in row.items())<=r*xd for _,r,row in j.raw)
    mm=matrix_sum(j,xt,[1]*len(xt))
    return spd.check([[xd*z-t for z,t in zip(a,b)]for a,b in zip(j.M,mm)])
def certify_upper(j,xt,xd,hi,spd):
    assert admissible(j,xt,xd,spd)
    gl=matrix_sum(j,xt,[ln(j.n*j.n)[0]-ln(d)[1]for d in j.ds])
    if not spd.check(gl):return None
    a=np.array([[x/S for x in row]for row in hi]);g=np.array([[x/(xd*S) for x in row]for row in gl])
    val=eigh(a,g,eigvals_only=True)[-1]
    w=math.ceil(val*1e8)+2;unit=10**8
    while not spd.check([[w*x-unit*xd*y for x,y in zip(r,s)]for r,s in zip(gl,hi)]):w+=max(1,abs(w)//10000)
    return F(w,unit)
import math
