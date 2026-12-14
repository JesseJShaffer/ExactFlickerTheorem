"""One-sided Selberg donor LP. Every equality uses a supported physical period."""
from exact import *
from scipy.sparse import csr_matrix,csc_matrix,vstack
from scipy.optimize._highspy._core import _Highs,HighsBasisStatus as BS,HighsModelStatus as MS
import numpy as np,subprocess,tempfile,hashlib,zlib,os
from array import array
from collections import defaultdict
HERE=Path(__file__).resolve().parent
QPRICE=1<<135
@cache
def native(name):
    src=HERE/(name+'.cpp');exe=Path(tempfile.gettempdir())/('saito19_'+name+hashlib.sha256(src.read_bytes()).hexdigest()[:16])
    if not exe.exists():
        with tempfile.TemporaryDirectory() as td:
            tmp=Path(td)/'exe';subprocess.run(['g++','-O3','-std=c++17',str(src),'-lgmpxx','-lgmp','-o',str(tmp)],check=True);tmp.replace(exe)
    return str(exe)
def progression(n,d,m,r):
    q=2*n;g=gcd(d,m);period=d//g*m
    if period>q or min(m,d)<1:raise ValueError(('horizon',n,d,m))
    L=n*n;U=L+q
    for addr in (L,U):
        t_wave,r_slot=divmod(addr,m);u_cof,rem=divmod(addr,d)
        assert t_wave*m+r_slot==d*u_cof+rem
    if r%g:return 0
    residue=d*((r//g*pow(d//g,-1,m//g))%(m//g)) if m!=g else 0
    cnt=(U-residue)//period-(L-residue)//period
    full,tail=divmod(q,period);first=1+(residue-L-1)%period
    assert cnt==full+int(first<=tail)
    return cnt
def domains(n,low,high):
    raw=np.frombuffer(subprocess.check_output([native('generate'),str(n),'1',str(low),str(high),'0']),np.uint32)
    j=0;out=[]
    while j<len(raw):
        h=int(raw[j]);k=int(raw[j+1]);out.append((h,tuple(sorted(map(int,raw[j+2:j+2+k])))));j+=k+2
    return out
@cache
def small(n):
    t=[[] for _ in range(n+1)]
    for d in range(1,n+1):
        for h in range(d,n+1,d):t[h].append(d)
    return [(i,tuple(t[i])) for i in range(1,n+1)]
def collar(n,kind):
    lo=n*n;Q=2*n
    return (lo-Q,lo+2*Q) if kind=='b1' else (lo,lo+int(kind[1:])*Q)
def design(n,kind,mods):
    lo,hi=collar(n,kind);q=2*n;bad=Support(n).forbidden
    defs=[(d,1,0)for d in range(1,q+1) if d not in bad]; dsnum={d:j for j,(d,_,_) in enumerate(defs)}
    group={};offset={}
    for d in range(1,q+1):
        ms=[m for m in mods if d*m<=q and gcd(d,m)==1]
        # Drop redundant lower-resolution rows if a supported refining modulus exists.
        ms=[m for m in ms if not any(m!=m2 and m2%m==0 for m2 in ms)]
        if ms:group[d]=ms
        for m in ms:
            offset[d,m]=len(defs)
            defs.extend((d,m,r) for r in range(1,m)) # missing r=0 follows from the exact raw d total
    rhs=np.array([progression(n,d,m,r) for d,m,r in defs],dtype='int64')
    top=1
    for m in mods:top=lcm(top,m)
    units=[r for r in range(top) if gcd(r,top)==1]
    allowed={g:sorted({(g*r)%top for r in units}) for g in range(1,top+1) if top%g==0}
    ptr=array('i',[0]);ix=array('i');ids=[];rails=[]
    sm=domains(n,lo,hi)
    for h,ds in small(n)+sm:
        base=[dsnum[d]for d in ds];parts=[(m,offset[d,m]) for d in ds if d in group for m in group[d]]
        for r in ([h%top] if h>n else allowed[gcd(h,top)]):
            ids.append(h);rails.append(r)
            ix.extend(base);ix.extend(t+r%m-1 for m,t in parts if r%m);ptr.append(len(ix))
    A=csc_matrix((np.ones(len(ix),dtype='int8'),np.frombuffer(ix,'i'),np.frombuffer(ptr,'i')),shape=(len(defs),len(ids)))
    return defs,rhs,A,ids,rails
@cache
def divisor_amp(n,b):
    den,la=fit(isqrt(2*n//b),b);return den,la
@cache
def hnorm(n,b,weights):
    den=weights[0];es=list(divisor_amp(n,b)[1])
    a=[0]*(n+1)
    for e,v in zip(es,weights):
        for d in range(e,n+1,e):a[d]+=v
    parts=[F(a[d]*a[d],d) for d in range(2,n+1) if a[d] and gcd(d,b)==1]
    while len(parts)>1:
        parts=[parts[i]+parts[i+1]for i in range(0,len(parts)-1,2)]+(parts[-1:]if len(parts)%2 else [])
    return parts[0]*(2*n)/den**2

def budget_cost(n,b,ids,vector=None):
    den,la=divisor_amp(n,b)
    if vector is not None:den=vector[0];la=dict(zip(la,vector))
    am={};lo={};hi={};base=ln(n*n)
    for h in set(ids):
        v=sum(c for e,c in la.items() if h%e==0) if gcd(h,b)==1 else 0
        am[h]=v
        ll,hh=ln(h);div=S*den*den
        lo[h]=v*v*(base[0]-hh)*QPRICE//div;hi[h]=ceildiv(v*v*(base[1]-ll)*QPRICE,div)
    norm=hnorm(n,b,tuple(la.values()))
    return [lo[x] for x in ids],[hi[x] for x in ids],norm,am
def eqsolve(A,rhs):
    A=A.tocsr();m,k=A.shape
    if m==0:return []
    assert m==k
    parts=[f'{m} {k}']
    for i,b in enumerate(rhs):
        links=A.indices[A.indptr[i]:A.indptr[i+1]]
        parts.append(str(len(links))+' '+str(b)+' '+' '.join(map(str,links)))
    parts.append('0 '*k)
    v=subprocess.run([native('exact_solve')],input='\n'.join(parts),text=True,capture_output=True,check=True)
    return list(map(F,v.stdout.split()))
def propose(A,rhs,lo,method='simplex'):
    h=_Highs()
    for k,v in [('output_flag',False),('threads',1),('solver',method),('primal_feasibility_tolerance',1e-9),('dual_feasibility_tolerance',1e-10)]:h.setOptionValue(k,v)
    m,n=A.shape
    h.addRows(m,rhs,rhs,0,np.zeros(m+1,'i'),np.zeros(0,'i'),np.zeros(0))
    h.addCols(n,np.array([v/QPRICE for v in lo]),np.zeros(n),np.full(n,np.inf),A.nnz,A.indptr,A.indices,A.data.astype(float));h.run()
    if h.getModelStatus()!=MS.kOptimal:raise ArithmeticError(str(h.getModelStatus()))
    bs=h.getBasis();rr=np.array([i for i,t in enumerate(bs.row_status)if t!=BS.kBasic]);cc=np.array([i for i,t in enumerate(bs.col_status)if t==BS.kBasic])
    assert len(rr)==len(cc)
    return rr.tolist(),cc.tolist()
def pack(p,obj):
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_bytes(zlib.compress(json.dumps(obj,separators=(',',':')).encode(),6))
def unpack(p):return json.loads(zlib.decompress(p.read_bytes()))
def witness(A,rhs,lo,seed,discover):
    if discover and not seed.exists():
        rr,cc=propose(A,rhs,lo,'simplex' if len(rhs)<6000 else 'ipm')
        BB=A[rr,:][:,cc];qd=[lo[j]for j in cc]
        if len(rr)>3500:
            from lift import lift_primal,lift_dual
            try:
                xd,xi=lift_primal(BB,rhs[rr]);yy=lift_dual(BB.T,qd)
            except ArithmeticError:
                x=eqsolve(BB,rhs[rr]);y=eqsolve(BB.T,qd);xd=1
                for v in x:xd=lcm(xd,v.denominator)
                xi=[int(v*xd)for v in x];yy=[v.numerator//v.denominator for v in y]
        else:
            x=eqsolve(BB,rhs[rr]);y=eqsolve(BB.T,qd);xd=1
            for v in x:xd=lcm(xd,v.denominator)
            xi=[int(v*xd)for v in x];yy=[v.numerator//v.denominator for v in y]
        assert min(xi)>=0
        div=gcd(xd,*xi);xd//=div;xi=[x//div for x in xi]
        obj=[format(xd,'x'),[[j,format(v,'x')]for j,v in zip(cc,xi) if v],[[r,format(v,'x')]for r,v in zip(rr,yy) if v]]
        pack(seed,obj)
    den,x,y=unpack(seed);return int(den,16),[(j,int(v,16))for j,v in x],[(i,int(v,16))for i,v in y]
def certify(A,rhs,lo,hi,proof,norm):
    den,x,y=proof;m,k=A.shape;assert den>0 and all(0<=j<k and v>=0 for j,v in x) and all(0<=i<m for i,_ in y)
    marks=[0]*m;upper=0
    for j,v in x:
        upper+=hi[j]*v
        for r in A.indices[A.indptr[j]:A.indptr[j+1]]:marks[r]+=v
    if any(a!=int(v)*den for a,v in zip(marks,rhs)):raise ValueError('inconsistent chiral mass')
    yy=[0]*m
    for i,v in y:yy[i]=v
    link=A.indices.tolist();st=A.indptr.tolist()
    repair=max(0,max(sum(yy[r] for r in link[st[j]:st[j+1]])-lo[j] for j in range(k)))
    yy[0]-=repair
    low=F(sum(v*int(w)for v,w in zip(yy,rhs)),QPRICE);up=F(upper,den*QPRICE);assert low<=up
    return low,up,[ticks(low/norm),-ticks(-up/norm)],repair
def solve(n,b,kind,mods,data,discover,vector=None,suffix=''):
    defs,rhs,A,ids,rails=data
    lo,hi,norm,_=budget_cost(n,b,ids,vector)
    key=f"{n}_{b}_{kind}_{'-'.join(map(str,mods)) or '0'}{suffix}"
    file=HERE/'seeds'/(key+'.bin')
    proof=witness(A,rhs,lo,file,discover)
    low,up,bounds,repair=certify(A,rhs,lo,hi,proof,norm)
    return dict(N=n,base=b,collar=kind,moduli=mods,rows=len(rhs),atoms=len(ids),ticks=bounds,budget_abs_ticks=[ticks(low),-ticks(-up)],repair=str(repair),witness=file.name,max_period=max(lcm(x,m) for x,m,r in defs)),proof
