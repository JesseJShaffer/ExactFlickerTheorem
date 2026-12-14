"""Common-law Rayleigh upper certificates and fixed-selector dual improvements."""
from mixed import *
def pdt(a):
    return subprocess.check_output([native('posdef')],input=str(len(a))+' '+' '.join(str(v)for i,r in enumerate(a)for v in r[:i+1])+'\n',text=True).strip()=='1'
def moment_matrix(n,b,es,weights):
    mat=[[0]*len(es) for _ in es]
    for h,c in weights.items():
        if c==0 or gcd(h,b)>1:continue
        ids=[k for k,e in enumerate(es)if h%e==0]
        for k in ids:
            for l in ids:mat[k][l]+=c
    return mat
def head_matrix(n,b,es,ids,proof):
    den,x,y=proof
    p={}
    for j,z in x:p[ids[j]]=p.get(ids[j],0)+z
    return moment_matrix(n,b,es,{h:ceildiv(z*(ln(n*n)[1]-ln(h)[0]),den)for h,z in p.items()})
def generalized_upper(B,G):
    if not pdt(G):return None
    bb=np.array([[s/S for s in row]for row in B]);gg=np.array([[s/S for s in row]for row in G])
    lam=eigh(bb,gg,eigvals_only=True)[-1]
    if len(B)<=20:
        # A strict upper on the largest generalized eigenvalue is a positive
        # integer pivot test. Tighten it without rounding any matrix entries.
        centre=max(0,int(lam*T));step=1<<23
        with subprocess.Popen([native('posdef')],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)as proc:
            def check(k):
                entries=[k*G[i][u]-T*B[i][u]for i in range(len(B))for u in range(i+1)]
                proc.stdin.write(str(len(B))+' '+' '.join(map(str,entries))+'\n');proc.stdin.flush()
                return proc.stdout.readline().strip()=='1'
            lower=centre-step;upper=centre+step
            while check(lower):
                step*=2;lower=centre-step
            while not check(upper):
                step*=2;upper=centre+step
            while upper-lower>1:
                mid=(lower+upper)//2
                if check(mid):upper=mid
                else:lower=mid
            proc.stdin.close()
        return F(upper,T)
    # Canonical first accepting lattice point independent of the approximate eigensolver.
    tick=max(0,int(lam*10**5)+1)
    def accepts(q):
        return pdt([[q*g-10**5*b for g,b in zip(a,row)]for a,row in zip(G,B)])
    while not accepts(tick):tick+=1
    while tick>0 and accepts(tick-1):tick-=1
    if tick==10**5:
        # A strict pivot certificate at one gives a quantitative strict
        # bound below one. A coarse display grid must preserve that sign.
        for power in range(18,513,4):
            q=1<<power
            if pdt([[(q-1)*g-q*b for g,b in zip(a,row)]for a,row in zip(G,B)]):
                return F(q-1,q)
    return F(tick,10**5)
def mixed_matrix(j,x):
    sums=defaultdict(F)
    for i,u in x.items():
        d,_=j.dr[i];sums[d]+=u
    return moment_matrix(j.n,j.b,j.es,{d:int(v*(ln(j.n*j.n)[0]-ln(d)[1])) for d,v in sums.items()})
def compose_upper(j,mats,x,g):
    scale=F(g['shrink']);x={i:v*scale for i,v in x.items()};G=mixed_matrix(j,x);res=[]
    if not pdt(G):return [None]*len(mats)
    for mat in mats:res.append(generalized_upper(mat,G))
    return res
def single_floor(j):
    # A single large prime multiplier has amplitude lambda_1 at every normalized selector.
    # Choose a rail and certify its rank-one update against each matrix block by exact signs.
    dsprime=set(primes(j.n));cut=isqrt(j.q)
    for i,(d,r)in enumerate(j.dr):
        if d<=cut or d not in dsprime:continue
        bound=min([F(j.cap[i])]+[F(rhs,co[i])for rhs,den,co in j.raw if co.get(i,0)])
        for m,u,sub in j.blocklist:
            if r%m!=u:continue
            es,gr=j.matrices[m,u]
            if 0 not in sub:continue
            A=[[gr[k][l]for l in sub]for k in sub]
            h=es.index(1);ix=sub.index(h)
            aa=np.array(A,dtype=float)
            # Integer PD after one rank-one decrement; halve until certified. An
            # exact PSD check also covers rank-deficient matrices at small scale.
            for _ in range(20):
                scaled=[[v*bound.denominator-(bound.numerator if k==ix==l else 0)for l,v in enumerate(row)]for k,row in enumerate(A)]
                # Sylvester for the rank-one update using only the selected Gram.
                if pdt(scaled):break
                bound/=2
            else:bound=F(0);break
        if bound>0:return d,r,bound*F(ln(j.n*j.n)[0]-ln(d)[1],S)
    raise ArithmeticError('no uniform single-slice lower')
def prepare_gradient(n,b,data,proof,j):
    ids=data[3];mat=head_matrix(n,b,j.es,ids,proof)
    return np.array([[v/S for v in row]for row in mat])
def propose_vector(j,B,x,initial):
    w=np.array([c/initial[0]for c in initial]);GG=mixed_matrix(j,x)
    G=np.array([[v/S for v in row]for row in GG]);sw=w@B@w/(w@G@w)
    grad=(B@w-sw*(G@w));grad[0]=0
    if np.linalg.norm(grad)<1e-12:return initial
    grad/=np.linalg.norm(grad)
    p=w+grad/16
    return [int(round(v*(1<<24)))for v in p]
def project_dual(n,b,kind,mods,data,v,reference):
    # A changed selector may retain the previous dual after paying one worst column.
    # Reuse direct charges, debit only the constant row, then reprice all columns.
    defs,rhs,A,ids,rails=data;low,hi,H,_,=budget_cost(n,b,ids,v)
    y=reference[2];l,u,out,fix=certify(A,rhs,low,hi,reference,H)
    return dict(N=n,base=b,collar=kind,moduli=mods,ticks=out,budget_abs_ticks=[ticks(l),-ticks(-u)],repair=str(fix),method='repaired_feasible_dual_and_witness')
