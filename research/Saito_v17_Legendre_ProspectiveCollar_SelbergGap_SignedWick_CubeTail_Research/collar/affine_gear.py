from gear_optimum import *
from functools import cache
@cache
def affine_exe():
    src=BASE/'affine.cpp';exe=Path(tempfile.gettempdir())/('saito_v17_affine_'+hashlib.sha256(src.read_bytes()).hexdigest()[:16])
    if not exe.exists():
        tmp=exe.with_suffix('.'+str(os.getpid()));subprocess.run(['g++','-O3','-std=c++17',str(src),'-lgmpxx','-lgmp','-o',str(tmp)],check=True);os.replace(tmp,exe)
    return exe
cached={}
def projected(a,b,g,hs,pr,Bticks,at,xx,cc,relax=None):
    key=id(a)
    if key not in cached:
        lt=[l*T//SCALE for l,h in pr];ht=[h*T//1 for h in hs]
        keep=[];frozen={}
        for j in np.where(xx>1e-10)[0]:
            z=F(float(xx[j])).limit_denominator(32)
            if abs(float(z)-xx[j])<1e-12:frozen[j]=z
            else:keep.append(int(j))
        rhs=list(map(F,map(int,b)))
        for j,v in frozen.items():
            for i in a.indices[a.indptr[j]:a.indptr[j+1]]:rhs[i]-=v
        ar=a[:,keep].tocsr();lines=[f'{ar.shape[0]} {ar.shape[1]}']
        for i,v in enumerate(rhs):
            ds=ar.indices[ar.indptr[i]:ar.indptr[i+1]];lines.append(f'{len(ds)} {v} '+' '.join(map(str,ds)))
        lines.append(' '.join('0' for j in keep))
        proc=subprocess.run([str(affine_exe())],input='\n'.join(lines),encoding='ascii',capture_output=True,timeout=100)
        if proc.returncode:return
        raw=proc.stdout.splitlines();K=int(raw[0]);basis=[list(map(F,line.split())) for line in raw[1:]]
        if K>60:raise ValueError('too many free directions')
        # Each column of this small matrix carries the band response of an
        # exact null direction. Save the decomposition for all perturbations.
        mixed=[j for j in keep if g[j]>=0];pos={t:j for j,t in enumerate(keep)}
        G=[]
        for v in basis:
            band=[F() for h in hs]
            for j in mixed:band[g[j]]+=v[pos[j]]*lt[j]
            G.append(band)
        for j,v in frozen.items():
            if g[j]>=0:G[0][g[j]]+=v*lt[j]
        cached[key]=(a,K,keep,frozen,ht,basis,G)
    anchor,K,keep,frozen,ht,basis,G=cached[key]
    assert anchor is a;eqs=[]
    eqs.append(([(i,sum(G[i+1])) for i in range(K) if sum(G[i+1])],Bticks-sum(G[0])))
    for u in at:
        eqs.append(([(i,G[i+1][u]) for i in range(K) if G[i+1][u]]+[(K,-ht[u])],F((relax or {}).get(u,0))-G[0][u]))
    free=[F()]*K+[F(float(cc))];x=eliminate(eqs,free)
    law=frozen|{j:basis[0][i]+sum(x[k]*basis[k+1][i] for k in range(K) if basis[k+1][i]) for i,j in enumerate(keep)}
    if not incidence(a,b,law):return
    return law,x[-1]

if __name__=='__main__':
    import gear_optimum as m
    m.get_primal=projected
    n,w,p,f=sys.argv[1:];m.solve(int(n),int(w),'BUF',int(p),f)
