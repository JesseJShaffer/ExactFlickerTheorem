"""Compact Weil and Gram columns on physical prime powers, with rigorous Toeplitz pencils."""
from common19 import *
from interval18 import *
from weil_function18 import arch,g
from screen18 import character
from collections import defaultdict
HS=[720,900,27720,360360,12252240];DISCS=[1,-4,12,-163,-462883]
UNIT=10**12;SCALE=10**12
def columns():
    saved=upstream('t3')['weil']['frames']
    archive={(v['shape'],v['b'],v['disc']):v['columns'] for v in saved if 'columns' in v}
    cap=math.ceil(ends(iv.exp(pt(Q(33,2))))[1])
    pp=primes(cap).astype(np.int64);parts=[(pp,pp,np.ones_like(pp))]
    for prime in pp[:pp.searchsorted(math.isqrt(cap),'right')]:
        p=int(prime);v=p*p;k=2
        while v<=cap:parts.append(([v],[p],[k]));v*=p;k+=1
    n,p,e=[np.concatenate([np.asarray(a[j]) for a in parts]) for j in range(3)]
    order=n.argsort();n,p,e=n[order],p[order],e[order]
    log=logints(n);weights=2*log/(Box(e)*sqrtbox(Box(n)))
    chis={d:np.where(e%2, (v:=character(d,p)),v*v) for d in DISCS}
    out=[]
    for shape in ('Fejer','Hann','B3','Sonine'):
      for b in (4,8,16):
       for spacing in ((4,8) if shape=='Hann' and b==4 else (4,)):
        col={d:[] for d in DISCS};gram=[]
        for j in range(64):
            dt=j/spacing;gram.append(g(shape,0,dt,b).ints())
            old=spacing==4 and b in (4,16) and j<32
            if old:
                for d in DISCS:
                    row=archive[shape,b,d][j]
                    col[d].append([[row[str(H)][i] for i in (0,1,2)] for H in HS])
                continue
            lo=int(log.u.searchsorted(dt-3/b));hi=int(log.l.searchsorted(dt+3/b,'right'));ns=n[lo:hi]
            y=g(shape,log[lo:hi],dt,b)*weights[lo:hi];idx=ns.searchsorted(HS,'right')
            for d in DISCS:
                signed=y*Box(chis[d][lo:hi]);allv=signed.total()
                archv=arch(shape,b,dt,d<0)+g(shape,0,dt,b)*exactiv(iv.ln(I(abs(d))))
                # Invariant on each atom: the GRH8 classes partition support; k-free correction recombines exactly.
                depth=e[lo:hi];split=sum((signed[q].total() for q in (depth==1,depth%2==0,(depth>1)&(depth%2==1))),Box(0))-allv
                assert split.l<=0<=split.u
                col[d].append([[(archv-signed[:i].total()).ints(),signed[i:].total().ints(),(archv-allv).ints()] for i in idx])
        out.append(dict(shape=shape,b=b,spacing=spacing,gram=gram,cols=col))
    return out
def definiteness(a):
    # Integer, fraction-free Durbin recursion. Every positive pivot is necessary and sufficient.
    a=list(map(gp.mpz,a));den=gp.mpz(1);pivot=a[0];u=[]
    if pivot<=0:return False
    for j in range(1,len(a)):
        c=-a[j]*den-sum((x*y for x,y in zip(u,a[j-1:0:-1])),gp.mpz(0))
        if abs(c)>=pivot:return False
        u=[gp.divexact(x*pivot+c*y,den) for x,y in zip(u,reversed(u))]+[c]
        den,pivot=pivot,gp.divexact(pivot*pivot-c*c,den)
    return True
def extremes(a,g0):
    a=np.asarray(a,dtype=np.int64);g0=np.asarray(g0,dtype=np.int64)
    ix=np.abs(np.subtract.outer(np.arange(len(a)),np.arange(len(a))))
    am=(a[:,0]+a[:,1])//2;gm=(g0[:,0]+g0[:,1])//2
    ar=np.maximum(am-a[:,0],a[:,1]-am);gr=np.maximum(gm-g0[:,0],g0[:,1]-gm)
    A=am[ix]/UNIT;G=gm[ix]/UNIT
    L=np.linalg.cholesky(G);Y=np.linalg.solve(L,A);T=np.linalg.solve(L,Y.T);guess=round(float(np.linalg.eigvalsh((T+T.T)/2)[0])*SCALE)
    ar=int(ar[ix].sum(axis=1).max());gr=int(gr[ix].sum(axis=1).max())
    def test(v,side):
        p=[SCALE*int(x)-v*int(y) for x,y in zip(am,gm)]
        p[0]+=side*(SCALE*ar+abs(v)*gr)
        return definiteness(p)
    def seek(sign):
        delta=1
        while test(guess+sign*delta,sign)==(sign==1):delta*=2
        return guess+sign*delta
    low,high=seek(-1),seek(1)
    # Far-lag enclosure widths affect boundary coordinates most. A weighted
    # diagonal bound keeps that localization in the positive-definiteness proof.
    if low<=0<guess:
        ar0=np.maximum(am-a[:,0],a[:,1]-am)
        gr0=np.maximum(gm-g0[:,0],g0[:,1]-gm)
        for target in (guess//2,guess//8,1):
            Z=A-target/SCALE*G
            val,vec=np.linalg.eigh(Z)
            weight=np.sqrt((vec**2)@(1/np.maximum(val,1e-25)))
            b=[max(1,round(1e7*x/max(weight))) for x in weight]
            c=[int(x)*SCALE-target*int(y) for x,y in zip(am,gm)]
            rr=[int(x)*SCALE+abs(target)*int(y) for x,y in zip(ar0,gr0)]
            diag=[sum(rr[abs(i-j)]*v for j,v in enumerate(b)) for i in range(len(b))]
            mat=[[gp.mpz(c[abs(i-j)]-((-(-diag[i]//b[i])) if i==j else 0)) for j in range(len(b))] for i in range(len(b))]
            prev=1
            for j in range(len(b)):
                pivot=mat[j][j]
                if pivot<=0:break
                for i in range(j+1,len(b)):
                    for k in range(i,len(b)):
                        mat[i][k]=mat[k][i]=gp.divexact(pivot*mat[i][k]-mat[i][j]*mat[j][k],prev)
                prev=pivot
            else:
                low=target;break
    return [low,high]
def symbol(a,g):
    # Certified extrema of the finite-column trigonometric ratio via uniform second-derivative errors.
    a=np.array(a,np.int64);g=np.array(g,np.int64);j=np.arange(len(a));P=32768
    ac=a.sum(axis=1)/2/UNIT;gc=g.sum(axis=1)/2/UNIT;ar=(a[:,1]-a[:,0]).sum()/UNIT;gr=(g[:,1]-g[:,0]).sum()/UNIT
    def values(c):
        v=np.zeros(P);v[0]=c[0];v[1:len(c)]=c[1:];v[-len(c)+1:]=c[:0:-1]
        return np.fft.rfft(v).real
    # FFT is only a locator. Certified nodal values use cached MPFR cosine brackets.
    from math import ceil
    C=cosines(P);W=np.full(P//2+1,ac[0]);G=np.full_like(W,gc[0])
    for k in range(1,len(a)):
        idx=(k*np.arange(len(W)))%P
        W+=2*ac[k]*C[idx];G+=2*gc[k]*C[idx]
    # cosine midpoint and sums: |cos error| < 3e-15, binary64 summation error < 1e-13 times column l1 here.
    wa=ar+2e-13*(1+abs(ac).sum());ga=gr+2e-13*(1+abs(gc).sum())
    if G.min()<=ga and G.max()>ga:
        # A certified simple sign change with numerator strictly away from zero at the pole.
        signs=np.flatnonzero((G[:-1]-ga>0)&(G[1:]+ga<0)|(G[:-1]+ga<0)&(G[1:]-ga>0))
        slope=2*(j*abs(ac)).sum()*6.284/P+wa
        if any(abs(W[i])>slope for i in signs):return dict(kind='unbounded_below',sign_changes=len(signs))
    # Between nodes, the extremum of W-tG is bounded via its linear interpolant.
    ea=wa+(6.284/P)**2*(j*j*abs(ac)).sum()/4
    eg=ga+(6.284/P)**2*(j*j*abs(gc)).sum()/4
    if G.min()<=eg:return dict(kind='denominator_unresolved')
    low=np.minimum((W-ea)/(G-eg),(W-ea)/(G+eg)).min()
    high=np.maximum((W+wa)/(G-ga),(W+wa)/(G+ga)).min()
    return dict(kind='finite',interval=[math.floor((low-1e-12*max(1,abs(low)))*SCALE),math.ceil((high+1e-12*max(1,abs(high)))*SCALE)])
@functools.lru_cache(2)
def cosines(P):
    return np.array([float((sum(ends(iv.cos(2*iv.pi*j/P)))/2)) for j in range(P)])
def matrices():
    groups=read(D/'t3_weil_columns.json');rows=[]
    for z in groups:
      for ds,col in z['cols'].items():
       for M in (2,4,8,16,32,64):
        gram=z['gram'][:M];identity=[[UNIT,UNIT]]+[[0,0]]*(M-1)
        whole=[r[0][2] for r in col[:M]]
        raw=extremes(whole,identity);mu=extremes(whole,gram);gg=extremes(gram,identity)
        assert gg[0]>0
        sym=symbol(whole,gram);hs=[];ix=np.abs(np.subtract.outer(np.arange(M),np.arange(M)))
        for i,H in enumerate(HS):
            prefix=[r[i][0] for r in col[:M]];tail=np.array([max(map(abs,r[i][1])) for r in col[:M]],np.int64)
            C=int(tail[ix].sum(axis=1).max())
            if not C:hp=mu;sm=sym
            else:hp=extremes(prefix,gram);sm=symbol(prefix,gram)
            # C is in UNIT; gg in SCALE. Transfer Rayleigh quotient using lower Gram eigenvalue.
            margin=hp[0]-math.ceil(Q(C*SCALE*SCALE,UNIT*gg[0]))
            hs.append(dict(H=H,C=C,head=hp,margin=margin,symbol=sm))
        rows.append(dict(d=int(ds),shape=z['shape'],b=z['b'],spacing=z['spacing'],M=M,raw=raw,mu=mu,gram=gg,symbol=sym,horizons=hs))
    return rows
if __name__=='__main__':
    name=sys.argv[2];run_mode(name,columns if name=='t3_weil_columns' else matrices)

