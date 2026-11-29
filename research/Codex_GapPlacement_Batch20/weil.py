"""Compact explicit formula on a dimensionless grid with directed interval arithmetic."""
from common20 import *
from interval18 import Box,exactiv,box,expneg,logints,sqrtbox,iv,I,pt
from weil_function18 import r0,gauss8
from screen18 import character
import scipy.linalg as la
from itertools import product
HS=[720,900,27720,360360,12252240];DS=[1,-4,12,-163,-462883]
SHAPES={'Fejer':2,'Hann':3,'B3':4,'Sonine':2}
UNIT=10**12
def coeff(w):
    c=expneg(w/2)+expneg(-w/2)
    return [Box(1),-2*c,2+c*c,-2*c,Box(1)]
def correlation(shape,z,cc):
    z=box(z);result=Box(np.zeros_like(z.l))
    for i,c in zip(range(-2,3),cc):
        t=z-i;mask=t.abs().l<1
        if np.ndim(mask)==0:
            if mask:result=result+c*r0(shape,t)
        elif np.any(mask):
            l=result.l.copy();u=result.u.copy();sub=result[mask]+c*r0(shape,t[mask]);l[mask]=sub.l;u[mask]=sub.u;result=Box(l,u)
    return result
def translate(shape,z,j,cc):
    if j==0:return correlation(shape,z,cc)
    return (correlation(shape,z-j,cc)+correlation(shape,z+j,cc))/2
def arch_columns(shape,w,M,cc,fine=False):
    # Panels are exactly dyadic in dimensionless coordinates. Integrate all lags together.
    points=[]; ends=[]; ids=[];tiny=2.**(-37 if fine else -25)
    for j in range(M):
        start=max(tiny,j-3);end=j+3
        while start<end:
            # quarter knots resolve spline pieces, step is dyadic apart from the first low panels
            right=min(end,(math.floor(4*start)+1)/4,start+min(start/(16 if fine else 8),1/(64 if fine else 32)))
            points.append(start);ends.append(right);ids.append(j);start=right
    l=Box(points);u=Box(ends);ids=np.array(ids)
    mid=(l+u)/2;half=(u-l)/2; g0=correlation(shape,Box(np.arange(M)),cc)
    vals=[Box(np.zeros(len(ids))) for _ in range(2)]
    for node,weight in zip(*gauss8()):
        t=mid+half*node
        y=(correlation(shape,t-ids,cc)+correlation(shape,t+ids,cc))/2
        common=weight*2*w*w*(g0[ids]-y)/(1-expneg(-2*w*t))
        for k,a in enumerate((.25,.75)):vals[k]=vals[k]+common*expneg(-2*a*w*t)
    rad=Box(np.minimum(l.l/2,.125));B=1e8*w*w*(1+w*l)/(w*l)
    err=(u-l)*B*((u-l)/rad)**16/(17*math.comb(16,8)**2)
    outputs=[[],[]]
    for k,a in enumerate((.25,.75)):
        integrand=vals[k]*half
        psi=exactiv(-iv.euler+(-1 if k==0 else 1)*iv.pi/2-3*iv.ln(I(2))-iv.ln(iv.pi))
        for j in range(M):
            hit=ids==j;v=integrand[hit].total()
            z=err[hit].total()
            if j<=3:z=z+8192*w*tiny*tiny
            if j<3:
                y=w*(j+3);term=expneg(-2*a*y);r=expneg(-2*y);tail=Box(0);t=0
                while term.u>1e-18:
                    tail=tail+term/(a+t);term=term*r;t+=1
                v=v+w*g0[j]*(tail+Box(0,(term/((a+t)*(1-r))).u))
            outputs[k].append(v.widen(z.u)+w*g0[j]*psi)
    return g0*w,outputs
@lru_cache(1)
def atoms():
    top=HS[-1];pr=history.primes(top).astype(np.int64);ns=[pr];ps=[pr];es=[np.ones(len(pr),np.uint8)]
    small=[]
    for pp in pr[:pr.searchsorted(math.isqrt(top),'right')]:
        p=int(pp);n=p*p;e=2
        while n<=top:small.append((n,p,e));n*=p;e+=1
    n,p,e=np.transpose(small);ns=np.r_[pr,n];ps=np.r_[pr,p];es=np.r_[es[0],e]
    ix=ns.argsort();n,p,e=ns[ix],ps[ix],es[ix]
    logs=logints(n);wt=2*logs/(Box(e)*sqrtbox(Box(n)))
    chi={d:np.where(e%2,(a:=character(d,p)),a*a) for d in DS}
    return n,p,e,logs,wt,chi
def ints(boxes):
    return np.array([b.ints(UNIT) for b in boxes],np.int64)
def sobolev(s,M,g0):
    # Fourier coefficients of |1-rho exp(i theta)|^(-2s) by finite differences.
    rho=F(1,4);z=rho*rho
    def entry(j):
        v=[math.comb(s+t-1,s-1)*math.comb(s+t+j-1,s-1) for t in range(2*s-1)]
        ans=F(0)
        for k in range(2*s-1):
            ans+=v[0]*z**k/(1-z)**(k+1);v=[b-a for a,b in zip(v,v[1:])]
        return ans*rho**j
    d0=entry(0)
    return np.array([[math.floor(entry(j)/d0*int(g0[0])),math.ceil(entry(j)/d0*int(g0[1]))] for j in range(M)],np.int64)
def eig(a,b):
    # Enclose both forms in an approximate generalized eigenbasis via residual row norms.
    # The positive lower bound for V^t B V also certifies invertibility of V.
    n=len(a);ix=np.abs(np.subtract.outer(np.arange(n),np.arange(n)))
    def middle(t):
        v=(t[:,0]+t[:,1])//2
        return v[ix]/UNIT,(np.maximum(v-t[:,0],t[:,1]-v)[ix]+.01)/UNIT
    A,ar=middle(a);B,br=middle(b);ev,V=la.eigh(A,B,driver='gvd')
    v=np.abs(V)
    def error(T,r,diag):
        X=V.T@T@V;dev=np.abs(X-np.diag(diag))
        # Dot products with two n-term sums. Coefficient conversion/division and all
        # remaining roundoff are dominated by this absolute product majorant.
        R=v.T@(r+(8*n+20)*2.**-52*np.abs(T))@v
        return np.max((dev+R).sum(axis=1))*(1+1e-12)+1e-14,dev[0,0]+R[0,0]+1e-14
    aw,au=error(A,ar,ev);bg,bu=error(B,br,np.ones(n))
    if bg>=1:
        from weil19 import extremes
        return extremes(a,b)
    x=float(ev[0])-aw;y=float(ev[0])+au
    return [math.floor(min(x/(1-bg),x/(1+bg))*UNIT-2),math.ceil(max(y/(1-bu),y/(1+bu))*UNIT+2)]
def colset(shape,w,M):
    ns,ps,es,logs,wt,chis=atoms();cc=coeff(w);gram,arch=arch_columns(shape,w,M,cc)
    cols={d:[] for d in DS};g=ints([gram[j] for j in range(M)])
    counts=[];last={d:[] for d in DS}
    for j in range(M):
        l=int(logs.u.searchsorted(max(0,((j-3)*w).l)))
        u=int(logs.l.searchsorted(((j+3)*w).u,'right'))
        n,p,e=ns[l:u],ps[l:u],es[l:u];x=logs[l:u]/w
        f=translate(shape,x,j,cc)*w*wt[l:u] if len(n) else Box(np.array([]))
        cuts=n.searchsorted(HS,'right')
        channels=[int((e==1).sum()),int((e%2==0).sum()),int(((e%2==1)&(e>1)).sum())];assert sum(channels)==len(n)
        counts.append(channels)
        for d in DS:
            base=arch[int(d<0)][j]+gram[j]*exactiv(iv.ln(I(abs(d))))
            val=f*chis[d][l:u];total=val.total()
            # Exact decomposition by atom owner, squarebackbone correction and GRH8 depth.
            masks=[p==2,p==3,p==5,p==7,~np.isin(p,[2,3,5,7])]
            wheel_parts=[val[m].total() for m in masks]
            recon=sum(wheel_parts,Box(0))-total;assert recon.l<=0<=recon.u
            kept=val[e<2].total()
            corr=val[e>=2].total();check=kept+corr-total;assert check.l<=0<=check.u
            nonzero=(chis[d][l:u]!=0)&((val.l>0)|(val.u<0));could=(chis[d][l:u]!=0)&((val.l!=0)|(val.u!=0))
            last[d].append([int(n[nonzero][-1]) if np.any(nonzero) else 0,int(n[could][-1]) if np.any(could) else 0])
            hs=[]
            for cut in cuts:
                post=Box(0) if cut==len(n) else val[cut:].total()
                hs.append([(base-val[:cut].total()).ints(),post.ints()])
            cols[d].append([(base-total).ints(),hs,[v.ints() for v in wheel_parts],kept.ints(),corr.ints()])
    return g,cols,counts,last
def summarize(label,shape,M,g,col,counts,last):
    whole=np.asarray([a[0] for a in col],np.int64);eye=np.zeros((M,2),np.int64);eye[0]=UNIT
    raw=eig(whole,eye);mu=eig(whole,g);wd=eig(whole,sobolev(SHAPES[shape],M,g[0]));hs=[]
    ix=np.abs(np.subtract.outer(np.arange(M),np.arange(M)))
    for t,H in enumerate(HS):
        tails=np.array([a[1][t][1] for a in col]);C=int(np.max(np.max(abs(tails),axis=1)[ix].sum(axis=1)))
        # Direct signed continuation may certify even when the unsigned prefix bound fails.
        head=raw if C==0 else eig(np.asarray([a[1][t][0] for a in col]),eye)
        hs.append([H,C,head[0]-C])
    ceilH=[max(r[k] for r in last) for k in range(2)]
    return dict(frame=label,M=M,shape=shape,raw=raw,mu=mu,weighted=wd,horizons=hs,atom_horizon=ceilH,
                first_grid_zero=next((h for h,c,_ in hs if not c),None),
                first_grid_signed_norm=next((h for h,c,f in hs if f>0),None),depth=sum(map(np.asarray,counts)).tolist())
def run():
    result=[];frames=[]
    for label in ['fixed',*HS]:
      for M0 in ([128] if label=='fixed' else [4,8,16,32,64,128]):
       w=Box(.0625) if label=='fixed' else exactiv(iv.ln(I(label))/(M0+2))
       for shape in SHAPES:
        g,cols,counts,last=colset(shape,w,M0)
        frames.append(dict(frame=label,M=M0,shape=shape,gram=g.tolist(),cols=cols,last=last,depth=counts))
        for M in ((4,8,16,32,64,128) if label=='fixed' else (M0,)):
            for d in DS:
                r=summarize(label,shape,M,g[:M],cols[d][:M],counts[:M],last[d][:M]);r['d']=d;result.append(r)
       print('Weil',label,M0,flush=True)
    save('t3_weil_columns.json',frames);save('t3_weil.json',result)
if __name__=='__main__':run()
