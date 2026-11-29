from common15 import *
from b14_twin import read_cases,death_fields,lattice,next_partition,sweep,conductors
from probe_r15_gate4_mod210_inertsmall_frechet import kronecker_neg_d as chi
def gate():
    adm=[r for r in range(210) if math.gcd(r*(r+2),210)==1];out=[]
    for d in (163,10343,77683,85507):
        decomposition=factors(d);assert max(decomposition.values())==1
        x=np.arange(d,dtype=np.int64);ch=np.ones(d,np.int8)
        for ell in decomposition:
            residues=np.arange(1,ell,dtype=np.int64); leg=-np.ones(ell,np.int8)
            leg[residues**2%ell]=1;leg[0]=0;ch*=leg[x%ell]
        live=(ch==-1)&(np.roll(ch,-2)==-1)
        for q in (11,13,17):
            hi=q**3-3
            ps=conductors(math.isqrt(hi+2),'native')
            small=math.prod(int(p) for p in ps if p<q)
            split=[int(p) for p in ps if q<=p and chi(d,int(p))==1]
            rows=[];globalX=np.zeros(d,np.int32)
            def bound(X):
                # Exponential Markov on the exact finite shift distribution, base d+1.
                # For l=min X: sum (d+1)^(l-1-X) <= d/(d+1)<1.
                bound=int(X.min());return dict(L_mm=bound,argmin=int(X.argmin()),origin=int(X[0]),hist=np.bincount(X).tolist())
            for r in adm:
                C=[n for n in range(q*q+(r-q*q)%210,hi+1,210) if math.gcd(n*(n+2),small)==1]
                X=np.zeros(d,np.int32)
                for n in C:X+=np.roll(live,-(n%d))
                globalX+=X
                S=[n for n in C if chi(d,n)==chi(d,n+2)==-1];assert len(S)==X[0]
                il=ih=bc=pa=sl=sh=0
                for n in S:
                    fl,fu=factors(n),factors(n+2)
                    assert max(*fl.values(),*fu.values())==1
                    l=sum(fl.values())>1;u=sum(fu.values())>1
                    il+=l and chi(d,min(fl))==-1;ih+=u and chi(d,min(fu))==-1
                    sl+=l and chi(d,min(fl))==1;sh+=u and chi(d,min(fu))==1
                    bc+=l and u;pa+=not(l or u)
                assert pa==len(S)-il-ih-sl-sh+bc
                b=bound(X);rows.append(dict(r=r,complete_character_frames=len(range(q*q+(r-q*q)%210,hi+1,210))//d,S=len(S),il=il,ih=ih,sl=sl,sh=sh,bc=bc,pa=pa,
                  modelB=len(S),**b,passes=b['L_mm']+bc>il+ih+sl+sh))
            b=bound(globalX);tot=lambda key:sum(row[key] for row in rows)
            out.append(dict(D=d,q=q,prime_character_theorem_eligible=len(decomposition)==1,split_primes=split,SplitSmall=tot('sl')+tot('sh'),classes=rows,global_bound=b,
             global_pass=b['L_mm']+tot('bc')>tot('il')+tot('ih')+tot('sl')+tot('sh'),
             class_passes=tot('passes'),S=tot('S'),PA_PA=tot('pa')))
    return out
def run():
    rows=[]
    for tag,X,alpha,lo,hi in read_cases():
        first,n=lattice(lo,hi,6);x=first+6*np.arange(n,dtype=np.int64)
        a,b,g,h,raw,truth=death_fields(first,n,'native');z=root(hi,4)
        head=((a==0)|(a>z))&((b==0)|(b>z));left=a[head]>0;right=b[head]>0
        H=int(head.sum()-left.sum()-right.sum());pa=int(((a==0)&(b==0)).sum())
        assert pa==H+int((left&right).sum())
        credits={}
        for w,nclass in ((210,15),(2310,135)):
            assert sum(math.gcd(r*(r+2),w)==1 for r in range(w))==nclass
            cuts=np.r_[0,np.flatnonzero(np.diff(x[head]//w))+1,len(left)]
            credits[str(w)]=next_partition(left,right,cuts)
            assert credits[str(w)]<=int((left&right).sum())
        assert credits['210']>=credits['2310']
        bybeta=[]
        for beta in range(20,35):
            cut=root(X**beta,100);J=int((head&(a>z)&(a<=cut)&(b>z)&(b<=cut)).sum())
            bybeta.append([beta,cut,J,*[H+max(J,v) for v in credits.values()]])
        budgets=[]
        if alpha in (60,65):
            v=sweep(lo,hi,6,z,conductors(math.isqrt(hi),'native'),list(range(40,46)),hi)
            assert v['m']==head.sum()
            budgets=[{k:y[k] for k in ('gamma','levels','Q','cuts','optimal','ratio')} for y in v['variants']]
        rows.append(dict(X=X,alpha=alpha,place=tag,first=first,lo=lo,hi=hi,z=z,head=int(head.sum()),H=H,PA_PA=pa,frechet=credits,beta=bybeta,grouped=budgets))
    units=[r for r in range(30) if math.gcd(r,30)==1]
    struck=sorted({(r*r+2)%30 for r in units});assert struck==[3,21] and not set(units)&set(struck)
    return dict(windows=rows,gate=gate(),signed_mod30=dict(units=units,struck=struck))
