from b14_common import *
from b13_budget import sweep
from b10_t1 import cases
from b10_t3 import omc
from math import prod
from b12_budget import exact_stages,gap_gain

BETAS=tuple(range(34,41))
GAMMAS=(44,45,46,47)
def death_fields(first,n,mode):
    l,g,raw,truth=owners(first,first+6*(n-1)+2,mode)
    return l[::3],l[1::3],g[::3],g[1::3],raw,truth

def partition(a,b,head,x):
    left=(a[head]>0);right=(b[head]>0);coords=x[head];m=len(left)
    counts=[]
    for n in (32,64):
        cuts=[i*m//n for i in range(n+1)]
        counts.append(next_partition(left,right,cuts))
    cuts=np.r_[0,np.flatnonzero(np.diff(coords//210))+1,m]
    counts.append(next_partition(left,right,cuts))
    return counts

def next_partition(left,right,cuts):
    l=np.r_[0,left.cumsum()];r=np.r_[0,right.cumsum()]
    return int(np.maximum(0,np.diff(l[cuts])+np.diff(r[cuts])-np.diff(cuts)).sum())

def moments(n,q1,q2):
    """Exact misses among n sites when each tail wheel can hit at most one site."""
    P=q1*q2
    neither=(q1-2*n)*(q2-2*n)
    one=2*n*(q1+q2-4*n)+4*n
    two=4*n*(n-1)
    assert neither+one+two==P and min(neither,one,two)>=0
    return [(n,neither),(n-1,one),(n-2,two)]

def weld(first,n,large,mode):
    D=7;P1=D*5;m=n//P1;L=m*P1
    assert L>=35
    squares={q*q%D for q in range(1,D)}
    live=[j for j in range(P1) if all((6*j+b)%D not in squares|{0} and (6*j+b)%5 for b in (5,7))]
    assert 4*len(live)==(D-3)*(5-2)
    k=int(large.searchsorted(6*(L-1)+2,'right'))
    q1,q2=map(int,large[k:k+2]);P=q1*q2;Tw=(q1-2)*(q2-2)
    N=m*len(live)
    assert q1>6*(L-1)+2 and q1<q2 and 2*N<q1
    # Enumerate only the at most four phase-locked wheel hits in this clip.
    start=(first-5)//6;loss=set()
    for q in (q1,q2):
        iv=pow(6,-1,q)
        for b in (5,7):
            j=((-b*iv)-start)%q
            if j<L and (start+j)%P1 in live:loss.add(j)
    actual=N-len(loss);assert actual>=N-4>0
    one=moments(m,q1,q2);all_channels=moments(N,q1,q2)
    def central(rows,mean,e):return sum(w*(P*y-mean)**e for y,w in rows)
    polynomial=[]
    for e in (2,4,8,16):
        r12=Fraction(central(one,m*Tw,e),len(live)*(m*Tw)**e)
        markov=Fraction(central(all_channels,N*Tw,e),P*(N*Tw)**e)
        polynomial.append(dict(order=e,R12_channel_test=str(r12),zero_fraction=str(markov)))
    assert 2*(P-Tw)<=P and (P1*P).bit_length()<=N
    assert all(w==0 for count,w in all_channels if count==0)
    return dict(D=D,Q_sel=[5],P1=P1,q=[q1,q2],L=L,m=m,live=live,N=N,origin=start,
        physical_live_after_tail=actual,P2=P,Tw2=Tw,Chernoff_fraction_power=[P-Tw,P,N],
        zero_ceiling_integer=0,exact_zero_shifts=0,markov=polynomial,
        ignored_edge=n-L)

def read_cases():return [(tag,X,int(a),lo,hi) for topic,tag,X,a,lo,hi in cases() if topic=='T1b']
def window(job,mode,large):
    tag,X,alpha,lo,hi=job;first,n=lattice(lo,hi,6);z=root(hi,4)
    x=first+6*np.arange(n,dtype=np.int64)
    a,b,g,h,raw,truth=death_fields(first,n,mode)
    head=((a==0)|(a>z))&((b==0)|(b>z))
    H=int(head.sum())-int((head&(a>0)).sum())-int((head&(b>0)).sum())
    fr=partition(a,b,head,x);ps=conductors(isqrt(hi),mode)
    qs=np.array([root(X**beta,100) for beta in BETAS],np.int64)
    grid=np.zeros((len(qs),7),np.int64);tot=np.zeros(3,np.int64)
    if mode=='native':
        f=native('b13_credit').credits;f.argtypes=[i64,i64,U,i64,i64,I,i64,I,I];f.restype=None
        f(first,n,ps,len(ps),z,qs,len(qs),grid,tot)
        assert tot.tolist()==[int(head.sum()),H,fr[0]]
    square=[]
    for pos,lp,gp in ((x,a,g),(x+2,b,h)):
        square.append(int(((lp>0)&(gp==lp)&(gp*gp==pos)).sum()))
    assert square[0]==0
    credits=[]
    for i,(beta,q) in enumerate(zip(BETAS,qs.tolist(),strict=True)):
        J=int((head&(a>z)&(a<=q)&(b>z)&(b<=q)).sum())
        if mode=='native':crt=grid[i,2:].tolist()
        else:
            selected=J
            # Audit guarded residual veto charges via an independently sorted CRT ledger.
            import b14_twin_verify
            crt=b14_twin_verify.crt(first,n,z,ps,q)
            assert selected>=max(crt)
        assert all(c<=J for c in crt)
        credits.append(dict(beta=beta,Q=q,crt=crt,J_small=J,
            floor=H+max(*crt,*fr,J),without_exact_pair=H+max(*crt,*fr)))
    result=dict(place=tag,X=X,alpha=alpha,lo=lo,hi=hi,z=z,head=int(head.sum()),H1=H,frechet=fr,
        signed_mod30_struck=[3,21],signed_wheel_survives=8,physical_SQA=square,
        credits=credits,weld=weld(first,n,large,mode))
    return result,(a,b,g,h,raw,truth,head,x,ps)
def conductors_for_weld(jobs,mode):
    horizon=max(lattice(lo,hi,6)[1] for _,_,_,lo,hi in jobs)
    return primes(6*horizon+1000,mode)
def build():
    out=[];jobs=read_cases();large=conductors_for_weld(jobs,'native')
    for job in jobs:
        r,_=window(job,'native',large)
        if r['alpha'] in (60,65):
            v=sweep(r['lo'],r['hi'],6,r['z'],conductors(isqrt(r['hi']),'native'),list(GAMMAS),r['hi'])
            assert v['m']==r['head'];r['budget']=v
        out.append(r)
    return out
def audit(rows):
    jobs=read_cases();large=conductors_for_weld(jobs,'audit');out=[]
    for job,old in zip(jobs,rows,strict=True):
        r,(a,b,g,h,raw,truth,head,x,ps)=window(job,'audit',large)
        assert r=={k:v for k,v in old.items() if k!='budget'}
        L=truth[::3].astype(bool);R=truth[1::3].astype(bool);both=L&R
        J=int((head&~L&~R).sum());W0=int(both.sum())
        assert W0==r['H1']+J
        assert max(r['frechet'])<=J and all(q['J_small']<=J and q['floor']<=W0 for q in r['credits'])
        u=dict(omc=omc(len(a),L.sum(),R.sum(),W0,int(np.where(x[both]%4==1,1,-1).sum())),
            J_both=J,owner_sha=[sig(memoryview(np.ascontiguousarray(v))) for v in (a,b,g,h,raw)],
            J_margins=[J-q['J_small'] for q in r['credits']])
        if 'budget' in old:
            death=np.where(a==0,b,np.where(b==0,a,np.minimum(a,b)))
            order=np.where(head&(death>0),ps.searchsorted(death)+1,0).astype(np.uint32)
            state=2*head.astype(np.uint8)-both.astype(np.uint8)
            for v in old['budget']['variants']:
                stages=[dict(lo=h0['lo'],hi=h0['hi'],raw=h0['raw'],C_raw=gap_gain(h0['D']),C_grouped=gap_gain(h0['D'])) for h0 in v['stages']]
                exact=exact_stages(state,order,ps,dict(head=r['head'],bands=stages))
                assert exact['gain']<=v['optimal']
            u['gain']=exact['gain']
        out.append(u)
    return dict(soundness_violations=0,windows=len(rows),weld_windows=len(rows),energy_windows=sum('budget' in r for r in rows),rows=out)

