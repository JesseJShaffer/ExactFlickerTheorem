"""Adaptive two-level owner cut, exact repair prices, and synchronized Gate 4 portfolios."""
from collections import Counter
from core17 import *
from critical16 import bands
from t2gen import factor,second_floor,character_intersection,frechet

def cut_study(X,a,disjoint):
    width=root(X**a,100);origin=X+sum(root(X**j,100) for j in range(60,a))*disjoint
    lo=origin+1;hi=origin+width;z=root(hi,4);P=primes(math.isqrt(hi+2));last=math.isqrt(hi+2)
    cuts=[z]+list(map(int,P[P>z]));first=lo+(5-lo)%6;n=(hi-first)//6+1
    edge=np.array(bands(z,last),np.int64);f=kernel('b13_caps').profiles;i=ctypes.c_int64;p=ctypes.c_void_p
    f.argtypes=[i,i,i,p,i,i,p,i,p,i,p];f.restype=i
    vals=[]
    for j in range(0,len(cuts),12):
        qs=np.asarray(cuts[j:j+12],np.int64);nq=len(qs)
        out=np.zeros((2*nq,len(edge),5),np.int64)
        m=f(first,n,6,P.ctypes.data,len(P),z,qs.ctypes.data,nq,edge.ctypes.data,len(edge),out.ctypes.data)
        for q,row in zip(qs,out[nq:]):
            opt=optimize([dict(hi=int(h),raw=int(v[0]),D=int(v[1])) for h,v in zip(edge,row)],m)
            vals.append([int(q),opt['ratio']])
    best=min(Q(v) for _,v in vals);winners=[q for q,v in vals if Q(v)==best]
    x=np.arange(first,hi+1,6,dtype=np.int64)
    allfields=[]
    for arm in (0,2):
        f0=first+arm;col=odd_owners(f0,(int(x[-1])-first)//2+1,P)[::3];assert len(col)==len(x)
        allfields.append(col)
    L,U=allfields;sel=((L==0)|(L>z))&((U==0)|(U>z))
    assert int(sel.sum())==m
    sign=((L>0).astype(np.int8)+(U>0).astype(np.int8)-1)[sel]
    addr=x[sel];H=-int(sign.sum());repairs=[]
    for fine,wide in ((210,2310),(30,210),(6,2310)):
        cells=Counter()
        for t,v in zip(addr,sign):cells[int(t)//fine]+=int(v)
        grouped={}
        for j,v in cells.items():
            B=grouped.setdefault(j//(wide//fine),[0,0]);B[v<0]+=abs(v)
        gain=sorted(([min(pos,neg),j] for j,(pos,neg) in grouped.items() if pos and neg),reverse=True)
        base=H+sum(max(0,p-n) for p,n in grouped.values())
        total=base+sum(g for g,j in gain)
        needed=0
        while needed<len(gain) and base+sum(v[0] for v in gain[:needed])<=0:needed+=1
        repairs.append(dict(fine=fine,wide=wide,base=base,full=total,gains=gain,
                       min_parents=needed if total>0 else None))
    ref=frechet(lo,hi)
    assert ref['wins']==int(((L==0)&(U==0)).sum()) and ref['H']==H
    for r in repairs[:2]:assert r['full']==H+ref['frechet'][str(r['fine'])]
    return dict(X=X,alpha=a,origin=origin,hi=hi,z=z,cut=vals,best=str(best),first=winners[0],
            best_two_nonempty=str(min(Q(v) for _,v in vals[1:-1])),first_rank=ratio(cuts.index(winners[0]),len(cuts)-1),optima=winners,repairs=repairs,PA_PA=ref['wins'])

def gates(q,baseline_gate):
    Ds=(200011,1080703,1442491);common=math.gcd(Ds[1],Ds[2])
    low=q*q;high=q**3-3;P=primes(math.isqrt(high+2));wheel=math.prod(int(p) for p in primes(q-1))
    C=[n for n in range(low|1,high+1,2) if math.gcd(n*(n+2),wheel)==1]
    lp=odd_owners(low|1,(high+2-(low|1))//2+1,P)
    owner={n:(int(lp[(n-(low|1))//2]),int(lp[(n+2-(low|1))//2])) for n in C}
    live0=[];channel=[];classrows=[];slices=[]
    for D0 in Ds:
        fact=factor(D0);ar=np.arange(D0,dtype=np.int64);ch=np.ones(D0,np.int8)
        for p,e in fact:
            assert e==1
            leg=-np.ones(p,np.int8);s=np.arange(1,p,dtype=np.int64);leg[s*s%p]=1;leg[0]=0;ch*=leg[ar%p]
        live=(ch==-1)&(np.roll(ch,-2)==-1)
        count=character_intersection(D0,(0,2));assert int(live.sum())==count
        X=np.zeros(D0,np.int16);net=X.copy();selected=set();lanes={};charged=Counter()
        for r in sorted({v%210 for v in C}):
            v=np.zeros(D0,np.int16)
            for n in C:
                if n%210!=r:continue
                pulse=np.roll(live,-n);v+=pulse
                if owner[n]==(0,0):net+=pulse
                if not live[n%D0]:continue
                selected.add(n)
                for arm,p in enumerate(owner[n]):
                    if p:charged[(arm,int(ch[p]))]+=1
            lanes[r]=int(v.min());X+=v
        assert int(X[0])==len(selected)
        members=sorted({math.prod(p for i,(p,_) in enumerate(fact) if mask>>i&1) for mask in range(1<<len(fact))})
        cyl={m:second_floor(X[::m])+[int(X[::m].min())] for m in members}
        winners=sum(owner[n]==(0,0) for n in selected);loss=len(selected)-winners
        netmin=int(net.min());netc={m:second_floor(net[::m])+[int(net[::m].min())] for m in members}
        assert int(net[0])==winners
        ref=baseline_gate.get((D0,q))
        if ref:assert ref['min_global']==int(X.min()) and ref['cert']==int(X.min())-loss
        channel.append(dict(D=D0,factors=fact,period_moments=cyl,minimum=int(X.min()),origin=len(selected),wins=winners,loss=loss,
             coupled_min=netmin,coupled_cylinders=netc,exact_cylinder_surplus={m:v[3]-loss for m,v in cyl.items()},ledger=sorted([i,j,k] for (i,j),k in charged.items()),cylinder_floors={m:v[2]-loss for m,v in cyl.items()}))
        slices.append([second_floor(X[j::common])+[int(X[j::common].min())] for j in range(common)] if D0%common==0
                      else [second_floor(X)+[int(X.min())]]*common)
        classrows.append(lanes);live0.append(selected)
    # Given a shared residue mod 59, the three CRT coordinates vary independently.
    # Compute exact first two moments on the lcm period, with integer denominators.
    period=math.lcm(*Ds);mom1=mom2=0;minima=[];strata=[]
    for j in range(common):
        loc=[t[j] for t in slices];sizes=[D0//math.gcd(D0,common) for D0 in Ds];mult=period//common
        mean=sum(Q(v[0],n) for n,v in zip(sizes,loc))
        var=sum(Q(v[1],n)-Q(v[0],n)**2 for n,v in zip(sizes,loc))
        mom1+=mult*mean;mom2+=mult*(mean**2+var);minima.append(sum(v[3] for v in loc))
        strata.append([str(mean),str(var),minima[-1]])
    assert mom1.denominator==mom2.denominator==1
    s=int(mom1);ss=int(mom2);cs=max(0,-((math.isqrt((period-1)*(period*ss-s*s))-s)//period))
    assert cs<=min(minima)
    union=set.union(*live0);loss=sum(owner[n]!=(0,0) for n in union)
    bound=max(max(r['minimum'] for r in channel),(min(minima)+2)//3,sum(max(row[r] for row in classrows) for r in classrows[0]))
    assert bound<=len(union)
    return dict(q=q,copies=len(C),channels=channel,crt_period=period,common=common,strata=strata,moments=[s,ss,cs],
       exact_min_sum=min(minima),distinct_floor=bound,origin_union=len(union),physical_losses=loss,union_cert=bound-loss,
       individual_best=max(r['minimum']-r['loss'] for r in channel),union_PA=len(union)-loss)

def run():
    old=old16('t2');b={(r['D'],r['q']):r for r in old['gate']};charts=[]
    for a,dis in ((60,False),(60,True),(65,False),(65,True)):
        pair=[cut_study(x,a,dis) for x in (10**6,10**7)]
        # Consolidate the full spectrum and replay historical fixed gamma projections.
        for rec in pair:
            oldr=next(v for v in old['windows'] if v['X']==rec['X'] and v['alpha']==a and v['place']==('disjoint' if dis else 'common_origin'))
            for g,_,val,_ in oldr['energy']:
                threshold=root(rec['hi']**g,100)
                assert [v for q,v in rec['cut'] if q<=threshold][-1]==val
        charts.append(dict(alpha=a,disjoint=dis,stable=Q(pair[1]['best'])<=Q(pair[0]['best']),pair=pair))
    return dict(adaptive=charts,gate=[gates(q,b) for q in (11,17,23,31)],guards=old['continuous_cells'])

