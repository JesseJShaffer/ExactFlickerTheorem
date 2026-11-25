"""Aligned single-arm and A.7 bilateral full-wave first obstructions."""
from b11_common import *
from b8_t1 import setup,primes
from math import gcd,lcm,factorial
from b10_t3 import omc
WIDTHS=(6,24,30,120,210,720)
RES=lcm(*WIDTHS)
# Fixed whole-tile horizon so timed and subsequent runs use identical arithmetic.
END=RES*(1_000_000_000//RES)
BILATERAL_END=60060
B=array(np.uint8);U=array(np.uint32);I=array(np.int64)
def mask(lo,hi,p,mode):
    assert lo%2==hi%2==1
    n=(hi-lo)//2+1;out=np.empty(n,np.uint8)
    np0=int(p.searchsorted(isqrt(hi),'right'))
    if mode=='audit':
        setup().classical_segment(lo,hi,p,np0,out)
    else:
        f=native('b11_wave').native_segment
        f.argtypes=[i64,i64,U,i64,B];f.restype=None
        f(lo,n,p,np0,out)
    if lo==1:out[0]=0
    return out
def certificate(W,lo,mode):
    slots=[lo+r for r in range(W) if gcd(r,W)==1]
    ls,gs,_,truth=owners(lo+1,lo+W-1,mode)
    index=[(x-lo-1)//2 for x in slots]
    L,G=ls[index],gs[index]
    assert np.all(L>0) and (mode=='native' or not np.any(truth[index]))
    assert all(x%int(a)==0 and x%int(b)==0 for x,a,b in zip(slots,L,G,strict=True))
    left=max(3,lo-8*W+1);right=lo+9*W-1
    p=primes(isqrt(right),mode,setup());neighbor=left+2*np.flatnonzero(mask(left,right,p,mode))
    j=int(neighbor.searchsorted(lo))
    assert 0<j<len(neighbor) and neighbor[j]>=lo+W
    return dict(k_over_W=ratio(lo,W*W),phi=len(slots),lp_count=len(set(map(int,L))),
                gp_count=len(set(map(int,G))),owners=[[x,int(a),int(b)] for x,a,b in zip(slots,L,G)],
                bracketing_primes=[int(neighbor[j-1]),int(neighbor[j])])
def crt(W,mode):
    eligible=[r for r in range(W) if gcd(r,W)==1]
    p=primes(10000,mode,setup());p=p[p>W][:len(eligible)]
    assert len(p)==len(eligible)
    k=0;M=1;rows=[]
    for r,p0 in zip(eligible,p,strict=True):
        q=int(p0);target=-r*pow(W,-1,q)%q
        k+=M*((target-k)*pow(M,-1,q)%q);M*=q;rows.append([r,q])
    k+=M
    assert all((k*W+r)%q==0 and k*W+r>q for r,q in rows)
    return dict(k=str(k),lo=str(k*W),modulus=str(M),rays=rows)
def solo(mode):
    p=primes(isqrt(END),mode,setup());r=np.full((6,8),-1,np.int64);r[:,6]=0
    prev=np.array([2],np.int64);f=native('b11_wave').solo
    f.argtypes=[i64,i64,B,I,I];f.restype=None
    block=RES*256
    for a in range(0,END,block):
        b=min(a+block,END);x=mask(a+1,b-1,p,mode);f(a,len(x),x,r,prev)
    out=[]
    for W,row in zip(WIDTHS,r,strict=True):
        first,m,where,a,b,post,n,above=map(int,row)
        out.append(dict(width=W,horizon=END,first=first,prefix_min=m,prefix_at=where,post_min=post,
                        gap=[a,b],tiles=n,first_above30m=above,
                        first_certificate=certificate(W,first,mode) if first>=0 else None,
                        above30m_certificate=certificate(W,above,mode) if W==210 and above>=0 else None,
                        crt_obstruction=crt(W,mode)))
    return out
def paired_record(E,a,w,lower,upper):
    l=lower.astype(bool);u=upper.astype(bool);both=l&u;x=a+1+2*np.flatnonzero(both)
    return dict(E=E,lo=a,hi=a+w,reflected_even_bounds=[E-a-w,E-a],
                omc=omc(len(l),l.sum(),u.sum(),len(x),2*int((x%4==1).sum())-len(x)),
                **rail(E%12))
def scan(mode):
    low=4;high=BILATERAL_END;p=primes(isqrt(high),mode,setup());odd=mask(1,high-1,p,mode)
    sums=np.full((12,32),-1,np.int64);sums[:,[1,2,8,9]]=0
    data=np.zeros(((high-low)//2+1,12,4),np.int64)
    f=native('b11_wave').bilateral;f.argtypes=[B,i64,i64,I,I];f.restype=None
    f(odd,low,high,sums,data)
    out=[]
    for j,r in enumerate(sums):
        W=WIDTHS[j%6];d=data[:,j,:];f0,f1=None,None
        for i,key in [(4,'phase'),(10,'aligned')]:
            if r[i]<0:continue
            E,a=int(r[i]),int(r[i+1])
            y=paired_record(E,a,W,odd[a//2:(a+W)//2],odd[(E-a-W)//2:(E-a)//2][::-1])
            assert y['omc'][1:3]==[int(r[i+2]),int(r[i+3])] and y['omc'][5]==0
            if i==4:f0=y
            else:f1=y
        streak=[]
        for k in (0,2):
            eligible=np.flatnonzero(d[:,k]);bad=np.flatnonzero(d[:,k+1])
            first_bad=int(bad[0]) if len(bad) else len(d)
            eligible_before=eligible[eligible<first_bad]
            streak.append(dict(prefix_eligible=len(eligible_before),
                prefix_last=low+2*int(eligible_before[-1]) if len(eligible_before) else None,
                eligible_targets=len(eligible),obstructed_targets=len(bad),last_clean=int(r[15+k//2])))
        out.append(dict(carrier=('middle' if j<6 else 'extremis'),width=W,min=int(r[3]),both_aligned_min=int(r[14]),
            tiles=int(r[1]),empty=int(r[2]),aligned_tiles=int(r[8]),aligned_empty=int(r[9]),entry=int(r[0]),phase_first=f0,
            aligned_first=f1,coverage=streak,digest=sig(d.astype('<i8').tobytes())))
    # Per-target charts preserve both nested chains and all incomparable widths.
    charts=np.zeros((len(data),2,4),np.uint8)
    for c in range(2):
        for j in range(6):
            d=data[:,6*c+j,:]
            for k,flag in enumerate((d[:,0]>0,d[:,1]==0,d[:,2]>0,d[:,3]==0)):
                charts[:,c,k]|=(flag.astype(np.uint8)<<j)
    charts[:,:,1]&=charts[:,:,0];charts[:,:,3]&=charts[:,:,2]
    return dict(from_E=low,to_E=high,summary=out,charts=blob(charts))
def promotions(mode):
    delta=24;rows=[]
    for N in (6,7):
        A=factorial(N);entry=A*A;length=A//2
        maxE=entry+2*720+delta
        p=primes(isqrt(maxE),mode,setup())
        lp=mask(1,length-1,p,mode)
        start=entry-length+1;up=mask(start,maxE-1,p,mode)
        for W in WIDTHS:
            summary=[dict(width=W,N=N,alignment=label,tiles=0,empty=0,first=None,min=None) for label in ('reflected','both')]
            for E in range(entry+2,maxE+1,2):
                H=(E-2)//delta*delta
                lo=max(delta,E-H+delta+1);hi=min(length-delta,E-H+length-delta+1)
                for a in range(((lo+W-1)//W)*W,hi-W+1,W):
                    L=lp[a//2:(a+W)//2]
                    r=(E-a-start)//2+1;U0=up[r-W//2:r][::-1]
                    assert len(U0)==len(L)
                    ct=int((L&U0).sum())
                    for item in summary[:2 if E%W==0 else 1]:
                        item['tiles']+=1;item['empty']+=ct==0
                        item['min']=min(item['min'],ct) if item['min'] is not None else ct
                        if ct==0 and item['first'] is None:item['first']=paired_record(E,a,W,L,U0)
            for item in summary:item.update(entry=entry+2,end=maxE)
            rows.extend(summary)
    return rows
def first_aligned_extension(mode,rows):
    Emax=30_000_000
    p=primes(isqrt(Emax),mode,setup());odd=mask(1,Emax-1,p,mode)
    f=native('b11_wave').strict_first
    f.argtypes=[B,i64,i64,i64,i64,I];f.restype=None
    ans=[]
    for s in rows:
        if s['aligned_first'] is not None:continue
        c=s['carrier'];w=s['width'];h=2_000_000 if c=='middle' else Emax
        r=np.array([-1,-1,0],np.int64)
        f(odd,BILATERAL_END+2,h,w,int(c=='extremis'),r)
        E,a,tested=map(int,r)
        hit=paired_record(E,a,w,odd[a//2:(a+w)//2],odd[(E-a-w)//2:(E-a)//2][::-1]) if E>=0 else None
        if hit:assert hit['omc'][5]==0
        ans.append(dict(carrier=c,width=w,first=hit,horizon=h,tested=tested))
    return ans
def run(mode):
    b=scan(mode)
    return dict(solo=solo(mode),bilateral=b,promotions=promotions(mode),
                dual_aligned_extension=first_aligned_extension(mode,b['summary']))
def build():return run('native')
def audit(frozen):
    assert run('audit')==frozen
    return dict(soundness_violations=0,single_arm_horizon=END,bilateral_targets=(BILATERAL_END-4)//2+1,
                verified_single_tiles=sum(r['tiles'] for r in frozen['solo']),
                verified_bilateral_tiles=sum(r['tiles'] for r in frozen['bilateral']['summary'])+sum(r['tiles'] for r in frozen['promotions'] if r['alignment']=='reflected'),
                additional_both_aligned_tiles=sum(r['tested'] for r in frozen['dual_aligned_extension']))

