"""Proper-subperiod twin certificates and minimum selective-refinement fractions."""
from collections import Counter
from core18 import *
from t2gen import factor,second_floor
from screen18 import character

def refine(X,a):
    width=root(X**a.numerator,a.denominator);hi=X+width
    first=X+1+(5-X-1)%6;n=(hi-first)//6+1
    ps=primes(math.isqrt(hi+2));z=root(hi,4)
    x=first+6*np.arange(n,dtype=np.int64)
    L,U=[odd_owners(first+i,3*n-2,ps)[::3] for i in (0,2)]
    head=((L==0)|(L>z))&((U==0)|(U>z))
    sign=(L[head]>0).astype(np.int8)+(U[head]>0).astype(np.int8)-1
    addr=x[head];baseH=-int(sign.sum());rows=[]
    for fine,wide in ((30,210),(210,2310),(6,2310)):
        start=int(addr[0])//wide;stop=int(addr[-1])//wide
        sub=np.zeros((stop-start+1,wide//fine),np.int64)
        np.add.at(sub,((addr//wide)-start,addr//fine%(wide//fine)),sign)
        pos=np.maximum(0,sub).sum(axis=1);neg=np.maximum(0,-sub).sum(axis=1)
        gains=np.minimum(pos,neg);coarse=baseH+int(np.maximum(0,pos-neg).sum())
        prefix=np.r_[0,np.cumsum(np.sort(gains)[::-1])]
        finefloor=baseH+int(pos.sum());assert coarse+prefix[-1]==finefloor<=int(((L==0)&(U==0)).sum())
        j=int(np.searchsorted(prefix,1-coarse));j=j if j<len(prefix) else None
        # Record the whole optimal credit curve via its integer histogram.
        rows.append(dict(fine=fine,wide=wide,parents=len(gains),mixed=int((gains>0).sum()),coarse=coarse,
            fine_floor=finefloor,gains=sorted((int(k),int(v)) for k,v in Counter(gains.tolist()).items()),
            min_parents=j,fraction=ratio(j,len(gains)) if j is not None else None))
    return dict(X=X,alpha=str(a),width=width,head=len(addr),wins=int(((L==0)&(U==0)).sum()),refinements=rows)

def gate(q,ref):
    Ds=(200011,1080703,1442491);lo=q*q;hi=q**3-3
    P=primes(math.isqrt(hi+2));lp=odd_owners(lo,(hi+2-lo)//2+1,P)
    a=np.arange(lo,hi+1,2,dtype=np.int64);l=lp[:len(a)];u=lp[1:len(a)+1]
    rough=((l==0)|(l>=q))&((u==0)|(u>=q));a=a[rough];win=((l==0)&(u==0))[rough]
    rs=[];lives=[]
    for d in Ds:
        ch=character(-d,np.arange(d,dtype=np.int64));live=(ch==-1)&(np.roll(ch,-2)==-1);lives.append(live)
        mask=live[a];loss=int((mask&~win).sum());twice=np.r_[live,live]
        divs=[1]
        for p,e in factor(d):
            assert e==1;divs +=[j*p for j in divs]
        data=[]
        for m in sorted(x for x in divs if x>1 and x<d):
            X=np.zeros(d//m,np.int32)
            for n in a:X+=twice[n:n+d:m]
            s,v,f=second_floor(X);assert X[0]==int(mask.sum())
            if ref:
                assert ref[d]['cylinder_floors'][str(m)]==f-loss
            data.append([m,len(X),s,v,f-loss,int(X.min())-loss])
        rs.append(dict(D=d,loss=loss,wins=int((mask&win).sum()),proper=data))
    portfolios=[]
    for free in ((7,13,23),(7,59,59),(7,13,59),(7,59,23)):
        M=math.lcm(*(d//p for d,p in zip(Ds,free)))
        periods=[d//math.gcd(M,d) for d in Ds];T=math.lcm(*periods)
        # A single synchronous multiplier j implements all shared-factor congruences.
        bits=[]
        for d,period,live in zip(Ds,periods,lives):
            bits.append([int.from_bytes(np.packbits(live[(a+(M*j)%d)%d],bitorder='little').tobytes(),'little') for j in range(period)])
        masks=[bits[0][j%periods[0]]|bits[1][j%periods[1]]|bits[2][j%periods[2]] for j in range(T)]
        origin=masks[0];good=int.from_bytes(np.packbits(win,bitorder='little').tobytes(),'little')
        loss=(origin&~good).bit_count()
        X=np.array([m.bit_count() for m in masks],np.int32);s,v,f=second_floor(X)
        net=np.array([(m&good).bit_count() for m in masks],np.int32)
        sn,vn,fn=second_floor(net)
        # On the shared-59 example retain the exact two-channel joint phase,
        # with both conductors on proper subperiods.
        if free==(7,59,59):
            pairT=math.lcm(*periods[1:]);pair=[bits[1][j%periods[1]]|bits[2][j%periods[2]] for j in range(pairT)]
            xx=np.array([u.bit_count() for u in pair],np.int32);ss,vv,ff=second_floor(xx)
            pn=np.array([(u&good).bit_count() for u in pair],np.int32);s1,v1,f1=second_floor(pn)
            loss2=(pair[0]&~good).bit_count()
            portfolios.append(dict(M=M,periods=periods[1:],total=pairT,free=free[1:],first=ss,second=vv,
                floor=ff,loss=loss2,surplus=ff-loss2,exact_min=int(xx.min()),winners=int(pn[0]),net_min=int(pn.min()),net_moments=[s1,v1,f1]))
        portfolios.append(dict(net_moments=[sn,vn,fn],M=M,periods=periods,total=T,free=free,first=s,second=v,floor=f,loss=loss,
              surplus=f-loss,exact_min=int(X.min()),winners=(origin&good).bit_count(),net_min=min((m&good).bit_count() for m in masks)))
    return dict(q=q,rough=len(a),channels=rs,portfolios=portfolios)
def run():
    r=next(s for s in old('t2')['gate'] if s['q']==31)
    return dict(refinement=[refine(10**j,a) for j in range(6,11) for a in (Q(5,8),Q(13,20),Q(27,40))],
                gates=[gate(q,{s['D']:s for s in r['channels']} if q==31 else None) for q in (31,37,41,43,47)])

