from core16 import *
from collections import Counter

def aperture(E,u0,W,A):
    assert u0%2 and E%2==0 and 2<=u0 and E-u0-W+2>=2
    hi=u0+W-2;z=root(hi,3)
    src=primes(math.isqrt(max(hi,E-u0)))
    lp=odd_owners(u0,W//2,src);don=odd_owners(E-hi,W//2,src)[::-1]==0
    pa=lp==0; rough=pa|(lp>z); F=int((don&rough).sum());idx=np.flatnonzero(don&pa)
    U=int((don&(lp>z)).sum());W0=len(idx);n=W//2;l=int(don.sum());u=int(pa.sum())
    assert W0==F-U
    sq=p2=0;owners=Counter()
    for j in np.flatnonzero(don&(lp>z)):
        p=int(lp[j]);v=u0+2*int(j);q=v//p
        assert p*q==v and p<=q and v<(z+1)**3
        owners[(p,q)]+=1;sq+=p==q;p2+=p<q
    assert U==sq+p2 and W0==(F-sq)-p2
    return dict(E=E,rail=E%12,A=A,u0=u0,width=W,F=F,U=U,W=W0,SQA=sq,P2=p2,
        OMC=[n,l,u,l-W0,n-l-u+W0,W0],Wmin=2*(1+int(idx[0])) if W0 else None,
        first_pair=[u0+2*int(idx[0]),E-u0-2*int(idx[0])] if W0 else None,loss_ratio=ratio(U,F),
        modelB_twisted=F-2*sq,owners_sha=sha(enc(sorted(owners.items()))))

def ladder(E,ps):
    assert E%6==2
    # Full-period state (units, one-arm square, both squares).
    T=4;S=1;J=int(E%8==2);M=24;out=[]
    for p in [None]+ps:
        if p is not None:
            e=E%p;chi=lambda n:0 if n%p==0 else (1 if pow(n%p,(p-1)//2,p)==1 else -1)
            t=p-1 if e==0 else p-2
            s=(p-1)//2-int(chi(e)==1)
            j=(p-1)//2*int(chi(-1)==1) if not e else (p-2-2*chi(e)-chi(-1))//4
            Qr={i*i%p for i in range(1,p)}
            assert j==sum((e-a)%p in Qr for a in Qr)
            T*=t;S*=s;J*=j;M*=p
        clear=T-2*S+J
        if M<=120120:
            sq={n*n%M for n in range(M)}
            C=[a for a in range(1,M,6) if math.gcd(a*(E-a),M)==1]
            assert [len(C),sum(a in sq for a in C),sum(a in sq and (E-a)%M in sq for a in C),
                 sum(a not in sq and (E-a)%M not in sq for a in C)]==[T,S,J,clear]
        out.append([M,T,S,J,clear,ratio(clear,T)])
    return out

def chiral(E,A):
    # The bounded fixtures store every physical row, both exponent sets and signs.
    from math import prod
    ps=primes(math.isqrt(E));src=[int(x) for x in ps]
    def factor(n):
        f=[];v=n
        for p in src:
            if p*p>v:break
            e=0
            while v%p==0:e+=1;v//=p
            if e:f.append((p,e))
        if v>1:f.append((v,1))
        assert prod(p**e for p,e in f)==n
        b=prod(p for p,e in f if e%2);y=prod(p**(e//2) for p,e in f);assert b*y*y==n
        return f
    fields=[];selected=[];tot=Counter();z=root(E-3,3)
    for a in range(3,E//2+1,2):
        u=E-a;tl,r=divmod(a,A);tu,ru=divmod(u,A);te,re=divmod(E,A)
        assert (tu,ru)==(te-tl-int(r>re),(re-r)%A)
        lower,upper=factor(a),factor(u)
        pa=lambda f:len(f)==1 and f[0][1]==1
        l,h=pa(lower),pa(upper)
        for n,fac,targetsign in ((a,lower,0),(u,upper,E)):
            for p,e in fac:
                for j in range(1,e+1):
                    d=p**j
                    assert n//d-(n-1)//d==1
                    if math.gcd(A,d)==1:assert tl%d==((targetsign-r)*pow(A,-1,d))%d
        cl=1 if a%4==1 else -1;cu=1 if u%4==1 else -1
        fields.append([tl,r,tu,ru,r%12,r%30,lower,upper,cl,cu,int(l),int(h)])
        win=l and h;tot['W']+=win;tot['L']+=l;tot['U']+=h
        if not l or not(h or upper[0][0]>z):continue
        sq=not h and len(upper)==1
        typ='PA' if h else ('SQ' if sq else 'P2')
        selected.append((cl*cu,Q(1,(a*u)**2),typ));tot[typ]+=1
    energies={}
    for typ in ('all','PA','P2','SQ','sqf'):
        rows=[(s,b) for s,b,g in selected if typ in ('all',g) or (typ=='sqf' and g!='SQ')]
        sums=[0]
        for sign,_ in rows:sums.append(sums[-1]+sign)
        coef=[b-(rows[i+1][1] if i+1<len(rows) else 0) for i,(_,b) in enumerate(rows)]
        val=sum((s*b for s,b in rows),Q());assert val==sum((w*y for w,y in zip(sums[1:],coef)),Q())
        lo=sum((min(sums)*w if w>=0 else max(sums)*w for w in coef),Q())
        hi=sum((max(sums)*w if w>=0 else min(sums)*w for w in coef),Q())
        assert lo<=val<=hi
        energies[typ]=list(map(str,(val,lo,hi)))
    assert Q(energies['PA'][0])==Q(energies['sqf'][0])-Q(energies['P2'][0])
    F=len(selected);sq=tot['SQ'];assert tot['W']==F-sq-tot['P2']
    den=Q(energies['all'][0])
    # Pincer on numerator and signed denominator with directed rational rounding.
    def pinch(x,b=10**12):
        return Q(math.floor(x*b),b),Q(math.ceil(x*b),b)
    w=Q(energies['PA'][0]);na,nb=pinch(w);da,db=pinch(den)
    candidates=[n/d for n in (na,nb) for d in (da,db)] if da*db>0 else []
    if candidates:assert min(candidates)<=w/den<=max(candidates)
    return dict(ratio_pincer=list(map(str,(min(candidates),max(candidates)))) if candidates else None,E=E,A=A,F=F,W=tot['W'],sq=sq,p2=tot['P2'],modelB=F-2*sq,physical=fields,weighted=energies,
                signed_purity=str(Q(energies['PA'][0])/den) if den else None)

def run():
    hist=baseline('t4');controls=[]
    for E,w in zip(hist['slide']['min_target'],hist['slide']['inner_min']):
        l,h=hist['slide']['inner_upper'];v=aperture(E,l,h-l+2,hist['slide']['A'])
        assert v['W']==w;controls.append(v)
    offsets=[aperture(479001610,119750401+shift,width,math.factorial(12))
        for shift in (-2,0,2,18) for width in (720,838,840,2310,30030)]
    assert [v['Wmin'] for v in offsets if v['u0']==119750401][:3]==[None,None,840]
    seams=[];step_checks=[]
    for n in range(10,15):
        A=math.factorial(n);H=A;unit=A//n;m=n
        while H<=math.factorial(14):
            # Fixed-width fibers in the old chart, near midpoint and pinned extremis.
            for kind,base in [('midpoint',(H//2-15015)|1),('extremis',(H-30029)|1)]:
                # Keep upper origin fixed at all three targets.
                for delta in (-2,0,2,5040):
                    u0=base if kind=='midpoint' else base-8
                    W=30030 if kind=='midpoint' else 30020
                    rec=aperture(H+delta,u0,W,A)
                    rec.update(H=H,kind=kind,delta=delta,N=n);seams.append(rec)
                # Direct winner-set symmetric difference at H and H+2 on same upper carrier.
                u=u0+2*np.arange(W//2);Z=primes(math.isqrt(H+5040))
                up=odd_owners(u0,len(u),Z)==0
                a=odd_owners(H-int(u[-1]),len(u),Z)[::-1]==0
                b=odd_owners(H+2-int(u[-1]),len(u),Z)[::-1]==0
                rel=int((up&~a&b).sum());blk=int((up&a&~b).sum())
                assert seams[-3]['W']+rel-blk==seams[-2]['W']
                step_checks.append([H,n,kind,seams[-3]['W'],rel,blk,seams[-2]['W']])
            if m==n*(n+1) or n==14:break
            m=min(n*(n+1),3*m//2);H=m*unit
    # Outgoing and incoming charts at an actual factorial promotion have distinct
    # donor apertures. Their overlap, entrants, and departures remain physical.
    promotions=[]
    for N in range(10,14):
        A=math.factorial(N);H=math.factorial(N+1)
        # Extremal donor origins differ by an anchored k-orial even shift.
        oldlo=10081;newlo=oldlo+math.factorial(N)//math.factorial(N-2)
        width=30030
        def winners(E,lo):
            u0=E-(lo+width-2)
            rec=aperture(E,u0,width,A if E==H else H)
            upper=odd_owners(u0,width//2,primes(math.isqrt(E)))==0
            donor=odd_owners(lo,width//2,primes(math.isqrt(lo+width)))==0
            win=set((lo+2*np.flatnonzero(donor&upper[::-1])).tolist())
            assert len(win)==rec['W']
            return win,rec
        w0,v0=winners(H,oldlo)
        for step in (2,5040):
            w1,v1=winners(H+step,newlo)
            oldend=oldlo+width-2
            common0={a for a in w0 if a>=newlo}
            common1={a for a in w1 if a<=oldend}
            entry=len(w1-common1);exit0=len(w0-common0)
            rel=len(common1-common0);blk=len(common0-common1)
            assert len(w1)==len(w0)+rel-blk+entry-exit0
            # Propagate only old winners on common donors. Charge a blocked old
            # winner to the first new square-onset source in the shifted phase.
            remaining=set(common0);first_owner=Counter()
            high=H+step-newlo
            for pv in primes(math.isqrt(high)):
                p=int(pv)
                if p==2:continue
                if step%p==0 and H-oldend>p:continue
                final=min(oldend,H+step-p*p)
                first=newlo+(H+step-newlo)%p
                if first%2==0:first+=p
                for donor in range(first,final+1,2*p):
                    if donor in remaining:
                        remaining.remove(donor);first_owner[p]+=1
            assert remaining==common0&common1 and sum(first_owner.values())==blk
            promotions.append(dict(guaranteed_from_old=len(remaining),blocked_first_LPF=sorted(first_owner.items()),N=N,H=H,step=step,donor_origins=[oldlo,newlo],old=v0,new=v1,
                                   release=rel,block=blk,enter=entry,leave=exit0))
    # All six adjacent target rails at each frozen promotion. Hold the upper aperture fixed.
    rails=[]
    for n in range(10,15):
        H=math.factorial(n)
        for j in range(6):
            v=aperture(H+2*j,H-30031,30030,H);v['N']=n
            if v['rail'] in (4,10):
                # Any small prime donor exception is tested from its physical endpoint.
                assert v['SQA']==0 or (H+2*j-3>=H-30029 and math.isqrt(H+2*j-3)**2==H+2*j-3)
            rails.append(v)
    clipped=[]
    for E in (5000,5018):
        for M in (24,120,840):
            sq={a*a%M for a in range(M)}
            C=[a for a in range(1,M,6) if math.gcd(a*(E-a),M)==1 and a not in sq and (E-a)%M not in sq]
            for lo,hi in ((7,151),(113,1247)):
                floor_count=sum((hi-r)//M-(lo-1-r)//M for r in C)
                direct=sum(a%6==1 and math.gcd(a*(E-a),M)==1 and a%M not in sq and (E-a)%M not in sq for a in range(lo,hi+1))
                assert floor_count==direct
                clipped.append([E,M,lo,hi,floor_count])
    twin_struck=sorted({(r*r+2)%30 for r in range(30) if math.gcd(r,30)==1})
    assert twin_struck==[3,21]
    ladder_rows=[dict(E=E,levels=ladder(E,[5,7,11,13,17,19])) for E in (50,56,110,140,2102,4208,479001608)]
    fixtures=[chiral(E,max(math.factorial(n) for n in range(2,11) if math.factorial(n)<=E)) for E in (100,210,420,720,1000,2310)]
    for a,b in zip(fixtures,hist['fixtures']):assert a['W']==b['W'] and a['physical'][0][0]==b['tensor'][0][0]
    return dict(factorial_rails=rails,bilateral_clips=clipped,twin_signed_lanes=twin_struck,promotions=promotions,controls=controls,offsets=offsets,seams=seams,step_checks=step_checks,ladder=ladder_rows,fixtures=fixtures)
