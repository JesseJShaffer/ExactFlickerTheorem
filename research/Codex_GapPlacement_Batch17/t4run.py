"""Factorial promotions on moving physical donor windows, with per-owner reserves."""
from collections import Counter
from core17 import *
from balls16 import I,iv,ends
from t4gen import chiral,ladder

@functools.lru_cache(350)
def owners(first,n):
    assert first%2 and first>=3
    P=primes(math.isqrt(first+2*(n-1)));out=np.zeros(n,np.int64)
    f=kernel('b17_owner').owners;i=ctypes.c_int64;ptr=ctypes.c_void_p
    f.argtypes=[i,i,ptr,i,ptr];f.restype=None
    f(first,n,P.ctypes.data,len(P),out.ctypes.data)
    return out

def sheet(E,lo,W):
    a=np.arange(lo,lo+W,2,dtype=np.int64);lower=owners(lo,len(a));up=owners(E-int(a[-1]),len(a))[::-1]
    l=lower==0;u=up==0;w=l&u;z=root(int(a[-1]),3)
    F=u&((lower==0)|(lower>z));square=F&(lower*lower==a);pq=F&(lower>0)&~square
    assert np.array_equal(w,F&~square&~pq)
    for j in np.flatnonzero(pq|square):
        v=int(a[j]);p=int(lower[j]);assert v%p==0 and p<=v//p and (z+1)**3>v
    # Catalan weights keep each arm sign. The 10^55 directed brackets are summed as integers.
    scale=10**55;weighted=[[0,0] for _ in range(3)]; signs=Counter();M=840
    qr={j*j%M for j in range(M)};lad=[0]*4
    for j in np.flatnonzero(F):
        v=int(a[j]);uval=E-v;ss=(1 if v%4==1 else -1)*(1 if uval%4==1 else -1)
        den=(v*uval)**2;b=ss*scale;idx=0 if w[j] else (1 if square[j] else 2)
        weighted[idx][0]+=b//den;weighted[idx][1]+=-((-b)//den);signs[ss]+=1
        if E%6==2 and v%6==1 and math.gcd(v*uval,M)==1:
            ll=v%M in qr;uu=uval%M in qr
            lad[0]+=1;lad[1]+=ll;lad[2]+=uu;lad[3]+=ll and uu
            assert not(square[j] and not ll)
    denom=[sum(v[i] for v in weighted) for i in (0,1)]
    rr=[Q(n,d) for n in weighted[0] for d in denom] if denom[0]*denom[1]>0 else []
    L=int(l.sum());U=int(u.sum());win=int(w.sum());sq=int(square.sum());p2=int(pq.sum());f=int(F.sum())
    assert win==f-sq-p2 and win==(f+(f-2*sq))//2-p2
    return a,w,up,dict(E=E,rail=E%12,OMC=[len(a),L,U,L-win,len(a)-L-U+win,win],F=f,SQ=sq,P2=p2,W=win,
       U_over_F=ratio(sq+p2,f),modelB=f-2*sq,projected=f-sq,weighted=weighted,signs=sorted(signs.items()),
       catalan_ratio=list(map(str,(min(rr),max(rr)))) if rr else None,clipped_ladder=lad+[lad[0]-lad[1]-lad[2]+lad[3]])
def run():
    b=old16('t4');fixtures=[]
    for v in b['fixtures']:
        r=chiral(v['E'],v['A']);assert enc(r['physical'])==enc(v['physical']) and r['weighted']==v['weighted'] and r['W']==v['W']
        counts=Counter();ticks=0
        for row in r['physical']:
            tl,rl,tu,ru,rail,lane,lower,upper,cl,cu,pl,pu=row
            A=v['A'];E=v['E'];a=A*tl+rl;n=E-a
            assert divmod(n,A)==(tu,ru)
            def species(fs):
                if any(e>=2 for p,e in fs):return 'SQ-A'
                if len(fs)==1:return 'PA'
                return f'pure P-{len(fs)}'
            counts[(rail,lane,species(lower),species(upper),cl,cu)]+=1
            for off,fs in ((0,lower),(E,upper)):
                for p,e in fs:
                    for j in range(1,e+1):
                        power=p**j;g=math.gcd(A,power);T=power//g
                        assert (off-rl)%g==0
                        if T>1:
                            inv=pow(A//g,-1,T)
                            assert tl%T==((off-rl)//g*inv)%T
                            if 6%g==0:assert (((off+6-rl)//g)*inv)%T==(tl+6//g*inv)%T
                        ticks+=1
            for fs,k in ((lower,a),(upper,n)):
                assert math.prod(p**e for p,e in fs)==k and all(p**e<=k for p,e in fs)
                assert math.prod(map(int,primes(100)[:len(fs)]))<=k
        assert sum(counts.values())==len(r['physical']) and sum(num for (_,_,l,u,_,_),num in counts.items() if l==u=='PA')==r['W']
        fixtures.append(dict(physical=r['physical'],tensor=[[*key,val] for key,val in sorted(counts.items())],F37_checks=ticks,**{k:r[k] for k in ('E','weighted','ratio_pincer','modelB','W')}))
    rows=[];ladders=[];rails=[];boundaries=[]
    for new in range(10,16):
        N=new-1;H=math.factorial(new);gap=N*(N-1);anchor=math.factorial(N);lo=10081
        for c,A in ((8,840),(32,2310)):
            t=c*iv.ln(I(H))**2/A;u,v=ends(t);assert math.ceil(u)==math.ceil(v)
            W=math.ceil(v)*A
            for delta in range(0,12,2):
                E=H+delta;a,w,up,base=sheet(E,lo,W);rails.append([new,A,base])
                for d in (2,24,5040):
                    baddr,w1,up1,nxt=sheet(E+d,lo+gap,W)
                    # Same physical donor a, compared in the two differently clipped windows.
                    common=w[gap//2:];dest=w1[:-gap//2];owner=up1[:-gap//2]
                    block=common&~dest;keep=common&dest;rel=~common&dest
                    pairs=Counter(map(int,owner[block]));assert all(p>0 and d%p for p in pairs)
                    idx=np.flatnonzero(block)
                    for j in idx:
                        p=int(owner[j]);v=int(baddr[j]);assert (E+d-v)%p==0 and p*p<=E+d-v and (E-v)%p
                    k=int(w[:gap//2].sum());enter=int(w1[-gap//2:].sum());release=int(rel.sum())
                    total=int(common.sum());lost=sum(pairs.values());ret=int(keep.sum())
                    assert ret==total-lost and int(w1.sum())==base['W']-k+enter+release-lost
                    if delta==0 and c==8:
                        bounds=[]
                        for p,num in sorted(pairs.items()):
                            aa=lo+gap;bb=min(lo+W-2,E+d-p*p);first=aa+(E+d-aa)%p
                            if first%2==0:first+=p
                            cap=max(0,1+(bb-first)//(2*p));assert num<=cap
                            bounds.append([p,num,cap])
                    else:bounds=None
                    rows.append(dict(N=N,H=H,E=E,A=A,W=W,d=d,origins=[lo,lo+gap],factorial_anchor=anchor,
                        old=base['W'],new=nxt['W'],B=lost,R=release,J=enter,K=k,common=total,retained=ret,ratio=ratio(lost,total),
                        owners=sorted(pairs.items()),phase_caps=bounds))
        E=H+2;ladders.append([E,ladder(E,[5,7,11,13])])
        if new>=11:boundaries.append([N,new,H])
    old=b['promotions']
    for r in old:
        assert r['old']['W']-r['leave']-sum(z for _,z in r['blocked_first_LPF'])==r['guaranteed_from_old']
    twin=sorted({(p*p+2)%30 for p in range(30) if math.gcd(p,30)==1});assert twin==[3,21]
    return dict(rows=rows,rails=rails,ladders=ladders,fixtures=fixtures,twin=twin,b16_promotions=len(old),transitions=boundaries)

