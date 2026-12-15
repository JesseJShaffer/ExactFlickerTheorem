"""Split each earlier price label at its first descending source product over D."""
from math import isqrt,prod
from collections import Counter


def labels(N,frozen,pulse):
    bank=frozen(isqrt(2*N))
    for low in range(N,2*N,16384):
        high=min(low+16384,2*N)
        rest=list(range(low+1,high+1))
        hits=[{} for _ in rest]
        for q in bank:
            for u in range(low//q+1,high//q+1):
                i=q*u-low-1
                while pulse(q,rest[i]):
                    hits[i][q]=hits[i].get(q,0)+1
                    rest[i]//=q
        for t,x in enumerate(rest):
            if x!=1:
                assert x>isqrt(2*N)
                hits[t][x]=1
            yield low+t+1,hits[t]


def trial(N,frozen,pulse,registers,crest):
    ref=set(frozen(2*N))
    X=N*N
    Y=X+2*N
    m=N//3
    H=2*N-m
    J=N//2
    Dmax=isqrt(isqrt(N))
    cuts=sorted({1,2,isqrt(Dmax),Dmax})
    data={D:Counter() for D in cuts}
    witness={}
    for p,f in labels(N,frozen,pulse):
        k,j,_,ell,_,s,B=registers(f)
        K=k+2*B+3*ell
        assert K==sum(f.values()) and k+j+ell-s==len(f)
        assert int(p in ref)==int(K==1)
        price=prod([p]*20).bit_length()-1
        visit=[]
        for j in range(max(J,X//p)+1,min(N,Y//p)+1):
            x=j*p
            hold=min(m,x-X)-max(0,x-X-H)
            assert pulse(j,x) and pulse(p,x)
            visit.append((j,hold,crest(j)-crest(j-1)))
        assert len(visit)<=2
        net=price*sum(h*a for j,h,a in visit)
        ds=[(1,1)]
        for q in sorted(f,reverse=True):
            ds.extend([(d*q,-sign) for d,sign in ds if d<=Dmax])
        for D in cuts:
            amax=isqrt(2*N)
            small=paired=raw=0
            r=data[D]
            for a,sign in ds:
                if a<=D:
                    small+=sign
                elif a<=amax:
                    b=p//a
                    lpf=next(q for q in f if pulse(q,a))
                    if a//lpf>D:
                        continue
                    raw+=sign
                    if any(q<lpf and pulse(q,b) for q in f):
                        r['guard_excluded']+=1
                        continue
                    assert a*b==p and D*D<=amax and D<a and D<b
                    assert a//lpf==1 or a<=D*D
                    paired+=sign
                    r['frontier_abs']+=abs(net)
                    r['frontier_rows']+=1
                    r['split' if a>lpf else 'one']+=sign*net
                    if net and a>lpf and D not in witness:
                        witness[D]=dict(p=p,factors=list(f.items()),wave=p//30,slot=p%30,
                            a=a,q=lpf,b=b,prev=a//lpf,sign=sign,visits=visit,net=net)
            assert small+paired==int(p in ref)
            r.update(labels=1,exterior=int(p in ref),earlier_price=price,mismatch_off=int(small!=int(p in ref)),
                     mismatch_on=int(small+paired!=int(p in ref)),mismatch_removed_guard=int(small+raw!=int(p in ref)),
                     small=net*small,net=net*int(p in ref),frontier=net*paired,flat_abs=abs(net*small),
                     cell_abs=sum(abs(h*a)*price for j,h,a in visit)*int(p in ref))
    assert len({r['net'] for r in data.values()})==1
    for r in data.values():
        assert r['net']==r['small']+r['frontier']
        assert r['frontier']==r['split']+r['one']
    return dict(cuts=data,trace=witness)


def run(frozen,pulse,registers,crest):
    return dict(rows={n:trial(n,frozen,pulse,registers,crest) for n in [210,1000,2310,8192,30030,510510]},
        scope="All earlier labels N < p <= 2N on j > N/2. EFT-OFF cuts after complete products through D. ON retains the first longer product with #066 order test. Counts include unmarked labels. Signed rows include their exact holding time.")
