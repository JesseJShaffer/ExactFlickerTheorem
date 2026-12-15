"""Square-slope transport under finite displacements. The onset bounds are in Lean."""
from math import prod
from fractions import Fraction as Q
from collections import Counter


def slack(X,Y,J,B,u,d):
    # xu/j - d(j+u) is decreasing in j and increasing in x.
    j=J+B-1
    return max((Y*u+J-1)//J-d*(J+u),d*(j+u)-X*u//j,0)


def align(X,Y,J,B,W,D,search):
    def choices():
        for k in range(search+1):
            u=k*W+1
            lo=X*u//(J*J*D)
            for i in {max(1,lo),lo+1}:
                d=D*i
                yield (abs(X*u-d*J*J),u,d)
    dev,u,d=min(choices())
    return u,d,slack(X,Y,J,B,u,d),dev


def waveTest(N,bank,pulse,crest,table):
    X=N*N
    Y=X+2*N
    m=N//3
    H=2*N-m
    start=N//2+1
    primes=bank(2*N+30000)
    weights={p:prod([p]*20).bit_length()-1 for p in primes if N<p<=Y//6}
    bound=40*N.bit_length()
    wave={}
    def window(j):
        if j not in wave:
            row=[]
            for p in range(X//j+1,Y//j+1):
                x=p*j
                h=min(m,x-X)-max(0,x-X-H)
                assert h>=0 and pulse(j,x) and X<x<=Y
                row.append((p,h))
            assert len(row)<=4
            wave[j]=row
        return wave[j]
    def read(j,d):
        raw=sum((weights.get(p+d,0)-29)*h for p,h in window(j))
        if N<=210:
            val=sum(weights.get(p+d,0)-29 for s in range(m)
                    for p in range((X+s)//j+1,(X+s+H)//j+1))
            assert val==raw
        assert abs(raw)<=2*bound*N
        return raw
    results={}
    settings=[(30,1,0),(30,1,16),(30,6,16),(30,30,16),(30,216,16),(210,30,6),(2310,30,3)]
    score={}
    for W in (30,210,2310):
        c=0
        for j in range(1,W+1):
            score[W,j-1]=c
            c+=table[j][{30:0,210:1,2310:3}[W]]
        assert c==0
    for W,D,search in settings:
        B=min(N-start+1,1536)
        mu=max(score[W,j] for j in range(W))
        def cs(j):
            return 2*score[W,(j-1)%W]-mu
        htot=Counter()
        example=None
        for J in range(start,N+1,B):
            L=min(B,N+1-J)
            u,d,S,A=align(X,Y,J,L,W,D,search)
            assert (u-1)//W*W+1==u and d>0 and pulse(D,d)
            assert Y//J+d<2*N+30000
            htot['chunks']+=1
            htot['shiftTotal']+=u
            htot['rays']+=L
            htot['reserve']+=S*L
            htot['slopeError']+=A
            actual=turn=drift=0
            for j in range(J,J+L):
                assert max(abs(H0*u-d*j*(j+u)) for H0 in (X,Y))<=S*j
                at=cs(j+u)
                assert at==cs(j+1)
                assert abs(at)<=mu
                if W==30:
                    assert at==48*(2*crest(j)-1)
                F=read(j,0)
                G=read(j+u,d)
                new=read(j+u,0)
                assert abs(F-G)<=4*bound*S*(m//j+1)
                actual+=(at-cs(j))*F
                turn+=at*(G-new)
                drift+=at*(F-G)
                for p,h in window(j+u):
                    f0,f1=weights.get(p,0),weights.get(p+d,0)
                    kind=('keep' if f0 else 'gain') if f1 else ('release' if f0 else 'quiet')
                    htot[kind]+=1
                    htot[kind+'Signed']+=at*(f1-f0)*h
                    htot['unsigned']+=abs(at*(f1-f0)*h)
                    if f0!=f1:
                        # Unit eligibility across all prime divisors of D.
                        for q in (2,3,5):
                            if pulse(q,D):
                                assert not pulse(q,p) and not pulse(q,p+d)
                                if D==216:
                                    for k in (q*q,q*q*q):
                                        assert pulse(k,p*(j+u))==pulse(k,(p+d)*(j+u))
                        if example is None:
                            example=dict(J=J,u=u,d=d,cofactor=j+u,p=p,p_next=p+d,
                                t=p//D,r_slot=p-p//D*D,t_next=(p+d)//D,
                                x=p*(j+u),rem=0,width=h,shifted_price=f1,old_price=f0,
                                slope_error=A,slack=S)
            edge=sum(cs(j)*read(j,0) for j in range(J+L,J+L+u))-sum(
                cs(j)*read(j,0) for j in range(J,J+u))
            assert actual==turn+edge+drift
            assert abs(edge)<=2*u*mu*(2*bound*N)
            assert abs(drift)<=mu*L*(4*bound*S*(m//J+1))
            htot.update(net=actual,turn=turn,edge=edge,drift=drift,
                         absDrift=abs(drift),absTurn=abs(turn),absEdge=abs(edge))
        assert htot['rays']==N-N//2
        assert sum(htot[k+'Signed'] for k in ('gain','release','keep'))==htot['turn']
        assert htot['unsigned']>=htot['absTurn']
        results[f'{W}/{D}/{search}']=dict(sums=htot,first_change=example,
            mean_slack=str(Q(htot['reserve'],htot['rays'])),
            normalized=str(Q(htot['net'],96*N*m)))
    assert len({v['sums']['net'] for k,v in results.items() if k.startswith('30/')})==1
    return results


def run(frozen,pulse,crest,marks):
    return dict(rows={N:waveTest(N,frozen,pulse,crest,marks) for N in [210,2310,10000,30030,510510]},
                key="cofactor period / label period / search height; OFF is 30/1/0. Width B at most 1536. Scale net in 96Nm. Finite shifts minimize the rational slope error subject to the shown search height. No use of the asymptotic cutoff.")
