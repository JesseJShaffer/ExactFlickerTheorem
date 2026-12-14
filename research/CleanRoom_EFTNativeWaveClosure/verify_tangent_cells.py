#!/usr/bin/env python3
"""Two simultaneous prime coordinates on the late terminal hyperbola."""
from collections import Counter,defaultdict
from math import prod, factorial
import json
from verify_lifted_shadow import (HERE,source_bank,proper_flicker_rows,profile_from_flicker,
                                 grid,pulse,factorial_ruler)
from verify_tapered_shadow import prefix_waves

def face(p,u,T):
    a,b,c,d=1,0,1,1
    while a+c<=T:
        if p*(a+c)>=(b+d)*u:
            a,b=a+c,b+d
        else:
            c,d=a+c,b+d
    assert a*d==b*c+1 and max(a,c)<=T<a+c
    assert b*u<=p*a and c*p<=d*u
    assert c*(p*a-u*b)<=u and a*(d*u-c*p)<=u
    return a,b,c,d

def inverse(i,j,M):
    a,b,c,d=M
    return d*i-b*j,a*j-c*i

def weights(D):
    F={frozenset():1}
    for p in source_bank(D):
        F.update({s|{p}:v*p for s,v in F.items() if v*p<=D})
    den=factorial(D)
    spans={s:den//prod(p-1 for p in s) for s in F}
    G=sum(spans.values())
    W={s:(1-2*(len(s)&1))*F[s]*sum(spans[t] for t in F if s<=t) for s in F}
    assert W[frozenset()]==G and all(abs(v)<=D*G for v in W.values())
    C=Counter()
    for s,v in W.items():
        for r,w in W.items():
            C[prod(s|r)]+=v*w
    assert all(den*den==d*(den*den//d) for d in C)
    assert sum(t*(den*den//d) for d,t in C.items())==G*den*den*den
    return G,den,W,C

def mask(t,W):
    v=sum(w*pulse(prod(s),t) for s,w in W.items())
    return v*v

def tiles(stats):
    rows=[]
    for D in (2,4,8,16):
        G,den,W,C=weights(D)
        for m,(p,u,T) in enumerate(((37,59,13),(3,7,8),(71,211,31),(101,103,27))):
            M=face(p,u,T)
            a,b,c,d=M
            I,J=-3*a+2,4*c+1
            A,B=1+4*a,2+3*c
            points=[inverse(I+i,J+j,M) for i in range(A) for j in range(B)]
            assert len(set(points))==A*B
            hist=Counter()
            for f in C:
                for g in C:
                    t=sum(pulse(f,x)*pulse(g,y) for x,y in points)
                    assert abs(f*g*t-A*B)<=2*(A+B)*f*g*f*g
                    hist[f,g]=t
                    stats['tilted_divisor_windows']+=1
                    if f*g<=24:
                        v=f*g
                        residues=set()
                        for i in range(v):
                            for j in range(v):
                                x,y=inverse(I+i,J+j,M)
                                residues.add((x-v*(x//v),y-v*(y//v)))
                        assert len(residues)==v*v
                        stats['complete_grids']+=1
            joint=sum(mask(x,W)*mask(y,W) for x,y in points)
            flat=G*G*sum(mask(x,W) for x,y in points)
            assert joint==sum(w*C[f]*C[g] for (f,g),w in hist.items())
            nominal=A*B*den*den*G*G
            assert abs(joint-nominal)<=2*(A+B)*prod([D]*12)*prod([G]*4)
            rows.append(dict(D=D,M=M,size=[A,B],unit=prod([G]*4),EFT_ON=joint,
                             EFT_OFF=flat,main=nominal))
    return rows

def independent(u,bank):
    for q in bank:
        if q*q>u:
            return True
        if pulse(q,u):
            return False
    raise AssertionError('bank too short')

def scan(n,bank,stats):
    L=n*n
    W=max(w for w in prefix_waves() if w<=n)
    active=[]
    for x,S in proper_flicker_rows(n,bank).items():
        if 64*S[0]<=n:
            continue
        pf=profile_from_flicker(x,S)
        if len(pf)==2 and all(e==1 for p,e in pf):
            p,u=pf[0][0],pf[1][0]
            assert p<=n<u and pulse(p,x) and pulse(u,x)
            active.append((u,p))
        else:
            assert n<64*64*64
    active.sort()
    assert all(n<u<=128*n and 64*p>n for u,p in active)
    T=1
    while prod([T+1]*4)<=n:
        T+=1
    cuts=[]
    for G in (1,2,4):
        if 2*G>T:
            continue
        by=defaultdict(list)
        good=[]
        for u,p in active:
            a,b,c,d=face(p,u,T)
            if min(a,c)<G:
                h,k=(a,b) if a<G else (c,d)
                assert abs(h*p-k*u)*T<=2*u
                by[h,k].append((u,p))
            else:
                good.append((u,p,a,b,c,d))
        i=length=blocks=0
        best=[0,1]
        example=None
        while i<len(good):
            u,p,a,b,c,d=good[i]
            upper=u+a*c
            start=i
            while i<len(good) and good[i][0]<upper:
                v,q,*_=good[i]
                r,s=a*(q-p)+b*(v-u),c*(q-p)+d*(v-u)
                assert inverse(r,s,(a,b,c,d))==(q-p,v-u)
                assert abs(q-p)<=v-u+2
                assert abs(r)<=6*a and abs(s)<=6*c
                if example is None and q!=p and v!=u:
                    example=dict(M=[a,b,c,d],anchor=[p,u],target=[q,v],ij=[r,s],
                                 grid=grid(q*v,W,q),W=W)
                stats['physical_cells']+=1
                i+=1
            if (i-start)*best[1]>best[0]*a*c:
                best=[i-start,a*c]
            blocks+=1
            length+=a*c
        assert length<=129*n
        bad=sum(map(len,by.values()))
        for (a,b),vals in by.items():
            u,p=vals[0]
            v,q=vals[-1]
            if b==0:
                assert T<16384
                stats["zero_numerator_small_t"]+=len(vals)
            else:
                assert T*(v-u)<=1024*n
            assert len(vals)<=2*(v-u+1)
            stats['resonant_groups']+=1
        small=sum(len(z) for (a,b),z in by.items() if b==0)
        assert (bad-small)*T<=2100*G*G*n
        cuts.append(dict(G=G,T=T,exception=bad,zero_numerator=small,covered=len(good),width=length,
                         blocks=blocks,largest_block_density=best,example=example))
    # Paired columns at the actual product clip. One-axis relaxations
    # keep the prime p but forget whether u has a proper strike.
    off=on=0
    for p in bank:
        if p>n:break
        if 64*p<=n:continue
        lower=L//p+1
        upper=(L+2*n)//p
        off+=upper-lower+1
        on+=sum(independent(u,bank) for u in range(lower,upper+1))
    assert on==len(active)
    stats['physical_terminals']+=on
    return dict(N=n,anchor=factorial_ruler(n),EFT_ON=on,EFT_OFF=off,panels=cuts)


def fast_face(p,u,T):
    a,b,c,d=1,0,1,1
    while a+c<=T:
        left=a*p-b*u
        right=d*u-c*p
        if left>=right:
            k=(T-a)//c
            if right:
                k=min(k,left//right)
            a,b=a+k*c,b+k*d
        else:
            k=(T-c)//a
            if left:
                k=min(k,(right-1)//left)
            c,d=c+k*a,d+k*b
        assert k>=1
    assert a*d==b*c+1 and max(a,c)<=T<a+c
    assert b*u<=p*a and c*p<=d*u
    return a,b,c,d

def power_gates(stats):
    out=[]
    for j in [1,2,3,7,16,48]:
        D=1<<j
        G=prod([D]*16)
        T=G*G*G
        N=prod([T]*4)
        assert N==1<<(192*j) and 64*D<=N and 2*G<=T and j*j*G*G<=T
        cases=Counter()
        for i in range(1,75):
            u=N+1+((i*i+7)*N)//95+(N//(i*i+1))//T
            p=N*N//u+1
            if p*u>N*N+2*N or p*64<=N:
                continue
            a,b,c,d=fast_face(p,u,T)
            if min(a,c)<G:
                h,k=(a,b) if a<G else (c,d)
                assert k and abs(h*p-k*u)*T<=2*u
                cases['exception']+=1
            else:
                cases['regular']+=1
                assert (169*4*a*c+26*j*j*prod([D]*12)*(a+c))<=728*a*c
            for v in (u,u+a*c//2,u+a*c-1):
                q=N*N//v+1
                if q*v>N*N+2*N:
                    continue
                I,J=a*(q-p)+b*(v-u),c*(q-p)+d*(v-u)
                assert abs(I)<=6*a and abs(J)<=6*c
                assert inverse(I+6*a,J+6*c,(a,b,c,d))==(q-p+6,v-u)
                stats['power_gate_integer_placements']+=1
        out.append(dict(j=j,exponent=192*j,partition=cases))
    return out

def universal(stats):
    out=[]
    for j in [1,2,4,16,256,4096,100000000]:
        # Constant checks are reduced before specializing large exponents.
        assert j<=1<<min(j,32)
        bound=129*(169*4+52)+2100
        assert bound<=100000
        out.append([j,100000*384,j])
        stats['octave_constants']+=1
    for T in (1,3,5,9,16,25,41,64):
        n=max(16,prod([T]*4))
        for u in range(n+1,n+47):
            for p in range(n*n//u+1,(n*n+2*n)//u+1):
                a,b,c,d=face(p,u,T)
                assert fast_face(p,u,T)==(a,b,c,d)
                for v in (u,u+1,u+a*c-1):
                    for q in range(n*n//v+1,(n*n+2*n)//v+1):
                        assert abs(a*(q-p)+b*(v-u))<=6*a
                        assert abs(c*(q-p)+d*(v-u))<=6*c
                        stats['edge_checks']+=1
    return out

def run():
    stats=Counter()
    panels=tiles(stats)
    scales=universal(stats)
    ns=[210,511,2310,20887,30030,117091,262144,510510,531441]
    bank=source_bank(ns[-1])
    rows=[scan(n,bank,stats) for n in ns]
    gates=power_gates(stats)
    assert all(v>0 for v in stats.values()) and all(r["EFT_ON"]<=r["EFT_OFF"] for r in rows)
    ret=dict(all_checks_ok=True,integer_gates_no_primality=gates,native_operator_receipts=stats,shells=rows,tiles=panels,constants=scales,
        carrier='Physical late p u near square. Full prime support from proper_flicker_rows, grid at p, inverse integral tangent shear on each cell.',
        ablation='EFT_ON uses both factors. EFT_OFF drops u primality on the shell or drops the second squared mask in the rectangle.',
        test_range='The small-scale G values test the partition and local inequalities. The full dyadic gate also has integer geometry tests, with neither axis required prime for that part.')
    (HERE/'tangent_cells_receipt.json').write_text(json.dumps(ret,sort_keys=True,indent=2)+'\n')
    print(stats)
if __name__=='__main__':
    run()
