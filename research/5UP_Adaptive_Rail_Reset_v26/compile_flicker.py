#!/usr/bin/env python3
"""Compile the protected A.7 one-arm ratchet into wheel classes and sparse
first-owner defects. Exact finite evaluator, not an all-scale survival proof.
No direct prime test on either arm in the prospective evaluator.
"""
import argparse, bisect, csv, gzip, json, math, time
from collections import Counter, defaultdict
from pathlib import Path
from native_v07_reference import wave_horizon_primes

M=105 # odd-slot conductor; physical 210
DENSE=(3,5,7)

def ceildiv(x,y): return -(-x//y)
def ap_count(lo,hi,r,m): # half-open interval
    return max(0,(hi-1-r)//m-(lo-1-r)//m)
def count_classes(lo,hi,rs,m=None):
    if m is None:m=M
    return sum(ap_count(lo,hi,r,m) for r in rs)
def affine_clock(c,d,m):
    g=math.gcd(abs(d),m)
    if c%g: return None
    m0=m//g
    return (0 if m0==1 else (-c//g)*pow(d//g,-1,m0)%m0,m0)
def depth(x,m): return x//m-(x-1)//m

def promotion(N,prev):
    """A.3: construct next Wave-0 from old Wave-0 and following-wave clips.
    Use residual clocks on each new block; no independent prime oracle."""
    A=math.factorial(N); B=A*(N+1)
    assert math.isqrt(B-1)<A
    out=list(prev)
    generators=[p for p in prev if p<=N]
    base=[r for r in range(1,A) if all(depth(r,p)==0 for p in generators)]
    for t in range(1,N+1):
        Q=math.isqrt((t+1)*A-1)
        ext=[p for p in prev if N<p<=Q]
        hit=set()
        for p in ext:
            phase=(-t*A)%p
            hit.update(range(phase,A,p))
        out.extend(t*A+r for r in base if r not in hit)
    assert len(out)==len(set(out)) and out[-1]<B
    return out

class Arm:
    def __init__(self,c,d,lo,hi,alphabet,prior=None,shift=0):
        assert d in (-2,2) and lo<hi and min(c+d*lo,c+d*(hi-1))>7
        self.c,self.d,self.lo,self.hi=c,d,lo,hi
        self.rs={r for r in range(M) if all((c+d*r)%p for p in DENSE)}
        self.dense={r:next((p for p in DENSE if (c+d*r)%p==0),0) for r in range(M)}
        self.defects={};self.records=[];self.reused=0;self.fresh_slots=hi-lo
        parts=[(lo,hi)]
        if prior:
            assert prior.d==d and c+d*shift==prior.c
            l=max(lo,prior.lo+shift);h=min(hi,prior.hi+shift)
            if l<h:
                self.reused=h-l;self.fresh_slots-=h-l
                self.defects.update({i+shift:p for i,p in prior.defects.items() if l<=i+shift<h})
                parts=[(a,b) for a,b in ((lo,l),(h,hi)) if a<b]
        for l,h in parts:
            bound=max(c+d*l,c+d*(h-1))
            for p in alphabet:
                if p*p>bound:break
                if p<=7:continue
                r,m=affine_clock(c,d,p)
                if d==2: L=max(l,ceildiv(p*p-c,2));U=h
                else: L=l;U=min(h,(c-p*p)//2+1)
                if L>=U:continue
                # Intersect the raw source ray with the dense Coset via the
                # physical clock itself; materialize only actual defect addresses.
                first=L+(r-L)%m
                if first>=U:continue
                n=0
                for i in range(first,U,m):
                    if i%M in self.rs and i not in self.defects:
                        self.defects[i]=p;n+=1
                if n:self.records.append((p,L,U,r,m,n))
        self.sorted=sorted(self.defects)
    def value(self,i):
        assert self.lo<=i<self.hi
        return i%M in self.rs and i not in self.defects
    def cut(self,lo,hi):
        return self.sorted[bisect.bisect_left(self.sorted,lo):bisect.bisect_left(self.sorted,hi)]

# Formula in the fixed lower i=s+j coordinate.  B_i classes are the dense
# prefix, D_i are disjoint first-owner defects. W=C-L-R+X.
def formula(F,R,s,l,h,owners=True):
    assert F.lo<=l<=h<=F.hi and R.lo<=l-s<=h-s<=R.hi
    rs=F.rs & {(r+s)%M for r in R.rs}
    C=count_classes(l,h,rs)
    f=F.cut(l,h);r=R.cut(l-s,h-s)
    LF=sum((i-s)%M in R.rs for i in f)
    LR=sum((j+s)%M in F.rs for j in r)
    X=sum(j+s in F.defects for j in r)
    W=C-LF-LR+X
    PL=count_classes(l,h,F.rs)-len(f)
    PU=count_classes(l-s,h-s,R.rs)-len(r)
    miss=PL-W;CC=h-l-PL-PU+W
    assert min(W,PL,PU,miss,CC)>=0
    # a=3+2i: chi4(a)=+1 iff i odd. Count classes on odd i without bitmap.
    rs2=[r+(M if r%2==0 else 0) for r in rs]
    plus=count_classes(l,h,rs2,2*M)-sum(i%2==1 and (i-s)%M in R.rs for i in f)-sum((j+s)%2==1 and (j+s)%M in F.rs for j in r)+sum((j+s)%2==1 and j+s in F.defects for j in r)
    o=Counter()
    if owners:
        for p in DENSE:
            rsP={i for i in F.rs if R.dense[(i-s)%M]==p}
            v=count_classes(l,h,rsP)-sum(i%M in rsP for i in f)
            if v:o[p]=v
        for j in r:
            if F.value(j+s):o[R.defects[j]]+=1
        assert sum(o.values())==miss
    return dict(slots=h-l,C=C,LF=LF,LR=LR,X=X,PL=PL,PU=PU,miss=miss,CC=CC,W=W,chi4=2*plus-W),o

def interval(H,W,delta,s,mode):
    E=H+2+2*s
    if mode=='extremis':
        # Protected strict extremis: a in [delta,W-delta), b in old sliver.
        al=delta;ah=W-delta-1
        bl=H-W+3;bh=H-1
    else:
        # Explicit common midpoint core clip: both arms in C(H), a<=E/2.
        al=bl=ceildiv(H,4);ah=bh=3*H//4
    al=max(3,al,E-bh);ah=min(ah,E-bl,E//2)
    return ceildiv(al-3,2),(ah-3)//2+1

def phase_renewal(F,R,s,l,h):
    """Same dense phase s -> s+M; fixed physical lower clip only.
    Counts sparse entering/exiting upper defects using prefix differences."""
    a,_=formula(F,R,s,l,h,False);b,_=formula(F,R,s+M,l,h,False)
    entering=sum((j+s)%M in F.rs for j in R.cut(l-s-M,l-s))
    exiting=sum((j+s)%M in F.rs for j in R.cut(h-s-M,h-s))
    assert a['C']==b['C'] and a['LF']==b['LF']
    assert b['LR']-a['LR']==entering-exiting
    assert b['W']-a['W']==exiting-entering+b['X']-a['X']
    return entering,exiting,b['X']-a['X']

def independent_prime_map(c,d,lo,hi,primes):
    # Independent segmented Eratosthenes audit, deliberately not used in formula.
    out=bytearray(b'\1')*(hi-lo)
    for p in primes:
        if p*p>max(c+d*lo,c+d*(hi-1)):break
        if p==2:continue
        if d==2:L=max(lo,ceildiv(p*p-c,2));U=hi
        else:L=lo;U=min(hi,(c-p*p)//2+1)
        if L>=U:continue
        r=(-c*pow(d,-1,p))%p;start=L+(r-L)%p
        if start<U:out[start-lo:U-lo:p]=b'\0'*ap_count(start,U,r,p)
    return out

def sieve(n):
    a=bytearray(b'\1')*(n+1);a[:2]=b'\0\0'
    for p in range(2,math.isqrt(n)+1):
        if a[p]:a[p*p::p]=b'\0'*((n-p*p)//p+1)
    return [i for i,v in enumerate(a) if v]

def rsc_record(x,fs,A):
    R=S=C=1;k=j=ell=shared=B=0
    for p,e in fs:
        cb=min(e%2,e//2);lin=e%2-cb;sq=e//2-cb;si=min(1,sq)
        R*=p**lin;S*=p**sq;C*=p**cb;k+=lin;j+=si;ell+=cb;shared+=si*cb;B+=sq
        t,r=divmod(x,A)
        for m in (p**e,p**(e+1)):
            cr=affine_clock(r,A,m)
            assert (cr is not None and (t-cr[0])%cr[1]==0)==bool(depth(x,m))
        assert depth(x,p**e)-depth(x,p**(e+1))==1
    assert R*S*S*C**3==x
    if k==j==ell==0:sp='PS_UNIT'
    elif j==ell==0:sp='PS_PA' if k==1 else 'PS_PB'
    elif k==ell==0:sp='PS_SQ'
    elif k==j==0:sp='PS_C'
    elif ell==0:sp='PS_P_SQ'
    elif j==0:sp='PS_P_C'
    elif k==0:sp='PS_SQ_C'
    else:sp='PS_P_SQ_C'
    t,r=divmod(x,A)
    return dict(x=x,t=t,r=r,R=R,S=S,C=C,k=k,j=j,j0=j-shared,ell=ell,c0=ell-shared,shared=shared,B=B,rankA=k+B+2*ell,rankB=k+ell+min(1,B+ell),pseudo=sp,LPF=fs[0][0],GPF=fs[-1][0],support=';'.join(f'{p}^{e}' for p,e in fs),offsets=';'.join(f'{p}^{e}:{(-t*A)%(p**e)}' for p,e in fs))

def decode_arm(arm,P,A):
    # Full support from depth bands on the physical clipped addresses; any
    # residual >1 is the unique large prime factor, not another square strike.
    n=arm.hi-arm.lo;xs=[arm.c+arm.d*i for i in range(arm.lo,arm.hi)];rem=xs[:];fs=[[] for _ in xs]
    for p in P:
        if p*p>max(xs[0],xs[-1]):break
        if p==2:continue
        r,m=affine_clock(arm.c,arm.d,p)
        for i in range(arm.lo+(r-arm.lo)%m,arm.hi,m):
            j=i-arm.lo;e=0;pe=p
            while depth(xs[j],pe):e+=1;pe*=p
            fs[j].append((p,e));rem[j]//=p**e
    for j,x in enumerate(xs):
        if rem[j]>1:fs[j].append((rem[j],1))
        assert math.prod(p**e for p,e in fs[j])==x
        r=rsc_record(x,fs[j],A)
        assert (r['pseudo']=='PS_PA')==arm.value(j+arm.lo)
        yield r

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--out',type=Path,default=Path(__file__).parent);args=ap.parse_args();out=args.out;out.mkdir(exist_ok=True,parents=True)
    A7=math.factorial(7);P=wave_horizon_primes(A7-1);alph={7:P};prom=[]
    for N in (7,8):
        P=promotion(N,P);alph[N+1]=P;prom.append(dict(N=N+1,A=math.factorial(N+1),primes=len(P)))
    for N,P in alph.items():assert P==sieve(math.factorial(N)-1)
    # Tests span both sides of 7!/8! and 8!/9! square-horizon promotions.
    # Larger anchor tests are clipped, not an exhaustive full shell.
    cases=[(7,518400,120,'extremis'),(7,A7*A7-120,120,'extremis'),(8,A7*A7,120,'extremis'),(8,223093320,720,'extremis'),(8,math.factorial(8)**2-720,720,'extremis'),(9,math.factorial(8)**2,720,'extremis'),(9,math.factorial(9)**2-720,720,'extremis'),(7,5040,120,'midpoint'),(7,7560,120,'midpoint'),(8,40320,120,'midpoint')]
    rows=[];resets=[];summ=[];md=0;phase=0;split=0;ledger=0;reverse=0;phase_max=0
    mf=None
    with gzip.open(out/'rsc_metadata.csv.gz','wt',newline='') as stream:
        for case,(N,H0,delta,mode) in enumerate(cases):
            A=math.factorial(N);W=math.factorial(N-1);k=delta//2;prior=None
            for reset in range(2):
                H=H0+reset*delta
                # Stop before the certified Wave-0 square horizon. Cross-promotion
                # is tested by the adjacent case at the next N instead.
                if H>=A*A:continue
                clips=[interval(H,W,delta,s,mode) for s in range(k)];assert all(l<h for l,h in clips)
                fl=min(l for l,h in clips);fh=max(h for l,h in clips)
                rl=min(l-s for s,(l,h) in enumerate(clips));rh=max(h-s for s,(l,h) in enumerate(clips))
                assert min(3+2*fl,H-1-2*(rh-1))>7 and max(3+2*(fh-1),H-1-2*rl)<A*A
                F=Arm(3,2,fl,fh,alph[N]);R=Arm(H-1,-2,rl,rh,alph[N],prior,k)
                if prior:
                    fresh=Arm(H-1,-2,rl,rh,alph[N]);assert R.defects==fresh.defects
                    resets.append(dict(case=case,N=N,H=H,replayed=R.reused,fresh=R.fresh_slots,total=rh-rl))
                prior=R
                audF=independent_prime_map(3,2,fl,fh,alph[N]);audR=independent_prime_map(H-1,-2,rl,rh,alph[N])
                assert all(F.value(i)==bool(audF[i-fl]) for i in range(fl,fh));assert all(R.value(j)==bool(audR[j-rl]) for j in range(rl,rh))
                for s,(l,h) in enumerate(clips):
                    f,o=formula(F,R,s,l,h);E=H+2+2*s
                    # independent full slot audit AFTER compilation
                    w=sum(audF[i-fl] and audR[i-s-rl] for i in range(l,h));assert f['W']==w
                    pl=sum(audF[l-fl:h-fl]);pu=sum(audR[l-s-rl:h-s-rl]);assert (pl,pu)==(f['PL'],f['PU'])
                    assert f['chi4']==sum((1 if i%2 else -1) for i in range(l,h) if audF[i-fl] and audR[i-s-rl]);ledger+=1
                    # Donor bisection exactly additive, including signed terms and owners.
                    m=(l+h)//2;left,ol=formula(F,R,s,l,m);right,orr=formula(F,R,s,m,h);assert all(f[key]==left[key]+right[key] for key in f) and o==ol+orr;split+=1
                    # Reverse transpose Hrev=E+2s, pinned lower i: b=Hrev-3-2(s+i)=E-a.
                    assert H+2+4*s-3-2*(s+l)==E-(3+2*l);reverse+=1
                    if s+M<k and clips[s+M]==(l,h):phase_renewal(F,R,s,l,h);phase+=1
                    rows.append(dict(case=case,N=N,A=A,H=H,delta=delta,mode=mode,s=s,E=E,rail=E%12,i_lo=l,i_hi=h,**f,owners=len(o),owner_max=max(o.values(),default=0),owner_profile=';'.join(f'{p}:{v}' for p,v in sorted(o.items()))))
                for tag,arm in [('F',F),('R',R)]:
                    for r in decode_arm(arm,alph[N],A):
                        r=dict(case=case,N=N,H=H,arm=tag,**r)
                        if mf is None:mf=csv.DictWriter(stream,fieldnames=list(r));mf.writeheader()
                        mf.writerow(r);md+=1
                rr=[r for r in rows if r['case']==case and r['H']==H]
                # Lag bisection preserves exact records (not resampling); min combines by min.
                assert min(r['W'] for r in rr)==min(min(r['W'] for r in rr[:k//2]),min(r['W'] for r in rr[k//2:]))
                summ.append(dict(case=case,N=N,H=H,delta=delta,mode=mode,lag_count=k,minimum=min(r['W'] for r in rr),zero_lags=sum(r['W']==0 for r in rr),F_slots=fh-fl,R_slots=rh-rl,F_defects=len(F.defects),R_defects=len(R.defects),F_dense_classes=len(F.rs),R_dense_classes=len(R.rs),R_replayed=R.reused,R_fresh=R.fresh_slots))
                print(summ[-1],flush=True)
    # Check same physical coordinates across factorial promotion, via anchor transport.
    for N in (7,8):
        A=math.factorial(N);B=A*(N+1)
        for t in range(N+1):
            for r in (0,1,A//2,A-1):
                x=A*t+r;T,u=divmod(t,N+1);assert divmod(x,B)==(T,A*u+r)
    def write(name,rs):
        with (out/name).open('w',newline='') as f:w=csv.DictWriter(f,fieldnames=list(rs[0]));w.writeheader();w.writerows(rs)
    write('lag_ledger.csv',rows);write('cells.csv',summ);write('reset_replay.csv',resets);write('promotion.csv',prom)
    report=dict(lag_records=len(rows),zero_lags=sum(r['W']==0 for r in rows),donor_bisection_checks=split,lag_bisections=len(summ),reverse_coordinate_checks=reverse,phase_renewal_checks=phase,OMC_ledger_checks=ledger,RSC_records=md,reset_checks=len(resets),alphabet_counts={N:len(P) for N,P in alph.items()},max_endpoint=max(r['E'] for r in rows))
    (out/'audit.json').write_text(json.dumps(report,indent=2)+'\n');print(report)
if __name__=='__main__':main()
