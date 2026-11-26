#!/usr/bin/env python3
"""Native Prefix/Coset-Wave-Shear-Ray correction to v32. No CRT construction.
Exact integer depth rays, quotient-shear residual, clipped donor PA comparison.
"""
from fractional import seed,promote,ceildiv,pulse
from collections import Counter
from pathlib import Path
import csv,json,math
import numpy as np
ROOT=Path(__file__).parent

def native(L,U,A,P):
    assert 2<=L<U<=A*A
    x=np.arange(L,U,dtype=np.int64);rem=x.copy();support=[[] for _ in x];raw=np.zeros(len(x),np.int16);powered=np.zeros(len(x),bool);checks=Counter()
    # Wave decomposition. Exact phase -tA mod p^e; nested depth rays, not independent charges.
    for p in P:
        if p*p>=U:break
        pe=p;e=1
        while pe<U:
            for t in range(L//A,(U-1)//A+1):
                l=max(0,L-t*A);h=min(A,U-t*A);phase=(-t*A)%pe
                r=l+(phase-l)%pe
                if r>=h:continue
                idx=t*A+np.arange(r,h,pe,dtype=np.int64)-L
                # exact valuation selector: threshold minus next threshold
                idx=idx[pulse(x[idx],pe*p)==0]
                if not len(idx):continue
                assert np.all(pulse(x[idx],pe)==1)
                rem[idx]//=pe;raw[idx]+=(x[idx]>=p*p);powered[idx]|=e>=2
                for i in idx:support[int(i)].append((p,e))
                checks['depth_ray_records']+=len(idx)
            pe*=p;e+=1
    # Full source horizon makes residual a singleton prime or 1.
    for i,c in enumerate(rem):
        if c>1:support[i].append((int(c),1))
    pa=raw==0;kind=np.where(pa,0,np.where(powered,2,1));assert not np.any(pa&powered)
    for i,fs in enumerate(support):
        assert math.prod(p**e for p,e in fs)==L+i
        assert bool(pa[i])==(len(fs)==1 and fs[0][1]==1)
    return dict(L=L,U=U,x=x,kind=kind,support=support,checks=checks)

def independent(x):
    n=x;f=[];p=2
    while p*p<=n:
        if n%p==0:
            e=0
            while n%p==0:n//=p;e+=1
            f.append((p,e))
        p=3 if p==2 else p+2
    if n>1:f.append((n,1))
    return f

def regs(fs):
    D=math.prod(p**(e%2) for p,e in fs);T=math.prod(p**(e//2) for p,e in fs);C=math.gcd(D,T);return D//C,T//C,C,D,T

def get(g,x):return int(g['kind'][x-g['L']]),g['support'][x-g['L']]
def write(name,rows):
    with (ROOT/name).open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)

def textfs(fs):return ';'.join(f'{p}^{e}' for p,e in fs)
def summary_word(word):
    # Combined shadow monoid (length, shadow prefix/suffix, longest gap, PA count)
    n=len(word);p=0;s=0;r=0;m=0
    for v in word:
        if v:r+=1;m=max(m,r)
        else:r=0
    for v in word:
        if not v:break
        p+=1
    for v in reversed(word):
        if not v:break
        s+=1
    return n,p,s,m,word.count(0)
def join(a,b):
    n,p,s,m,c=a;N,P,S,M,C=b
    return n+N,n+P if p==n else p,N+s if S==N else S,max(m,M,s+P),c+C

def main():
    P=seed(5039);P8=promote(7,P);A=5040;B=40320
    low=native(3,5040,A,P);checks=Counter(low['checks']);rows=[];owners=[];bands=[];pairs=[];promotion=[]
    cases=list(csv.DictReader((ROOT/'input_binding.csv').open()))
    for case in cases:
        E=int(case['E']);U=E+19;L=E-5040-18;g=native(L,U,A,P);gp=native(L,U,B,P8);checks.update(g['checks']);checks.update(gp['checks']);assert g['support']==gp['support'];assert np.array_equal(g['kind'],gp['kind']);checks['promotion_rows']+=U-L
        for x,fs in zip(g['x'],g['support']):
            assert fs==independent(int(x));checks['factor_audit']+=1
            t,r=divmod(int(x),A);T,R=divmod(int(x),B);assert t==8*T+R//A and r==R%A
            for p,e in fs:
                pe=p**e;assert r%pe==(-t*A)%pe and R%pe==(-T*B)%pe
                assert (r% (pe*p))!=(-t*A)%(pe*p);checks['phase_transport']+=1
        for policy,l,h in [('parent',120,600),('child',60,660),('promoted',120,4920)]:
            old=[]
            for target in range(E-12,E+13,6):
                W=Counter();miss=Counter();win=[]
                for a in range(l|1,h,2):
                    ak,af=get(low,a);b=target-a;bk,bf=get(g,b);W['slots']+=1;W['P_low']+=ak==0;W['P_up']+=bk==0;W['CC']+=ak!=0 and bk!=0
                    if ak!=0:continue
                    if a%6 in (1,5) and b%6 in (1,5):
                        W['unit_P']+=bk==0;W['unit_K']+=bk==1;W['unit_N']+=bk==2
                    W['PA']+=bk==0;W['K']+=bk==1;W['N']+=bk==2
                    if bk==0:win.append((a,b))
                    else:miss[bf[0][0]]+=1
                    if target==E and policy=='parent' and a%6 in (1,5) and b%6 in (1,5):
                        t,r=divmod(b,A);R,S,C,D,T=regs(bf);owners.append(dict(E=E,family=f'E{E%12:02}',a=a,b=b,lower_rail=a%12,upper_rail=b%12,wave=t,slot=r,kind='PKN'[bk],support=textfs(bf),R=R,S=S,C=C,D=D,T=T,owner=bf[0][0] if bk else 0,phase=(-t*A)%bf[0][0],chi4=1 if a%4==1 else -1))
                assert W['P_low']==W['PA']+W['K']+W['N'];assert W['PA']==W['P_low']+W['P_up']-W['slots']+W['CC'];assert sum(miss.values())==W['K']+W['N'];checks['six_tuple']+=1
                rows.append(dict(E=E,target=target,policy=policy,family=f'E{target%12:02}',slots=W['slots'],P_low=W['P_low'],P_up=W['P_up'],miss=W['K']+W['N'],CC=W['CC'],PA=W['PA'],K=W['K'],N=W['N'],unit_PA=W['unit_P'],unit_K=W['unit_K'],unit_N=W['unit_N'],witnesses=';'.join(f'{a}+{b}' for a,b in win)))
                if target==E:
                    if policy=='parent':assert W['PA']==int(case['PA']) and W['unit_K']==int(case['K']) and W['unit_N']==int(case['N'])
                    else:assert W['PA']>0
                # Old fixed physical lower donor bank: compare exact +6 signed source turnover.
                if old:
                    oldt,oldwin=old;oo={a for a,b in oldwin};nn={a for a,b in win};assert len(nn)-len(oo)==len(nn-oo)-len(oo-nn)
                    checks['renewal']+=1
                old=(target,win)
            # Native ray gap word for header a0 of each compatible lower parent rail.
            for r in (1,5):
                donors=[a for a in range(l|1,h,2) if a%6==r and get(low,a)[0]==0 and (E-a)%6 in (1,5)]
                if not donors:continue
                a0=min(donors);xs=list(range(E-a0-12,E-a0+13,6));word=[get(g,x)[0] for x in xs];s=summary_word(word)
                for k in range(len(word)+1):assert join(summary_word(word[:k]),summary_word(word[k:]))==s;checks['shadow_join']+=1
                bands.append(dict(E=E,policy=policy,lower_mod6=r,header=a0,upper_start=xs[0],word=''.join('PKN'[v] for v in word),longest_shadow=s[3],PA=s[4],sources='|'.join(textfs(get(g,x)[1]) for x in xs)))
    # Native factorial persistence: for r<=N/2, r and 2r occur in N!, r²|A.
    # No arbitrary phase assignments, no need to factor giant cofactor.
    for N in (12,24,48,96,192,300):
        A0=math.factorial(N)
        for r in range(5,N//2+1,2):
            if r%3==0:continue
            assert A0%(r*r)==0
            fs=independent(r)
            for t in (1,2,3):
                x=t*A0+r;co=x//r;assert x%r==0 and co%r==1 and co>1
                for p,e in fs:assert pulse(x,p**e)==1 and pulse(x,p**(e+1))==0;checks['factorial_lock_depth']+=1
                promotion.append(dict(N=N,wave=t,residual=r,rail=r%12,prefix_support=textfs(fs),cofactor=str(co),guaranteed_kind='N' if any(e>=2 for p,e in fs) else 'K_or_N'))
    write('native_binding_ledger.csv',rows);write('native_owner_ledger.csv',owners);write('header_shadow_words.csv',bands);write('factorial_lock.csv',promotion)
    checks['binding_targets']=len(cases);checks['comparisons']=len(rows);checks['owner_rows']=len(owners);checks['factorial_lock_rows']=len(promotion);(ROOT/'audit.json').write_text(json.dumps(checks,indent=2)+'\n');print(checks)
if __name__=='__main__':main()
