"""v22: all tight triple incidence; shifted-target ternary supply; guarded first-owner capacity.
No reflected prime labels consulted until after certificates. No ternary trust import.
"""
import csv,math,bisect as bi,json,argparse
from collections import Counter
from pathlib import Path
import numpy as np
from ancestry import original,moments
from native_v07_reference import wave_horizon_primes
HERE=Path(__file__).parent

def inverse(n,f):
    lo,hi=0,1
    while f(hi)<n:hi*=2
    while lo<hi:
        m=(lo+hi)//2
        if f(m)<n:lo=m+1
        else:hi=m
    return lo

def topinv(weights,target):
    if target<=0:return 0
    s=0
    for i,w in enumerate(sorted(weights,reverse=True),1):
        s+=w
        if s>=target:return i
    raise ValueError('inadequate capacity')

def degrees(B,X):
    S=set(B);d=Counter();r=0
    for i,u in enumerate(B):
        if 3*u>=X:break
        for v in B[i+1:]:
            w=X-u-v
            if w<=v:break
            if w in S:r+=1;d[u]+=1;d[v]+=1;d[w]+=1
    assert sum(d.values())==3*r
    return r,d

def mask_counts(A,masks,B,w=None):
    c=Counter()
    for a,m in zip(A,masks):
        a=int(a)
        if a in B:c[int(m)]+=1 if w is None else w[a]
    return c

def raster(E,J,A,P,weights):
    # Each square-guarded ray is charged only on not-yet-struck addresses.
    A=np.array(sorted(A),dtype=np.int64);w=np.array([weights.get(int(a),0) for a in A]);m=np.zeros(len(A),dtype=np.int64);full=(1<<J)-1;owner=[]
    for p in P[:bi.bisect_right(P,math.isqrt(E+420*(J-1)))]:
        live=np.flatnonzero(m!=full)
        if not len(live):break
        a=A[live];r=(a-E)%p;ns=[];ws=[]
        for t in range(J):
            hit=live[(r==(420*t)%p)&(E+420*t-a>=p*p)&((m[live]&(1<<t))==0)]
            m[hit]|=1<<t;ns.append(len(hit));ws.append(int(w[hit].sum()))
        if any(ns):owner.append((p,ns,ws))
    assert sum(sum(v[1]) for v in owner)==sum(int(x).bit_count() for x in m)
    assert sum(sum(v[2]) for v in owner)==sum(int(x).bit_count()*int(y) for x,y in zip(m,w))
    return A,m,owner

def cell(row,E,J,depth,P,prime,parents,ev,sh,ow,prior):
    N=int(row['N']);sub=int(row['subframe']);M=E//2;E1=E+420*(J-1);z=math.isqrt(E1//2)+1;b=(E-3)//z
    Q=set(P[bi.bisect_left(P,z):bi.bisect_right(P,b)]);add=set(parents[0]);win=set(parents[1]);deg=Counter();cap=Counter();clear=Counter();ccap=Counter();nt=ne=ng=checks=0;first=None
    for a,p,q in original(E,P,prime):
        X=p*q;ne+=1
        if first is None:first=(p,q,X)
        D=min(1080,3*p-1);L=max(b+1,(X-D+2)//3,5);U=min(M-1,(X+D)//3);assert U-L<2*p
        B=P[bi.bisect_left(P,L):bi.bisect_right(P,U)];win.update(B);r,d=degrees(B,X);nt+=r;deg.update(d);add.update(d)
        F={u for u in B if all((E+420*t-u)%p and (E+420*t-u)%q for t in range(J))}
        rb,_=degrees([u for u in B if u not in F],X);ng+=r-rb
        for u in B:
            v=max(0,(len(B)-1)//2);cap[u]+=v
            if u in F:ccap[u]+=v
        for u in F:
            if d[u]:clear[u]+=d[u]
        if ne%29==1:
            S=set(B)
            for u in B:
                s=X-u;g=sum(s-v in S for v in B);diag=int(s%2==0 and s//2 in S);rep=2*int(X-2*u in S and X!=3*u)
                assert g-diag-rep==2*d[u];checks+=1
        ev.append(dict(N=N,subframe=sub,E0=E,depth=depth,a=a,p=p,q=q,X=X,Y=X-p-q,D=D,L=L,U=U,candidates=len(B),triples=r,support=len(d),uniform_clear_triples=r-rb,uniform_clear_inc=sum(d[u] for u in F),R=X,S=1,C=1,D_abs=X,T_abs=1,rankA=2,rankB=2,quotient=X//math.factorial(N),residual=X%math.factorial(N)))
    add-=Q;win-=Q;win|=add;assert parents[0]<=add|Q and parents[1]<=win|Q;assert all(3<=a<M for a in Q|win)
    sf=topinv(cap.values(),3*nt);cf=topinv(ccap.values(),ng);assert sf<=len(deg) and cf<=len(clear)
    if first:
        p,q,X=first;low=3*b+1;hi=M-1;l=low+(X-low)%(2*p);u=hi-(hi-X)%(2*p);ms=max(0,(u-l)//(2*p)+1);ma=max(0,(hi-(low+(1-low)%2))//2+1);assert b<2*p
        sh.append(dict(N=N,E0=E,depth=depth,p=p,q=q,X=X,b=b,M=M,shift_targets=ms,shift_supply=inverse(ms,lambda r:2*r+math.comb(r+1,2)+math.comb(r+2,3)),all_odd_targets=ma,all_odd_supply=inverse(ma,lambda r:r*(b-2)+math.comb(r+1,2)*((b-1)//2)+math.comb(r+2,3))))
    A,m,owner=raster(E,J,Q|win,P,clear);n=len(Q|add);wc=sum(clear.values())
    _,_,fq=moments(mask_counts(A,m,Q),J,len(Q));_,_,fa=moments(mask_counts(A,m,add),J,len(add));_,_,fc=moments(mask_counts(A,m,Q|add),J,n);_,_,fw=moments(mask_counts(A,m,Q|win),J,len(Q|win));S,T,fi=moments(mask_counts(A,m,set(clear),clear),J,wc);wf=topinv(clear.values(),fi);sep=max(0,wc-sum(max(v[2]) for v in owner))
    for p,ns,ws in owner:ow.append(dict(N=N,E0=E,depth=depth,source=p,J=J,physical_total=sum(ns),physical_max=max(ns),weighted_total=sum(ws),weighted_max=max(ws)))
    floor=max(fq+fa,fc,fq+wf);actual=[];aw=[];ai=[]
    # Only now consult reflected prime truth for the independent audit.
    for t in range(J):
        e=E+420*t;assert all(((int(k)>>t)&1)==int(e-int(a) not in prime) for a,k in zip(A,m));actual.append(sum(e-a in prime for a in Q|add));aw.append(sum(e-a in prime for a in Q|win));ai.append(sum(w for a,w in clear.items() if e-a in prime))
    assert floor<=min(actual) and fw<=min(aw) and fi<=min(ai) and sep<=min(ai)
    return dict(N=N,subframe=sub,E0=E,E1=E1,depth=depth,J=J,Q=len(Q),events=ne,triples=nt,degree_checks=checks,current_support=len(deg),new_bank=len(add),window_bank=len(win),uniform_clear_support=len(clear),uniform_clear_triples=ng,uniform_clear_incidences=wc,degree_supply_floor=sf,clear_supply_floor=cf,weighted_S=S,weighted_T=T,weighted_survival=fi,weighted_distinct_floor=wf,separate_owner_weight_floor=sep,narrow_floor=fq,combined_floor=fc,portfolio=floor,window_floor=fw,actual=min(actual),actual_window=min(aw),actual_weight=min(ai),v21_floor=int(prior.get('portfolio',0)),v21_bank=int(prior.get('additive',0))),add,win

def save(name,rows):
    if rows:
        with (HERE/name).open('w',newline='') as f:
            w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--N',nargs='+',type=int,default=[9,10]);ap.add_argument('--depth',type=int,default=1);ap.add_argument('--limit-roots',type=int,default=0);args=ap.parse_args();old=list(csv.DictReader((HERE/'v21_cells.csv').open()));lookup={(int(r['N']),int(r['E0']),int(r['depth'])):r for r in old};roots=[r for r in old if r['depth']=='0' and int(r['N']) in args.N];roots=roots[:args.limit_roots] if args.limit_roots else roots
    mx=max(int(r['E1']) for r in roots);P=wave_horizon_primes(mx);prime=set(P);rows=[];ev=[];sh=[];ow=[]
    for r in roots:
        def rec(E,J,d,parents=(set(),set())):
            c,A,W=cell(r,E,J,d,P,prime,parents,ev,sh,ow,lookup.get((int(r['N']),E,d),{}));rows.append(c)
            if d<args.depth and J>1:
                k=J//2;rec(E,k,d+1,(A,W));rec(E+420*k,J-k,d+1,(A,W))
        rec(int(r['E0']),int(r['J']),0);print(r['N'],r['phase'],rows[-1]['portfolio'],flush=True)
    for name,rs in [('cells.csv',rows),('events.csv',ev),('shift_supply.csv',sh),('owner_capacity.csv',ow)]:save(name,rs)
    sieve=bytearray(b'\1')*(mx+1);sieve[:2]=b'\0\0'
    for p in range(2,math.isqrt(mx)+1):
        if sieve[p]:sieve[p*p::p]=b'\0'*((mx-p*p)//p+1)
    assert P==[i for i,v in enumerate(sieve) if v]
    receipt=dict(cells=len(rows),roots=len(roots),events=len(ev),triples=sum(r['triples'] for r in rows),degree_checks=sum(r['degree_checks'] for r in rows),lag_incidences=sum(r['J'] for r in rows),prime_horizon=mx,prime_count=len(P),violations=0);(HERE/'receipt.json').write_text(json.dumps(receipt,indent=2));print(receipt,flush=True)
if __name__=='__main__':main()
