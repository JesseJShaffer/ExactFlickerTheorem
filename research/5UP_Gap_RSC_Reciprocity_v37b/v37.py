#!/usr/bin/env python3
"""Native exact distinct-source exponent-prefix receipts and dual-owner capacity.
No current upper PA identities used to produce the certificate. Independent
segmented factor/depth audit after all producer decisions. Python + NumPy.
"""
import math,csv,json,time,bisect
from pathlib import Path
from collections import Counter,defaultdict
from itertools import product
import numpy as np
ROOT=Path(__file__).parent; RAILS=(1,5,7,11)

def root(n,e):
    if n<0: return -1
    if e==1:return n
    if e==2:return math.isqrt(n)
    lo=0;hi=1<<((n.bit_length()+e-1)//e)
    while lo<hi:
        m=(lo+hi+1)//2
        if m**e<=n:lo=m
        else:hi=m-1
    return lo

def pulse(x,d):return x//d-(x-1)//d

def seed(U):
    P=[]
    for x in range(2,U+1):
        if all(not pulse(x,p) for p in P[:bisect.bisect_right(P,math.isqrt(x))]):P.append(x)
    return P

def native_bits(U,P):
    a=np.ones(U+1,dtype=bool);a[:2]=False
    for p in P:
        if p*p>U:break
        a[p*p::p]=False
    return a

def compositions(n):
    if n==0:yield ();return
    for e in range(1,n+1):
        for es in compositions(n-e):yield (e,)+es

def band(p):return p.bit_length()-1

def ranks(es):return sum((e+1)//2 for e in es),sum(e%2 for e in es)+int(any(e>=2 for e in es))

def write(name,rows):
    if rows:
        with (ROOT/name).open('w',newline='') as f:
            w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)

def factor(n,P):
    f=[];x=n
    for p in P:
        if p*p>x:break
        if x%p==0:
            e=0
            while x%p==0:x//=p;e+=1
            f.append((p,e))
    if x>1:f.append((x,1))
    return f

class Grid:
    def __init__(self,B,kmax):
        self.B=B;self.P=seed(math.isqrt(B)+1);self.Pa=np.array(self.P,dtype=np.int64)
        self.zmin=max(4,root(B,kmax));U=max(30000,B//(self.zmin+1));self.bits=native_bits(U,seed(math.isqrt(U)+1));self.qrails={r:np.flatnonzero(self.bits[r::12])*12+r for r in RAILS};self.qrail_list={r:a.tolist() for r,a in self.qrails.items()};self.words={};self.stats=Counter()
    def prefixes(self,k):
        if k in self.words:return self.words[k]
        z=root(self.B,k);P=[p for p in self.P if p>z and p>=5];out=[]
        # Increasing distinct source words, final source q with exact exponent e.
        for j in range(2,k):
            for es in compositions(j):
                def walk(i,m,prev,first,word):
                    if i==len(es)-1:
                        out.append((m,prev,first,es,word));return
                    rem=sum(es[i:]);start=bisect.bisect_right(P,prev)
                    for p in P[start:]:
                        if m*p**rem>self.B:break
                        walk(i+1,m*p**es[i],p,first or p,word+(p,))
                walk(0,1,max(z,4),0,())
        self.words[k]=out;self.stats['prefix_rows']+=len(out);return out
    def clear(self,l,h,r,k):
        x=np.arange(l+(r-l)%12,h+1,12,dtype=np.int64);z=root(self.B,k);assert x[0]>z
        p=self.Pa[(self.Pa>=5)&(self.Pa<=z)]
        return x,x[~np.any((x[None,:]%p[:,None]==0)&(x[None,:]>=p[:,None]**2),axis=0)]
    def receipt(self,l,h,r,k,mode='dual'):
        x,S=self.clear(l,h,r,k);idx={int(b):i for i,b in enumerate(x)};Sset=set(map(int,S));z=root(self.B,k)
        counts=Counter();masks=defaultdict(int);tight=defaultdict(int);profiles=Counter();root_counts=Counter();sc=0
        for m,last,first,es,word in self.prefixes(k):
            e=es[-1];lo=max(last+1,root((l+m-1)//m-1,e)+1);hi=root(h//m,e)
            if hi<lo:continue
            self.stats['nonempty_root_intervals']+=1
            u=(r*pow(m%12,-1,12))%12
            rails=RAILS if e%2==0 and u==1 else () if e%2==0 else (u,)
            pa,pb=ranks(es);prof='+'.join(map(str,es));isN=any(t>1 for t in es)
            # Dyadic GPF bands, exact cofactor counts; no final q identities read.
            for gb in range(band(lo),band(hi)+1):
                L=max(lo,1<<gb);H=min(hi,(1<<(gb+1))-1)
                for qr in rails:
                    arr=self.qrail_list[qr];c=bisect.bisect_right(arr,H)-bisect.bisect_left(arr,L)
                    # Physical LPF band equals GPF band for pure powers.
                    lb=band(first) if first else gb
                    bands=tuple(map(band,word))+(gb,)
                    db=[b for b,e0 in zip(bands,es) if e0%2];tb=[b for b,e0 in zip(bands,es) if e0>=2]
                    key=(prof,pa,pb,lb,gb,min(db,default=-1),max(db,default=-1),min(tb,default=-1),max(tb,default=-1))
                    if c:counts[key]+=c;profiles[prof]+=c;root_counts['N' if isN else 'K']+=c
                    # Envelope admits ALL unit q with this rail, root window and
                    # owner band; does NOT ask if individual q is prime.
                    for q in range(L+(qr-L)%12,H+1,12):
                        b=m*q**e
                        if b in Sset:
                            masks[key]|=1<<idx[b];sc+=1
                            if c:tight[key]|=1<<idx[b]
        assert sum(counts.values())<=len(S)
        assert all(c<=masks[key].bit_count() for key,c in counts.items())
        self.stats['receipt_calls']+=1;self.stats['raw_placement_incidences']+=sc
        clear_mask=sum(1<<idx[b] for b in Sset)
        return dict(l=l,h=h,r=r,k=k,x=x,S=Sset,clear_mask=clear_mask,counts=counts,masks=masks,tight=tight,profiles=profiles,K=root_counts['K'],N=root_counts['N'],c=sum(counts.values()),prime_count=len(S)-sum(counts.values()))

def project(rec,T):
    mask=0
    for b in T:
        if b in rec['S']:mask|=1<<((b-int(rec['x'][0]))//12)
    n=mask.bit_count();c=rec['c'];base=max(0,n-c)
    # Exact bucket counts and independent raw geometric support. Zero-count
    # prefix rows still contribute to active bucket envelope (blind mode).
    levels=[defaultdict(lambda:[0,0]) for _ in range(5)];union=0;tight_union=0
    for key,v in rec['counts'].items():
        p,ra,rb,l,g,dl,dg,tl,tg=key;M=rec['masks'][key];union|=M;tight_union|=rec['tight'][key]
        keys=[('N' if any(int(e)>1 for e in p.split('+')) else 'K'),(p,ra,rb),(p,ra,rb,l),(p,ra,rb,l,g),key]
        for dic,k in zip(levels,keys):dic[k][0]+=v;dic[k][1]|=M
    caps=[c]+[sum(min(c,(m&mask).bit_count()) for c,m in dic.values()) for dic in levels]+[(union&mask).bit_count()]
    # Raw supports may overlap, so retain the smaller parent cap on refinement.
    best=c;out=[]
    for cap in caps:
        best=min(best,cap);out.append(max(0,n-best))
    out.append(max(out[-1],n-(tight_union&mask).bit_count()))
    assert list(out)==sorted(out)
    return out,mask,0,0

def groups(E,D,w):
    g=defaultdict(set)
    for a in D:
        b=E-int(a);g[b//w,b%12].add(b)
    return g

def make_receipt(G,key,w,k):
    i,r=key;return G.receipt(i*w,min((i+1)*w-1,G.B),r,k)

def energy(bits):
    p=[-1]+[i for i,b in enumerate(bits) if b]+[len(bits)];return sum((b-a)*(b-a-1) for a,b in zip(p,p[1:]))

def audit_receipt(G,rec):
    truth=Counter();N=K=0;fsmap={};z=root(G.B,rec['k'])
    for b in rec['x']:
        b=int(b);fs=factor(b,G.P);fsmap[b]=fs;es=tuple(e for _,e in fs)
        if len(fs)==1 and es==(1,):assert b in rec['S'];continue
        if b not in rec['S']:continue
        assert fs[0][0]>z;assert sum(es)<rec['k'];ra,rb=ranks(es);db=[band(p) for p,e in fs if e%2];tb=[band(p) for p,e in fs if e>=2];key=('+'.join(map(str,es)),ra,rb,band(fs[0][0]),band(fs[-1][0]),min(db,default=-1),max(db,default=-1),min(tb,default=-1),max(tb,default=-1));truth[key]+=1
        assert rec['masks'][key]>>( (b-int(rec['x'][0]))//12 )&1
    assert truth==rec['counts'];assert rec['prime_count']==sum(len(f)==1 and f[0][1]==1 for f in fsmap.values());return fsmap

def main():
    start=time.monotonic();H=math.factorial(12);B=H+6*720+1440;G=Grid(B,5);w=1440;R={};receipts=[];targets=[];profile_rows=[];aud=Counter()
    # Independent reconstruction of v35 style chronological acquisition, using
    # k=3 baseline and removal of Newton square shadows (not prior saved receipts).
    for frame in range(6):
        U=10000+2000*frame;newlo=720 if not frame else U-2000;A=np.flatnonzero(G.bits[720:U])+720
        for E in range(H+720*frame+2,H+720*(frame+1)+1,2):
            D=A[np.isin(A%12,RAILS)&np.isin((E-A)%12,RAILS)];assert np.all((D>=720)&(D+720<math.factorial(11)//4)&(D<=E//2));j=(H+720*frame-1-(E-D))//2;s=(E-(H+720*frame)-2)//2;assert np.all(j>=0) and np.all(3+2*(s+j)==D)
            T=groups(E,D,w)
            def baseline(key):
                if key not in R:return 0
                S,c=R[key]['base'];return max(0,len(S&T[key])-c)
            due=sum(baseline(key) for key in T);f=due;nq=0
            if not f:
                fresh=groups(E,D[D>=newlo],w)
                for key,_ in sorted(fresh.items(),key=lambda kv:(-len(kv[1]),kv[0])):
                    if key in R:continue
                    rec=make_receipt(G,key,w,3)
                    # All N in rank<3 are pure squares. Remove from baseline using native p² rays.
                    S=rec['S'];sq={b for b in S if math.isqrt(b)**2==b};c=rec['c']-len(sq);assert len(sq)==rec['N']
                    R[key]=dict(first=E,frame=frame,base=(S-sq,c),rec={3:rec});nq+=1;f+=baseline(key)
                    if f:break
            targets.append(dict(E=E,frame=frame,family=f'E{E%12:02}',U=U,newlo=newlo,donors=len(D),due=due,baseline=f,new_receipts=nq))
        print('frame',frame,'receipts',len(R),'baseline',sum(t['baseline']>0 for t in targets if t['frame']==frame),flush=True)
    # Freeze acquisitions. All-k source count and coarse placement support, not new upper PA data.
    for key,r in R.items():
        for k in (4,5):r['rec'][k]=make_receipt(G,key,w,k)
        for k,rec in r['rec'].items():
            assert rec['prime_count']==r['rec'][3]['prime_count']
            receipts.append(dict(block=key[0],rail=key[1],first_E=r['first'],frame=r['frame'],k=k,head=root(B,k),clear=len(rec['S']),K=rec['K'],N=rec['N'],PA=rec['prime_count'],buckets=len(rec['counts'])))
            for bk,c in rec['counts'].items():
                prof,ra,rb,lb,gb,dl,dg,tl,tg=bk;profile_rows.append(dict(block=key[0],rail=key[1],k=k,profile=prof,rho_A=ra,rho_B=rb,LPF_band=lb,GPF_band=gb,LPF_D_band=dl,GPF_D_band=dg,LPF_T_band=tl,GPF_T_band=tg,count=c,raw_support=rec['masks'][bk].bit_count(),tight_support=rec['tight'][bk].bit_count()))
    print('rank receipts',G.stats,flush=True)
    labels=('cell','KN','profile','LPF','dual','pseudo','union','tight_control')
    # No upper PA identities in replay: all caps come from source prefix and root intervals.
    for t in targets:
        E=t['E'];A=np.flatnonzero(G.bits[720:t['U']])+720;D=A[np.isin(A%12,RAILS)&np.isin((E-A)%12,RAILS)];T=groups(E,D,w)
        for k in (3,4,5):
            total=np.zeros(len(labels),dtype=np.int64)
            for key,bs in T.items():
                if key not in R or R[key]['first']>E:continue
                f,mask,KC,NC=project(R[key]['rec'][k],bs);total+=f;aud['cell_projections']+=1
            for name,v in zip(labels,total):t[f'k{k}_{name}']=int(v)
    # Independent truth and exact six cardinalities on FULL odd legal bank, after producer.
    fsmap={};truth_rows=[]
    for key,r in R.items():
        for k,rec in r['rec'].items():fsmap.update(audit_receipt(G,rec));aud['bucket_receipt_audits']+=1
    L=H-20000;U=H+6*720+1;live=np.ones(U-L,bool)
    for p in G.P:
        b=max(p*p,((L+p-1)//p)*p)
        if b<U:live[b-L::p]=False
    for t in targets:
        E=t['E'];a=np.arange(721,t['U'],2,dtype=np.int64);lp=G.bits[a];up=live[E-a-L];W=int((lp&up).sum());CC=int((~lp&~up).sum());t.update(slots=len(a),P_low=int(lp.sum()),P_up=int(up.sum()),miss=int(lp.sum())-W,CC=CC,W=W);assert W==int(lp.sum()+up.sum())-len(a)+CC
        for k in (3,4,5):assert t[f'k{k}_tight_control']<=W
        aud['six_cardinality_audits']+=1
    # Full native source rows and Pseudo ownership for acquired cells; independent factor audit.
    for b,fs in sorted(fsmap.items()):
        D=math.prod(p for p,e in fs if e%2);T=math.prod(p**(e//2) for p,e in fs);assert D*T*T==b;es=tuple(e for p,e in fs);ra,rb=ranks(es);df=[p for p,e in fs if e%2];tf=[p for p,e in fs if e>=2];R0=math.prod(p for p,e in fs if e==1);C=math.prod(p for p,e in fs if e>=3 and e%2);S=math.prod(p**(e//2-int(e>=3 and e%2)) for p,e in fs);assert R0*S*S*C**3==b
        for p,e in fs:
            assert p**e<=b and p<=root(b,e);assert pulse(b,p**e)==1 and pulse(b,p**(e+1))==0
            for A in (1,120,720,5040,40320):
                t,r=divmod(b,A);assert r%p**e==(-t*A)%p**e and r%(p**(e+1))!=(-t*A)%(p**(e+1));aud['depth_transport']+=1
        truth_rows.append(dict(b=b,rail=b%12,chi4=1 if b%4==1 else -1,source=';'.join(f'{p}^{e}' for p,e in fs),R=R0,S=S,C=C,D=D,T=T,LPF=fs[0][0],GPF=fs[-1][0],LPF_D=min(df,default=0),GPF_D=max(df,default=0),LPF_T=min(tf,default=0),GPF_T=max(tf,default=0),rho_A=ra,rho_B=rb))
    write('targets.csv',targets);write('receipts.csv',receipts);write('owner_buckets.csv',profile_rows);write('source_audit.csv',truth_rows)
    summary=[]
    for k in (3,4,5):
        for label in labels:
            for family in ('ALL','E00','E02','E04','E06','E08','E10'):
                rr=[t for t in targets if family=='ALL' or t['family']==family];v=[t[f'k{k}_{label}'] for t in rr];summary.append(dict(k=k,head=root(B,k),method=label,family=family,targets=len(rr),certified=sum(n>0 for n in v),min_floor=min(v),sum_floor=sum(v),excess=sum(energy([t[f'k{k}_{label}']>0 for t in rr if t['frame']==f]) for f in range(6))))
    write('summary.csv',summary);(ROOT/'audit.json').write_text(json.dumps(dict(targets=len(targets),physical_receipts=len(R),baseline_positive=sum(t['baseline']>0 for t in targets),audit=aud,producer=G.stats,seconds=time.monotonic()-start),indent=2));print('DONE',aud,G.stats,flush=True)
if __name__=='__main__':main()
