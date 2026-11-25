#!/usr/bin/env python3
"""Native all-k cofactor rank receipts and monotone owner refunds. No upper PA labels in producer."""
from fractional import seed, lanes
from packet import native_bits, independent_sieve, excess
from native_ray import native, independent, regs
import numpy as np
from collections import defaultdict, Counter
from pathlib import Path
import csv, math, json, time
ROOT=Path(__file__).parent; RAILS=(1,5,7,11)
def root(B,k):
    l,h=0,1<<((B.bit_length()+k-1)//k)
    while l<h:
        m=(l+h+1)//2
        if m**k<=B:l=m
        else:h=m-1
    assert l**k<=B<(l+1)**k
    return l
def profile(es):return '+'.join(map(str,sorted(es)))
def runs(word):
    es=[];last=None
    for p in word:
        if p==last:es[-1]+=1
        else:es.append(1);last=p
    return es
def write(name,rows):
    with (ROOT/name).open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
def load(name):return list(csv.DictReader((ROOT/name).open()))
class Grid:
    def __init__(self,B,kmax):
        self.B=B;self.P=seed(math.isqrt(B)+1);self.p=np.array(self.P,dtype=np.int64)
        U=max(30000,B//max(5,root(B,kmax)+1));self.bits=native_bits(U,seed(math.isqrt(U)+1) if U>B else self.P)
        assert np.array_equal(self.bits,independent_sieve(U));self.qmax=U
        ps=np.flatnonzero(self.bits);self.qr={r:ps[ps%12==r] for r in RAILS};self.cache={};self.stats=Counter()
    def count(self,lo,hi,r):
        out=np.zeros(len(lo),np.int64)
        for a in RAILS:
            ok=r==a;u=self.qr[a];out[ok]=np.maximum(0,np.searchsorted(u,hi[ok],side='right')-np.searchsorted(u,lo[ok]))
        return out
    def words(self,z,j):
        if (z,j) in self.cache:return self.cache[z,j]
        P=[p for p in self.P if p>z and p>=5];g=defaultdict(list)
        def rec(m,i,word):
            remaining=j-len(word)
            if remaining==1:
                es=runs(word);g[profile(es+[1]),profile(es[:-1]+[es[-1]+1])].append((m,word[-1]));return
            for t in range(i,len(P)):
                p=P[t]
                if m*p**remaining>self.B:break
                rec(m*p,t,word+(p,))
        rec(1,0,());out={}
        for key,v in g.items():
            a=np.array(v,np.int64);m=a[:,0];p=a[:,1];inv=np.array([pow(int(x%12),-1,12) for x in m],np.int64);out[key]=(m,p,inv)
        self.cache[z,j]=out;self.stats['prefix_words']+=sum(len(v[0]) for v in out.values());return out
    def rank_count(self,l,h,r,k):
        z=root(self.B,k);assert max(z+1,5)**k>self.B;out=Counter()
        for j in range(2,k):
            for (s,e),(m,p,inv) in self.words(z,j).items():
                lo=np.maximum(p+1,(l+m-1)//m);hi=h//m
                out[s]+=int(self.count(lo,hi,(r*inv)%12).sum());v=m*p
                out[e]+=int(np.count_nonzero((v>=l)&(v<=h)&(v%12==r)));self.stats['prefix_queries']+=len(m)
        return +out
    def cell(self,block,r,width,k):
        l=block*width+r;h=min((block+1)*width-1,self.B);h-=(h-r)%12
        x=np.arange(l,h+1,12,dtype=np.int64);z=root(self.B,k);assert len(x)>0 and l>z
        p=self.p[(self.p>=5)&(self.p<=z)]
        clear=x[~np.any((x[None,:]%p[:,None]==0)&(x[None,:]>=p[:,None]**2),axis=0)]
        prof=self.rank_count(l,h,r,k);c=sum(prof.values());K=sum(v for s,v in prof.items() if set(s.split('+'))=={'1'});assert c<=len(clear)
        return x,clear,c,K,c-K,prof
    def ladder(self,block,r,width,thresholds):
        x,S,c,K,N,pr=self.cell(block,r,width,3);p=self.p[(self.p>=5)&(self.p**2<=int(x[-1]))]
        S=S[~np.any(S[None,:]%(p[:,None]**2)==0,axis=0)];c=K;out={thresholds[0]:(S,c)};old=thresholds[0]
        for t in thresholds[1:]:
            p=self.p[(self.p>old)&(self.p<=t)];bad=np.any((S[None,:]%p[:,None]==0)&(S[None,:]>=p[:,None]**2),axis=0)
            c-=int(bad.sum());S=S[~bad];assert 0<=c<=len(S);out[t]=(S,c);old=t
        return out

def main():
    start=time.monotonic();B=math.factorial(12)+6*720+1440;G=Grid(B,5);audit=Counter();rows=[];tout=[];full=[]
    rec=[r for r in load('coarseness_receipts.csv') if r['case']=='width1440_novel_growth'];print('coarse receipts',len(rec),flush=True)
    def receipt(g,domain,block,rail,w,k,actual=None):
        x,S,c,K,N,pr=g.cell(block,rail,w,k);n=len(S)-c
        rows.append(dict(domain=domain,block=block,rail=rail,width=w,k=k,z=root(g.B,k),clear=len(S),late=c,late_K=K,late_N=N,prime_count=n,profiles=';'.join(f'{s}:{v}' for s,v in sorted(pr.items()))))
        if actual is not None:
            z=root(g.B,k);assert pr==Counter(profile([e for _,e in fs]) for fs in actual if fs[0][0]>z and sum(e for _,e in fs)>=2);assert n==sum(len(fs)==1 and fs[0][1]==1 for fs in actual);audit['independent_rank_receipts']+=1
        return n
    for r in rec:
        b=int(r['block']);a=int(r['rail']);assert all(receipt(G,'12fact_coarse',b,a,1440,k)==int(r['prime_count']) for k in (3,4,5))
    print('rank receipts complete',G.stats,flush=True)
    z=root(B,3);th=[z,2*z,4*z,8*z,16*z];assert th[-1]<math.isqrt(B);cells={}
    for r in rec:
        key=(int(r['block']),int(r['rail']));lad=G.ladder(*key,1440,th);assert lad[z][1]==int(r['late']);assert set(lad[z][0])==set(map(int,filter(None,r['clear_addresses'].split(';'))));cells[key]=(int(r['first_E']),lad)
    targets=[r for r in load('coarseness_targets.csv') if r['case']=='width1440_novel_growth']
    for r in targets:
        E,L,U=int(r['E']),int(r['L']),int(r['U']);D=np.flatnonzero(G.bits[L:U])+L;D=D[np.isin(D%12,[a for a,b in lanes(E%12)])];T=set(map(int,E-D));floors=[];offcounts=[]
        assert np.all((D>=int(r['Delta']))&(D+int(r['Delta'])<int(r['W']))&(D<=E//2))
        for i,t in enumerate(th):
            f=off=0
            for key,(first,lad) in cells.items():
                if first>E:continue
                S,c=lad[t];n=sum(int(x) in T for x in S);f+=max(0,n-c)
                if i:
                    S0,c0=lad[th[i-1]];n0=sum(int(x) in T for x in S0);refund=c0-c;on=n0-n;assert 0<=on<=refund
                    assert max(0,n-c)-max(0,n0-c0)==max(0,refund-on-max(0,c0-n0));off+=refund-on;audit['refund_identities']+=1
            assert not floors or f>=floors[-1];floors.append(f);offcounts.append(off)
        assert floors[0]==int(r['floor']),(E,floors,r['floor']);assert floors[-1]<=int(r['actual'])
        tout.append(dict(E=E,frame=r['frame'],family=r['family'],actual=r['actual'],**{f'floor_{t}':f for t,f in zip(th,floors)},**{f'off_refund_{t}':f for t,f in zip(th,offcounts)},first_positive=next((t for t,f in zip(th,floors) if f),0)))
    print('refund results',[(t,sum(r[f'floor_{t}']>0 for r in tout)) for t in th],flush=True)
    for r in rec:
        b=int(r['block']);a=int(r['rail']);l=b*1440+a;h=min((b+1)*1440-1,B);h-=(h-a)%12;actual=[(x,independent(x)) for x in range(l,h+1,12)]
        for k in (3,4,5):
            zz=root(B,k);_,S,_,_,_,p=G.cell(b,a,1440,k);assert p==Counter(profile([e for _,e in fs]) for x,fs in actual if fs[0][0]>zz and sum(e for _,e in fs)>=2);assert len(S)-sum(p.values())==sum(len(fs)==1 and fs[0][1]==1 for _,fs in actual);audit['independent_rank_receipts']+=1
        for x,fs in actual:
            R,S,C,D,T=regs(fs);assert R*S*S*C**3==D*T*T==x
            full.append(dict(x=x,rail=a,source=';'.join(f'{p}^{e}' for p,e in fs),Omega=sum(e for _,e in fs),omega=len(fs),R=R,S=S,C=C,D=D,T=T,LPF=fs[0][0],GPF=fs[-1][0],chi4=1 if x%4==1 else -1))
    for B0,kmax,blocks in [(10080,6,[20,30,40,60,82]),(25401600,6,[211570,211600,211660])]:
        g=Grid(B0,kmax)
        for b in blocks:
            for a in RAILS:
                actual=[independent(x) for x in range(b*120+a,min((b+1)*120,B0+1),12)]
                for k in range(2,kmax+1):receipt(g,f'B{B0}',b,a,120,k,actual)
        print('lower control',B0,g.stats,flush=True)
    P=seed(5040);n=native(2,10081,5040,P);n2=native(2,10081,40320,P);assert n['support']==n2['support']
    for b,fs in zip(n['x'],n['support']):
        b=int(b);assert fs==independent(b);assert fs[0][0]**sum(e for _,e in fs)<=b
        for p,e in fs:
            assert p<=root(b,e) and b%p**e==0 and b%p**(e+1)!=0
            for A in (1,24,120,720,5040,40320):
                t,r=divmod(b,A);assert r%p**e==(-t*A)%p**e and r%(p**(e+1))!=(-t*A)%(p**(e+1));audit['all_depth_phase_checks']+=1
        audit['full_grid_rows']+=1
    write('rank_receipts.csv',rows);write('refund_targets.csv',tout);write('rsc_audit.csv',full)
    agg=[]
    for t in th:
        for e in ('ALL','E00','E02','E04','E06','E08','E10'):
            rr=[r for r in tout if e=='ALL' or r['family']==e];agg.append(dict(cut=t,family=e,targets=len(rr),certified=sum(r[f'floor_{t}']>0 for r in rr),holes=sum(r[f'floor_{t}']==0 for r in rr),min_floor=min(r[f'floor_{t}'] for r in rr),excess=sum(excess(np.array([r[f'floor_{t}']>0 for r in rr if int(r['frame'])==f])) for f in range(6))))
    write('refund_summary.csv',agg);(ROOT/'audit.json').write_text(json.dumps(dict(audit=audit,grid=G.stats,thresholds=th,B=B,seconds=time.monotonic()-start,rank_receipts=len(rows),coarse_targets=len(tout),physical_rsc_rows=len(full)),indent=2));print('DONE',audit,flush=True)
if __name__=='__main__':main()
