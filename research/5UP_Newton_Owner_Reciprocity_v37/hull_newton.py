#!/usr/bin/env python3
"""Coarse owner and Pseudo Species capacities: no upper product placement masks.
Independent D*T^2 Newton root count, and low-scale all-exponent controls."""
from v37 import *

def load(name):return list(csv.DictReader((ROOT/name).open()))

def hull_receipt(G,l,h,r,k):
    x,S=G.clear(l,h,r,k);counts=Counter();hulls={};stats=Counter()
    for m,last,first,es,word in G.prefixes(k):
        e=es[-1];lo=max(last+1,root((l+m-1)//m-1,e)+1);hi=root(h//m,e)
        if hi<lo:continue
        u=r*pow(m%12,-1,12)%12;rails=RAILS if e%2==0 and u==1 else () if e%2==0 else (u,)
        pa,pb=ranks(es);prof='+'.join(map(str,es))
        for gb in range(band(lo),band(hi)+1):
            L=max(lo,1<<gb);H=min(hi,(1<<(gb+1))-1)
            for qr in rails:
                qlo=L+(qr-L)%12;qhi=H-(H-qr)%12
                if qlo>qhi:continue
                bands=tuple(map(band,word))+(gb,);db=[b for b,v in zip(bands,es) if v%2];tb=[b for b,v in zip(bands,es) if v>=2]
                key=(prof,pa,pb,band(first) if first else gb,gb,min(db,default=-1),max(db,default=-1),min(tb,default=-1),max(tb,default=-1))
                arr=G.qrail_list[qr];c=bisect.bisect_right(arr,H)-bisect.bisect_left(arr,L)
                if c:counts[key]+=c
                # Only two clipped endpoints, not q-by-q products or bits.
                Lb,Hb=m*qlo**e,m*qhi**e
                if key in hulls:Lb,Hb=min(Lb,hulls[key][0]),max(Hb,hulls[key][1])
                hulls[key]=Lb,Hb;stats['hull_intervals']+=1
    return set(map(int,S)),counts,hulls,stats

def floor_hull(rec,T):
    S,c,H,_=rec;T=S&T;n=len(T);best=sum(c.values());out=[max(0,n-best)]
    for i in range(5):
        g={}
        for key,v in c.items():
            p,ra,rb,l,gp,dl,dg,tl,tg=key
            k=[('N' if any(int(e)>1 for e in p.split('+')) else 'K'),(p,ra,rb),(p,ra,rb,l),(p,ra,rb,l,gp),key][i]
            lo,hi=H[key]
            if k in g:
                v0,l0,h0=g[k];v+=v0;lo=min(lo,l0);hi=max(hi,h0)
            g[k]=v,lo,hi
        cap=sum(min(c,sum(l<=b<=h for b in T)) for c,l,h in g.values());best=min(best,cap);out.append(max(0,n-best))
    return out

def smaller_support(U,P):
    # Native depth pulses from complete small alphabet; use integer quotient
    # division and final residual, no upper sample factorization.
    x=np.arange(1,U+1,dtype=np.int64);rem=x.copy();omega=np.zeros(U+1,np.int16);Omega=omega.copy();squarefree=np.ones(U+1,bool);lpf=np.zeros(U+1,np.int64);gpf=lpf.copy()
    for p in P:
        if p*p>U:break
        indices=np.arange(p,U+1,p,dtype=np.int64);lpf[indices[lpf[indices]==0]]=p;gpf[indices]=p;omega[indices]+=1
        power=p
        while power<=U:
            ix=np.arange(power,U+1,power,dtype=np.int64);Omega[ix]+=1;rem[ix-1]//=p
            if power==p*p:squarefree[ix]=False
            power*=p
    ix=np.flatnonzero(rem>1)+1;v=rem[ix-1];lpf[ix[lpf[ix]==0]]=v[lpf[ix]==0];gpf[ix]=v;omega[ix]+=1;Omega[ix]+=1
    return lpf,gpf,omega,Omega,squarefree

class Newton:
    def __init__(self,B,z):
        self.B=B;self.z=max(4,z);P=seed(math.isqrt(B)+1);p0=next(p for p in P if p>self.z) if any(p>self.z for p in P) else self.z+1
        U=max(math.isqrt(B),B//p0**2);self.l,self.g,self.w,self.O,self.sf=smaller_support(U,P)
        vals=np.arange(U+1);valid=(vals==1)|(self.l>self.z);valid &=np.isin(vals%12,RAILS)
        d=vals[valid&self.sf];self.D={(int(j),r):d[(self.w[d]==j)&(d%12==r)].tolist() for j in np.unique(self.w[d]) for r in RAILS}
        self.T=vals[(vals>1)&(vals<=math.isqrt(B))&valid];self.stats=Counter()
    def count(self,l,h,r,k):
        cnt=Counter();physical=Counter();n=0
        for T in map(int,self.T):
            t=int(self.O[T]);lim=k-1-2*t
            if lim<0:continue
            lo=(l+T*T-1)//(T*T);hi=h//(T*T)
            if lo>hi:continue
            q,g=int(self.l[T]),int(self.g[T]);assert q**t<=T and q**(t-1)*g<=T
            for d in range(lim+1):
                arr=self.D.get((d,r),[]);a=bisect.bisect_left(arr,lo);b=bisect.bisect_right(arr,hi);c=b-a
                if not c:continue
                cnt[d+t,d+1]+=c;n+=c
                # Owner census of smaller D/T objects only, no upper prime test.
                for D in arr[a:b]:
                    p,f=int(self.l[D]),int(self.g[D]);P=min([x for x in (p,q) if x]);G=max(f,g);assert D*T*T<=self.B
                    if d:assert p**(d-1)*f<=D
                    physical[(d+t,d+1,band(P),band(G),band(p) if p else -1,band(f) if f else -1,band(q),band(g))]+=1
                self.stats['nonzero_intervals']+=1
        return n,cnt,physical

def main():
    start=time.monotonic();H=math.factorial(12);B=H+6*720+1440;G=Grid(B,5);keys={};stats=Counter();rows=[];summary=[];nr=[]
    for row in load('receipts.csv'):
        key=int(row['block']),int(row['rail']);k=int(row['k']);l=key[0]*1440;h=min((key[0]+1)*1440-1,B);rec=hull_receipt(G,l,h,key[1],k);assert len(rec[0])-sum(rec[1].values())==int(row['PA']);keys.setdefault(key,dict(first=int(row['first_E'])))[k]=rec;stats.update(rec[3])
    for t in load('targets.csv'):
        E=int(t['E']);U=int(t['U']);A=np.flatnonzero(G.bits[720:U])+720;D=A[np.isin(A%12,RAILS)&np.isin((E-A)%12,RAILS)];T=groups(E,D,1440);out=dict(E=E,frame=t['frame'],family=t['family'],W=int(t['W']))
        for k in (3,4,5):
            f=np.zeros(6,np.int64)
            for key,bs in T.items():
                if key in keys and keys[key]['first']<=E:f+=floor_hull(keys[key][k],bs)
            assert f[-1]<=int(t[f'k{k}_pseudo']);assert f[-1]<=out['W'];stats['hull_target_checks']+=1
            for label,v in zip(('cell','KN','profile','LPF','dual','pseudo'),f):out[f'k{k}_{label}']=int(v)
        rows.append(out)
    for k in (3,4,5):
        for m in ('cell','KN','profile','LPF','dual','pseudo'):
            for family in ('ALL','E00','E02','E04','E06','E08','E10'):
                rr=[r for r in rows if family=='ALL' or r['family']==family];v=[r[f'k{k}_{m}'] for r in rr];summary.append(dict(k=k,head=root(B,k),method=m,family=family,targets=len(rr),certified=sum(x>0 for x in v),min_floor=min(v),sum_floor=sum(v),excess=sum(energy([r[f'k{k}_{m}']>0 for r in rr if int(r['frame'])==f]) for f in range(6))))
    # Independently count Newtonian species using D*T^2 and Pseudo ranks.
    def test(B,G,clips,ks,domain):
        for k in ks:
            z=root(B,k);N=Newton(B,z)
            for l,h,r in clips:
                rec=G.receipt(l,h,r,k);total,counts,owners=N.count(l,h,r,k);assert total==rec['N'];truth=Counter();tru=Counter()
                for (p,ra,rb,lp,gp,dl,dg,tl,tg),c in rec['counts'].items():
                    if tl>=0:truth[ra,rb]+=c;tru[ra,rb,lp,gp,dl,dg,tl,tg]+=c
                assert counts==truth and owners==tru
                # independent upper factorization only after both producers
                audit_receipt(G,rec);stats['Newton_receipts']+=1
                nr.append(dict(domain=domain,k=k,head=z,L=l,H=h,rail=r,PA=rec['prime_count'],K=rec['K'],N=total,profiles=';'.join(f'{a},{b}:{c}' for (a,b),c in sorted(counts.items())),root_owner_buckets=len(owners)))
            stats.update(N.stats)
    clips=[(b*1440,min((b+1)*1440-1,B),r) for b,r in keys];test(B,G,clips,(3,4,5),'12fact')
    # Wider powered controls: all possible unit-rail factor multiplicities up to 5^k > B.
    B0=50000;g=Grid(B0,7);clips=[(l,l+719,r) for l in (720,5040,14400,24480,48960) for r in RAILS];test(B0,g,clips,range(2,8),'Newton_control')
    write('hull_targets.csv',rows);write('hull_summary.csv',summary);write('newton_root_receipts.csv',nr)
    (ROOT/'hull_audit.json').write_text(json.dumps(dict(stats=stats,seconds=time.monotonic()-start),indent=2));print(stats,flush=True)
if __name__=='__main__':main()
