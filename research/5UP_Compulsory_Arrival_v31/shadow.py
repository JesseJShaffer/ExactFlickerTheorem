#!/usr/bin/env python3
"""v30: disjoint squarefree cofactor and canonical Newton shadow generation.
Native complete alphabet; arithmetic rays and unique cofactor labels. Independent
segmented SPF-style factor audit follows construction. No partial PA bitmap.
"""
import math,csv,json,gzip,time
from pathlib import Path
from collections import Counter,defaultdict
from functools import lru_cache
import numpy as np
from fractional import seed,promote,pulse,ceildiv
ROOT=Path(__file__).parent

class Compiler:
    def __init__(self,A,P):self.A=A;self.P=tuple(P)
    @lru_cache(maxsize=250000)
    def support(self,x):
        assert 1<=x<self.A**2
        c=x;out=[]
        for p in self.P:
            if p*p>c:break
            if pulse(c,p):
                e=0
                while pulse(c,p):c//=p;e+=1
                out.append((p,e))
        if c>1:out.append((c,1))
        return tuple(out)
    def sqfree(self,x):return all(e==1 for p,e in self.support(x))
    def compile(self,L,U):
        assert 1<=L<U<=self.A**2
        # C: squarefree proper composites. Unique p=LPF, c=x/p is squarefree
        # and every prime in c > p. N: T>=2, D squarefree, x=D*T*T.
        out={};candidates=Counter()
        for p in self.P:
            if p*p>=U:break
            for c in range(max(p+1,ceildiv(L,p)),(U-1)//p+1):
                candidates['C_cofactor']+=1
                fs=self.support(c)
                if fs and fs[0][0]>p and all(e==1 for q,e in fs):
                    x=p*c;assert x not in out;out[x]=('C',p,c,((p,1),)+fs)
        for T in range(2,math.isqrt(U-1)+1):
            q=T*T
            for D in range(max(1,ceildiv(L,q)),(U-1)//q+1):
                candidates['N_cofactor']+=1
                fs=self.support(D)
                if any(e>1 for p,e in fs):continue
                x=D*q;assert x not in out
                ex=Counter(dict(fs));ex.update({p:2*e for p,e in self.support(T)})
                out[x]=('N',T,D,tuple(sorted(ex.items())))
        return out,candidates

def registers(fs):
    R=S=C=D=T=1;k=j0=ell=sh=B=0;omega=len(fs);Omega=0
    for p,e in fs:
        rho=int(e==1);cb=int(e>=3 and e%2==1);sq=e//2-cb;ss=int(sq>0)*cb
        R*=p**rho;S*=p**sq;C*=p**cb;D*=p**(e%2);T*=p**(e//2)
        k+=rho;j0+=int(sq>0)-ss;ell+=cb;sh+=ss;B+=sq;Omega+=e
    x=R*S*S*C**3;assert x==D*T*T
    return (R,S,C,D,T,k,j0,ell,sh,B,omega,Omega,k+B+2*ell,k+ell+int(B+ell>0))

def independent(L,U,P):
    # conventional segmented factor stripping; not used to generate either contributor
    rem=np.arange(L,U,dtype=np.int64);fs=[[] for _ in rem]
    for p in P:
        if p*p>=U:break
        for x in range(ceildiv(L,p)*p,U,p):
            i=x-L;e=0
            while rem[i]%p==0:rem[i]//=p;e+=1
            if e:fs[i].append((p,e))
    for i,r in enumerate(rem):
        if r>1:fs[i].append((int(r),1))
    return [tuple(f) for f in fs]

def save(name,rows):
    if not rows:return
    op=gzip.open if name.endswith('.gz') else open
    with op(ROOT/name,'wt',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)

def packed(arr):
    return int.from_bytes(np.packbits(arr,bitorder='little').tobytes(),'little')

def parent_checks(A,comp,L,U,labels,fs):
    counts=Counter();examples=[]
    # Every integer x >=2 in these finite clips: all admissible q and q²
    # from fixed representative source set. Full depth/RSC and PA zero monotonicity.
    for x in range(max(2,L),U):
        old=fs[x-L];r=registers(old);D,T=r[3:5];old_lp=old[0][0]
        for q in (2,3,5,7,11,13,17,19):
            for step in (1,2):
                y=x*q**step
                if y>=A*A:continue
                new=comp.support(y);pred=Counter(dict(old));pred[q]+=step
                assert new==tuple(sorted(pred.items()));s=registers(new)
                if step==2:
                    assert s[3:5]==(D,q*T);assert s[12]==r[12]+1 and s[13]==r[13]+int(T==1)
                    if q>=5:assert y%12==x%12 and y//12==q*q*(x//12)+(q*q-1)*(x%12)//12
                elif D%q:
                    assert s[3:5]==(D*q,T);assert s[12]==r[12]+1 and s[13]==r[13]+1
                else:
                    assert s[3:5]==(D//q,T*q);assert s[12]==r[12] and s[13]==r[13]-1+int(T==1)
                assert new[0][0]==min(old_lp,q)
                assert s[11]>=2 # multiplication of any x>=2 by a prime cannot be PA
                oldkind=labels[x-L];newkind='C' if s[4]==1 else 'N'
                counts[f'{oldkind}_to_{newkind}_q{step}']+=1
                # Guarded all-strike activation: old support persists, but a previously
                # inactive large GPF can now become square-onset active.
                before={p for p,e in old if p*p<=x};after={p for p,e in new if p*p<=y}
                activated={p for p,e in old if x<p*p<=y}
                extra={q} if q not in dict(old) and q*q<=y else set()
                assert before<=after and after-before==activated|extra
                counts['old_inactive_sources_activated']+=len(activated)
                counts['new_active_sources']+=len(extra)
                # Two operations commute on actual address and complete exponents,
                # not just on projected pseudo ranks.
                if step==2 and x*5*q*q<A*A:
                    z=comp.support(y*5);a=Counter(dict(comp.support(x*5)));a[q]+=2
                    assert z==tuple(sorted(a.items()));counts['commuting_attachments']+=1
                # Reflected affine shadow orbit, including p==q degeneracy.
                E=2*U
                for ell in (5,7,11):
                    assert (E-y)%ell==(q**step*(E-x)+(1-q**step)*E)%ell
                counts['phase_checks']+=3
                counts['transitions']+=1
    return counts

def main():
    P7=seed(5039);P8=promote(7,P7);P9=promote(8,P8);P={7:P7,8:P8,9:P9}
    # Independent alphabet audit (ordinary sieve is audit only).
    for N,ps in P.items():
        b=np.ones(math.factorial(N),bool);b[:2]=False
        for p in range(2,math.isqrt(len(b)-1)+1):
            if b[p]:b[p*p::p]=False
        assert ps==list(map(int,np.flatnonzero(b)))
    comps={N:Compiler(math.factorial(N),ps) for N,ps in P.items()}
    cfg=[('full_reference',7,3,10081,3,10081),*[(f'mid_{H}',7,(H+3)//4,3*H//4+1,(H+3)//4,3*H//4+1) for H in (120,720,5040,5760,6480,7920)],*[(f'ext_{H}_{d}',7,d,720-d,H-720+3,H) for H,d in ((25316040,120),(25316040,60),(25316040,30),(25316100,120))]]
    led=[];grids={};data=[];counters=Counter();regdata=[];alladdr=0
    # 7! -> 8! same-address transport, then new square-horizon clip and 8! -> 9!.
    extra=[('old7',7,5040**2-720,5040**2),('replayed8',8,5040**2-720,5040**2),('new8',8,5040**2,5040**2+720),('old8',8,40320**2-720,40320**2),('replayed9',9,40320**2-720,40320**2),('new9',9,40320**2,40320**2+720)]
    clips=[(n+':L',N,L,U) for n,N,L,U,l,u in cfg]+[(n+':U',N,l,u) for n,N,L,U,l,u in cfg]+extra
    for name,N,L,U in clips:
        comp=comps[N];out,work=comp.compile(L,U);fs=independent(L,U,P[N]);kinds=[];vals=[];cc=Counter();owner=Counter()
        for i,f in enumerate(fs):
            x=L+i;r=registers(f);assert r[0]*r[1]**2*r[2]**3==x
            kind='U' if x==1 else 'P' if r[11]==1 else 'C' if r[4]==1 else 'N';kinds.append(kind)
            if kind in ('C','N'):
                z=out[x];assert z[0]==kind and z[3]==f
                if kind=='C':assert z[1]==f[0][0] and z[1]*z[2]==x
                else:assert z[1]==r[4] and z[2]==r[3] and z[1]**2*z[2]==x
                owner[(kind,f[0][0])]+=1
            else:assert x not in out
            # Compare generator with exact PA projected from square-onset source list.
            hits=[p for p,e in f if p*p<=x];assert (x>=2 and not hits)==(kind=='P')
            if kind in ('C','N'):assert min(hits)==f[0][0]
            if kind=='N':
                p=next(p for p,e in f if e>=2);y=x//(p*p);fr=comp.support(y);ry=registers(fr)
                assert ry[3]==r[3] and ry[4]*p==r[4] and all(e<2 or q>=p for q,e in fr)
                # canonical Newton parent: peel least repeated factor; inverse
                # requires p <= min repeated factor in parent (if any).
                assert (x>=2 and kind!='P') and p*p*y==x
            cc[kind]+=1;cc[f'{kind}_R{x%12}']+=1
            regdata.append(dict(clip=name,N=N,x=x,wave=x//comp.A,cell=x//12,rail=x%12,kind=kind,LPF=f[0][0] if f else 0,GPF=f[-1][0] if f else 0,support=';'.join(f'{p}^{e}' for p,e in f),**dict(zip(('R','S','C','D','T','k','j0','ell','shared','B','omega','Omega','rankA','rankB'),r))))
        assert len(out)==cc['C']+cc['N'] and sum(cc[k] for k in 'UPCN')==U-L
        arr=np.array([out[x][0] if x in out else ('U' if x==1 else 'P') for x in range(L,U)]);assert arr.tolist()==kinds;grids[name]=(L,U,arr,fs);alladdr+=U-L
        data.append(dict(clip=name,N=N,L=L,U=U,addresses=U-L,PA=cc['P'],squarefree_composite=cc['C'],powered_composite=cc['N'],C_candidates=work['C_cofactor'],N_candidates=work['N_cofactor'],**{f'{k}_R{r}':cc[f'{k}_R{r}'] for k in 'PCN' for r in (1,5,7,11)}))
        for (kind,p),n in sorted(owner.items()):led.append(dict(clip=name,N=N,kind=kind,p=p,count=n))
        print(name,U-L,cc['P'],cc['C'],cc['N'],flush=True)
    for name,N,L,U in [clips[0],*extra]:
        l,u,arr,fs=grids[name];counters.update(parent_checks(math.factorial(N),comps[N],l,u,arr,fs))
    for a,b in [('old7','replayed8'),('old8','replayed9')]:
        l,u,x,f=grids[a];ll,uu,y,g=grids[b];assert (l,u)==(ll,uu) and np.array_equal(x,y) and f==g;counters['promotion_replay_addresses']+=u-l
    # Reconstruct all old target counts, preserve six OMC cardinalities, and
    # track exact 3x3 P/C/N pair ledger + powered vs combinatorial upper misses.
    target=[];tot=defaultdict(Counter);old=list(csv.DictReader((ROOT/'v29_targets.csv').open()))
    for rr in old:
        name=rr['case'];E=int(rr['E']);al,ah,F,_=grids[name+':L'];bl,bh,G,_=grids[name+':U']
        lo=max(al,E-bh+1,3);hi=min(ah,E-bl+1,E//2+1);a=np.arange(lo+(lo%2==0),hi,2,dtype=np.int64);b=E-a
        l=F[a-al];r=G[b-bl];c={x+y:int(np.sum((l==x)&(r==y))) for x in 'PCN' for y in 'PCN'}
        n=len(a);pl=sum(c['P'+y] for y in 'PCN');pu=sum(c[x+'P'] for x in 'PCN');W=c['PP'];miss=c['PC']+c['PN'];cc=sum(c[x+y] for x in 'CN' for y in 'CN');assert sum(c.values())==n and W==int(rr['W']) and W==pl+pu-n+cc and pl==W+miss
        z=dict(case=name,E=E,family=rr['family'],slots=n,P_low=pl,P_up=pu,miss=miss,CC=cc,W=W,**{'pair_'+k:v for k,v in c.items()});target.append(z);tot[(name,rr['family'])].update({**{'pair_'+k:v for k,v in c.items()},'targets':1,'slots':n,'P_low':pl,'P_up':pu,'miss':miss,'CC':cc,'W':W})
    summ=[dict(case=n,family=f,**c) for (n,f),c in sorted(tot.items())]
    save('clips.csv',data);save('owner_ledger.csv',led);save('species_ledger.csv',summ);save('target_ledger.csv.gz',target);save('rsc_grid.csv.gz',regdata)
    receipt=dict(addresses=alladdr,clips=len(clips),target_checks=len(target),**counters);(ROOT/'audit.json').write_text(json.dumps(receipt,indent=2)+'\n');print(receipt,flush=True)
if __name__=='__main__':main()
