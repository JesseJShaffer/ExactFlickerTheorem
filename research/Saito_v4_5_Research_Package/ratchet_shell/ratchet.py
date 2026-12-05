"""Consecutive-shell pronic and Fourier-energy transfer, with an optional C++ accelerator."""
import subprocess,shutil,tempfile
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from incidence import (log_table,PREC,primes_to,eighth,ceil)
S=10**9
HERE=Path(__file__).resolve().parent

def table():
    return [(a*S//PREC,ceil(b*S,PREC)) for a,b in map(log_table,range(1025))]

def packets(anchor,exe):
    start,last=anchor-50,anchor+49
    tb=table()
    if exe and last**2+2*last<2**52 and 2*last*(2*last.bit_length()+2)*S<2**62:
        msg='\n'.join(f'{a} {b}' for a,b in tb)+f'\n{start} {last}\n'
        msg+='\n'.join(str(eighth(n**9)) for n in range(start,last+1))
        rows=subprocess.check_output([exe],input=msg,text=True).splitlines()
        assert len(rows)==100
        for n,s in enumerate(rows,start):
            vals=list(map(int,s.split()));assert vals[0]==n and len(vals)==151
            it=iter(vals[1:]);a=[[[[next(it),next(it)] for _ in range(6)] for _ in range(4)] for _ in range(3)]
            yield n,a,[[next(it),next(it)] for _ in range(3)]
        return
    ps=primes_to(last)
    for n in range(start,last+1):
        L=n*n; first=L+1; rem=list(range(first,L+2*n+1))
        for p in ps:
            if p*p>L+2*n:break
            for i in range((-first)%p,len(rem),p):
                while rem[i]%p==0:rem[i]//=p
        cut=eighth(n**9)
        a=[[[[0,0] for _ in range(6)] for _ in range(4)] for _ in range(3)]
        theta=[[0,0] for _ in range(3)]
        for i,q in enumerate(rem):
            if q<=cut: continue
            m=first+i;j=m//q;half=0 if m<L+n else 1 if m==L+n else 2
            v=theta[half] if j==1 else a[half][(j>6)+(j>30)+(j>210)][j%6]
            e=q.bit_length()-1;unit=1<<e;mant,r=divmod(q*1024,unit);den=mant*unit
            v[0]+=e*tb[1024][0]+tb[mant-1024][0]+(r*S//den)*2047//2048
            v[1]+=e*tb[1024][1]+tb[mant-1024][1]+ceil(r*S,den)
        yield n,a,theta

def analyze(anchor,exe,tower):
    add,sc,sq=tower.add,tower.scale,tower.square
    jump=[-tower.modes(6,i) for i in range(6)]
    def dot(h):return add(*(sc(v,b) for v,b in zip(jump,h)))
    def loss(old,new):
        diff=[add(x,sc(-1,y)) for x,y in zip(new,old)]
        E=(0,0)
        for d,w in ((1,1),(2,-2),(3,-3),(6,6)):
            E=add(E,sc(w,add(*(sq(add(*diff[r::d])) for r in range(d)))))
        u=2*max(0,E[1]); k=isqrt(u)
        return k+int(k*k<u)
    def stat(u,v):
        m=len(u);au=sc(F(1,m),add(*u));av=sc(F(1,m),add(*v))
        diffs=[(add(x,sc(-1,au)),add(y,sc(-1,av))) for x,y in zip(u,v)]
        vx=sc(F(1,m),add(*(sq(x) for x,y in diffs)));vy=sc(F(1,m),add(*(sq(y) for x,y in diffs)))
        cv=sc(F(1,m),add(*((min(a*b for a in x for b in y),max(a*b for a in x for b in y)) for x,y in diffs)))
        def root(f):
            z=f*10**18
            return isqrt(z.numerator//z.denominator)
        corr=[F(c*10**9,k) for c in cv for k in (root(vx[0]*vy[0]),root(vx[1]*vy[1])+1)]
        return dict(variance=tower.scaled(vx,1),lag_covariance=tower.scaled(cv,1),lag_correlation=tower.scaled((min(corr),max(corr)),1))
    plain=[]; hists=[]
    for n,parts,theta in packets(anchor,exe):
        # n(n+1) has no prime factor exceeding n+1. q>n^beta>n+1.
        assert all(sum(v)==0 for ring in parts[1] for v in ring) and theta[1]==[0,0]
        half=[dot([add(*(ring[r] for ring in h)) for r in range(6)]) for h in parts]
        h=[[[sum(parts[i][k][r][side] for i in range(3)) for side in (0,1)] for r in range(6)] for k in range(4)]
        hists.append(h)
        plain.append(dict(N=n,raw=add(*half),pronic_parts=[tower.scaled(b,n*S) for b in half],
                          theta_parts=[tower.scaled(b,n*S) for b in theta]))
    normalized=[sc(F(1,item['N']*S),item['raw']) for item in plain]
    inc=[sc(F(1,plain[i]['N']*S),add(plain[i+1]['raw'],sc(-1,plain[i]['raw']))) for i in range(99)]
    stats=stat(normalized[:-1],normalized[1:])
    stats['cold_rms']=tower.rms(normalized,1); stats['step_rms']=tower.rms(inc,1)
    stats['step_variance']=stat(inc,inc)['variance']
    sched={}
    for g,k in enumerate((6,30,210)):
        heads=[];tails=[]
        for h in hists:
            heads.append(dot([add(*(item[r] for item in h[:g+1])) for r in range(6)]))
            tails.append([add(*(item[r] for item in h[g+1:])) for r in range(6)])
        chain=[0]*100
        for i in range(51,100):chain[i]=chain[i-1]+loss(tails[i-1],tails[i])
        for i in range(49,-1,-1):chain[i]=chain[i+1]+loss(tails[i+1],tails[i])
        floors=[];direct=[];transfer=[]
        for i,item in enumerate(plain):
            b=plain[50]['raw'][0]+heads[i][0]-heads[50][1]
            floors.append((b-chain[i])*10**6//(S*item['N']))
            tail_radius=loss(tails[50],tails[i])
            direct.append((b-tail_radius)*10**6//(S*item['N']))
            # Expose the signed head change and phase-invariant loss without any anchor B6 value.
            transfer.append((heads[i][0]-heads[50][1]-tail_radius)*10**6//(S*item['N']))
        def contiguous(a):
            low=high=50
            while low and a[low-1]>0:low-=1
            while high<99 and a[high+1]>0:high+=1
            return [plain[low]['N'],plain[high]['N']]
        sched[k]=dict(chained_floor=floors,anchor_radial_floor=direct,anchor_free_transfer_floor=transfer,chain_positive_window=contiguous(floors),
                      radial_positive_window=contiguous(direct),min_radial=min(direct),min_chained=min(floors))
    for p in plain:p['raw']=tower.scaled(p['raw'],p['N']*S)
    return dict(anchor=anchor,rows=plain,steps=stats,cutoff_results=sched)
def all_ladders(tower):
    # Compiler availability changes throughput only. Both paths use the same integer algorithm.
    cc=shutil.which('g++') or shutil.which('clang++')
    with tempfile.TemporaryDirectory() as td:
        exe=None
        if cc:
            exe=str(Path(td)/'ratchet')
            subprocess.run([cc,'-std=c++17','-O3',str(HERE/'ladder.cpp'),'-o',exe],check=True)
        if exe:
            assert list(packets(100,exe))==list(packets(100,None))
        return [analyze(n,exe,tower) for n in (10000,100000,250000)]
