#!/usr/bin/env python3
"""V13 finite audit of actual Burau rough-semiprime witness graph.
Native square-guarded wave prime generator. Return certificates use only lower prime
alphabet and earlier-owner screening; full prime bitmap consulted after bounds.
"""
import argparse,math,csv,time
from pathlib import Path
import numpy as np
from native_v07_reference import wave_horizon_primes
HERE=Path(__file__).parent
PHASES=(12,146,4,6,8,10)
def catalog(E,z,lo,hi,P,M):
    """Canonical LPF/GPF pairs, both >= z; return upper product in [lo,hi]."""
    pp=[];gg=[]
    for p in P[np.searchsorted(P,z):np.searchsorted(P,math.isqrt(hi),side='right')]:
        p=int(p)
        l=max(p,(lo+p-1)//p);h=hi//p
        if l>h:continue
        g=P[np.searchsorted(P,l):np.searchsorted(P,h,side='right')]
        if M%p==0:continue
        g=g[M%g!=0]
        pp.extend([p]*len(g));gg.extend(g.tolist())
    return np.array(pp,dtype=np.int64),np.array(gg,dtype=np.int64)
def screen(E,M,V,P,z):
    if not len(V):return V
    V=V[(V>=3)&(V<M)&(np.gcd(V,M)==1)&(V%2==1)]
    x=E-V;keep=np.ones(len(V),bool)
    for p in P[:np.searchsorted(P,z)]:
        # x>M, so prime-self exception never needed
        keep &= x%p!=0
    return V[keep]
def cap(E,M,z,b,P,V,T):
    """No upper prime truth. Use only independent narrow rough product catalog."""
    if not len(T):return dict(catalog=0,matching=0,vertex_cap=0,rail_cap=0,bin_cap=0,guaranteed=0,weighted_phase_floor=0,loops=0)
    p,g=catalog(E,z,E-int(T[-1]),E-int(T[0]),P,M)
    n=p*g;a=E-n
    # product factor supports disjoint within this interval if width<z.
    assert int(T[-1]-T[0])<z
    distinct=np.r_[p,g[p!=g]];assert len(np.unique(distinct))==len(distinct)
    loops=int((p==g).sum());assert loops<=1
    assert np.all(np.diff(p)>0) and np.all(np.diff(g)<0) and np.all(np.diff(p+g)<=0)
    # factor closure: for an actual losing donor in T, both factors must be in V
    # where V is the full factor support of all original screened obstructions.
    incl=np.isin(p,V)&np.isin(g,V);match=int(incl.sum())
    vc=(len(V)+loops)//2
    # rail bins are disjoint; min before summing. Use mod420 locked physical phases
    tc=np.bincount(T%420,minlength=420);ac=np.bincount(a[incl]%420,minlength=420)
    rc=int(np.minimum(tc,ac).sum())
    # Use future prime > z, q distinct from all early source primes, preserve physical rail.
    q=int(P[np.searchsorted(P,z)])
    key=lambda x:x%q*12+x%12
    tkey=key(T);akey=key(a[incl]);tq=np.bincount(tkey,minlength=12*q);aq=np.bincount(akey,minlength=12*q)
    bc=int(np.minimum(tq,aq).sum())
    # q >= z and diameter<z => phase projection itself injective, hence exact return loss
    assert len(np.unique(T%q))==len(T)
    loss=min(match,vc,rc,bc)
    return dict(catalog=len(p),matching=match,vertex_cap=vc,rail_cap=rc,bin_cap=bc,guaranteed=len(T)-loss,weighted_phase_floor=len(T)-loss,loops=loops)
def prefix_rail_caps(E,T,V):
    """Quotient-prefix capacities: no returned composite event list.
    V already satisfies gcd(M,V)=1. Both factors must belong to V by closure.
    """
    if not len(T):return np.zeros(420,dtype=np.int64),0
    lo=E-int(T[-1]);hi=E-int(T[0]);groups={int(r):V[V%420==r] for r in np.unique(V%420)}
    counts=np.zeros(420,dtype=np.int64);total=0
    for p in V[V<=math.isqrt(hi)]:
        p=int(p);l=max(p,(lo+p-1)//p);h=hi//p
        if l>h:continue
        total+=int(np.searchsorted(V,h,side='right')-np.searchsorted(V,l))
        for r,G in groups.items():
            k=int(np.searchsorted(G,h,side='right')-np.searchsorted(G,l));counts[(E-p*r)%420]+=k
    return counts,total

def graph_budget(E,T,V,p,g,truth):
    # All edges are original distinct physical factor pairs; loops are counted once.
    C,tot=prefix_rail_caps(E,T,V)
    t=np.bincount(T%420,minlength=420);k=np.minimum(t,C)
    both=np.isin(p,T)&np.isin(g,T);p,g=p[both],g[both]
    S=len(p);degree={}
    for u,v in zip(p,g):
        u,v=int(u),int(v);degree[u]=degree.get(u,0)+1
        if v!=u:degree[v]=degree.get(v,0)+1
    maxdeg=max(degree.values(),default=0)
    # Same residue cross-products and diagonal loops are disjoint cells.
    cells={};loops={}
    for u,v in zip(p,g):
        r,s=sorted((int(u%420),int(v%420)));cells[r,s]=cells.get((r,s),0)+1
        if u==v:loops[r]=loops.get(r,0)+1
    doublecap=0
    for (r,s),n in cells.items():
        cap=int(k[r]*k[s]) if r!=s else int(k[r]*(k[r]-1)//2)+min(int(k[r]),loops.get(r,0))
        doublecap+=min(n,cap)
    totalbad=int(k.sum());doublecap=min(doublecap,totalbad*(totalbad-1)//2+min(totalbad,sum(loops.values())))
    actualdouble=int((~truth[E-p]&~truth[E-g]).sum());assert actualdouble<=doublecap
    floor=(S-doublecap+maxdeg-1)//maxdeg if maxdeg else 0
    assert floor<=int(truth[E-T].sum())
    return dict(prefix_total=tot,prefix_rail_cap=totalbad,screened_edges=S,screened_graph_max_degree=maxdeg,double_cap=doublecap,graph_return_floor=floor)

def target(N,kind,phase,E,P,truth):
    M=E//2;z=math.isqrt(M)+1;b=(E-3)//z
    # Exact original rough semiprime graph: upper product independent catalog;
    # lower primality from certified donor bank, not upper labels.
    p,g=catalog(E,z,M+1,E-3,P,M)
    aa=E-p*g;hit=truth[aa];p,g=p[hit],g[hit]
    V=np.unique(np.r_[p,g]);centers=np.unique(p+g)
    assert np.all(2*centers<=E) and np.all(V>=z) and np.all(V<=b)
    T=screen(E,M,V,P,z);c=cap(E,M,z,b,P,V,T)
    # Expand both arms of known pairs on every witnessed smaller even, restricted
    # to the same factor band. This is an actual WitnessReturn.bank projection.
    Q=P[np.searchsorted(P,z):np.searchsorted(P,b,side='right')]
    expanded=np.zeros(len(Q),bool)
    for f in centers:
        a=f-Q;ok=(a>=3)&(a<=f);expanded |= ok & truth[np.clip(a,0,len(truth)-1)]
    X=Q[expanded];assert np.all(np.isin(V,X))
    TX=screen(E,M,X,P,z);cx=cap(E,M,z,b,P,V,TX)
    # Actual upper primality is used only after certificates are frozen.
    aw=int(truth[E-T].sum());ax=int(truth[E-TX].sum())
    assert c['guaranteed']==aw and cx['guaranteed']==ax # phase bin injective, verify exactness
    assert len(T)-aw<=c['matching']<=c['catalog'];assert len(T)-aw<=c['vertex_cap']
    assert len(TX)-ax<=cx['matching']<=cx['catalog']
    # Paired return: original graph edges share vertices, so cannot sum successful pairs as distinct winners.
    ts=set(map(int,T));bad=set(map(int,T[~truth[E-T]]));edges_screen=sum(int(x) in ts and int(y) in ts for x,y in zip(p,g));double=sum(int(x) in bad and int(y) in bad for x,y in zip(p,g))
    deg=np.bincount(np.r_[np.searchsorted(V,p),np.searchsorted(V,g[p!=g])],minlength=len(V)) if len(V) else np.array([],int)
    gb=graph_budget(E,T,V,p,g,truth);assert gb['prefix_total']==c['matching'] and gb['prefix_rail_cap']==c['rail_cap']
    return dict(**gb,N=N,subframe=kind,phase=phase,E=E,M=M,z=z,b=b,span=b-z,original_edges=len(p),original_squares=int((p==g).sum()),witnessed_centers=len(centers),factor_vertices=len(V),max_degree=int(deg.max()) if len(deg) else 0,screened_factor_vertices=len(T),**c,actual_return=aw,expanded_vertices=len(X),expanded_screened=len(TX),**{'expanded_'+k:v for k,v in cx.items()},expanded_actual_return=ax,both_arms_screened=edges_screen,double_losses=double)
def interval_certificate(N,kind,phase,E,P,truth,events):
    """Common donor bank via known diagonal witnesses a+a.
    Screen only early proper sources; use a single quotient-prefix cap for whole cell.
    No upper primality used until audit. Not a symbolic screen floor at all scales.
    """
    z0=math.isqrt(E//2)+1
    lagcount=max(2,z0//420+1)
    E1=E+420*(lagcount-1);M1=E1//2;z=math.isqrt(M1)+1;b=(E-3)//z
    Q=P[np.searchsorted(P,z):np.searchsorted(P,b,side='right')]
    assert len(Q)>0 and 2*b<=E//2 and z**3>E1 and E-b>=3
    D=int(Q[-1]-Q[0]);width=E1-E+D;assert width<2*z
    # all rough returned products in union clip; no gcd(M,.) restriction because M varies.
    lo=E-int(Q[-1]);hi=E1-int(Q[0]);G=P[np.searchsorted(P,z):np.searchsorted(P,hi//z,side='right')]
    groups={int(r):G[G%420==r] for r in np.unique(G%420)}
    C=np.zeros(420,dtype=np.int64);K=0
    for p in G[G<=math.isqrt(hi)]:
        p=int(p);l=max(p,(lo+p-1)//p);h=hi//p
        if l>h:continue
        K+=int(np.searchsorted(G,h,side='right')-np.searchsorted(G,l))
        for r,gg in groups.items():
            C[(E-p*r)%420]+=int(np.searchsorted(gg,h,side='right')-np.searchsorted(gg,l))
    assert C.sum()==K
    # Independent catalog audit of the symbolic antitone law; not used in the bound.
    cp,cg=catalog(E,z,lo,hi,P,1)
    assert len(cp)==K and np.all(np.diff(cp)>0) and np.all(np.diff(cg)<0) and np.all(np.diff(cp+cg)<=0)
    support=np.r_[cp,cg[cp!=cg]];assert len(np.unique(support))==len(support)
    # Audit-only full exact/pseudo metadata of the surviving rough catalog.
    # Earlier screened-out species are not decoded in this focused return audit.
    A=math.factorial(N);base=list(map(int,P[P<=N]));W=math.prod(base)
    graded=W*math.prod(p*p for p in base if p*p<=N)
    cube=graded*math.prod(p**3 for p in base if p**3<=N)
    def offset(x,m):
        r=x%m;return r if 2*r<=m else r-m
    for p,g in zip(cp,cg):
        p,g=int(p),int(g);x=p*g;square=p==g
        rscR,rscS,rscC=(1,p,1) if square else (x,1,1)
        sqD,sqT=rscR*rscC,rscS*rscC
        assert rscR*rscS*rscS*rscC**3==sqD*sqT*sqT==x
        events.append(dict(N=N,subframe=kind,phase=phase,E0=E,E1=E1,physical=x,quotient=x//A,residual=x%A,rail=x%12,mod420=x%420,LPF=p,GPF=g,LPF_depth=2 if square else 1,GPF_depth=2 if square else 1,active_distinct=1,crossing_credit=0,R=rscR,S=rscS,C=rscC,D=sqD,T=sqT,pseudo9='PS_SQ' if square else 'PS_PB',rankA=1 if square else 2,rankB=1 if square else 2,reflected_at_E0=E-x,reflected_at_E1=E1-x,graded_squareorial=graded,graded_offset=offset(x,graded),full_squareorial=W*W,full_offset=offset(x,W*W),graded_cubeorial=cube,cube_offset=offset(x,cube),LPF_period_e1=p//math.gcd(A,p),LPF_period_e2=p*p//math.gcd(A,p*p),LPF_period_e3=p**3//math.gcd(A,p**3),GPF_period_e1=g//math.gcd(A,g)))
    # Exact dense-screen population, not final endpoint tests. Take min of screen-minus-C.
    minT=10**9;minMargin=10**9;minRail=10**9;minBS=10**9;actual=10**9
    dense_cut=math.isqrt(math.isqrt(E1));early=P[P<z]
    for et in range(E,E1+1,420):
        T=screen(et,et//2,Q,P,z);h=np.bincount(T%420,minlength=420)
        floor=len(T)-int(np.minimum(h,C).sum())
        # v12 conditioned third-order bound on physical source strikes, per residue.
        B=Q[np.gcd(Q,et//2)==1];x=et-B;d=np.zeros(len(B),np.int64);s=d.copy()
        for p in early:
            if p<=dense_cut:d+=x%p==0
            else:s+=x%p==0
        assert np.all(s<=3)
        def b3(m):return m-m*(m-1)//2+m*(m-1)*(m-2)//6
        penalty=b3(d)+(d==0)*b3(s)
        lower=np.bincount(B%420,minlength=420)-np.bincount(B%420,weights=penalty,minlength=420).astype(np.int64)
        lower=np.maximum(0,lower);assert np.all(lower<=h)
        bs=int(np.maximum(0,lower-C).sum());minBS=min(minBS,bs);assert bs<=floor
        minT=min(minT,len(T));minMargin=min(minMargin,len(T)-K);minRail=min(minRail,floor)
        a=int(truth[et-T].sum());actual=min(actual,a);assert floor<=a
    return dict(N=N,subframe=kind,phase=phase,E0=E,E1=E1,lags=lagcount,z=z,b=b,bank=len(Q),span=D,union_width=width,common_catalog=K,min_screen=minT,coarse_margin=minMargin,phase_margin=minRail,dense_BS3_margin=minBS,actual_min=actual)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--N',nargs='+',type=int,default=[9,10,11]);a=ap.parse_args();rows=[];cells=[];events=[]
    for N in a.N:
        H=math.factorial(N);t=time.monotonic();P=np.array(wave_horizon_primes(3*H//2),dtype=np.int64);truth=np.zeros(3*H//2+1,bool);truth[P]=1
        for kind in (1,2):
            lo,hi=(H+2,5*H//4) if kind==1 else (5*H//4+2,3*H//2)
            mid=(lo+hi)//2
            for phase in PHASES:
                E=mid+(phase-mid)%420
                r=target(N,kind,phase,E,P,truth);rows.append(r)
                cells.append(interval_certificate(N,kind,phase,E,P,truth,events))
                with (HERE/'cell_bounds.csv').open('w',newline='') as f:
                    w=csv.DictWriter(f,fieldnames=list(cells[0]));w.writeheader();w.writerows(cells)
                print(N,kind,phase,'V',r['factor_vertices'],'T',r['screened_factor_vertices'],'cap',r['catalog'],r['rail_cap'],r['bin_cap'],'return',r['guaranteed'],'expanded',r['expanded_guaranteed'],flush=True)
                with (HERE/'return_bounds.csv').open('w',newline='') as f:
                    w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
        print('done',N,round(time.monotonic()-t,2),flush=True)
    with (HERE/'offset_event_ledger.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(events[0]));w.writeheader();w.writerows(events)
if __name__=='__main__':main()
