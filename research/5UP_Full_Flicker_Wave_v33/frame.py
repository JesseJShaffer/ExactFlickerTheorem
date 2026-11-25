#!/usr/bin/env python3
"""Prospective interval certificate. No current upper PA evaluation in producer.
Same-species +12 frames, native early/powered ray exclusion across whole frame,
late squarefree cofactor interval envelope from the smaller full grid."""
from pincer import *
from functools import lru_cache

@lru_cache(maxsize=None)
def truth(n):
    return tuple(independent(n))

def first_active(b0,power,guard,J):
    # E(t)=E0+12t, p>=5. A native Ray first-incidence in parent cell index.
    # Avoid overflow by reducing the initial phase first.
    phase=((-b0%power)*pow(12,-1,power))%power
    start=np.maximum(0,(guard-b0+11)//12)
    h=start+(phase-start)%power
    return h<J

def protected_bank(E0,J,D,P,z):
    E1=E0+12*(J-1);b0=E0-D
    n=np.zeros(len(D),bool);k=n.copy()
    for p in P:
        if p<5:continue
        if p*p>E1-int(D.min()):break
        n|=first_active(b0,p*p,p*p,J)
        if p<=z:k|=first_active(b0,p,p*p,J)
    k&=~n
    return D[~(n|k)],int(k.sum()),int(n.sum())

def uniform_capacity(E0,J,D,z,P,tab,width):
    """All E in the frame, not sum over target times. Fixed donor groups,
    and one broad cofactor interval per p and group. Each target injects
    its late misses into this cofactor envelope. No future PA labels."""
    if not len(D):return (0,0,0,0,{})
    E1=E0+12*(J-1);ps=np.array([p for p in P if z<p<=math.isqrt(E1-int(D.min()))],np.int64)
    inv=np.array([pow(int(p),-1,12) for p in ps],np.int64)
    floor=0;rawfloor=0;G=groups(D,E0,12,width);nodes={}
    for key,aa in G.items():
        _,_,u=key
        l,h=aa[0],aa[-1];r=((E0-u)*inv)%12
        low=np.maximum(ps+1,(E0-h+ps-1)//ps);high=(E1-l)//ps
        cnt=tab.count(low,high,r);raw=np.where(high>=low,np.maximum(0,(high-r)//12-(low-1-r)//12),0)
        assert np.all(cnt<=raw)
        n=len(aa);cap=min(n,int(cnt.sum()));rcap=min(n,int(raw.sum()));nodes[key]=(n,cap,rcap)
        floor+=n-cap;rawfloor+=n-rcap
    return floor,rawfloor,len(G),len(G)*len(ps),nodes

def main():
    start=time.monotonic();P=seed(5039);P8=promote(7,P)
    base=[(f'binding_{r["E"]}',int(r['E'])) for r in csv.DictReader((ROOT/'input_binding.csv').open())]+[('species_control',E) for E in range(25281600,25281612,2)]
    maxq=max((E+48-60)//(cbrt(E+48-60)+1) for _,E in base)+1
    g=native(2,maxq+1,5040,P);bits=np.zeros(maxq+1,bool);bits[2:]=g['kind']==0;tab=CofactorPrefix(bits,12)
    rows=[];checks=Counter();span=(1,2,3,5,9)
    for case,E in base:
        for label,L,U in POLICIES:
            a=np.arange(L|1,U,2,dtype=np.int64);D=a[bits[a]&(a%3!=0)&((E-a)%3!=0)]
            for J in span:
                E0=E-12*(J//2);E1=E0+12*(J-1);z=cbrt(E1-int(D.min()));Pc=P if E1-3<5040**2 else P8
                good,ek,n=protected_bank(E0,J,D,Pc,z)
                out=[]
                for width in (0,120,12):
                    f,raw,ng,nr,nodes=uniform_capacity(E0,J,good,z,Pc,tab,width);out.append((width,f,raw,ng,nr,nodes))
                # Independent exact upper factor audit after producer.
                possible=np.ones(len(D),bool);actual=[]
                for t in range(J):
                    fs=[truth(E0+12*t-int(a)) for a in D]
                    bpa=np.array([len(f)==1 and f[0][1]==1 for f in fs]);actual.append(int(bpa.sum()))
                    possible&=np.array([all(e==1 and (p>z or len(f)==1) for p,e in f) for f in fs]);checks['donor_target_audits']+=len(D)
                assert np.array_equal(good,D[possible]);checks['protected_bank_checks']+=1
                assert len(D)==len(good)+ek+n
                # Across time, q envelopes of adjacent children may overlap.
                # A parent bound is not discarded: optimize the tree locally.
                def fold(parent,child,ratio):
                    sums=defaultdict(lambda:[0,0,0])
                    for (k,b,u),(n,c,r) in child.items():
                        key=(k,b//ratio if ratio else 0,u);v=sums[key];v[0]+=n;v[1]+=c;v[2]+=r
                    assert set(sums)==set(parent)
                    out={}
                    for key,(n,c,r) in parent.items():
                        N,C,R=sums[key];assert n==N;out[key]=(n,min(c,C),min(r,R))
                    return out
                top,mid,leaf=(x[5] for x in out)
                optmid=fold(mid,leaf,10)
                opt=[top,fold(top,mid,0),fold(top,optmid,0)]
                floors=[sum(n-c for n,c,r in v.values()) for v in opt]
                assert floors[0]<=floors[1]<=floors[2]
                checks['independent_refinement_regressions']+=int(out[0][1]>out[1][1])+int(out[1][1]>out[2][1])
                for idx,(width,f,raw,ng,nr,nodes) in enumerate(out):
                    tree=floors[idx];assert f<=tree<=min(actual)
                    assert 0<=raw<=f<=min(actual)
                    rows.append(dict(case=case,E=E,family=f'E{E%12:02}',carrier=label,J=J,E0=E0,E1=E1,width=width,donors=len(D),early_K_union=ek,Newton_union=n,protected=len(good),floor=f,tree_floor=tree,raw_floor=raw,actual_min=min(actual),actual_counts=';'.join(map(str,actual)),groups=ng,source_rows=nr))
                    checks['uniform_capacity_checks']+=1
    write('frame_capacity.csv',rows)
    summ=[]
    for pol,_,_ in POLICIES:
        for J in span:
            for w in (0,120,12):
                x=[r for r in rows if r['carrier']==pol and r['J']==J and r['width']==w];summ.append(dict(carrier=pol,J=J,width=w,frames=len(x),actual_safe=sum(r['actual_min']>0 for r in x),certified_safe=sum(r['floor']>0 for r in x),tree_safe=sum(r['tree_floor']>0 for r in x),uniform_floor_sum=sum(r['floor'] for r in x),tree_floor_sum=sum(r['tree_floor'] for r in x),actual_min_sum=sum(r['actual_min'] for r in x),protected_sum=sum(r['protected'] for r in x)))
    write('frame_summary.csv',summ);checks['independent_cached_addresses']=truth.cache_info().currsize;checks['elapsed_seconds']=round(time.monotonic()-start,3);(ROOT/'frame_audit.json').write_text(json.dumps(checks,indent=2)+'\n');print(checks)
if __name__=='__main__':main()
