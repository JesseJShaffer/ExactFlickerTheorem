#!/usr/bin/env python3
"""Same-species shadow calendar with donor turnover. Exact early/powered
ray union; late cofactor envelope intervals; signed prefix event integration.
No current upper PA input in certificate. Fine singleton leaves exact; use
coarser 120/720 partitions separately to assess nontrivial reserve.
"""
from pincer import *
from frame import truth
from functools import lru_cache


def early_calendar(E0,J,D,P,z):
    h=np.arange(J,dtype=np.int64);b0=E0-D;b=b0[:,None]+12*h
    n=np.zeros(b.shape,bool);k=n.copy()
    for p in P:
        if p<5:continue
        if p*p>int(b.max()):break
        n|=((b0[:,None]%(p*p)+12*h)%(p*p)==0)&(b>=p*p)
        if p<=z:k|=((b0[:,None]%p+12*h)%p==0)&(b>=p*p)
    k&=~n
    return ~(k|n),k,n


def event_group(E0,J,u,l,h,ps,inv,tab,qrails):
    """The exact *envelope* count for one hull. Each p,q contributes one
    signed interval, not one event per possible target. No upper PA labels."""
    E1=E0+12*(J-1);low=np.maximum(ps+1,(E0-h+ps-1)//ps);high=(E1-l)//ps
    r=((E0-u)*inv)%12
    envelope=tab.count(low,high,r);diff=np.zeros(J+1,np.int64);events=0
    for idx in np.flatnonzero(envelope):
        p=int(ps[idx]);qs=qrails[int(r[idx])];lo=int(low[idx]);hi=int(high[idx]);q=qs[np.searchsorted(qs,lo):np.searchsorted(qs,hi,side='right')]
        assert len(q)==envelope[idx]
        # Native reflected interval: a=E-p*q lies inside the hull, same rail.
        begin=np.maximum(0,(p*q+l-E0+11)//12);end=np.minimum(J-1,(p*q+h-E0)//12)
        valid=begin<=end;begin=begin[valid];end=end[valid]
        np.add.at(diff,begin,1);np.add.at(diff,end+1,-1);events+=len(begin)
    assert int(diff.sum())==0
    cap=np.cumsum(diff)[:-1]
    # Independent prefix-difference count across each target, for audit only.
    Es=E0+12*np.arange(J,dtype=np.int64);lo=np.maximum(ps[:,None]+1,(Es[None,:]-h+ps[:,None]-1)//ps[:,None]);hi=(Es[None,:]-l)//ps[:,None]
    direct=tab.count(lo,hi,r[:,None]).sum(axis=0);assert np.array_equal(cap,direct)
    return cap,events


def fixed_group_calendar(E0,J,D,clear,z,P,tab,qrails,width):
    G=groups(D,E0,12,width);ps=np.array([p for p in P if z<p<=math.isqrt(E0+12*(J-1)-int(D.min()))],np.int64);inv=np.array([pow(int(p),-1,12) for p in ps],np.int64)
    floors=np.zeros(J,np.int64);events=0;rows=0;nodes={}
    for key,aa in G.items():
        _,_,u=key;l,h=aa[0],aa[-1];ind=np.searchsorted(D,aa);assert np.array_equal(D[ind],aa)
        available=clear[ind].sum(axis=0);cap,e=event_group(E0,J,u,l,h,ps,inv,tab,qrails);cap=np.minimum(cap,available)
        floors+=available-cap;events+=e;rows+=len(ps);nodes[key]=(available,cap)
    return floors,events,rows,nodes


def fold(parent,child,ratio):
    sums={}
    for (k,b,u),(n,c) in child.items():
        key=(k,b//ratio if ratio else 0,u)
        if key not in sums:sums[key]=[n.copy(),c.copy()]
        else:sums[key][0]+=n;sums[key][1]+=c
    assert set(sums)==set(parent)
    out={}
    for key,(n,c) in parent.items():
        N,C=sums[key];assert np.array_equal(n,N);out[key]=(n,np.minimum(c,C))
    return out


def main():
    start=time.monotonic();P=seed(5039);P8=promote(7,P)
    base=[(f'binding_{r["E"]}',int(r['E'])) for r in csv.DictReader((ROOT/'input_binding.csv').open())]+[('species_control',E) for E in range(25281600,25281612,2)]
    maxq=max((E+96-60)//(cbrt(E+96-60)+1) for _,E in base)+1
    g=native(2,maxq+1,5040,P);bits=np.zeros(maxq+1,bool);bits[2:]=g['kind']==0;tab=CofactorPrefix(bits,12);q=np.flatnonzero(bits);qrails=[q[q%12==u] for u in range(12)]
    out=[];targetrows=[];checks=Counter();span=(1,3,5,9,17)
    for case,E in base:
        for label,L,U in POLICIES:
            a=np.arange(L|1,U,2,dtype=np.int64);D=a[bits[a]&(a%3!=0)&((E-a)%3!=0)]
            for J in span:
                E0=E-12*(J//2);E1=E0+12*(J-1);z=cbrt(E1-int(D.min()));Pc=P if E1-3<5040**2 else P8
                clear,k,n=early_calendar(E0,J,D,Pc,z);assert np.all(clear.astype(int)+k.astype(int)+n.astype(int)==1)
                results=[]
                for w in (0,120,12):
                    f,ev,rows,nodes=fixed_group_calendar(E0,J,D,clear,z,Pc,tab,qrails,w);results.append((w,f,ev,rows,nodes));checks['cofactor_interval_events']+=ev;checks['group_source_rows']+=rows
                top,mid,leaf=(x[4] for x in results);optmid=fold(mid,leaf,10);opt=[top,fold(top,mid,0),fold(top,optmid,0)];floors=[sum((n-c for n,c in nodes.values()),np.zeros(J,np.int64)) for nodes in opt]
                # All truth reads occur AFTER the producer has finished.
                actual=[];actualk=[];actualn=[];six=[]
                for t in range(J):
                    Et=E0+12*t;fs=[truth(Et-int(a)) for a in D]
                    pa=np.array([len(f)==1 and f[0][1]==1 for f in fs]);power=np.array([any(e>=2 for p,e in f) for f in fs]);early=np.array([any(p<=z and p*p<=Et-int(a) for p,e in f) for a,f in zip(D,fs)])&~power
                    assert np.array_equal(n[:,t],power) and np.array_equal(k[:,t],early)
                    assert np.array_equal(clear[:,t],~(power|early));assert all(len(f)==1 or (len(f)==2 and all(p>z and e==1 for p,e in f)) for f,c in zip(fs,clear[:,t]) if c)
                    actual.append(int(pa.sum()));actualn.append(int(power.sum()));actualk.append(len(D)-int(pa.sum())-int(power.sum()));checks['donor_target_audits']+=len(D)
                    # Preserve complete odd-carrier six-cardinality ledger,
                    # including nonunit misses; no leakage into unit certificate.
                    fup=[truth(Et-int(x)) for x in a];up=np.array([len(f)==1 and f[0][1]==1 for f in fup]);lp=bits[a];W=int((lp&up).sum());CC=int((~lp&~up).sum());assert W==int(lp.sum()+up.sum())-len(a)+CC
                    six.append((len(a),int(lp.sum()),int(up.sum()),int(lp.sum())-W,CC,W));checks['six_tuple']+=1
                assert np.array_equal(floors[2],actual)
                assert np.all(floors[0]<=floors[1]) and np.all(floors[1]<=floors[2])
                for idx,(w,f,ev,rows,nodes) in enumerate(results):
                    tree=floors[idx];assert np.all(f<=tree) and np.all(tree<=actual)
                    out.append(dict(case=case,E=E,family=f'E{E%12:02}',carrier=label,J=J,E0=E0,E1=E1,width=w,donors=len(D),floor_min=int(tree.min()),floor_sum=int(tree.sum()),actual_min=min(actual),actual_sum=sum(actual),positive_steps=int((tree>0).sum()),events=ev,source_rows=rows,early_clear_min=int(clear.sum(axis=0).min())))
                    checks['frame_certificates']+=1
                for t in range(J):
                    S,PL,PU,A,CC,W=six[t];targetrows.append(dict(case=case,E=E,target=E0+12*t,family=f'E{E%12:02}',carrier=label,J=J,slots=S,P_low=PL,P_up=PU,miss=A,CC=CC,W=W,unit_PA=actual[t],unit_K=actualk[t],unit_N=actualn[t],early_clear=int(clear[:,t].sum()),floor_whole=int(floors[0][t]),floor_120=int(floors[1][t]),floor_12=int(floors[2][t])))
    write('calendar_frames.csv',out);write('calendar_targets.csv',targetrows)
    summ=[]
    for label,_,_ in POLICIES:
        for J in span:
            for w in (0,120,12):
                rr=[r for r in out if r['carrier']==label and r['J']==J and r['width']==w]
                summ.append(dict(carrier=label,J=J,width=w,frames=len(rr),actual_safe=sum(r['actual_min']>0 for r in rr),certified_safe=sum(r['floor_min']>0 for r in rr),min_floor_sum=sum(r['floor_min'] for r in rr),positive_steps=sum(r['positive_steps'] for r in rr),events=sum(r['events'] for r in rr)))
    write('calendar_summary.csv',summ);checks['independent_cached_addresses']=truth.cache_info().currsize;checks['elapsed_seconds']=round(time.monotonic()-start,3);(ROOT/'calendar_audit.json').write_text(json.dumps(checks,indent=2)+'\n');print(checks)
if __name__=='__main__':main()
