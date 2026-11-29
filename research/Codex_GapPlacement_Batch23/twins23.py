"""Exact square-onset twin portfolios, variance flows and nested third-conductor tests."""
import argparse
import concurrent.futures
import ctypes
import gzip
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
from collections import Counter, defaultdict
from fractions import Fraction

import numpy as np

HERE=Path(__file__).resolve().parent
PREV=HERE.parent/'Codex_GapPlacement_Batch22'
HS=(2,4,8)
COLUMNS=('odd','through13','rough','W3','W5','W7','W11','W13')
def prime(x):
    return x>=2 and all(x%j for j in range(2,math.isqrt(x)+1))
QS=tuple(n for n in range(31,200) if prime(n))
CUTS=(3,5,7,11,13,17,19,23,29,*QS)
BOUND=8*199**3-1
SCALE=1<<60
PROBES=(199,199**2,BOUND-42)


def encoding(x):
    return (json.dumps(x,separators=(',',':'),sort_keys=True)+'\n').encode()


def digest(x):
    return hashlib.sha256(x).hexdigest()


def save(name,obj,replay):
    data=encoding(obj)
    if name.endswith('.gz'):
        data=gzip.compress(data,compresslevel=6,mtime=0)
    path=HERE/name
    if replay:
        if path.read_bytes()!=data:raise ValueError('Replay differed '+name)
    else:
        path.write_bytes(data)
    return [name,len(data),digest(data)]


def native():
    src=HERE/'twins23_kernel.cpp';so=HERE/'twins23_kernel.so'
    if not so.exists() or src.stat().st_mtime_ns>so.stat().st_mtime_ns:
        subprocess.run(['c++','-std=c++17','-O3','-fPIC','-shared',str(src),'-o',str(so)],
                       check=True,env={**os.environ,'TMPDIR':str(HERE)})
    lib=ctypes.CDLL(str(so));i,ptr=ctypes.c_int,ctypes.c_void_p
    for name,types in dict(twin_init=(i,ptr,i),twin_grid=(i,i,i,ptr),
                           twin_facts=(i,i,ptr),twin_portfolio=(i,i,ptr,i,ptr,i,ptr)).items():
        func=getattr(lib,name);func.argtypes=types;func.restype=None
    cuts=np.array(CUTS,dtype=np.int32);lib.twin_init(BOUND,cuts.ctypes.data,len(cuts))
    return lib


def carriers(q):
    end=len(CUTS)
    return [(0,end),(CUTS.index(17),end),(CUTS.index(q),end),
            *[(CUTS.index(p),CUTS.index(p)+1) for p in (3,5,7,11,13)]]


def requests():
    keys={};rects=[]; index={}
    def add(key,lo,hi,c,d):
        r=(lo,hi,c,d)
        if r not in index:index[r]=len(rects); rects.append(r)
        keys[key]=index[r]
    for h in HS:
        for j,q in enumerate((29,*QS)):
            lo=q*q; top=h*q**3-1
            for k,(c,d) in enumerate(carriers(q)):
                add((h,q,k,'full'),lo,top,c,d)
                if j:
                    prev=QS[j-2] if j>1 else 29
                    old=h*prev**3-1; c0,d0=carriers(prev)[k]
                    add((h,q,k,'left'),prev**2,lo,c0,d0)
                    add((h,q,k,'right'),old,top,c,d)
                    if k==2:add((h,q,k,'owners'),lo,old,c0,c)
                if h>2:
                    add((h,q,k,'height'),(h//2)*q**3-1,top,c,d)
    for lo in PROBES:add(('probe',lo),lo,lo+22,0,len(CUTS))
    return keys,np.asarray(rects,dtype=np.int32)


def designs(history):
    inherited=[(p,tuple(ds),stride) for p,ds,stride,_ in history['portfolios']]
    portfolios=list(inherited); alternatives={}
    ps=defaultdict(set)
    for p,ds,_ in inherited:ps[p].update(ds)
    for ix,(p,ds,_) in enumerate(inherited):
        if len(ds)!=2:continue
        available=sorted(ps[p]-set(ds))
        if not available:
            b=3
            while len(available)<2:
                d=p*b
                if (b!=p and prime(b) and d not in ps[p] and d%8==3 and
                    all(pow(-d,(ell-1)//2,ell)==ell-1 for ell in (3,5,7,11))):
                    available.append(d)
                b+=2
        links=[]
        for d in available:
            group=tuple(sorted((*ds,d)));stride=math.lcm(*(a//p for a in group))
            key=p,group,stride
            if key not in portfolios:portfolios.append(key)
            links.append([d,portfolios.index(key)])
        alternatives[ix]=links
    return portfolios,alternatives


def character(d,n):
    sign=1
    while n%2==0:
        n//=2
        if d%8 in (3,5):sign=-sign
    a=d%n
    while a:
        while a%2==0:
            a//=2
            if n%8 in (3,5):sign=-sign
        if a%4==n%4==3:sign=-sign
        a,n=n%a,a
    return sign if n==1 else 0


def probes(p,ds,stride,result,idx):
    count=0; anchor=math.lcm(210,p*stride)
    for lo in PROBES:
        totals=[]
        for phase in range(p):
            cnt=0
            for a in range(lo,lo+22,2):
                x=a+phase*stride;t,r=divmod(x,anchor)
                marks=[]
                for d in ds:
                    u,v=divmod(x,d)
                    assert x==anchor*t+r==d*u+v
                    match=character(-d,x)==-1 and character(-d,x+2)==-1
                    if phase in (0,p-1):
                        assert match==(character(-d,x+anchor)==-1 and character(-d,x+2+anchor)==-1)
                    marks.append(match);count+=1
                cnt+=any(marks)
            totals.append(cnt)
        assert totals==list(result[idx['probe',lo],:p])
    return count


def variance(x):
    return len(x)*sum(v*v for v in x)-sum(x)**2


def summarize(row,p):
    z=list(map(int,row));x=z[:p];n=z[p];s=sum(x);V=variance(x)
    mass=np.array(z[p+1:],dtype=np.int64).reshape(3,2,3).tolist()
    win=sum(lane[0] for lane in mass[2]);loss=x[0]-win
    lower=(s-math.isqrt((p-1)*V)+p-1)//p
    assert sum(a[0] for a in mass[0])==n and sum(a[0] for a in mass[1])==x[0]
    assert lower<=min(x) and (lower>loss)==(s>p*loss and (s-p*loss)**2>(p-1)*V)
    return [n,s,V,loss,lower,lower-loss],mass


def grid(lib,history):
    old={int(k):v for k,v in history['physical_grid']['edges'].items()}
    edges=sorted({209,*old,*(q*q-2 for q in QS),*(h*q**3-1 for q in QS for h in HS)})
    state=hashlib.sha256();first=3;result=[]
    for stop in edges:
        while first<=stop:
            n=min(65536,(stop-first)//2+1)
            rows=np.empty((n,13),dtype=np.uint32)
            lib.twin_grid(first,n,210,rows.ctypes.data)
            state.update(rows.astype('<u4',copy=False).tobytes());first+=2*n
        val=[state.hexdigest(),rows[-1].tolist()]
        if stop in old:assert val==old[stop]
        result.append([stop,*val])
    return result


def facts(lib,history):
    old={(r[0],r[1]):r for r in history['windows']}; shapes=[]
    for h in HS:
        for q in QS:
            U=h*q**3;v=np.zeros(136+8*2*6,dtype=np.int64);lib.twin_facts(q,U,v.ctypes.data)
            n,l,u,miss,cc,w,rough,squares=map(int,v[:8]);t=v[8:136].reshape(2,8,8)
            assert n==(U-1-q*q)//2 and l==miss+w and w==l+u-n+cc
            assert t.sum()==n and t[:,1,1].sum()==w
            shape=[h,q,U,math.isqrt(U),[n,l,u,miss,cc,w],rough,squares,
                   [[int(j),int(a),int(b),int(t[j,a,b])] for j,a,b in zip(*t.nonzero())]]
            if (h,q) in old:assert old[h,q]==shape
            stats=v[136:].reshape(8,2,6)
            assert int((stats[2,:,1]+stats[2,:,2]-stats[2,:,3]).sum())==rough
            assert np.array_equal(stats[0],stats[1]+sum(stats[j] for j in range(3,8)))
            shape.append(stats.tolist());shapes.append(shape)
    return shapes


def integral(row,p):
    return list(map(int,row[:p]))


def stage_data(start,delta,p):
    x=integral(start,p);z=integral(delta,p)
    cross=2*(p*sum(a*b for a,b in zip(x,z))-sum(x)*sum(z))
    variance_z=variance(z);end=start+delta
    assert variance(integral(end,p))==variance(x)+cross+variance_z
    return [int(delta[p]),sum(z),variance_z,cross,
            [(int(end[p])),variance(integral(end,p))]]


def scan_job(ix,design,lib,idx,req,old,oldch):
    p,ds,stride=design
    assert all(prime(p) and a%p==0 and math.gcd(stride,a)*p==a for a in ds)
    comps=np.array([-a//(p if p%4==1 else -p) for a in ds],dtype=np.int32)
    out=np.empty((len(req),p+19),dtype=np.int64)
    lib.twin_portfolio(p,stride%p,comps.ctypes.data,len(ds),req.ctypes.data,len(req),out.ctypes.data)
    touch=probes(p,ds,stride,out,idx)
    scales=[];flows=[];summary=Counter();controls=0;folds={}
    for h in HS:
        for iq,q in enumerate(QS):
            prior=QS[iq-1] if iq else 29
            measured=[];tracked=[];xs=[]
            for j,tag in enumerate(COLUMNS):
                a=out[idx[h,q,j,'full']];stats,mass=summarize(a,p);x=integral(a,p);xs.append(x)
                x0=out[idx[h,prior,j,'full']];minus= -out[idx[h,q,j,'left']]
                tighter= -out[idx[h,q,j,'owners']] if j==2 else np.zeros_like(a)
                plus=out[idx[h,q,j,'right']]
                assert np.array_equal(x0+minus+tighter+plus,a)
                if h>2:assert np.array_equal(out[idx[h//2,q,j,'full']]+out[idx[h,q,j,'height']],a)
                if ix<27 and h<=4 and q<=151:
                    hist=old[ix][h,q];jj=oldch.index(tag);hm=hist[3][jj]
                    if hm[1] is None:hm=[hm[0],[[0,0,0],[0,0,0]]]
                    assert stats==hist[2][jj] and mass[1:]==hm
                    controls+=1
                if stats[-1]<=0:
                    summary[h,j]+=1
                    if h>=4:
                        stage=[stage_data(x0,minus,p),stage_data(x0+minus,tighter,p),stage_data(x0+minus+tighter,plus,p)]
                        prev=summarize(x0,p)[0]
                        # The signed left/owner/right vectors independently reconstruct all changes.
                        # Small-owner rows cannot be wins, so scalar flow diagnostics suffice there.
                        val=[h,q,j,prev,stats,stage,stage_data(out[idx[h//2,q,j,'full']],out[idx[h,q,j,'height']],p)]
                        if j<3:val.append([integral(x0,p),integral(minus,p),integral(tighter,p),integral(plus,p)])
                        flows.append(val)
                v0=variance(integral(x0,p)); N0=int(x0[p]);sgn=(stats[2]*N0*N0-v0*stats[0]*stats[0])
                key=(h,j)
                sums=folds.setdefault(key,[0,0,0,None,0])
                sums[0]+=1;sums[1]+=stats[-1]>0
                sums[2]+=stats[2]<p*p*stats[0]**2
                sums[3]=stats[-1] if sums[3] is None else min(sums[3],stats[-1])
                sums[4]+=bool(iq and sgn>=0)
                measured.append(stats);tracked.append([mass[1],mass[2] if any(v[0] for v in mass[2]) else None])
                if j>=3:assert all(u==0 for ch in mass[2] for u in ch)
            assert np.array_equal(out[idx[h,q,0,'full']],sum(out[idx[h,q,j,'full']] for j in (1,3,4,5,6,7)))
            scales.append([h,q,measured,tracked,xs])
    base_mass=[summarize(out[idx[h,q,j,'full']],p)[1][0] for h in HS for q in QS for j in range(8)] if ix==0 else []
    print('portfolio',ix,p,ds,'done',flush=True)
    return ([p,list(ds),stride,scales],flows,[[h,j,*v] for (h,j),v in folds.items()],touch,controls,base_mass)


def nested(allports,links):
    records=[];fold=defaultdict(lambda:[0,0,0,0]);repairs=Counter()
    for ix,combos in links.items():
        p,ds,stride,scales=allports[ix]
        for ti,(h,q,original,masses,phasev) in enumerate(scales):
            if h<4:continue
            for j,stats in enumerate(original):
                successes=0;tested=[]
                for d,ti_new in combos:
                    pn,dn,st,more=allports[ti_new];assert pn==p and set(ds)<set(dn)
                    hh,qq,added,m2,ph2=more[ti];assert (h,q)==(hh,qq)
                    remap=(st*pow(stride,-1,p))%p
                    gain=[ph2[j][i]-phasev[j][i*remap%p] for i in range(p)]
                    assert min(gain)>=0
                    n,s,V,L,lo,sur=stats; n1,s1,V1,L1,lo1,sur1=added[j];assert n==n1
                    base=[phasev[j][i*remap%p] for i in range(p)]
                    cross=2*(p*sum(x*z for x,z in zip(base,gain))-s*sum(gain))
                    assert V+variance(gain)+cross==V1 and sum(gain)==s1-s
                    added_loss=L1-L
                    assert added_loss>=0 and gain[0]>=added_loss
                    assert (lo1-lo)-added_loss==sur1-sur
                    if sur<=0:
                        successes+=sur1>0
                        tested.append([d,ti_new,s1-s,variance(gain),cross,gain[0],added_loss,lo1-lo,sur1])
                if stats[-1]<=0:
                    records.append([ix,h,q,j,stats[-1],tested])
                    v=fold[h,j];v[0]+=1;v[1]+=successes>0;v[2]+=successes;v[3]+=len(combos)
                    if j==2:repairs[ix,h,successes>0]+=1
    return dict(links=[[ix,cs] for ix,cs in links.items()],results=records,
                folds=[[h,j,*v] for (h,j),v in sorted(fold.items())],
                rough=[[ix,h,ok,v] for (ix,h,ok),v in sorted(repairs.items())])


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--replay',action='store_true')
    ap.add_argument('--workers',type=int,choices=(1,2),default=2);args=ap.parse_args()
    if not __debug__:raise ValueError('Assertions must be enabled')
    hist=json.loads((PREV/'twins22.json').read_bytes())
    planning,links=designs(hist)
    old=[{(r[0],r[1]):r for r in v[3]} for v in hist['portfolios']]
    lib=native();keys,req=requests()
    print('initialization',len(QS),'scales',len(planning),'portfolios',len(req),'distinct clips',flush=True)
    bounds=grid(lib,hist);shapes=facts(lib,hist)
    allports=[];allfold={};flows=[];checked=tests=0
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as executor:
        jobs=[executor.submit(scan_job,i,design,lib,keys,req,old,hist['channels']) for i,design in enumerate(planning)]
        for i,fut in enumerate(jobs):
            port,flow,fold,t,c,m=fut.result()
            checked+=c;tests+=t;allports.append(port);flows.append(flow)
            if i==0:mass=m
            for h,j,n,pos,eta,mn,rev in fold:
                tags=(i>=27,len(port[1]),h,j);out=allfold.setdefault(tags,[0,0,0,None,0])
                out[0]+=n;out[1]+=pos;out[2]+=eta
                out[3]=mn if out[3] is None else min(out[3],mn)
                out[4]+=rev
    nested_result=nested(allports,links)
    # All phase profiles are required only for the common-carrier inclusion and
    # variance check above. Commit them independently before removing duplicated scalars.
    commitment=hashlib.sha256()
    for port in allports:
        for scale in port[3]:
            for xs in scale.pop():commitment.update(np.asarray(xs,dtype='<i4').tobytes())
    blobs=[]
    blobs.append(save('twins23_portfolios.json.gz',allports,args.replay))
    blobs.append(save('twins23_flows.json.gz',flows,args.replay))
    blobs.append(save('twins23_thirds.json.gz',nested_result['results'],args.replay))
    rough_fails=[]
    for i,port in enumerate(allports):
        if i>=27:break
        for h,q,sts,ms in port[3]:
            if sts[2][-1]<=0:rough_fails.append([i,h,q,sts[2],ms[2]])
    meta=dict(scales=list(QS),supports=list(HS),channels=list(COLUMNS),mass_denominator=SCALE,
              parents=27,extensions=len(planning)-27,designs=[[p,ds,stride] for p,ds,stride in planning],
              verified_batch22_carrier_mass_rows=checked,
              physical_kronecker_tests=tests,physical_grid_edges=bounds,flow_resets_at_q=29,
              windows=shapes,carrier_masses=mass,blobs=blobs,all_phase_sha256=commitment.hexdigest(),
              aggregate=[[int(i),pp,h,j,*v] for (i,pp,h,j),v in sorted(allfold.items())],
              inherited_rough_failures=rough_fails,third_links=nested_result['links'],
              third_folds=nested_result['folds'],rough_repairs=nested_result['rough'],
              schema=dict(
                support='q^2<=a; a+2<h q^3; a odd. Twin endpoints are a and a+2, midpoint a+1.',
                mass='lower chiral +/- groups each [population,sum floor(2^60/a^2),sum floor(2^60/(a+2)^2)]; rigorous upper endpoints add population; null represents zero',
                window='h,q,U,isqrt(U),six OMC,rough either Omega>=3,either repeated,nonzero ordered chiral species histogram,carrier x lower lane [rows,lower Omega>=3,upper Omega>=3,both>=3,either>=4,twins]',
                grid='edges [largest odd,digest,crossing row] on contiguous odd prefix from 3. Rows are 13 little-endian uint32 address,wave210,slot,LPF,u,rem,exponent,LPFpower,cofactor,rem,GPF,Omega,species. Unit separate. Reflected F=2a+2.',
                portfolio='p,ds,stride,scales[h,q,stats of each carrier (N,s,V,L,floor,surplus),origin and origin-winner masses]',
                flow='per portfolio all nonpositive h=4,8 cells: [h,q,carrier,previous stats,current stats,consecutive-scale transfers left/owner/right,additional half-height to full-height extension,optional phase vectors old/signed left/signed owner/right for odd/through13/rough]. Each transfer [signed N,signed s,V(delta),bilinear cross,[Nnew,Vnew]]. Fixed-carrier owner debits identically zero.',
                third='failed original pair case [portfolio,h,q,carrier,old surplus, trials [added D,index,mean numerator gain,V(gain),bilinear cross,origin gain,loss gain,floor gain,new surplus]]',
                aggregate='extension flag,portfolio size,h,carrier,total,strict,pointwise C1,minimum surplus,nonpositive secants (q>31)',
                third_folds='h,carrier,failed pair cells,any successful third,successful trials,all trials',
                prespecified='For each pair use all archived shared-p alternatives. For an exhausted historical p-library add the least two new prime-cofactor b in ascending b for which D=pb is 3 mod 8 and 3,5,7,11 are inert.'))
    final=save('twins23.json',meta,args.replay)
    print('finished',final,flush=True)


if __name__=='__main__':main()
