"""Replay native square-cutoff twin carriers and signed common-phase portfolios."""
import argparse
import ctypes
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess

import numpy as np

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / 'Codex_GapPlacement_Batch21'
BSCALE = 1 << 60
COLUMNS = ('odd','through13','rough','W3','W5','W7','W13','W11',
           'lower3','lower5','lower7','lower13','upper3','upper5','upper7','upper13')
C = 19
QS = tuple(n for n in range(31,152,2) if all(n%p for p in range(3,math.isqrt(n)+1,2)))
CUTS = (3,5,7,11,13,17,19,23,29,*QS)
OUT = HERE / 'twins22.json'


def encoding(obj):
    return (json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n').encode()


def native():
    src=HERE/'twins22_kernel.cpp'; target=HERE/'twins22_kernel.so'
    if not target.exists() or src.stat().st_mtime_ns > target.stat().st_mtime_ns:
        subprocess.run(['c++','-std=c++17','-O3','-fPIC','-shared',str(src),'-o',str(target)],
                       cwd=HERE,env={**os.environ,'TMPDIR':str(HERE)},check=True)
    lib=ctypes.CDLL(str(target)); i,ptr=ctypes.c_int,ctypes.c_void_p
    lib.twin_init.argtypes=(i,ptr,i);lib.twin_init.restype=None
    lib.twin_grid.argtypes=(i,i,i,ptr);lib.twin_grid.restype=None
    lib.twin_facts.argtypes=(i,i,ptr);lib.twin_facts.restype=None
    lib.twin_portfolio.argtypes=(i,i,ptr,i,ptr,i,ptr);lib.twin_portfolio.restype=None
    cuts=np.array(CUTS,dtype=np.int32)
    lib.twin_init(4*151**3-1,cuts.ctypes.data,len(cuts))
    return lib


def grid_custody(lib):
    """The first and last prefix digests identify each clip in the common physical stream."""
    anchor=210
    ends=sorted({anchor-1, *(q*q-2 for q in QS), *(h*q**3-1 for q in QS for h in (2,4))})
    first=3
    state=hashlib.sha256()
    edges={}
    for stop in ends:
        while first<=stop:
            count=min(65536, (stop-first)//2+1)
            block=np.empty((count,13),dtype=np.uint32)
            lib.twin_grid(first,count,anchor,block.ctypes.data)
            state.update(block.astype('<u4',copy=False).tobytes())
            first+=2*count
        edges[stop]=[state.hexdigest(),block[-1].tolist()]
    return dict(anchor=anchor,unit=1,fields="address,wave,slot,LPF,u_cof,rem,depth,LPFpower,power_cofactor,power_rem,GPF,Omega,species",
                encoding="13 unsigned little-endian 32-bit columns per odd address >=3",edges=edges)


def requests():
    keys=[]; rects=[]
    for h in (2,4):
        for j,q in enumerate(QS):
            lb=q*q; ub=h*q**3-1
            all_end=len(CUTS)
            intervals=[(0,all_end),(CUTS.index(17),all_end),(CUTS.index(q),all_end)]
            intervals += [(CUTS.index(v),CUTS.index(v)+1) for v in (3,5,7,13,11)]
            intervals += [(all_end+i,all_end+i+1) for i in range(8)]
            for tag,(c,d) in zip(COLUMNS, intervals):
                keys.append((h,q,tag));rects.append((lb,ub,c,d))
            if j:
                old=QS[j-1]; old_end=h*old**3-1
                for tag,l,u,c,d in [('left',old**2,lb,CUTS.index(old),all_end),
                                    ('tighten',lb,old_end,CUTS.index(old),CUTS.index(q)),
                                    ('extend',old_end,ub,CUTS.index(q),all_end)]:
                    keys.append((h,q,tag));rects.append((l,u,c,d))
    # These clips straddle the prefix seam and test two high physical copies independently.
    for lo in (199, 151**2, 4*151**3-43):
        keys.append(("probe",lo));rects.append((lo,lo+22,0,len(CUTS)))
    return keys,np.array(rects,dtype=np.int32)


def kronecker(d, n):
    """Independent binary reciprocity evaluation at the actual translated address."""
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


def physical_probes(p, ds, stride, bykey):
    anchor=math.lcm(210,p*stride)
    touched=0
    for lo in (199,151**2,4*151**3-43):
        terms=[]
        for phase in range(p):
            count=0
            for a in range(lo,lo+22,2):
                x=a+phase*stride
                wave,slot=divmod(x,anchor)
                image=[]
                for d in ds:
                    u,r=divmod(x,d)
                    if wave*anchor+slot!=d*u+r:raise ValueError("Common-stride grid mismatch")
                    value=kronecker(-d,x)==-1 and kronecker(-d,x+2)==-1
                    if phase in (0,p-1):
                        later=kronecker(-d,x+anchor)==-1 and kronecker(-d,x+anchor+2)==-1
                        if later!=value:raise ValueError("Tail copy changed a physical character")
                    image.append(value);touched+=1
                count+=any(image)
            terms.append(count)
        if terms!=list(map(int,bykey["probe",lo][:p])):raise ValueError("Physical portfolio verification failed")
    return touched


def count_stats(values):
    s=sum(values);p=len(values)
    return s,p*sum(x*x for x in values)-s*s


def inspect_row(row,p):
    z=list(map(int,row)); xs=z[:p]; N=z[p]
    groups=np.array(z[p+1:],dtype=np.int64).reshape(3,2,3).tolist()
    origin, wins=groups[1],groups[2]
    assert groups[0][0][0]+groups[0][1][0]==N
    assert origin[0][0]+origin[1][0]==xs[0]
    assert all(0<=x<=N for x in xs)
    s,v=count_stats(xs)
    loss=xs[0]-sum(k[0] for k in wins)
    lower=(s-math.isqrt((p-1)*v)+p-1)//p
    margin=(s-p*loss)**2-(p-1)*v
    assert lower<=min(xs) and ((lower>loss)==(s>p*loss and margin>0))
    return [N,s,v,loss,lower,lower-loss],groups


def secant(before, after):
    n1,_,v1=before[:3];n2,_,v2=after[:3]
    return v2*n1*n1-v1*n2*n2


def stage_walk(p,prev,next_,left,tighten,extend):
    # s_2(J)-s_1(J) = new right strip - left clip - LPF promotions, for every phase J.
    arrays=[np.array(rr,dtype=np.int64) for rr in (prev,left,tighten,extend,next_)]
    x0,a,b,c,x2=arrays
    assert np.array_equal(x0-a-b+c,x2)
    stages=[x0,x0-a,x0-a-b,x2]
    return [[int(stage[p]), count_stats(list(map(int,stage[:p])))[1]] for stage in stages]


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--replay',action='store_true');args=ap.parse_args()
    if not __debug__:raise RuntimeError('Run with Python assertions enabled')
    history=json.loads((PREVIOUS/'twins.json').read_text())
    hist_mass=json.loads((PREVIOUS/'twins_mass.json').read_text())['rows']
    portfolios=[(r['p'],r['ds'],r['stride']) for r in history[0]['rows']]
    assert len(portfolios)==27 and len(QS)==26
    keys,req=requests();lib=native()
    cases=[]; shape={}; folds={}; controls=0; comparisons=0; probes=0
    for h in (2,4):
        for q in QS:
            facts=np.zeros(136,dtype=np.int64); U=h*q**3
            lib.twin_facts(q,U,facts.ctypes.data)
            N,l,u,miss,cc,w,deep,sq=map(int,facts[:8])
            assert N==(U-1-q*q)//2 and l==w+miss and w==l+u-N+cc
            tensor=facts[8:].reshape(2,8,8)
            assert int(tensor.sum())==N and int(tensor[:,1,1].sum())==w
            shape[h,q]=[h,q,U,math.isqrt(U),[N,l,u,miss,cc,w],deep,sq,
                        [[int(ch),int(lo),int(up),int(tensor[ch,lo,up])] for ch,lo,up in zip(*tensor.nonzero())]]
    for ix,(p,ds,stride) in enumerate(portfolios):
        other=np.array([-d//(p if p%4==1 else -p) for d in ds],dtype=np.int32)
        assert stride==math.lcm(*(d//p for d in ds)) and all(math.gcd(stride,d)*p==d for d in ds)
        output=np.empty((len(req),p+C),dtype=np.int64)
        lib.twin_portfolio(p,stride%p,other.ctypes.data,len(ds),req.ctypes.data,len(req),output.ctypes.data)
        bykey=dict(zip(keys, output))
        probes+=physical_probes(p,ds,stride,bykey)
        scales=[]
        for h in (2,4):
            for iq,q in enumerate(QS):
                stats=[]; groups=[];sec=[];walk=None
                for j,tag in enumerate(COLUMNS):
                    row=bykey[h,q,tag];summary,masses=inspect_row(row,p)
                    stats.append(summary);groups.append(masses)
                    pp=len(ds)
                    entry=folds.setdefault((h,pp,tag), [0,0,0,0,0,None])
                    entry[0]+=1;entry[1]+=summary[5]>0
                    if summary[2]:entry[2]+=summary[2]<p*p*summary[0]**2
                    entry[5]=summary[5] if entry[5] is None else min(entry[5],summary[5])
                    if tag not in ('odd','through13','rough'):
                        assert summary[3]==int(row[0]) and all(val==0 for ch in masses[2] for val in ch)
                    if iq:
                        prevrow=bykey[h,QS[iq-1],tag]
                        # Pearson variance scaled by p². All constants cancel in comparing V/N².
                        s0,v0=count_stats(list(map(int,prevrow[:p])))
                        n0=int(prevrow[p])
                        assert n0<summary[0] and v0>0 and summary[2]>0
                        delta=secant([n0,s0,v0],summary)
                        sec.append((delta>0)-(delta<0))
                        entry[3]+=1;entry[4]+=delta>=0
                    if h==2 and iq<len(history) and j<3:
                        hist=history[iq]['rows'][ix]['carriers'][j]
                        assert summary==[hist[k] for k in ('N','s','V','L','floor','surplus')]
                        assert hist['origin']==[ch[0] for ch in masses[1]]
                        if j==2:
                            old=hist_mass[iq]['records'][ix]['channels']
                            for arm in (0,1):
                                for lane in (0,1):
                                    jlane=lane^arm
                                    for g in (1,2):
                                        ct,lm,um=masses[g][jlane];mass=(lm,um)[arm]
                                        assert old[arm*2+lane][g-1]==[mass,mass+ct]
                            controls+=1
                        comparisons+=1
                # Disjoint pair-owner partition including W11; single-arm lanes overlap across arms.
                assert np.array_equal(bykey[h,q,'odd'],sum(bykey[h,q,x] for x in ('through13','W3','W5','W7','W11','W13')))
                if iq and len(ds)==3:
                    walk=stage_walk(p,bykey[h,QS[iq-1],'rough'],bykey[h,q,'rough'],
                                    *(bykey[h,q,x] for x in ('left','tighten','extend')))
                    assert (walk[-1][1]*walk[0][0]**2>=walk[0][1]*walk[-1][0]**2)==(sec[2]>=0)
                # Lane masses are stored as lower-, upper-arm floor numerators, count.
                # Carrier masses are common across portfolios and stored once.
                if ix==0: cases.append([h,q,[m[0] for m in groups]])
                else:
                    common=cases[(0 if h==2 else len(QS))+iq][2]
                    assert [m[0] for m in groups]==common
                scales.append([h,q,stats,[[m[1],m[2] if m[2][0][0]+m[2][1][0] else None] for m in groups],sec,walk])
        shape[ix]=[p,ds,stride,scales]
        print(f'portfolio {ix+1}/{len(portfolios)}',flush=True)
    data=dict(scales=list(QS),windows=[shape[h,q] for h in (2,4) for q in QS],channels=list(COLUMNS),
              support_convention='q^2 <= a, a+2<U, odd',mass_scale=BSCALE,
              schema=dict(window='h,q,U,isqrt(U),OMC,rough_Omega>=3,either_repeated,nonzero ordered (lower chi4 index,lower species,upper species,count)',
                          portfolio='p,conductors,stride,scales: h,q,stats,origin and origin-winner masses,secant debit signs,rough triple walk',
                          stats='N,s,V,L,floor,surplus; margin=(s-pL)^2-(p-1)V; strict requires s>pL',
                          mass='two lower-address lanes 1,3; each [count,floorLower,floorUpper]; null winners means two exact zero triples; upper lane exchanged. Each interval [floor,floor+count]/2^60',
                          debit_sign='sign(V2*N1^2-V1*N2^2); positive denotes negative log secant, zero denotes zero',
                          walk='rough triples: [N,V] old, after removing left clip, after removing newly barred owners, after right extension',
                          fold='heights,strict positive surplus,strict C1 eta>0,secants,nonpositive secants,minimum surplus'),
              physical_grid=grid_custody(lib),portfolios=[shape[i] for i in range(len(portfolios))],common_masses=cases,
              folds=[[h,k,t,*v] for (h,k,t),v in folds.items()],
              history=dict(carrier_comparisons=comparisons,full_chiral_comparisons=controls,independent_character_probes=probes))
    payload=encoding(data)
    if args.replay:
        if OUT.read_bytes()!=payload:raise RuntimeError('Twin receipt differs on fresh replay')
    else:OUT.write_bytes(payload)
    print(f'{len(payload)} bytes, sha256 {hashlib.sha256(payload).hexdigest()}',flush=True)


if __name__=='__main__':
    main()
