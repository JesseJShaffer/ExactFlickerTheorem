"""Exhaust every square interval to a witnessed upper bound; independently reprice the onset band."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from math import isqrt,prod
from pathlib import Path
import json,os,subprocess,tempfile
import numpy as np
from target_control import binary as target_binary
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
UPPER=isqrt(19553**3)+20000
CUTS=(500000,1000000,1500000,2000000,2300000,2500000,2650000,UPPER)
def out(name,obj):
    (ROOT/'receipts'/name).write_text(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n')
def sealed():
    lines=(ROOT/'FORECAST_COMMITMENTS.txt').read_text().splitlines()
    assert len(lines)==8 and all(sha256((ROOT/p).read_bytes()).hexdigest()==h for h,p in (x.split() for x in lines))
def compile_to(td):
    cmds=[('semirank','semirank.cpp',[]),('fullrank','scan.cpp',['-DSAITO_BLOCK_BYTES=262144'])]
    for dest,src,extra in cmds:
        subprocess.run(['g++','-std=c++17','-O3','-march=native','-fopenmp',*extra,str(HERE/src),'-o',str(td/dest)],check=True)
def call(binary,args,threads):
    subprocess.run([str(binary),*map(str,args)],check=True,env=dict(os.environ,OMP_NUM_THREADS=str(threads)))
def primary(td):
    a=8
    for b in CUTS:
        call(td/'semirank',[a,b,td/f'{a}_{b}.bin','both'],7);a=b+1
def independent_targets(ns,threads=7):
    ns=sorted(set(ns));exe=target_binary()
    def batch(group):
        args=list(map(str,group));modes=['nibble','lpf']
        results=[subprocess.check_output([exe,mode,*args]) for mode in modes]
        assert results[0]==results[1]
        rows=[]
        for n,r in zip(group,results[0].splitlines(),strict=True):
            nn,C,q,count,bad,m,*f=map(int,r.split())
            assert n==nn and 10*count<=C and (not bad or (prod(f)==m and min(f)>q and len(f)>=3 and n*n<m<=n*n+2*n))
            rows.append([n,C,q,count,bad,m,f])
        return rows
    with ThreadPoolExecutor(threads) as pool:
        return [r for group in pool.map(batch,[ns[i:i+32]for i in range(0,len(ns),32)])for r in group]
def finish(pieces,td):
    a=8;segments=[];arrays=[];candidates=[]
    for b in CUTS:
        p=pieces/f'{a}_{b}.bin';v=np.fromfile(p,dtype='<i4').reshape(-1,3)
        assert len(v)==b-a+1 and np.array_equal(v[:,0],np.arange(a,b+1))
        assert np.all((v[:,1]>=v[:,2])&(v[:,2]>=0))
        signed=10*v[:,2]-v[:,1]
        risk=(v[:,1]>0)&(signed<=0)
        candidates.extend(map(int,v[risk,0]));arrays.append(v)
        segments.append(dict(first=a,last=b,rank_rows=len(v),crossings=int(risk.sum()),sha256=sha256(p.read_bytes()).hexdigest()))
        a=b+1
    raw=np.concatenate(arrays);cross=candidates[0]
    assert len(raw)==UPPER-7 and np.array_equal(raw[:,0],np.arange(8,UPPER+1))
    # Generate ordered prime triples only where their least factor could exceed the
    # rank. For each ambiguous shell use two square-cutoff slot receivers that
    # count every multiplicity, including four and higher.
    first=None;rows=[]
    for i in range(0,len(candidates),32):
        if first and candidates[i]>first+20000:break
        rs=independent_targets([n for n in candidates[i:i+32] if not first or n<=first+20000])
        for r in rs:
            n,C,q,count,bad,m,f=r
            assert C==raw[n-8,1] and q**3<=n*n+2*n
            if bad and first is None:first=n
            if first is None or n<=first+20000:rows.append(r)
    assert first and first+20000<=UPPER
    end=first+20000
    # The second dense algorithm uses the full prime sieve and a separate
    # small-prime mask; the first uses a semiprime product/quotient rank bank.
    path=td/'check.bin';call(td/'fullrank',[cross,end,path],7)
    other=np.fromfile(path,dtype='<i4').reshape(-1,3)
    assert np.array_equal(raw[cross-8:end-7],other)
    # A numerical floor proposed in the mission receives a separate direct test.
    l,h=2438993,2447999;floorpath=td/'floor.bin'
    call(td/'semirank',[l,h,floorpath,'floor18500'],3)
    below=np.fromfile(floorpath,dtype='<i4').reshape(-1,3)[:,1];part=raw[l-8:h-7]
    reject=part[10*(part[:,1]-below)<=part[:,1],0].tolist()
    sentinels=[8,32,128,2048,150000,262144,1000000,1500000,2438993,cross-1,cross,first,first+1,end,isqrt(19553**3)]
    if reject:sentinels.append(reject[0])
    checks=independent_targets(sentinels)
    for n,C,q,count,bad,m,f in checks:
        rawC,above=map(int,raw[n-8,1:]);assert rawC==C
        assert ((10*above<=C)==(q**3<=n*n+2*n)) if C else True
    if reject:assert next(r for r in checks if r[0]==reject[0])[2]<18500
    # On n=1..7 there is no wheel-30 composite. The first candidate is 7^2,
    # omitted at the square seam, and the next possible product is 7*11.
    assert 6**2+2*6 < 7**2 and 7**2+2*7<7*11
    firstrow=next(r for r in rows if r[0]==first)
    xrow=next(r for r in rows if r[0]==cross)
    obj=dict(evidence_class='RETROSPECTIVE_CONTROL',W=30,scout_upper_prime_cube=19553,
             proof_prefix=[1,UPPER],empty_initial_quantiles=list(range(1,8)),dense_primary_rows=len(raw),
             rank_columns=['N','wheel_composites','least_prime_strictly_above_cube_root'],
             segment_digests=segments,first_cube_crossing=xrow,first_strict_failure=firstrow,
             onset_band=[cross,end],independent_dense_rank_rows=len(other),independent_dense_sha256=sha256(path.read_bytes()).hexdigest(),
             strict_failures_before_break=0,extra_shells_after_break=20000,rank_crossing_rows_to_end=len(rows),
             strict_failed_shells_through_end=sum(r[4]>0 for r in rows),strict_failed_members_through_end=sum(r[4] for r in rows),
             floor18500_test=dict(range=[l,h],number_of_violations=len(reject),first_violation=reject[0]if reject else None),
             direct_dual_engine_controls=checks)
    out('w4_first_break.json',obj)
    out('w4_critical_rows.json',dict(evidence_class='RETROSPECTIVE_CONTROL',columns=['N','C','q90','strict_tail','strict_bad','least_strict_bad','factors_of_least'],rows=rows))
    return obj
def main():
    sealed()
    with tempfile.TemporaryDirectory() as tmp:
        td=Path(tmp);compile_to(td);primary(td);report=finish(td,td)
        print('W30 first crossing and strict failure:',report['first_cube_crossing'],report['first_strict_failure'])
if __name__=='__main__':main()
