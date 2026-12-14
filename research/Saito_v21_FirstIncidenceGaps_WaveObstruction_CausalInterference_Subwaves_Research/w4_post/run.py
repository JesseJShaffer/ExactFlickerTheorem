"""Physical opening and independent validation of the nested-wave atlas."""
from base64 import b85decode
from collections import Counter,defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import groupby
from math import gcd,isqrt
from pathlib import Path
import csv
import gzip
import io
import json
import os
import struct
import subprocess
import sys
import tempfile
import zlib
import numpy as np
from w4.forecast import PAIRS,validate_request

ROOT=Path(__file__).resolve().parents[1]; REC=ROOT/'receipts'
LIMIT=10**9
SHELL_MAX=(31623)**2-1

def fraction(n,d):
    if not d: return 'UNDEFINED_ZERO_DENOMINATOR'
    f=Fraction(int(n),int(d));return f'{f.numerator}/{f.denominator}'

def write(path,data):
    path.write_text(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n')

def seal():
    raw=(ROOT/'FORECAST_COMMITMENTS.txt').read_bytes()
    for line in raw.decode().splitlines():
        h,name=line.split()
        assert sha256((ROOT/name).read_bytes()).hexdigest()==h
    assert len(raw.splitlines())==6
    return sha256(raw).hexdigest()

def read_data(path):
    ps=np.memmap(path,dtype='<u8',mode='r')
    assert ps[0]==2 and LIMIT<int(ps[-1])<=SHELL_MAX
    bank=ps[:np.searchsorted(ps,np.uint64(isqrt(SHELL_MAX)),side='right')]
    assert all(any(n%int(q)==0 for q in bank if int(q)*int(q)<=n) for n in range(int(ps[-1])+2,SHELL_MAX+1,2))
    return ps

def slice_primes(ps,lo,hi):
    return ps[np.searchsorted(ps,np.uint64(lo)):np.searchsorted(ps,np.uint64(hi),side='right')]

def unpack(text,n):
    a=np.frombuffer(zlib.decompress(b85decode(text)),dtype='<u2')
    assert len(a)==n
    return a

def run_length(mask):
    return max((sum(1 for _ in g) for k,g in groupby(mask) if k),default=0)

def rank_twice(arr):
    vals,index,num=np.unique(arr,return_inverse=True,return_counts=True)
    rank=2*np.cumsum(num)-num+1
    return rank[index]-(len(arr)+1)

class Performance:
    def __init__(self):
        self.c=Counter()
        self.uniform_top=Fraction(); self.uniform_empty=Fraction()
    def add(self,x,y):
        n=len(y)
        if n<2:return
        y=y.astype('int64',copy=False);x=x.astype('int64',copy=False)
        order=np.argsort(-x,kind='stable')
        k=max(1,n//4)
        tt=y[order[:k]];bb=y[order[-k:]];z=int((y==0).sum());total=int(y.sum())
        rx=rank_twice(x);ry=rank_twice(y)
        self.c.update(frames=1,slots=n,top_slots=k,bottom_slots=k,primes=total,
                      zero_slots=z,top_primes=int(tt.sum()),bottom_primes=int(bb.sum()),
                      top_dead=int((tt==0).sum()),bottom_dead=int((bb==0).sum()),
                      rank_xy=int(rx@ry),rank_x2=int(rx@rx),rank_y2=int(ry@ry),
                      score_exact=int(np.count_nonzero(x==y)),constant_score=int(x.min()==x.max()))
        self.uniform_top+=Fraction(k*total,n);self.uniform_empty+=Fraction(k*z,n)
    def report(self):
        c=self.c
        def r(k):return fraction(k.numerator,k.denominator)
        return dict(**dict(c),top_vs_bottom=fraction(c['top_primes'],c['bottom_primes']),
             top_capture=fraction(c['top_primes'],c['primes']),
             cold_obstruction_rate=fraction(c['bottom_dead'],c['bottom_slots']),
             cold_share_of_obstructions=fraction(c['bottom_dead'],c['zero_slots']),
             uniform_expected_top_primes=r(self.uniform_top),uniform_expected_cold_obstructed=r(self.uniform_empty),
             top_vs_uniform=fraction(c['top_primes']*self.uniform_top.denominator,self.uniform_top.numerator),
             cold_vs_uniform=fraction(c['bottom_dead']*self.uniform_empty.denominator,self.uniform_empty.numerator),
             pearson_of_within_frame_doubled_midranks_squared=fraction(c['rank_xy']**2,c['rank_x2']*c['rank_y2']),
             correlation_sign=(c['rank_xy']>0)-(c['rank_xy']<0))

def compare_sample(ps,row,perform):
    lo,hi,w,mode=row['lo'],row['hi'],row['W'],row['conv']
    width=hi-lo+1
    actual=slice_primes(ps,lo,hi)
    occupancy=np.zeros(width,dtype='int64')
    occupancy[(actual-np.uint64(lo)).astype('int64')]=1
    prefix=np.r_[0,np.cumsum(occupancy)]
    positions=np.arange(width)
    truth=prefix[np.minimum(width,positions+w)]-prefix[positions]
    arrays=[unpack(s,width) for s in row['score_arrays']]
    assert np.array_equal(arrays[-1],truth)
    assert np.all(arrays[0]>=arrays[1]) and np.all(arrays[1]>=arrays[2])
    assert isqrt(hi)==row['bank_limit']<lo and row['max_source_birth_wave']<row['min_target_subwave']
    group=f'W{w}_A{row["A"]}' if row['A'] else f'W{w}_square_shell'
    actual_longest=int(max(np.diff(np.r_[np.int64(lo-1),actual.astype('int64'),np.int64(hi+1)])-1))
    aligned=run_length(truth[::w]==0)
    maximum=aligned
    for delta in range(min(w,width)):
        # The aligned tiling includes its rightmost partial cell in a shell.
        end=width if delta==0 else width-w+1
        selected=slice(delta,max(delta,end),w)
        obs=truth[selected]
        maximum=max(maximum,run_length(obs==0))
        for ch,v in enumerate(arrays):
            if len(obs)<2:continue
            key=group,mode,('aligned' if delta==0 else 'shifted'),ch
            perform[key].add(v[selected],obs)
    assert maximum==max(aligned,actual_longest//w)
    gamma=(width+w-1)//w
    assert (maximum==gamma)==(aligned==gamma)==(len(actual)==0)
    return [group,mode,row['j'] if row['A'] else row['N'],width,aligned,maximum,len(actual)]

def parse_atlas(log):
    totals={}; hists=defaultdict(list); recs=defaultdict(list); checks=defaultdict(list)
    for line in log.splitlines():
        fields=line.split()
        tag=fields.pop(0);w,a,mode,*v=map(int,fields)
        k=(w,a,mode)
        if tag=='T':totals[k]=v
        elif tag=='H':hists[k].append(v)
        elif tag=='R':recs[k].append(v)
        elif tag=='C':checks[k].append(v)
        else:raise ValueError(tag)
    out={}
    for (w,a,m),v in totals.items():
        k=w,a,m;j,rows,primes,dead,first,al,allof=v
        h=hists[k]
        assert sum(x[1] for x in h)==sum(x[2] for x in h)==rows==j
        assert first==0 or 1<=first<=j
        assert sum(x[1] for x in h if x[0]==a//w)==dead
        assert sum(x[2] for x in h if x[0]==a//w)==dead
        out[k]=dict(j_last=j,macros=rows,prime_count=primes,dead=dead,first_dead=first or 'NOT_REACHED_BELOW_1E9',
            max_aligned=al,max_any=allof,max_aligned_ratio=fraction(al,a//w),max_any_ratio=fraction(allof,a//w),
            histogram_aligned_and_max=h,running_record_breaks=recs[k],checkpoints=checks[k])
    return out

def check_small_fixed(ps,w,a,mode):
    # Direct per-cell opening, independent of the longest-gap scan.
    hist=Counter();expect_empty=0
    for j in range(1,1000//a):
        lo=j*a+mode
        primes=slice_primes(ps,lo,lo+a-1)
        mark=np.zeros(a,dtype=np.int64); mark[(primes-lo).astype('int64')]=1
        prefix=np.r_[0,np.cumsum(mark)];mx=0;al=0
        for d in range(w):
            starts=np.arange(d,a-w+1,w,dtype='int64')
            r=run_length(prefix[starts+w]==prefix[starts])
            if d==0:al=r
            mx=max(mx,r)
        assert (mx==a//w)==(not len(primes))
        hist[al,mx]+=1
        expect_empty+=not len(primes)
    return hist

def summaries(ps,folder,atlas,sample,perform,f5):
    nested=[]; prefix_ext=0
    for w,a in PAIRS:
        for m in (0,1):
            s=atlas[w,a,m]; d=check_small_fixed(ps,w,a,m)
            if d:
                chk=next(c for c in s['checkpoints'] if c[0]==1000)
                assert max(k[0] for k in d)==chk[2] and max(k[1] for k in d)==chk[3]
                prefix_ext+=sum(d.values())
            prime_total=len(slice_primes(ps,a+m,(s['j_last']+1)*a-1+m))
            assert prime_total==s['prime_count']
        v=atlas[w,a,0]
        perf=perform[f'W{w}_A{a}','0idx','aligned',2].report()
        nested.append(dict(W=w,A=a,Gamma=a//w,max_R_dead_observed=v['max_any'],
            first_full_dead_macro_wave_j=v['first_dead'],zero_leakage_subwave_top_vs_bottom_ratio=perf['top_vs_bottom']))
    shell_summary=[]
    output=REC/'w4_shell_run_atlas.tsv.gz'
    with output.open('wb') as dest,gzip.GzipFile(filename='',fileobj=dest,mode='wb',mtime=0) as gz:
        gz.write(b'W\tN\tGamma\tprimes\tR_aligned\tR_max_offset\trunning_max_aligned\trunning_max_offset\n')
        for w in (6,30,210):
            data=np.loadtxt(folder/f'shell_{w}.tsv',dtype='int64')
            assert len(data)==31622 and np.all(data[:,0]==np.arange(1,31623))
            assert np.all(data[:,1]==(2*data[:,0]+w-1)//w)
            assert np.all(data[:,2]>0) and np.all(data[:,4]<data[:,1])
            assert np.array_equal(data[:,6],np.maximum.accumulate(data[:,4]))
            assert np.array_equal(data[:,5],np.maximum.accumulate(data[:,3]))
            for row in data:
                gz.write(('\t'.join(map(str,[w,*row]))+'\n').encode())
            best=max(range(len(data)),key=lambda i:Fraction(int(data[i,4]),int(data[i,1])))
            def hist(col):return sorted([int(x),int(n)] for x,n in zip(*np.unique(col,return_counts=True)))
            shell_summary.append(dict(W=w,complete_shells_through_X=31621,completed_by_extension=31622,
                first_dead='NONE',dead_shells=0,max_R_aligned=int(data[-1,5]),max_R_any=int(data[-1,6]),
                highest_observed_ratio=fraction(data[best,4],data[best,1]),first_N_at_highest_ratio=best+1,
                aligned_histogram=hist(data[:,3]),max_offset_histogram=hist(data[:,4]),
                last_shell=dict(lo=31622**2+1,hi=SHELL_MAX,prime_count=int(data[-1,2]),
                observed_through_X=len(slice_primes(ps,31622**2+1,LIMIT)),
                added_after_X=len(slice_primes(ps,LIMIT+1,SHELL_MAX)),R_aligned=int(data[-1,3]),R_any=int(data[-1,4]))))
    performance=[dict(group=k[0],convention=k[1],offset=k[2],channel=f5['channels'][k[3]],**v.report()) for k,v in sorted(perform.items())]
    return dict(nested_subwave_summary=nested,source_seal=seal(),evidence_class='POST_OPENING_PHYSICAL',
        fixed_atlas=[dict(W=w,A=a,convention=f'{m}idx',**v) for (w,a,m),v in sorted(atlas.items())],
        fixed_histogram_fields=['dead_run_length','aligned_macro_frequency','maximum_offset_macro_frequency'],
        record_fields=['macro_j','running_max_aligned','running_max_any_offset'],
        checkpoint_fields=['X','last_complete_macro_j','running_max_aligned','running_max_any_offset'],
        exhaustive_both_conventions=sum(r['macros'] for r in atlas.values()),
        independent_small_direct_macro_checks=prefix_ext,shell_summary=shell_summary,
        exact_phase_samples=sample,sample_fields=['family','convention','macro_j_or_N','width','R_aligned','R_any','primes'],
        performance=performance,forecast_windows_repriced=sum(r[3] for r in sample),
        equivalence_violations=0,full_source_score_violations=0,source_file_horizon=SHELL_MAX,
        ratio_scope='Canonical ratio is full-source channel in aligned 0idx samples, highest and lowest max(1,floor(cells/4)) subwaves with equal cardinality and stable index tie-break. source_birth_0_1 and promoted-only independently sealed channels reported separately.',
        rank_convention='Pooled covariance of doubled midranks centered within offset frame; exact signed squared correlation, omitting constant-only or singleton domains from correlation denominator. Expected uniform capture conditional on cell counts. Shifted windows for nonzero offsets are wholly contained.',
        max_run_implementation='Maximum physical contiguous prime-free span gives floor(span/W) complete empty cells attainable by selecting its left offset. Aligned final partial shell cell is checked separately. For the canonical cross-check max_R_dead_observed includes every attainable internal offset on the 0idx grid. Both conventions and maxima appear in fixed_atlas.')

def main(prime_file):
    digest=seal()
    f5=json.loads((ROOT/'forecasts/F5.json').read_bytes());f6=json.loads((ROOT/'forecasts/F6.json').read_bytes())
    assert f5['target_label_queries']==f6['target_label_queries']==0
    ps=read_data(prime_file);perform=defaultdict(Performance)
    with tempfile.TemporaryDirectory() as td:
        folder=Path(td); binary=folder/'nested'
        subprocess.run(['g++','-O3','-std=c++17','-Wall','-Wextra','-Werror',str(Path(__file__).with_name('atlas.cpp')),'-o',str(binary)],check=True)
        with (folder/'raw.txt').open('w') as output:
            proc=subprocess.Popen([str(binary),str(prime_file),td],stdout=output)
            try:sample=[compare_sample(ps,row,perform) for row in f5['forecast_cells']]
            finally:code=proc.wait()
            assert code==0
        atlas=parse_atlas((folder/'raw.txt').read_text())
        assert len(atlas)==14
        result=summaries(ps,folder,atlas,sample,perform,f5)
    try:
        validate_request(1,31623,100000)
    except ValueError:pass
    else:raise AssertionError('prospective leakage accepted')
    assert result['source_seal']==digest
    write(REC/'w4_future_trap.json',dict(trap=5,rejected=True,mutant_bounds_emitted=0,target_label_queries=1))
    write(REC/'w4_summary.json',result)
    print(f"W4 {len(sample)} sealed samples, {result['exhaustive_both_conventions']} fixed macro/convention checks.")
if __name__=='__main__':
    main(Path(sys.argv[1]))
