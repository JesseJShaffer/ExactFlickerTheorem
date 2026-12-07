"""Rebuild Gaussian intersections, rank horizon and first-owner counterexample."""
import argparse,csv,gzip,io,json,struct,subprocess,sys,tempfile
from fractions import Fraction
from hashlib import sha256
from math import isqrt,gcd,prod
from pathlib import Path
import numpy as np
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from intake import check
from selection import stage
BANDS=[(2,1000000),(1000001,1250000),(1250001,1500000),(1500001,1750000),(1750001,2000000),(3000000,3009999),(3380000,3389999)]
NAMES=['first_W','first_sub','sym_2sqrt','sym_sqrt_log2','sym_half_W','pronic_2sqrt','pronic_4sqrt','left_4sqrt','left_matched','whole','fan_best_W','fan_best_sub','physical_ordinary_best_W','physical_ordinary_best_sub','source_chosen_W','source_chosen_sub']
PREFIX='396454e715725ebb047d9d2fba44a7585a9dfcea0964a51587162145f6bb8284'
def gz(p,data):
    with p.open('wb') as f,gzip.GzipFile(fileobj=f,filename='',mode='wb',mtime=0,compresslevel=6) as z:z.write(data)
def index(arr,base):
    a=np.flatnonzero(arr);return None if not len(a) else int(a[0])+base
def numbers(p):return np.fromfile(p,dtype='<u4').reshape(-1,43)
def run(cached=None):
    check()
    with tempfile.TemporaryDirectory() as temp:
        tmp=Path(temp)
        for tag in ('fan','audit'):
            subprocess.run(['g++','-std=c++17','-O3','-fopenmp',str(HERE/(tag+'.cpp')),'-o',str(tmp/tag)],check=True)
        early=2;first_seen=None;allbands=[];firstrow=None;extra=None
        groups={}
        if not cached:stage(HERE.parent,tmp/"selection")
        for s,t in BANDS:
            ref='1' if s==2 else str(s)
            out=(cached if cached else tmp)/('r'+ref);trace=(cached if cached else tmp)/('s'+ref)
            if not cached:subprocess.run([str(tmp/'fan'),str(s),str(t),str(int(s==2)),str(out),str(trace),str(tmp/'selection')],check=True)
            d=numbers(out);assert d.shape[0]==t-s+1
            b=d[:,6].astype('i8');r9=d[:,9].astype('i8')
            high=index(b>=28,s)
            if high and first_seen is None:first_seen=high;firstrow=d[high-s,:10].tolist()
            groups[s]=(t,d[:,:10].copy())
            allbands.append(dict(N=[s,t],max_B6=int(b.max()),max_first=s+int(b.argmax()),first_B6_ge28=high,
                B6_ge28_count=int(np.count_nonzero(b>=28)),rank9_addresses=int(r9.sum()),first_rank9=index(r9>0,s),
                rounded_G7_loss_units=int(((b+56*r9)//28).sum()),ranks=d[:,:10].sum(axis=0).tolist()))
            if s==2:
                r=d[:,:9].astype('i8');pr=r[:,0];g5=pr-(r[:,4]+20*r[:,7]+105*r[:,8])//15
                assert sha256(r[:249999].astype('<u2').tobytes()).hexdigest()==PREFIX
                local={}
                for i,w in enumerate((24,210,2310)):
                    l5=d[:,10+i*2].astype('i8');l7=d[:,11+i*2].astype('i8')
                    assert np.all(l5>=g5) and np.all(l5<=pr) and np.all(l7==pr)
                    local[w]=dict(G5_units=int(l5.sum()),G5_gain=int((l5-g5).sum()),G5_lost=int((pr-l5).sum()),
                                  G5_exact=int(np.count_nonzero(l5==pr)),G7_exact=len(d),G7_units=int(l7.sum()))
                assert not d[:,40].any()
                sizes={}
                for i,k in enumerate(NAMES):
                    v=d[:,16+i]
                    sizes[k]={}
                    for m in (2,500,10000,100000):
                        z=v[m-2:];sizes[k][m]=dict(minimum=int(z.min()),first_min=m+int(z.argmin()),misses=int(np.count_nonzero(z==0)),primes=int(z.sum()))
                # Serializing the actual per-shell observables permits any re-aggregation.
                side=np.concatenate((d[:,:32],d[:,40,None]),axis=1);assert int(side.max())<65536
                gz(HERE/'million_fan_rows.u16.gz',side.astype('<u2').tobytes())
                raw=sorted((list(map(int,line)) for line in csv.reader(trace.open())),key=lambda x:x[:2])
                blob='N,segment,lo,exclusive_hi,W,fan_size,absorbed,Phi,Dmed,Dsingle,split_tail_bank,primes\n'+''.join(','.join(map(str,x))+'\n' for x in raw)
                gz(HERE/'deep_segments.csv.gz',blob.encode())
                last={NAMES[x[1]]:dict(zip(('lo','upper_exclusive','W','fan_size','absorbed','Phi','Dmed','Dsingle','split_tail_bank','primes'),x[2:])) for x in raw if x[0]==1000000}
                extra=dict(local=local,segments=sizes,N1000000=last,whole_primes=int(pr.sum()),whole_G5=int(g5.sum()),wide_masked_U6_excess_units=int(d[:,40].sum()),deep_rows=len(raw))
        assert first_seen==1475884
        prod9=prod((5,13,17,29,37,41,53,61,73));n9=isqrt(prod9);reps=[]
        for j in range(9):
            a=n9-j;k=isqrt(prod9-a*a)
            if k*k+a*a==prod9 and gcd(k,a)==1 and (k+a)%2:reps.append([j,k])
        assert reps and n9==3387171
        spots=[10000,16384,100000,1000000,1000001,first_seen-1,first_seen,first_seen+1,2000000,3000000,n9-1,n9,n9+1]
        text=subprocess.check_output([str(tmp/'audit'),*map(str,spots)],text=True)
        audited={};ncells=0;falseH=0
        for line in csv.reader(io.StringIO(text)):
            n,*v=map(int,line);a=[v[i]+v[10+i] for i in range(10)]
            start=next(k for k in groups if k<=n<=groups[k][0]);assert a==groups[start][1][n-start].tolist()
            ncells+=v[20];falseH+=v[23]
            if n in spots:audited[n]=dict(B=a,mask_nonempty=v[20],B5_units=v[21],nonzero_B5_groups=v[22],uncorrected_false_units=v[23])
        assert audited[n9]['uncorrected_false_units']==1
        result=dict(deep_segment_order=NAMES[:12],evidence_class='finite_exact_and_conditional_integer_geometry',columns_first_10='B0..B9',
          million_file_columns=['B0..B9','G5,G7 at 24,210,2310','16 physical prime counts in segment order','whole-fan wide masked excess'],
          segment_order=NAMES,bands=allbands,first_B6=first_seen,first_B6_row=firstrow,first_rank9=dict(N=n9,x=prod9,
          primitive_j_k=reps,sources=[5,13,17,29,37,41,53,61,73],wave73=divmod(prod9,73),wave64=divmod(prod9,64)),
          independent_checks=dict(shells=len(text.splitlines()),tile_source_groups=ncells,uncorrected_false_units=falseH,points=audited),million=extra)
        (HERE/'RESULTS.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
        print('Gaussian fan: one million segment comparisons, continuous rank horizon two million; product threshold and 64-wide source debit independently verified.')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--cached',type=Path);run(p.parse_args().cached)
