"""Post-opening Gaussian medium-layer replay, independent physical multiple sieve."""
import gzip
import json
import subprocess
import sys
import tempfile
from hashlib import sha256
from pathlib import Path

import numpy as np

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT))
sys.path.insert(0,str(ROOT/'w3_rank'))
from intake import check
from selection import stage

SEGS=['first_W','first_sub','sym_2sqrt','sym_sqrt_log2','sym_half_W','pronic_2sqrt','pronic_4sqrt','left_4sqrt','left_matched','whole','fan_best_W','fan_best_sub','physical_ordinary_best_W','physical_ordinary_best_sub','source_chosen_W','source_chosen_sub']
COLS=['N','segment','lo_offset','exclusive_hi_offset','W','last_head','fan_size','absorbed','Phi','Dmed','Dsingle','split_tail_bank','physical_primes','naive_medium_source_cap']+[f'medium_B{i}' for i in range(9)]+[f'{g}_{b}' for b in ('pooled',24,210,2310) for g in ('G5','G7')]+[f'{g}_{b}' for b in ('64','W') for g in ('masked_U6','nonzero_rank5_cells','max_B5_cell')]

def compressed(path,rows):
    # Column-first unsigned deltas modulo 2^32, little-endian byte planes.
    with path.open('wb') as f,gzip.GzipFile(fileobj=f,mode='wb',filename='',mtime=0,compresslevel=6) as z:
        for col in rows.T:
            d=np.empty(len(col),dtype='<u4')
            d[0]=col[0];np.subtract(col[1:],col[:-1],out=d[1:])
            z.write(d.view('u1').reshape(-1,4).T.tobytes())

def run():
    check()
    deep=ROOT/'w3_rank/deep_segments.csv.gz'
    with gzip.open(deep,'rt') as f:
        original=np.loadtxt(f,delimiter=',',skiprows=1,dtype='<u8').reshape(-1,12,12)
    ns=original[:,0,0].astype('i8')
    assert np.all(original[:,:,1]==np.arange(12))
    with gzip.open(ROOT/'w3_rank/million_fan_rows.u16.gz','rb') as f:
        prime_rows=np.frombuffer(f.read(),'<u2').reshape(999999,33)[ns-2,16:32].astype('<u8')
    assert np.array_equal(prime_rows[:,:12],original[:,:,11])
    with tempfile.TemporaryDirectory() as t:
        tmp=Path(t)
        stage(ROOT,tmp/'sel')
        sels=np.fromfile(tmp/'sel',dtype='<u4').reshape(999999,4)[ns-2].astype('<u8')
        inp=np.zeros((len(ns),16,12),dtype='<u8'); inp[:,:12,:]=original
        for j in range(4):
            i=j%2; r=inp[:,12+j,:];r[:,0]=ns;r[:,1]=12+j;r[:,4]=original[:,i,4]
            r[:,2]=original[:,i,2]+sels[:,j]*r[:,4]
            r[:,3]=r[:,2]+r[:,4];r[:,11]=prime_rows[:,12+j]
            assert np.all(r[:,2]>ns*ns) and np.all(r[:,3]<=(ns+1)**2)
        inp.tofile(tmp/'rows')
        subprocess.run(['g++','-std=c++17','-O3',str(HERE/'medium.cpp'),'-o',str(tmp/'medium')],check=True)
        subprocess.run([str(tmp/'medium'),str(tmp/'rows'),str(tmp/'out')],check=True)
        raw=np.fromfile(tmp/'out',dtype='<u4').reshape(len(ns),16,len(COLS))
    assert np.all(raw[:,:,14:23].sum(axis=2)==raw[:,:,8])
    assert np.array_equal(raw[:,:,12],prime_rows)
    assert np.array_equal(raw[:,:,25:31:2]>=raw[:,:,23,None],np.ones_like(raw[:,:,25:31:2],dtype=bool))
    assert (raw[:,:,26:31:2]>=raw[:,:,24,None]).all()
    rows=raw.reshape(-1,len(COLS))
    table=HERE/'medium_rows.u32d.gz'
    compressed(table,rows)
    def summary(a):
        def sums(j):return int(a[:,j].sum())
        return dict(rows=len(a),physical_prime_sum=sums(12),Phi_sum=sums(8),exact_Dmed_sum=sums(9),Dsingle_sum=sums(10),naive_medium_cap_sum=sums(13),medium_rank_histogram=[sums(k) for k in range(14,23)],medium_clear_bounds={b:[sums(i),sums(i+1)] for b,i in zip(('pooled','24','210','2310'),(23,25,27,29))},masked_U6={b:dict(cap_sum=sums(i),nonzero_rank5_cell_sum=sums(i+1),largest_rank5_charge=int(a[:,i+2].max()),rows_exact=int(np.count_nonzero(a[:,i]==a[:,9]))) for b,i in (('64',31),('W',34))})
    result=dict(evidence_class='post_opening_finite_exact_crosscheck',source='deep_segments.csv.gz plus four ordinary W1 selectors intersected with the primitive fan',shells=len(ns),N_grid='2..16384 inclusive; 32768,65536,131072,262144,524288,1000000',rows=len(rows),upstream_four_layer_rows_matched=len(ns)*12,upstream_physical_prime_rows_matched=len(rows),table=table.name,sha256=sha256(table.read_bytes()).hexdigest(),shape=list(rows.shape),columns=COLS,segment_order=SEGS,by_segment={name:summary(raw[:,i,:]) for i,name in enumerate(SEGS)},all=summary(rows))
    (HERE/'RESULTS.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print('Gaussian layer product:',len(rows),'segment rows;',result['sha256'])

if __name__=='__main__':run()
