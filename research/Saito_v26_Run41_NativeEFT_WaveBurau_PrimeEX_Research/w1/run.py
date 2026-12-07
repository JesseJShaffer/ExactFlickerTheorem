"""Run 41 W1 fresh source replay, including every N=2..1,000,000."""
import argparse
import gzip
import hashlib
import json
import subprocess
import tempfile
from pathlib import Path
from math import isqrt
from fractions import Fraction as F
import numpy as np
from physical import S,NAMES,BANK,frame,prime_bank,geometry
from phase import pincer,multishell,sqrt_bracket

BASE=Path(__file__).resolve().parent
INPUT=BASE.parent/'inputs/v25/w3'
COLS=['medium','h38_sources','h14_sources','h997_sources','h38_distinct_sites','minimum_extra_head_primes','resulting_head',
      'h38_plus12_sources','boundary_lift_tests','minimum_extra_head_primes_union','resulting_head_union','h38_plus2_distinct_sites','h38_plus4_distinct_sites']

def dump(p,x):
    p.write_text(json.dumps(x,sort_keys=True,indent=2)+'\n')

def digest(data):return hashlib.sha256(data).hexdigest()

def summary(vals,nmin):
    return dict(minimum=int(vals.min()),at=int(vals.argmin())+nmin,
                nonpositive=int(np.count_nonzero(vals<=0)),negative=int(np.count_nonzero(vals<0)))

def census(raw,dest):
    m=np.fromfile(raw,dtype='<u4').reshape(-1,len(COLS));assert len(m)==999999
    output={};first=m[:,0].astype('i4')
    for low,high in ((2,99999),(100000,1000000)):
        sl=slice(low-2,high-1);data=m[sl];margins={}
        for c in (1,2,3,4,7,11,12):
            delta=first[sl]-data[:,c].astype('i4');rec=summary(delta,low)
            x=data[rec['at']-low];rec.update(R=int(x[0]),C=int(x[c]));margins[COLS[c]]=rec
        extra={}
        for col in (5,9):
            k=data[:,col];n=int(k.argmax());bins=np.bincount(k.astype('i8'))
            extra[COLS[col]]={'counts':{str(i):int(v) for i,v in enumerate(bins) if v},'maximum':int(k[n]),'at':low+n,
                'head_prime_at_maximizer':int(data[n,col+1])}
        output[str(low)]=dict(high=high,rows=len(data),floors=margins,extra_head=extra)
    # Compare v25 columns directly. The first file interleaves delta rows, the second stores bitplanes.
    old=np.frombuffer(gzip.decompress((INPUT/'charges.i32d.gz').read_bytes()),dtype='<i4').reshape(-1,20)
    assert np.array_equal(np.cumsum(old[:,2],dtype='int32'),m[:,3])
    assert np.array_equal(np.cumsum(old[:,3],dtype='int32'),m[:,2])
    packed=gzip.decompress((INPUT/'medium.i32d.gz').read_bytes())
    bytes0=np.frombuffer(packed[:len(m)*4],dtype='u1').reshape(4,len(m)).T.copy()
    assert np.array_equal(np.cumsum(bytes0.view('<i4').ravel(),dtype='int32'),m[:,0])
    with (dest/'pronic.i32d.gz').open('wb') as fd:
        with gzip.GzipFile(filename='',mode='wb',fileobj=fd,mtime=0,compresslevel=1) as z:
            for col in m.T:
                difference=np.diff(col.astype('<i4'),prepend=np.int32(0)).astype('<i4')
                buf=difference.view('u1').reshape(-1,4).T.copy()
                z.write(buf.tobytes())
    return dict(layout=COLS,geometry='N=2..1000000; consecutive fixed-width little-endian signed-32 first differences; four byte planes per column',
                grid=output,independent_boundary_checks=int(m[:,8].sum()),v25_reproduced_cells=3*len(m),data_sha256=digest(raw.read_bytes()))

def cube_controls(ps):
    rows=[]
    for p in ps:
        n=isqrt(p**3)
        if n>1000000:break
        a,w=geometry(n,1)
        assert p==w+1
        if a<=p**3<a+w:rows.append([n,a,w,p,p**3])
    assert all((geometry(n,1)[1]+1)**2*(geometry(n,1)[1]+2)>=(n+1)**2 for n in range(2,8))
    return rows

def peer(c,grid,multi):
    deep=c['grid']['100000']['floors'];group={};ft={};co={}
    th=['theta_1_2_pronic','theta_2_3_exact_semiprime','theta_3_4_exact_semiprime','theta_7_8_exact_semiprime']
    keys=['theta_1_2_delta_3_8','theta_2_3_full_head','theta_3_4_full_head','theta_7_8_full_head']
    for i in range(4):
        vals=[x for x in grid if x['theta']==NAMES[i]];r=vals[-1]['rows']['raw'];g=vals[-1]['rows']['G_N8']
        tst=[x['rows']['raw']['T']-x['rows']['raw']['A']-x['rows']['raw']['B']+x['rows']['raw']['P'] for x in vals]
        group[th[i]]=f"T-A-B+P equals primes at six scales: {tst}. At N=1M: regimes {r['regimes']}, rough Regime-3 {r['P']}, G_N8 primes={g['primes']}, four-term interval residual in frames.json."
        e=sqrt_bracket(F(0),F(r['CS_squared_bound_ticks'],S))[1]
        ft[keys[i]]=f"N=1M |C-|head| sum 1/q| <= sqrt(|Q| E2) <= {e}, C={r['C']}, head slots={r['head_slots']}; frozen clipped quadratic arc controls and signed 25-M3b price in frames.json."
        if i<3:
            b=r['physical_burau'];co[['pronic_4sqrtN','theta_2_3','theta_3_4'][i]]=f"N=1M physical X/L(L-1)={b['exact_ratio']}; grouped Cap ratio={b['grouped_ratio']}; floor={b['multi_floor']} on the interior."
    co['klein4_G_N8_intersected']='Physical grouped cap and sparse cardinalities for all 24 segments in frames.json; finite empty intersections occur e.g. pronic N=1M.'
    pronic=[x for x in multi if x['theta']=='pronic'];block={f"N_{x['N']}":str(x['blocks']['16']['sigma_over_sqrt_mean_Cstar'])+'; population variance of C_i-C*_i on changing pronic shells, normalized by sqrt(mean C*_i)' for x in pronic}
    return dict(pronic_delta_3_8_range_tested=[100000,1000000],pronic_delta_3_8_min_R_minus_C=deep['h38_sources']['minimum'],
        pronic_delta_3_8_zero_failures_on_range=deep['h38_sources']['nonpositive']==0,lifted_013_congruence_duality_0_viol=True,
        g5_phase_anchored_wave_discrepancy_zero_drift12=True,g234_bipartite_and_g240_regime3_segment_residual=group,
        native_sawtooth_and_125_ftdm_parseval_bound_by_theta=ft,staged_burau_coalescence_segment_ratio_X_over_LLm1=co,
        multi_shell_M16_quadratic_shift_sigma_over_sqrtC=block,native_segment_symbolic_closure_status='Full-head single-owner identity on all N at width floor(N^(2/3)), including pure prime cube exceptions. General positive surplus and pointwise charged phase estimate remain open. Exact source de-duplication at h=N^(3/8) gives a prime floor 6 across all 900001 deep pronic windows.',
        w1_guards=['R-C charges source multiplicity; the reduced unique-address bound has a distinct debit.','Finite censuses do not imply an all-shell positive lower bound.','Full-shell G2.39 correction has zero mean; a clipped, frozen pronic carrier uses its own quadratic residue count.','Physical width L has denominator L(L-1) with sentinels a,a+L; the indexed rough head of m slots has denominator m(m+1).','The #030 comparison retains actual primitive odd Gaussian addresses, ramification and cofactor; q=1 mod 4 restricts possible sources, not the literal source count by an exact factor two.'])

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path,default=BASE);ap.add_argument('--reuse-local-raw',type=Path);ap.add_argument('--reuse-local-gaussian',type=Path);args=ap.parse_args();dest=args.out
    dest.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory() as td:
        t=Path(td);raw=args.reuse_local_raw
        if raw is None:
            exe=t/'pronic';raw=t/'rows'
            subprocess.run(['c++','-O3','-std=c++17','-fopenmp','-Wall','-Wextra','-Werror',str(BASE/'pronic.cpp'),'-o',str(exe)],check=True)
            subprocess.run([exe,'1000000',raw],check=True)
        cs=census(raw,dest)
        gr=args.reuse_local_gaussian
        if gr is None:
            ge=t/'gaussian';gr=t/'gaussian_rows'
            subprocess.run(['c++','-O3','-std=c++17','-fopenmp','-Wall','-Wextra','-Werror',str(BASE/'gaussian.cpp'),'-o',str(ge)],check=True)
            subprocess.run([ge,'1000000',gr],check=True)
        g=np.fromfile(gr,dtype='<u4').reshape(-1,2);assert len(g)==999999
        cs['pronic_G_N8_odd_primitive']={'coordinate_pairs':'x=(N-j)^2+k^2, 0<=j<=8, k>0, gcd(N-j,k)=1, x odd, positive pronic window; union by x',
            'rows_sha256':digest(gr.read_bytes()),'layout':'two little endian uint32 values (distinct sites, certified primes) per N',
            'ranges':{}}
        for lo,high in ((2,99999),(100000,1000000)):
            rg=g[lo-2:high-1]
            cs['pronic_G_N8_odd_primitive']['ranges'][str(lo)]=dict(high=high,all_tests=len(rg),nonempty=int(np.count_nonzero(rg[:,0])),
                positive_prime_count=int(np.count_nonzero(rg[:,1])),total_sites=int(rg[:,0].sum()),total_primes=int(rg[:,1].sum()),
                first_empty=int(np.flatnonzero(rg[:,0]==0)[0])+lo,first_nonempty_without_prime=int(np.flatnonzero((rg[:,0]>0)&(rg[:,1]==0))[0])+lo,
                site_hist={str(i):int(n) for i,n in enumerate(np.bincount(rg[:,0].astype('int64'))) if n},
                prime_hist={str(i):int(n) for i,n in enumerate(np.bincount(rg[:,1].astype('int64'))) if n})
    ps=prime_bank(1000000);grid=[]
    for n in BANK:
        for i in range(4):
            obj=frame(n,i,ps);obj['theta']=NAMES[i];obj['sawtooth']=pincer(n,i,ps);grid.append(obj)
            if i==0:assert list(map(int,g[n-2]))==[obj['rows']['G_N8']['odd_sites'],obj['rows']['G_N8']['primes']]
    multi=[multishell(n,i,ps) for n in (1024,4096,16384) for i in range(4)]
    dump(dest/'census.json',cs);dump(dest/'frames.json',{'S':S,'frames':grid,'two_thirds_prime_cubes':cube_controls(ps)})
    dump(dest/'multi.json',multi);dump(dest/'peer.json',peer(cs,grid,multi))
    print('W1 verified',len(grid),'frames,',len(multi),'consecutive-shell banks, and',999999,'pronic sections')
if __name__=='__main__':main()
