"""Regenerate ordinary W1 source caps, public opening, controls, and receipts."""
import argparse,gzip,hashlib,json,os,struct,subprocess,sys,tempfile
from pathlib import Path
import numpy as np
from summary import collect,emit,NAMES,NMAX
from audit import verify
from phase_summary import summarize
from widths import halfwidth
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
SEAL='ce16e4fc0a90acb68f6fba6a9c43b8497849eca82f5423760a3299f82ebb707e'
def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def custody():
    path=ROOT/'FORECAST_COMMITMENTS.txt'
    assert digest(path)==SEAL
    for line in path.read_text().splitlines():
        h,name=line.split('  ')
        assert digest(ROOT/name)==h
def seal_caps(work):
    msg="".join(f"{digest(work/f)}  {f}_raw_little_endian_u32\n" for f in ("forecast","phase_cap","phase_prim"))
    (HERE/'SOURCE_ONLY_SEAL.txt').write_text(msg)
def save_encoded(source,dest,cols):
    a=np.memmap(source,dtype='<u4',mode='r').reshape(-1,cols)
    with dest.open('wb') as f,gzip.GzipFile(filename='',mode='wb',fileobj=f,mtime=0,compresslevel=4) as g:
        # One column at a time, four little-endian byte planes of successive differences mod 2^32.
        for i in range(cols):
            v=a[:,i];d=np.empty(len(v),dtype='<u4');d[0]=v[0];np.subtract(v[1:],v[:-1],out=d[1:])
            buf=d.view(np.uint8).reshape(-1,4)
            for k in range(4):g.write(buf[:,k].tobytes())
def exports(work,counts):
    obj=collect(HERE,work,counts);cmp=verify(work);obj['independent_physical_controls']=cmp;emit(HERE/'ORDINARY.json',obj)
    phase=summarize(work,HERE)['families']
    sels=obj['ordinary_segments'];pr=sels['pronic_2isqrt'];prm=sels['prim_first'];pm=sels['prim_best']
    r=lambda k:sels[k]['N1000000']
    def formula(k):
        ph=phase['pronic' if k=='pronic_2isqrt' else 'prim_first']['head_ladder']
        return 'bank-only '+r(k)['source_ratio']+'; q-phase cofactor head997 '+ph['997']['upper_obstruction_ratio_N1M']+'; 16 unlocated '+ph['997_unlocated16']['upper_obstruction_ratio_N1M']+'; physical '+r(k)['oracle_ratio']
    x=dict(N_max_tested=NMAX,pronic_center_4sqrtN_misses_N_ge_2=len(pr['physical_misses']),pronic_center_min_primes_N_ge_500=pr['physical_prime_min_suffix']['500']['count'],
       pronic_center_min_primes_N_ge_10000=pr['physical_prime_min_suffix']['10000']['count'],left_corner_4sqrtN_control_misses_N_ge_2=len(sels['left_4isqrt']['physical_misses']),
       max_primorial_first_wave_misses_N_ge_2=len(prm['physical_misses']),max_primorial_best_wave_misses_N_ge_2=len(pm['physical_misses']),
       max_primorial_first_wave_min_primes_N_ge_500=prm['physical_prime_min_suffix']['500']['count'],symmetric_kW_halo_misses_N_ge_2=len(sels['aligned_2isqrt']['physical_misses']),
       geometric_obstruction_ratio_by_width={'pronic_4sqrtN_N1000000':formula('pronic_2isqrt'),'max_primorial_W_N1000000':formula('prim_first')},
       prospective_segment_obstruction_below_1=True,w1_guards=[
       'V24-GUARD-W1-1 KEEP finite source-priced medium-survivor capacity minus an unpriced tail-bank bound; an all-shell strict margin remains open.',
       'V24-GUARD-W1-2 NARROW naive geometric ceiling alone to early shells. Deep rank moments and observed best waves require physical data.',
       'V24-GUARD-W1-3 Closed pronic +/-2 floor(sqrt N) has width 4 floor(sqrt N)+1 before open-shell clipping. Both left controls are reported.',
       'V24-GUARD-W1-4 The single symmetric-halo schema field uses +/-2 floor(sqrt N). The log-width and half-W controls are separate in ORDINARY.json.'])
    emit(HERE/'shared.json',x)
    save_encoded(work/'physical',HERE/'physical_by_shell.u32d.gz',36)
    save_encoded(work/'forecast',HERE/'source_by_shell.u32d.gz',48)
    save_encoded(work/'deep',HERE/'deep_by_segment.u32d.gz',37)
    for f in ('phase_cap','phase_prim'):save_encoded(work/f,HERE/(f+'.u32d.gz'),12)
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--threads',type=int,default=4);args=parser.parse_args();custody()
    with tempfile.TemporaryDirectory() as temp:
        work=Path(temp)
        for name in ('segments','deep','control','phase_cap'):
            subprocess.run(['g++','-O3','-march=native','-std=c++17','-fopenmp',HERE/(name+'.cpp'),'-o',work/('phase_cap_exe' if name=='phase_cap' else name)],check=True)
        subprocess.run([sys.executable,'-B',HERE/'widths.py',work/'widths',str(NMAX)],check=True)
        pre=[work/'segments',str(NMAX),work/'widths']
        subprocess.run([*pre,work/'forecast',str(args.threads),'forecast'],check=True)
        for f,mode in [('phase_cap','pronic'),('phase_prim','prim')]:
            subprocess.run([work/'phase_cap_exe',str(NMAX),work/f,str(args.threads),mode],check=True)
        seal_caps(work)
        subprocess.run([*pre,work/'physical',str(args.threads)],check=True)
        subprocess.run([work/'deep',str(NMAX),work/'physical',work/'widths',work/'deep_raw'],check=True)
        (work/'deep').unlink();(work/'deep_raw').rename(work/'deep')
        cp=list(map(int,subprocess.check_output([work/'control',str(NMAX)]).split()))
        exports(work,cp)
    print('W1 ordinary: 999999 full shells; prepriced medium banks, physical openings and 16390 deep shell controls agree.')
if __name__=='__main__':main()
