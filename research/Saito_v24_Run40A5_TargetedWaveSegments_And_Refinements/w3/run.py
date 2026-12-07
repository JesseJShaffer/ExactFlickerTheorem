"""Generate W3 refinements. All post-opening calculations follow the frozen forecast seal."""
from hashlib import sha256
from pathlib import Path
import gzip,json,subprocess,tempfile
from phase import run as phases
from mod24 import t5,read_blocks

HERE=Path(__file__).resolve().parent
SEAL='ce16e4fc0a90acb68f6fba6a9c43b8497849eca82f5423760a3299f82ebb707e'
def emit(path,x):
    b=(json.dumps(x,sort_keys=True,separators=(',',':'))+'\n').encode()
    if path.suffix=='.gz':
        with path.open('wb') as f,gzip.GzipFile(filename='',mode='wb',fileobj=f,mtime=0,compresslevel=6) as z:z.write(b)
    else:path.write_bytes(b)

def main():
    root=HERE.parent;s=(root/'FORECAST_COMMITMENTS.txt').read_bytes()
    assert sha256(s).hexdigest()==SEAL
    for line in s.decode().splitlines():
        h,p=line.split('  ');assert sha256((root/p).read_bytes()).hexdigest()==h
    phase=phases();t=t5()
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'blocks'
        subprocess.run(['g++','-std=c++17','-O3',str(HERE/'blocks.cpp'),'-o',str(exe)],check=True)
        b=read_blocks(subprocess.check_output([exe],text=True))
    sec=phase['frames'][3]['segments']['full_shell_horizon'];pool=sec['results']['signed_support']['pooled']['fits'];sf=sec['results']['signed_support']['sf']['fits']
    key='QR24'; proj=pool[key]['projected_upper'];split=sf[key]['sf_upper_plus_exact_SC']
    kt={'twin_6kpm1':'twin','cousin_mod24':'cousin'}
    shared=dict(N1024_sc_core_split_gram_sf_bound=str(sf[key]['projected_upper']),
      N1024_expanded_12col_gram_bound=str(pool['Q12']['projected_upper']),N1024_joint_QR_feature_gram_bound=str(proj),
      N1024_strict_max_debit_for_positivity=sec['meta']['strict_max'],clears_N1024_161_threshold=min(proj,split)<=161,
      mod24_t5_variance_normalized_exceedance_kappa_1_4_9={k:[fr['counts'][v]['two_sided_exceed'] for fr in t] for k,v in kt.items()},
      mod24_19_primorial_g2_by_block_size={a:str(b['cousin'][str(B)]['lower']) for a,B in [('block_24',24),('block_48',48),('block_120',120),('block_720',720),('pooled',4*9699690)]},
      w3_guards=['The N1024 primary QR fit uses 24 marginal depth columns; 12 additional diagonal interactions are an explicitly separate ablation.',
       'A split bound adds the independently square-stride-priced signed SC contribution. Conditioning on nonzero signed rows and pricing response moments are post-opening operations.',
       'Segment fits report both the inherited 2N-period cutoff and a new local-width cutoff. A segment has its own strict debit threshold.',
       'C and J are cofactor-step counts. The shared T5 tables have rows in increasing window order and columns kappa=1,2,4,9; each row has 444 steps.',
       'The G2 shared block curve is the count lower bound for the 19# cousin base; both counts and twin curves are in the receipt.'])
    emit(HERE/'gram_frames.json.gz',phase);emit(HERE/'t5_frames.json.gz',t);emit(HERE/'blocks.json',b);emit(HERE/'shared.json',shared)
    print('W3: eight shell/segment phase experiments, independent SC reconstruction, six T5 windows and ten 19# block sizes reproduced.')
if __name__=='__main__':main()
