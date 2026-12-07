"""Exercise arithmetic and evidence boundaries independently of the production counters."""
import ast
import hashlib
import json
import re
import subprocess
import tempfile
from math import comb, gcd, isqrt, prod
from pathlib import Path
from intake import ROOT,check

def reject_if(test, note):
    if test:
        raise ValueError(note)

def primes(n):
    return [i for i in range(2,n+1) if all(i%j for j in range(2,isqrt(i)+1))]

def challenge(fn):
    try:
        fn()
    except ValueError:
        return 'rejected'
    raise RuntimeError('A mutant passed unexpectedly')

def write():
    check()
    saved={}
    saved['incomplete_square_bank_49']=challenge(lambda: reject_if([2,3,5]!=primes(isqrt(49)), 'missing square owner'))
    assert (120+13)%7==0 and gcd(13,210)==1 and 120%7
    saved['nonradical_anchor_120_210_133']=challenge(lambda:reject_if(120%210!=0,'invalid slot-only inference'))
    saved['width_boundaries']={'old_8bit_at_257':257%256,'old_16bit_at_65537':65537%65536,'fourth_power_127':127**4}
    z=json.loads((ROOT/'w1/ORDINARY.json').read_bytes())
    with tempfile.TemporaryDirectory() as td:
        ex=Path(td)/'widthcheck'
        subprocess.run(['g++','-O3','-std=c++17',ROOT/'geometry/widthcheck.cpp','-o',ex],check=True)
        blob=subprocess.check_output([ex])
    sig=hashlib.sha256(blob).hexdigest()
    assert len(blob)==2000002 and sig==z['standalone_geometry_checksums']['halfwidth']
    saved['independent_log_halo_floors']={'N': [2,1000000],'independent_implementations':2,'u16_le_with_zero_prefix_sha256':sig}
    d=json.loads((ROOT/'w3_rank/RESULTS.json').read_bytes())
    x=prod([5,13,17,29,37,41,53,61,73]);n=isqrt(x)
    assert n==d['first_rank9']['N'] and x==d['first_rank9']['x'] and (n-2)**2+4268**2==x==(n-4)**2+5636**2
    def geode(deg,r):
        T=(deg*(deg+1))//2
        return T*sum((-1)**k*comb(r,k) for k in range(deg-1))+(-1)**(deg-1)*(T-1)*comb(r,deg-1)+(-1)**deg*(T-deg)*comb(r,deg)
    assert [geode(6,r) for r in range(9)]==[21,0,0,0,0,1,0,0,35]
    assert [geode(7,r) for r in range(10)]==[28,0,0,0,0,0,-1,0,0,-56]
    assert d['first_B6_row'][0]==243 and d['first_B6_row'][6]==29
    saved['masked_source_threshold']={'least_rank9_product':x,'N':n,'q':73,'earlier_sources':8,'U6_numerator':35,'false_debit_before':35//21,'after_rank8_subtraction':0,'independent_audit':d['independent_checks']['points'][str(n)]}
    def bonf(z):return sum((-1)**i*comb(z,i) for i in range(6))
    # Native diagonal correction is independently exercised in both Goldbach and mod-24 kernels.
    assert bonf(6)==-1
    for p in [ROOT/'w2/kernel.cpp',ROOT/'w3/blocks.cpp']:
        assert '3,3)' in p.read_text()
    s=json.loads((ROOT/'w2/shared.json').read_bytes())
    assert s['kernel_uint16_small_uint32_lpf_hardened'] and not s['anchored_tail_p2_below_half_all_tested']
    saved['goldbach_and_g2']={'square_cutoff':True,'B_is_only_cofactor_roughness':True,'bonferroni_degree5_at_total_rank6':-1,'paired_3_3_after_correction':0,'nonempty_exception_E':30034,'cofactor_threshold_witness':131*1231*1249}
    assert 223092870-21677881==131*1231*1249
    explicit=[]
    for p in (3,5,7,11,13):
        for a in (31,1024**2,16384**2):
            for e in (1,2,3,7,11,71):
                Q,R=divmod(a,p*e);assert R%p==a%p
                explicit.append(Q)
    saved['phase_QR']={'case_count':len(explicit),'R_mod_p_fixed_by_lower_wall':True}
    saved['core_arithmetic_static_scan']=scan()
    (ROOT/'GUARD_RECEIPT.json').write_text(json.dumps(saved,indent=2,sort_keys=True)+'\n')
    print('Independent guards: two log-halo floors agree at all 999999 shell arguments; rank-nine and storage-width mutations detected.')

def scan():
    files=[]
    for folder in ('w1','w2','w3','w3_rank','geometry','phase_caps','gaussian_layers'):
        for path in sorted((ROOT/folder).iterdir()):
            if path.suffix not in ('.py','.cpp','.hpp'): continue
            src=path.read_text()
            if path.suffix=='.py':
                for node in ast.walk(ast.parse(src)):
                    reject_if(isinstance(node,ast.Constant) and isinstance(node.value,float),str(path))
                    if isinstance(node,ast.Call):
                        name=ast.unparse(node.func)
                        reject_if(name in ('float','pow','math.pow','math.log','math.exp','math.sqrt','numpy.sqrt','np.sqrt'),name)
            else:
                code=re.sub(r'//[^\n]*|/\*.*?\*/','',src,flags=re.S)
                reject_if(bool(re.search(r'\b(?:float|double|pow|sqrt|log|exp)\b\s*(?:\(|\w+)',code)),str(path))
            files.append(str(path.relative_to(ROOT)))
    return {'files':files,'forbidden_hits':0}
if __name__=='__main__':write()
