#!/usr/bin/env python3
"""R78 staged integer-only source forecast, separate post-open reference and replay."""
from pathlib import Path
from bisect import bisect_right
import hashlib
import json
import subprocess
import sys
import tempfile
import time
import zipfile

ROOT = Path(__file__).resolve().parent
STAGES = ('anchors', 'discrepancy', 'symbolic', 'gold_small', 'gold_large_251', 'gold_large_467', 'wide100k', 'wide1m', 'wide2m', 'wide5m', 'wide10m', 'macro10m', 'tape1m', 'tape10m_a', 'tape10m_b', 'old1m', 'old10m')

def digest(data):
    return hashlib.sha256(data).hexdigest()

def write(path, data):
    path.write_text(json.dumps(data, sort_keys=True, indent=2) + '\n')

def read(path):
    return json.loads(path.read_text())

def custody():
    a = ROOT / 'inputs/Round7_7_original.zip'
    with zipfile.ZipFile(a) as arc:
        pre = '5UP_Wave_MaxGap_Round7_7/'
        manifest = arc.read(pre + 'SHA256SUMS.txt').decode()
        count = 0
        for line in manifest.splitlines():
            h, p = line.split(maxsplit=1)
            assert digest(arc.read(pre + p.removeprefix('./'))) == h
            count += 1
        assert count == 147
    kit = ROOT / 'inputs/Borma_Round7_5_Toolkit'
    count2 = 0
    for line in (kit / 'SHA256SUMS.txt').read_text().splitlines():
        h, p = line.split(maxsplit=1)
        assert digest((kit / p.removeprefix('./')).read_bytes()) == h
        count2 += 1
    assert count2 == 18
    return {'r77_manifest_verified': count, 'toolkit_manifest_verified': count2, 'r77_archive_sha256': digest(a.read_bytes())}

def build(directory):
    directory.mkdir(parents=True, exist_ok=True)
    for exe, src in [('r78', 'r78.cpp'), ('ref78', 'postopen78.cpp')]:
        subprocess.run(['g++', '-O3', '-std=c++17', '-Wall', '-Wextra', '-Werror', '-Wno-unused-function', str(ROOT / 'sources' / src), '-o', str(directory / exe)], check=True, timeout=24)

def invoke(directory, *args):
    return json.loads(subprocess.check_output([str(directory / 'r78'), *map(str,args)], timeout=24))

def root_rank(values, X, k):
    lo, hi = 0, len(values)
    while hi - lo > 1:
        m = (lo + hi) // 2
        if values[m] ** k <= X:
            lo = m
        else:
            hi = m
    return lo

def anchors(directory):
    maximum = 8192
    bank = invoke(directory, 'bank', 8 * maximum * maximum.bit_length())
    ps = bank['primes']
    assert len(ps) >= maximum
    W, F, depth_prod, scale8, scale20 = 1, 1, 1, 1, 1
    primorials = [1]
    samples = {16, 64, 256, 1024, 4096, 8192}
    selected = []
    for i, p in enumerate(ps[:maximum], 1):
        d = i.bit_length()
        assert p >= i + 1 and i*d <= 20*p and p <= 8*i*d
        W *= p
        F *= i
        depth_prod *= d
        scale8 *= 8
        scale20 *= 20
        primorials.append(W)
        if i in samples:
            assert (i+1)*F <= W and F*depth_prod <= scale20*W and W <= scale8*F*depth_prod
            selected.append((i,W))
    factorials = [1,1]
    while factorials[-1] <= W:
        factorials.append(factorials[-1]*len(factorials))
    rows = []
    for p, X in selected:
        f = root_rank(factorials,X,1)
        assert factorials[f] <= X < factorials[f+1]
        assert f >= p+1
        nsrc = bisect_right(ps, f)
        assert factorials[f] % primorials[nsrc] == 0
        assert primorials[p] == X
        roots = []
        for k in (2,3,4):
            fp = root_rank(factorials,X,k)
            pp = root_rank(primorials,X,k)
            assert factorials[fp]**k <= X < factorials[fp+1]**k
            assert primorials[pp]**k <= X < primorials[pp+1]**k
            roots.append({'k':k,'flog_root':fp,'plog_root':pp,'flog_ratio_num':fp,'flog_ratio_den':f,'plog_ratio_num':pp,'plog_ratio_den':p})
        gap = f-p
        den = (1+f)*(1+p)
        assert f*(1+p)-p*(1+f) == gap
        j = p+1
        # Numerator of h+(1+h)^2-(1+h)^3 at h=1/j.
        assert j*j+j*(j+1)**2-(j+1)**3 == -(2*j+1)
        rows.append({'p':p,'f':f,'gap':gap,'X_bit_length':X.bit_length(),'index_ratio_num':p,'index_ratio_den':f,'factorial_radical_sources':nsrc,'parallax_num':gap,'parallax_den':den,'jet_regularized_num':-(2*j+1),'jet_regularized_den':j,'roots':roots})
    return {'prime_index_sandwich_checks':maximum,'product_sandwich_samples':len(rows),'index_convention':'one-based prime count; factorial inverse largest n','roots_exact':True,'rows':rows,'bank_setup':bank['setup']}

def gold_cases(stage):
    if stage == 'gold_small':
        return [(518400,127),(518400,251),(10000000,127),(10000000,251),(9999870,251)]
    return [(100000000, int(stage.rsplit('_',1)[1]))]

def reference(directory, mode, n, z=None):
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp) / 'ledger.bin'
        args = ['gold',n,z,p] if mode=='gold' else ['wide',n,0,0,p]
        ans = json.loads(subprocess.check_output([str(directory/'ref78'), *map(str,args)],timeout=24))
        ans['reference_ledger_sha256'] = digest(p.read_bytes())
        return ans

def baseline(n,z=None):
    with zipfile.ZipFile(ROOT/'inputs/Round7_7_original.zip') as arc:
        pre='5UP_Wave_MaxGap_Round7_7/receipts/pass1/'
        fn=f'gold_{n}_{z}_FORECAST.json' if z is not None else f'wide_{n}_7_FORECAST.json'
        return json.loads(arc.read(pre+fn))

def check_gold(m,post,old):
    for key,ref in [('V','V'),('minus_raw','minus_raw_hits'),('plus_raw','plus_raw_hits'),('minus_owner_union','actual_minus_composites'),('plus_owner_union','actual_plus_composites'),('canonical_overlap','actual_overlap'),('overlap_from_first_32_lower_rows','actual_overlap_first_32_lower_rows'),('floor','actual_oncarrier_G')]:
        assert m['metrics'][key]==post[ref],(key,m['metrics'][key],post[ref])
    assert m['metrics']['floor']==old['metrics']['floor']
    assert m['metrics']['target_label_queries']==0
    for i,b in enumerate(m['upper_blocks']):
        for k,ref in [('owner_mass','upper_owner_'),('exclusive_mass','upper_exclusive_'),('overlap','upper_credit_'),('credit32','upper_credit32_')]:
            assert b[k]==post[ref+str(i)]
    return {'exact_oncarrier_G':True,'upper_block_checks':len(m['upper_blocks']),'partial_credit_exact':True,'overshoot_count':0}

def check_wide(mode,f,post,old):
    m=f['metrics']
    assert m['R']==post['R'] and m['target_label_queries']==0
    if mode in ('wide','tape'):
        assert m['C']==post['actual_composites'] and m['floor']==post['actual_PA']==old['metrics']['floor']
        if mode=='wide':
            assert m['curved_LPF_owned']==post['curved_LPF_owned']
            assert f['owner_operations']['nonleast_rejected_prefix_candidates']==post['actual_duplicate_mass']
            for b in f['threshold_bounds']:
                assert b['cap']>=post['actual_composites'] and b['floor']<=post['actual_PA']
        return {'exact_PA':True,'overshoot_count':0}
    if mode=='macro':
        assert m['residual_cap']>=post['macro_residual_owner_mass'] and m['macro_high_cap']>=post['macro_high_owner_mass']
        assert m['total_cap']>=post['actual_composites'] and 0<m['floor']<=post['actual_PA']
        if m['residual_exact']:
            assert m['residual_cap']==post['macro_residual_owner_mass']
        if len(f['blocks'])==1:
            assert f['blocks'][0]['cap']>=post['macro_high_owner_mass']
        else:
            for j,b in enumerate(f['blocks']):
                assert b['cap']>=post['macro_high_block_'+str(j)]
        assert m['macro_single_source_blocks']==0 and m['macro_individual_source_capacity_evaluations']==0
        return {'macro_blocks_sound':len(f['blocks']),'positive_floor':True,'overshoot_count':0}
    if mode=='cap':
        assert m['C_upper']>=post['actual_composites'] and 0<m['floor']<=post['actual_PA']
        return {'positive_floor':True,'overshoot_count':0}
    assert mode=='old' and m['raw']==post['raw_divisor_hits']
    prior=old.get('raw_stage',old)['legacy_raw_operations']['remaining_cofactor_head_tests']
    assert f['physical_scan_operations']['remaining_cofactor_head_tests']+f['tail_scan_operations']['remaining_cofactor_head_tests']==prior
    return {'old_operation_count_matched':True,'overshoot_count':0}

def wide_schedule(stage):
    if stage.startswith('wide'):
        n={'wide100k':100000,'wide1m':1000000,'wide2m':2000000,'wide5m':5000000,'wide10m':10000000}[stage]
        cutoff={100000:31,1000000:63,2000000:127,5000000:127,10000000:255}[n]
        cases=[('wide',n,7),('cap',n,cutoff)]
        if n!=10000000:
            cases.append(('macro',n,1,1))
        if n==1000000:
            cases.extend([('wide',n,k) for k in (4,5,6)])
        return cases
    if stage=='macro10m':
        return [('macro',10000000,1,1),('macro',10000000,16,1),('macro',10000000,1,0)]
    if stage=='tape1m':
        return [('tape',1000000,k,7) for k in (2,4,8,16,32)]
    if stage=='tape10m_a':
        return [('tape',10000000,k,7) for k in (2,4,8)]
    if stage=='tape10m_b':
        return [('tape',10000000,k,7) for k in (16,32)]
    return [('old',1000000 if stage=='old1m' else 10000000)]

def run_stage(which,directory,stage):
    dest=ROOT/'receipts'/which
    dest.mkdir(parents=True,exist_ok=True)
    start=time.monotonic_ns()
    checked=[]
    if stage=='anchors':
        write(dest/'anchors.json',anchors(directory))
        checked.append({'anchor_samples':6})
    elif stage=='discrepancy':
        for dep in (4,5,6,7):
            for E,bi in [(0,0),(518400,1),(10000000,1),(100000000,1),(9999870,1)]:
                x=invoke(directory,'disc',E,dep,3,bi)
                write(dest/f'disc_{E}_{dep}.json',x)
                checked.append({'E':E,'depth':dep,'phase_identities':x['metrics']['identity_checks']})
    elif stage=='symbolic':
        for E,base,bi in [(0,4,0),(10000000,4,1),(10000000,5,1),(100000000,4,1),(874000,4,1)]:
            x=invoke(directory,'sym',E,base,bi)
            write(dest/f'sym_{E}_{base}.json',x)
            checked.append({'E':E,'base':base,'verified_clips':sum(v['metrics']['verified_clips'] for v in x['results'])})
    elif stage.startswith('gold'):
        for E,z in gold_cases(stage):
            name=f'gold_{E}_{z}'
            f=invoke(directory,'gold',E,z)
            write(dest/(name+'_FORECAST.json'),f)
            post=reference(directory,'gold',E,z)
            write(dest/(name+'_POSTOPEN.json'),post)
            checked.append({'case':name,**check_gold(f,post,baseline(E,z))})
    else:
        cases=wide_schedule(stage)
        n=cases[0][1]
        for c in cases:
            name='_'.join(map(str,c))
            f=invoke(directory,*c)
            write(dest/(name+'_FORECAST.json'),f)
        # Freeze ALL forecasts in this stage before reference readback.
        postfile=dest/f'wide_{n}_POSTOPEN.json'
        if postfile.exists():
            post=read(postfile)
        else:
            post=reference(directory,'wide',n)
            write(postfile,post)
        old=baseline(n)
        for c in cases:
            name='_'.join(map(str,c))
            f=read(dest/(name+'_FORECAST.json'))
            checked.append({'case':name,**check_wide(c[0],f,post,old)})
    write(dest/(stage+'_VERIFIED.json'),{'stage':stage,'checks':checked,'violations':0})
    ns=time.monotonic_ns()-start
    write(ROOT/'receipts/timing'/f'{which}_{stage}.json',{'elapsed_ns':ns})
    print(which,stage,ns,flush=True)
    assert ns<25*10**9, (stage,ns)

def finish():
    a=ROOT/'receipts/pass1'; b=ROOT/'receipts/pass2'
    names=sorted(p.name for p in a.glob('*.json'))
    assert names==sorted(p.name for p in b.glob('*.json'))
    assert all((a/n).read_bytes()==(b/n).read_bytes() for n in names)
    for p in (a,b):
        assert all(read(p/(s+'_VERIFIED.json'))['violations']==0 for s in STAGES)
    times=[read(ROOT/'receipts/timing'/f'{p}_{s}.json')['elapsed_ns'] for p in ('pass1','pass2') for s in STAGES]
    receipt={'byte_identical':True,'matching_receipts':len(names),'stages_per_pass':len(STAGES),'max_stage_elapsed_ns':max(times),'pass1_total_elapsed_ns':sum(times[:len(STAGES)]),'pass2_total_elapsed_ns':sum(times[len(STAGES):]),'hashes':{n:digest((a/n).read_bytes()) for n in names}}
    write(ROOT/'REPLAY_RECEIPT.json',receipt)
    print(json.dumps({k:v for k,v in receipt.items() if k!='hashes'}))

if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='custody':
        write(ROOT/'CUSTODY_RECEIPT.json',custody())
    elif mode=='build':
        build(Path(sys.argv[2]))
    elif mode=='finish':
        finish()
    else:
        assert mode in ('pass1','pass2') and sys.argv[3] in STAGES
        run_stage(mode,Path(sys.argv[2]),sys.argv[3])
