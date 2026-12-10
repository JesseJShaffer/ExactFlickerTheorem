#!/usr/bin/env python3
"""Round 7.9 independent staged forecasts, post-open checks and byte replay."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys
import time
import zipfile
from concurrent.futures import ThreadPoolExecutor

ROOT=Path(__file__).resolve().parent
SCALES=(100000,1000000,2000000,5000000,10000000)
EARLY=(100000,500000,1000000,2000000,5000000,10000000,20000000)
WIDE=tuple(('wide',n,k,0) for n in SCALES for k in (1,2,4,6))
DEGREE=tuple(('degree',n,k,0) for n in (100000,1000000,10000000) for k in (0,4,3))
BIL=tuple(('bilateral',E,z,mode) for E,z in ((518400,251),(10000000,251),(100000000,467),(100000000,251)) for mode in (1,2,6))
CASES=WIDE+tuple(('early',n,1,0) for n in EARLY)+DEGREE+BIL+(('symbolic',0,0,0),)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def write(p,x):
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(json.dumps(x,sort_keys=True,separators=(',',':'))+'\n')

def read(p):
    return json.loads(p.read_text())

def integers(x):
    if isinstance(x,dict):
        return all(isinstance(k,str) and integers(v) for k,v in x.items())
    if isinstance(x,list):
        return all(integers(v) for v in x)
    return x is None or isinstance(x,(int,bool,str))

def archive_check(fn,pre,n):
    with zipfile.ZipFile(ROOT/'inputs'/fn) as arc:
        manifest=arc.read(pre+'SHA256SUMS.txt').decode()
        count=0
        for line in manifest.splitlines():
            h,p=line.split(maxsplit=1)
            assert digest(arc.read(pre+p.removeprefix('./')))==h
            count+=1
        assert count==n
    return {'sha256':digest((ROOT/'inputs'/fn).read_bytes()),'verified_entries':count}

def custody():
    return {'r78':archive_check('5UP_Wave_MaxGap_Round7_8.zip','5UP_Wave_MaxGap_Round7_8/',262),'toolkit':archive_check('Borma_Round7_9_Toolkit_Bundle.zip','Borma_Round7_9_Toolkit/',30)}

def build(dir):
    dir.mkdir(parents=True,exist_ok=True)
    for exe,src in (('r79','r79.cpp'),('verify79','verify79.cpp'),('selftest','r79_cpp_selftest.cpp')):
        subprocess.run(['g++','-O3','-std=c++17','-Wall','-Wextra','-Werror',str(ROOT/'sources'/src),'-o',str(dir/exe)],check=True,timeout=24)

def run(dir,exe,*args):
    return json.loads(subprocess.check_output([str(dir/exe),*map(str,args)],timeout=24))

def rail(a,m,r):
    return sum(v for i,v in enumerate(a) if i%m==r)

def check(mode,f,r):
    assert f['target_label_queries']==0
    if mode=='wide':
        assert f['R60']==r['R60']
        refs={c['cut']:c['low60'] for c in r['cuts']}
        nc=nl=np=0
        for c in f['cuts']:
            low=refs[c['cut']]
            for x in range(60):
                assert c['low_raw60'][x]>=low[x] and c['low_gram60'][x]>=low[x] and c['low_wick60'][x]>=low[x]
                if f['k']==1:
                    assert c['low_early60'][x]>=low[x]
                    if c['cut']>=f['N']//6:
                        assert c['cofactor_projection60'][x]>=r['C60'][x]-low[x]
                        np+=1
                nl+=1
            for m in c['macro']:
                mod,t=m['m'],m['rail']
                assert m['R']==rail(r['R60'],mod,t)
                assert m['cap']>=rail(r['C60'],mod,t)-rail(low,mod,t),(f['N'],f['k'],c['cut'],m)
                assert m['individual_high_owner_evaluations']==0
                for key in ('raw_floor','gram_floor','wick_floor','early_floor'):
                    assert m[key]<=rail(r['PA60'],mod,t)
                if mod==12 and f['k']<=6:
                    assert m['noninjective_blocks']==0
                nc+=1
        return {'aggregate_macro_cap_checks':nc,'low_rail_capacity_checks':nl,'projection_rail_capacity_checks':np,'actual_PA':r['PA'],'overshoot_count':0,'verification_violations':0}
    if mode=='early':
        assert f['R60']==r['R60']
        low=next(c['low60'] for c in r['cuts'] if c['cut']==f['cut'])
        for i in range(60):
            assert f['low_cap60'][i]>=low[i]
            assert f['high_cap60'][i]>=r['C60'][i]-low[i]
        assert f['floor']<=r['PA'] and f['R11_floor']<=rail(r['PA60'],12,11)
        return {'low_high_rail_checks':120,'actual_PA':r['PA'],'actual_R11_PA':rail(r['PA60'],12,11),'overshoot_count':0,'verification_violations':0}
    if mode=='degree':
        assert f['R']==r['R'] and f['R11']==rail(r['R60'],12,11)
        low=next(c['low60'] for c in r['cuts'] if c['cut']==f['cube_cut'])
        assert f['low_cap']>=sum(low) and f['gram_low_cap']>=sum(low)
        assert f['low_cap11']>=rail(low,12,11) and f['gram_low_cap11']>=rail(low,12,11)
        for m in f['high_controls']:
            mod,t=m['m'],m['rail']
            assert m['high_cap']>=rail(r['C60'],mod,t)-rail(low,mod,t)
            assert m['floor']<=rail(r['PA60'],mod,t)
        return {'capacity_checks':len(f['high_controls'])+4,'actual_PA':r['PA'],'overshoot_count':0,'verification_violations':0}
    if mode=='bilateral':
        for k in ('R','Cminus','Cplus','overlap','floor','tile_overlap_lb'):
            assert f[k]==r[k],(k,f[k],r[k])
        assert f['tile_overlap_lb']<=f['overlap'] and f['tile_floor']<=r['floor']
        assert f['cross_arm_source_rows']==0
        assert [[b['fresh'],b['overlap'],b['exclusive']] for b in f['blocks']]==r['blocks']
        if f['mode']!=1:
            assert f['same_tail_source_diagonal']==r['diagonal']==0
        return {'exact_conservation':True,'owner_block_checks':len(f['blocks']),'tile_credit_sound':True,'overshoot_count':0,'verification_violations':0}
    raise AssertionError(mode)

def stage(dir,passno,case):
    mode,n,k,extra=case
    key=f'{mode}_{n}_{k}_{extra}'
    folder=ROOT/'receipts'/f'pass{passno}'
    start=time.monotonic_ns()
    if mode=='symbolic':
        f=json.loads(subprocess.check_output([sys.executable,'-B',str(ROOT/'sources/symbolic79.py')],timeout=24))
        assert integers(f);write(folder/(key+'_FORECAST.json'),f)
        v={'identity_controls':len(f['anchor']['rows'])+sum(a['frames'] for a in f['anchor']['cycles'])+len(f['anchor']['bilateral_controls'])+len(f['mirrored_matvec'])+len(f['jordan_orthogonal']['jordan'])+len(f['jordan_orthogonal']['orthogonal']),'verification_violations':0,'overshoot_count':0}
    else:
        f=run(dir,'r79',mode,n,k,*([extra] if mode=='bilateral' else []))
        assert integers(f);write(folder/(key+'_FORECAST.json'),f)
        # Freeze forecast bytes before independent reference labels are opened.
        fh=digest((folder/(key+'_FORECAST.json')).read_bytes())
        if mode=='bilateral':
            r=run(dir,'verify79','bilateral',n,k,extra)
        else:
            r=run(dir,'verify79','wide',n,k if mode=='wide' else 1,f['z'] if mode=='degree' else 0)
        assert integers(r);write(folder/(key+'_POSTOPEN.json'),r)
        v=check(mode,f,r)
        assert digest((folder/(key+'_FORECAST.json')).read_bytes())==fh
        v['forecast_sha256']=fh
    write(folder/(key+'_CHECK.json'),v)
    return {'stage':key,'elapsed_ns':time.monotonic_ns()-start,'violations':0}

def main():
    cmd=sys.argv[1];dir=Path(sys.argv[2])
    if cmd=='build':
        write(ROOT/'CUSTODY_RECEIPT.json',custody());build(dir)
        kit=run(dir,'selftest')
        write(ROOT/'receipts'/'toolkit_cpp_selftest.json',kit)
        py=json.loads(subprocess.check_output([sys.executable,'-B',str(ROOT/'sources/eft_r79_mod12_gram_tools.py')],timeout=24))
        assert kit['all_checks_ok'] and py['all_checks_ok'];write(ROOT/'receipts'/'toolkit_py_selftest.json',py)
    elif cmd=='pass':
        p=int(sys.argv[3]);workers=int(sys.argv[4]);select=sys.argv[5] if len(sys.argv)>5 else 'all'
        cases=[c for c in CASES if select=='all' or c[0]==select]
        with ThreadPoolExecutor(max_workers=workers) as pool:
            rows=list(pool.map(lambda c:stage(dir,p,c),cases))
        write(ROOT/'receipts'/f'timing_pass{p}_{select}.json',rows)
        print(json.dumps({'pass':p,'cases':len(rows),'sum_stage_ns':sum(r['elapsed_ns'] for r in rows),'longest_stage_ns':max(r['elapsed_ns'] for r in rows)}),flush=True)
    else:
        raise AssertionError(cmd)
if __name__=='__main__':
    main()
