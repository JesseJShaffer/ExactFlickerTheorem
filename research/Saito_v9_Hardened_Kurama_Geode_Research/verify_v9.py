"""Fail-closed release replay. Run with ordinary, assertion-enabled Python and C++17/GMP."""
import ast
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
import json
from math import isqrt
from itertools import product
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parent
LANES=('tail','nyquist','middle','density','qam','cubic','geode')
CLASSES={'complete_census','full_sieve_target_eval','partial_bank_constrained_lp','owner_free_gram','asymptotic_zero_pnt_proof'}
ENV=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PYTHONOPTIMIZE='0')

def demand(test,message):
    if not test:raise ValueError(message)

def discover(root=ROOT):
    scripts={p.parent.relative_to(root).as_posix() for p in root.rglob('run.py')}
    receipts={p.parent.relative_to(root).as_posix() for p in root.rglob('receipt.json')}
    demand(scripts==receipts==set(LANES),'Unregistered receipt, missing receipt, or missing producer: '+str((scripts,receipts)))
    return sorted(receipts)

def read_json(data):
    def pairs(items):
        out=dict(items)
        demand(len(out)==len(items),'Duplicate JSON field')
        return out
    def forbidden(_):
        raise ValueError('Noninteger JSON number')
    return json.loads(data,object_pairs_hook=pairs,parse_float=forbidden,parse_constant=forbidden)

def manifest():
    path=ROOT/'SHA256SUMS.txt';record={}
    for line in path.read_text().splitlines():
        m=re.fullmatch(r'([a-f0-9]{64})  (.+)',line)
        demand(m,'Malformed SHA-256 entry');digest,name=m.groups()
        demand(name not in record and name==Path(name).as_posix() and not Path(name).is_absolute()
               and '..' not in Path(name).parts,'Duplicate or invalid path');record[name]=digest
    paths=[p for p in ROOT.rglob('*') if p.is_file() and p!=path and '__pycache__' not in p.parts]
    demand(all(not p.is_symlink() for p in ROOT.rglob('*')),'Symlink in release')
    actual={p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest() for p in paths}
    demand(actual==record,'File membership or SHA-256 mismatch');return len(actual),sha256(path.read_bytes()).hexdigest()

def hygiene(body,suffix):
    words=['g'+'cd','l'+'cm','s'+'pf','dou'+'ble']
    pattern='|'.join(map(re.escape,words))+r'|flo' + r'at\s*\(|math\s*\.\s*(?:lo' + r'g|sq' +r'rt)\b'
    demand(not re.search(pattern,body),'Forbidden discrete core token')
    if suffix=='.py':
        tree=ast.parse(body);bad={'lo'+'g','sq'+'rt',*words}
        aliases={a.asname or 'math' for node in ast.walk(tree) if isinstance(node,ast.Import) for a in node.names if a.name=='math'}
        for node in ast.walk(tree):
            if isinstance(node,ast.ImportFrom) and node.module=='math':
                demand(all(x.name not in bad|{'*'} for x in node.names),'Forbidden arithmetic import')
            if isinstance(node,ast.Attribute) and isinstance(node.value,ast.Name) and node.value.id in aliases:
                demand(node.attr not in bad,'Forbidden module alias arithmetic')
            if isinstance(node,ast.Call) and isinstance(node.func,ast.Name) and node.func.id=='getattr' and node.args:
                demand(not(isinstance(node.args[0],ast.Name) and node.args[0].id in aliases),'Dynamic arithmetic dispatch')
            if isinstance(node,ast.Name):
                demand(node.id!='flo'+'at','Binary real constructor')
            if isinstance(node,ast.Constant):
                demand(type(node.value).__name__ not in ('flo'+'at','complex'),'Binary real literal')

PHYSICAL={
    'common/coordinates.hpp':('assert(Wide(p)*cof+rem==x)','assert(Wide(t)*A+r==x)','assert(Wide(T)*A*K+Wide(s)*A+r==x)'),
    'tail/raster.cpp':('assert(Wide(p)*cof+rem==x&&Wide(t)*anchor+r==x&&Wide(T)*(anchor*p)+s*anchor+r==x)','check_address(x,A,q);','check_address(v,A,q);','check_address(x,A,rem[i]);'),
    'nyquist/tiles.cpp':('locate(x,v,base,2*next/base)','locate(x,j,base,2*next/base)','assert(iroot(Umax)<=prime_bank_max','assert(carrier_count>0'),
    'nyquist/alias.cpp':('locate(L,j,w,2*v/w)','assert(iroot(max_target)<=prime_bank_max','assert(carrier_count>0)'),
    'middle/middle.cpp':('locate(u,q,A,q)','locate(a,q,A,q)','assert(iroot(max_target)<=prime_bank_max)','assert(carrier_count>0)'),
    'cubic/prefix.cpp':('locate(start,p,A,1)','locate(b,d,A,1)','locate(e*b,e,A,1)'),
    'cubic/run.py':('t*30*d+r==xx==p*co+rem',),
    'cubic/panels.py':('t*(30*d)+r==zandright*cof+rem==z',),
    'density/bank.cpp':('locate(k*f,f,6,f)','assert(iroot(max_target)<=prime_bank_max)'),
    'density/shared.py':('p*cof+rem==mandt*6+r==mandT*(6*p)+z*6+r==m',),
    'density/tuples.cpp':('locate(x+i,p,6,p).rem==0',),
    'geode/run.py':('t*6+r==xandp*cof+rem==x',),
    'geode/shell.cpp':('locate(x,p,6,p)','locate(x,30030,6,5005)','assert(iroot(max_target)<=prime_bank_max)','assert(carrier_count>0)'),
    'qam/run.py':('t*A+r==xandp*cof+rem==x',)}
# Remaining sources are runners, analytic routines, derived reducers, or independent toy controls.
OTHER=set("""verify_v9.py tail/model.py tail/prices.py tail/run.py tail/species.py nyquist/prices.py nyquist/run.py
middle/run.py density/audit_small.py density/run.py density/single.py cubic/bounds.py cubic/threshold.py
qam/charts.cpp qam/extreme.py qam/intervals.py""".split())

def static_checks():
    kinds={'.cpp','.py','.hpp','.cc','.cxx','.h','.hh','.hxx','.c'}
    cores={p.relative_to(ROOT).as_posix():p for p in ROOT.rglob('*') if p.suffix.lower() in kinds}
    demand(set(cores)==set(PHYSICAL)|OTHER,'Source registration mismatch '+str(set(cores)^(set(PHYSICAL)|OTHER)))
    for name,p in sorted(cores.items()):
        body=p.read_text()
        try:hygiene(body,p.suffix)
        except ValueError as err:raise ValueError(name+': '+str(err)) from err
        if name=='verify_v9.py':continue
        demand(not re.search('[-]D'+r'NDEBUG|#\s*define\s+'+'NDEBUG',body),'Disabled native assertions in '+name)
        if name not in PHYSICAL:continue
        if p.suffix=='.py':
            # Only executable assertion expressions count as coordinate checks.
            node=ast.parse(body)
            code='\n'.join(ast.get_source_segment(body,x.test) for x in ast.walk(node) if isinstance(x,ast.Assert))
        else:
            code=re.sub(r'//[^\n]*|/\*.*?\*/','',body,flags=re.S)
        code=''.join(code.split())
        for item in PHYSICAL[name]:demand(item in code,'Missing executing carry assertion or call in '+name)
        if any('locate(' in a for a in PHYSICAL[name]):
            demand('#include"../common/coordinates.hpp"' in code,'Shared coordinates missing in '+name)
    return len(cores)

def regen(lane):
    # Exclude the published answer when compiling or producing fresh evidence.
    with TemporaryDirectory() as td:
        t=Path(td);dst=t/lane
        shutil.copytree(ROOT/lane,dst,ignore=shutil.ignore_patterns('receipt.json','__pycache__'))
        shutil.copytree(ROOT/'common',t/'common')
        result=subprocess.run([sys.executable,'-B',str(dst/'run.py'),'--write'],cwd=dst,env=ENV,capture_output=True,text=True)
        demand(result.returncode==0,lane+' failed\n'+result.stdout+result.stderr)
        demand(list(t.rglob('receipt.json'))==[dst/'receipt.json'],'Unexpected replay receipt in '+lane)
        data=(dst/'receipt.json').read_bytes()
        demand(data==(ROOT/lane/'receipt.json').read_bytes(),'Replay differs: '+lane)
    return read_json(data)

def evidence(row,tag=None):
    demand(isinstance(row,dict) and row.get('evidence_class') in CLASSES,'Missing or unknown headline evidence class')
    if tag:demand(row['evidence_class']==tag,'Incorrect evidence class for metric')

def check_tags(R):
    expected={
        'tail':'evidence_class source cutoffs head discriminants carriers band_format phase_format ratio_format transports',
        'nyquist':'evidence_class unit_density_discrepancy_rows price_ticks_per_bit shells adjacent_shell_sliver_differences',
        'middle':'evidence_class carrier_count prime_bank_max frames joins codes chiral_pronic_mod12_rows owner_chiral_transition_rows examples',
        'density':'evidence_class factorial_error single all_prime_benchmark sensitivity tuples model_scope max_target prime_bank_max independent_oracles',
        'qam':'evidence_class carrier charts extreme_pair_constant summary',
        'cubic':'display_ticks dyadic_scale conductors conditional',
        'geode':'evidence_class full_million_carriers first_nine_rough_sources_product rank_rows_single rank_rows_multi physical million_shell_heads wheel first_full_tile count_full_tiles start_sliver end_sliver'}
    demand(set(R)==set(expected)==set(LANES),'Missing or unregistered tagged receipt')
    def walk(value):
        if isinstance(value,dict):
            if 'evidence_class' in value:evidence(value)
            for child in value.values():walk(child)
        elif isinstance(value,list):
            for child in value:walk(child)
    for lane,keys in expected.items():
        demand(set(R[lane])==set(keys.split()),'Unregistered top-level headline or missing metric in '+lane)
        walk(R[lane])
        if lane!='cubic':
            target={'density':'asymptotic_zero_pnt_proof','tail':'partial_bank_constrained_lp'}.get(lane,'complete_census')
            evidence(R[lane],target)
    for x in R['tail']['carriers']:evidence(x,'complete_census')
    for x in R['tail']['transports']:
        evidence(x)
        for s in x['stages']:
            evidence(s,'partial_bank_constrained_lp');evidence(s['bank_bands_and_global'],'complete_census');evidence(s['phase_supplies'],'complete_census')
            for p in s['series'].values():
                evidence(p);evidence(p['actual'],'full_sieve_target_eval');evidence(p['L0'],'partial_bank_constrained_lp')
                for name in ('L1','L2','L3'):
                    for key,child in p[name].items():
                        if isinstance(child,dict):
                            full=(key=='signed_Catalan_species_reconstruction' or (key=='signed_sorted_product_coupling' and child['undetermined_multiplicity_nonzero_vectors']==0))
                            evidence(child,'full_sieve_target_eval' if full else 'partial_bank_constrained_lp')
    for s in R['nyquist']['shells']:
        evidence(s)
        for m in s['slivers']:evidence(m)
    for row in R['middle']['frames']+R['geode']['physical']:evidence(row)
    d=R['density']
    for row in d['single']+d['all_prime_benchmark']+d['sensitivity']+list(d['tuples']['best'].values())+list(d['tuples']['joint_all_four_prices'].values()):evidence(row,'asymptotic_zero_pnt_proof')
    for row in [d['factorial_error'],d['tuples'],*d['factorial_error']['trials']]:evidence(row,'asymptotic_zero_pnt_proof')
    evidence(d['independent_oracles'],'complete_census')
    for g in R['geode']['full_million_carriers']:
        for obj in [g,g['rank_data'],*g['halves'],*g['cells']]:
            evidence(obj,'complete_census')
            if g['d']==9 and obj is not g:evidence(obj['reduced_depth8'],'complete_census')
    for c in R['qam']['charts']+[R['qam']['summary'],R['qam']['carrier']]:evidence(c,'complete_census')
    evidence(R['qam']['extreme_pair_constant'],'asymptotic_zero_pnt_proof')
    for c in R['cubic']['conductors']:evidence(c,'complete_census' if c['D']==163 else 'partial_bank_constrained_lp')
    evidence(R['cubic']['conditional'],'asymptotic_zero_pnt_proof')

def ablation(data):
    cutoffs=[11,31,97,149,211,307,397]
    demand([t['target'] for t in data['transports']]==[1000001,1000455,1002160],'Missing comparison')
    for t in data['transports']:
        demand([s['C'] for s in t['stages']]==cutoffs,'Missing bank cutoff')
        for s in t['stages']:
            demand(set(s['series'])=={'native/unit','native/bits','lambda37_66/unit','lambda37_66/bits'},'Missing signed observable')
            for p in s['series'].values():
                truth,other=p['actual']['exact_surrogate_numerators']
                demand(truth==other and p['denominator']>0,'Point evaluation or scale missing')
                err=p['price_error_numerators'];den=p['denominator']
                demand(err[0]<=0<=err[1],'Price error misses zero')
                for key,cell in [('L0',p['L0']),*((name,cell) for layer in ('L1','L2','L3') for name,cell in p[layer].items() if isinstance(cell,dict))]:
                    lo,hi=cell['exact_surrogate_numerators']
                    demand(cell['outward_integers']==[(lo+err[0])//den,-((-(hi+err[1]))//den)],'Outward pricing error in '+key)
                c=p['L3']['signed_Catalan_species_reconstruction']
                demand(sum(c['weighted_scaled_terms_raw_and_A2_A3_A4_and_prime_powers'])==c['integer_scale']*truth,'Exact species reconstruction')
                demand(p['L3']['signed_sorted_product_coupling']['exact_surrogate_numerators'][0]<=truth<=p['L3']['signed_sorted_product_coupling']['exact_surrogate_numerators'][1],'Signed product coupling')
                rows=p['L2']['ratio_rows_M_over_Nminus']
                for _,r12,m,neg,zero,pos,lo,hi in rows:
                    demand(r12 in (1,5,7,11) and min(neg,zero,pos,lo)>=0 and lo<=m<=hi<=neg+zero+pos,'Rail populations or constrained supply')
                def inside(x,y):
                    l,h=x['exact_surrogate_numerators'];a,b=y['exact_surrogate_numerators']
                    demand(l<=a<=truth<=b<=h,'Ablation containment failed')
                for mode in ('bracket','exact_totals'):
                    base=p['L1'][mode];ch=p['L2'][mode+'_mod4'];rail=p['L2'][mode+'_mod12'];phase=p['L3'][mode+'_quotient_phase']
                    for a,b in [(p['L0'],base),(base,ch),(ch,rail),(rail,phase)]:inside(a,b)
                demand(p['L2']['ratio_rows_M_over_Nminus'] and s['phase_supplies']['rows'],'Missing physical rail or phase supply')

def species(data,tail):
    frames=data['frames'];demand([f['frame'] for f in frames]==list(range(6)) and len(data['joins'])==5,'Missing physical frame')
    owners=['earlier_owner','LPF_eq_q_composite_cofactor','LPF_eq_q_prime_cofactor']
    demand([sum(f[k] for f in frames) for k in owners]==[4113695,478631,914743] and sum(f['raw'] for f in frames)==5507069,'Raw pooled Pven ledger drift')
    code_keys=['three_distinct','lower_repeat','upper_repeat','cube','P4']
    for i,rows in enumerate(data['joins']):
        for code,key in enumerate(code_keys,2):
            demand(sum(v for a,b,v in rows if a==code)==frames[i][key] and sum(v for a,b,v in rows if b==code)==frames[i+1][key],'Species-specific join fails for '+key)
    for q in frames:
        a,b,c=[q[k] for k in ('earlier_owner','LPF_eq_q_composite_cofactor','LPF_eq_q_prime_cofactor')]
        demand(min(a,b,c)>=0 and a+b+c==q['raw'],'Non-disjoint owner ledger')
        demand(sum(q[k] for k in ('three_distinct','lower_repeat','upper_repeat','cube','P4'))==b,'Broken cubic species')
    for x in tail['carriers']:
        a=x['owner_split'];demand(len(a)==3 and sum(a)==x['carrier_count'] and min(a)>=0,'Tail Pven split')
        demand(a==[sum(row[k] for row in x['pronic_chiral_species']) for k in (2,3,4)],'Chiral owner totals')

def geometry(R):
    middle=R['middle'];frames=middle['frames']
    demand({r[0] for r in middle['chiral_pronic_mod12_rows']}==set(range(6)),'Missing frame addresses')
    for i,rows in enumerate(middle['joins']):
        demand(sum(n for a,b,n in rows if 2<=a<=6)==frames[i]['LPF_eq_q_composite_cofactor'],'Old frame not conserved')
        demand(sum(n for a,b,n in rows if 2<=b<=6)==frames[i+1]['LPF_eq_q_composite_cofactor'],'New frame not conserved')
    demand(all((a+2)%4==b and (not p or p!=q) for _,_,_,_,a,b,p,q,_ in middle['owner_chiral_transition_rows']),'Chiral drift or repeating owner')
    for row in R['tail']['carriers']:
        demand({tuple(k[:2]) for k in row['pronic_chiral_species']}=={(i,j) for i in range(3) for j in range(3)},'Missing pronic/chiral cell')
    demand(len(R['nyquist']['adjacent_shell_sliver_differences'])==2,'Missing adjacent wave comparisons')
    for n in R['nyquist']['shells']:
        demand({r[4] for r in n['rows']}=={0,1} and {0,2}<={r[3] for r in n['rows']},'Missing Legendre half/chi')
    for g in R['geode']['physical']:demand(g['Q']==[sum(c[k] for half in g['rank_by_pronic_chiral'] for c in half) for k in range(g['d']+1)],'Physical rank sums')

def horizon(R):
    def check(x):demand(x['carrier_count']>0 and isqrt(x['max_target'])<=x['prime_bank_max'],'Empty carrier or insufficient source bank')
    for row in R['tail']['carriers']+R['cubic']['conductors']+[R['qam']['carrier']]+R['geode']['full_million_carriers']:check(row)
    expected_grid=set(product((1000000,1000001),(3,4,5,9)))
    g=R['geode']['full_million_carriers'];demand(len(g)==len(expected_grid) and {(x['n'],x['d']) for x in g}==expected_grid,'Missing new Geode carrier')
    for x in g:
        cells=x['cells'];halves=x['halves'];d=x['d'];q=x['rank_data']['Q']
        demand(x['max_target']==x['n']*(x['n']+2) and x['old']**(d+1)<=x['max_target']<x['u']**(d+1),'Geode square-onset horizon')
        demand(len(cells)==4 and len(halves)==2 and len(q)==d+1 and sum(q)==x['carrier_count'],'Geode carrier dimensions')
        for h in range(2):
            demand(halves[h]['Q']==[i+j for i,j in zip(cells[2*h]['Q'],cells[2*h+1]['Q'])],'Geode local half reconstruction')
        demand(q==[i+j for i,j in zip(halves[0]['Q'],halves[1]['Q'])],'Geode rank conservation')
        for c in cells:demand(sum(c['first_owner_split'])==sum(i*v for i,v in enumerate(c['Q'])),'Geode owner conservation')
    density=R['density'];keys=('B','h','richness')
    expected_single=set(product((43,59,73,97),('1/2000','1/6'),('0','7/10')))
    demand(len(density['single'])==len(expected_single) and {tuple(x[k] for k in keys) for x in density['single']}==expected_single,'Density experiment matrix')
    expected_tuple={f'{a}/{h}/{t}' for a,h,t in product(range(2,7),('1/2000','1/6'),('0','7/10'))}
    demand(set(density['tuples']['best'])==expected_tuple,'Missing tuple phase')
    demand({(x['N'],x['W'],x['W_next']) for x in R['nyquist']['shells']}=={(1000000,210,2310),(1000001,210,2310),(6000000,2310,30030),(6000001,2310,30030)},'Missing Nyquist shell')
    for row in R['nyquist']['shells']:
        demand(row['carrier_count']>0 and row['N']**2>row['W_next']**3,'Moving head outside its physical range')
    for row in R['tail']['carriers']:demand(row['n']**2>2310**3,'Empty moving range')
    demand(R['middle']['carrier_count']>0 and isqrt(407386990)<=R['middle']['prime_bank_max'],'Goldbach source horizon')
    demand(isqrt(R['density']['max_target'])<=R['density']['prime_bank_max'],'Density source horizon')
    ds={163,427,1007,1483,2683,4027,5923}; charts=R['qam']['charts']
    demand(len(charts)==63 and {(x['D'],x['total_shifts'],x['log_support']) for x in charts}==set(product(ds,(15,31,63),(6,9,12))),'Missing QAM chart')
    demand(len(R['cubic']['conductors'])==7 and {x['D'] for x in R['cubic']['conductors']}==ds,'Missing cubic conductor')

def require_rejection(f):
    try:f()
    except (ValueError,KeyError,AssertionError):return
    raise RuntimeError('Negative control unexpectedly passed')

if __name__=='__main__':
    demand(__debug__,'Assertions must be enabled')
    lanes=discover();snapshot=manifest();print(snapshot[0],'checksums valid before replay.',flush=True)
    print('CHECK-01 PASS',static_checks(),'sources scanned; physical carry sites registered.',flush=True)
    require_rejection(lambda:hygiene('x='+'flo'+'at(1)', '.py'))
    with ThreadPoolExecutor(max_workers=2) as pool:R=dict(zip(lanes,pool.map(regen,lanes)))
    print('CHECK-02 PASS all registered carry assertions ran in clean builds.',flush=True)
    geometry(R);print('CHECK-03 PASS pronic, chiral and adjacent ledgers.',flush=True)
    check_tags(R);require_rejection(lambda:evidence({'evidence_class':'unknown'}))
    bad_tags=R.copy();bad_tags['density']=deepcopy(R['density']);del bad_tags['density']['factorial_error']['trials'][0]['evidence_class']
    require_rejection(lambda:check_tags(bad_tags));print('CHECK-04 PASS headline evidence classes.',flush=True)
    ablation(R['tail'])
    broken=deepcopy(R['tail']);del broken['transports'][0]['stages'][0]['series']['native/unit']['L3']
    require_rejection(lambda:ablation(broken))
    print('CHECK-05 PASS all 84 four-layer series; deleted-layer test rejected.',flush=True)
    species(R['middle'],R['tail']);bad=deepcopy(R['middle']);bad['frames'][0]['raw']+=1
    require_rejection(lambda:species(bad,R['tail']))
    print('CHECK-06 PASS three-way Pven accounting and miscount negative control.',flush=True)
    horizon(R);print('CHECK-07 PASS source horizons, nonempty populations and moving thresholds.',flush=True)
    demand((ROOT/'SOURCE_AND_CLAIM_LEDGER.md').stat().st_size>0,'Claim ledger absent')
    demand(R['nyquist']['price_ticks_per_bit']==1<<20 and R['cubic']['dyadic_scale']==1<<54,'Price scale')
    demand(R['qam']['carrier']['signed_order_ticks'] and R['qam']['carrier']['dyadic_order_scale']>0,'Missing integer order')
    demand(snapshot==manifest(),'Manifest bytes or membership changed')
    print('CHECK-08 PASS all seven receipts regenerated byte for byte; pre/post SHA-256 verified.',flush=True)
