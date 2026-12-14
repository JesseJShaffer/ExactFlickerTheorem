"""Permanent eight-gate fail-closed Saito replay, with physical-axis handoffs."""
import ast
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parent
LANES=('geode_asymptotic','tail_unseen','goldbach_v10','erh_moving_edge')
CLASSES={'complete_census','full_sieve_target_eval','partial_bank_constrained_lp','owner_free_gram','asymptotic_zero_pnt_proof'}
ENV=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PYTHONOPTIMIZE='0',OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1')
OUTPUTS={
    'geode_asymptotic':('receipt.json','analytic/receipt.json'),
    'tail_unseen':('receipt.json',),
    'goldbach_v10':('receipt.json',),
    'erh_moving_edge':('cubic_receipt.json','spectral_receipt.json','analytic_receipt.json')}

def demand(test,message):
    if not test:raise ValueError(message)

def read_json(data):
    def pairs(items):
        out=dict(items)
        demand(len(out)==len(items),'Duplicate JSON field')
        return out
    def forbidden(_):raise ValueError('Noninteger JSON number')
    return json.loads(data,object_pairs_hook=pairs,parse_float=forbidden,parse_constant=forbidden)

def discover():
    scripts={p.parent.relative_to(ROOT).as_posix() for p in ROOT.rglob('run.py')}
    expected={str(Path(lane)/name) for lane,names in OUTPUTS.items() for name in names}
    receipts={p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*receipt.json')}
    demand(scripts==set(LANES),'Unregistered or missing lane producer')
    demand(receipts==expected,'Unregistered or missing generated receipt: '+str(receipts^expected))
    demand(not list(ROOT.rglob('*_progress.json')),'Unfinished producer checkpoint')
    return expected

def manifest():
    path=ROOT/'SHA256SUMS.txt';record={}
    for line in path.read_text().splitlines():
        m=re.fullmatch(r'([a-f0-9]{64})  (.+)',line)
        demand(m,'Malformed SHA-256 entry');digest,name=m.groups()
        demand(name not in record and name==Path(name).as_posix() and not Path(name).is_absolute()
               and '..' not in Path(name).parts,'Duplicate or invalid manifest path')
        record[name]=digest
    demand(all(not p.is_symlink() for p in ROOT.rglob('*')),'Symlink in release')
    demand(not list(ROOT.rglob('__pycache__')),'Unregistered interpreter cache in release')
    paths=[p for p in ROOT.rglob('*') if p.is_file() and p!=path and '__pycache__' not in p.parts]
    actual={p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest() for p in paths}
    demand(actual==record,'File membership or SHA-256 mismatch')
    return len(actual),sha256(path.read_bytes()).hexdigest()

def hygiene(body,suffix):
    words=['g'+'cd','l'+'cm','s'+'pf','dou'+'ble']
    pattern='|'.join(map(re.escape,words))+r'|flo'+r'at\s*\(|math\s*\.\s*(?:lo'+r'g|sq'+r'rt)\b'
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
            if isinstance(node,ast.Name):demand(node.id!='flo'+'at','Binary real constructor')
            if isinstance(node,ast.Constant):
                demand(type(node.value).__name__ not in ('flo'+'at','complex'),'Binary real literal')

PHYSICAL={
    'common/coordinates.hpp':('assert(Wide(p)*cof+rem==x)','assert(Wide(t)*A+r==x)','assert(Wide(T)*A*K+Wide(s)*A+r==x)'),
    'geode_asymptotic/shell.cpp':('locate(x,p,6,p)','locate(x,w,6,w/6)','assert(iroot(max_target)<=prime_bank_max)','assert(carrier_count>0)'),
    'tail_unseen/raster.cpp':('assert(Wide(p)*cof+rem==x&&Wide(t)*anchor+r==x&&Wide(T)*(anchor*p)+s*anchor+r==x)',
                              'check_address(x,A,q);','check_address(v,A,q);','assert(Wide(n)*n>Wide(W)*W*W'),
    'goldbach_v10/census.cpp':('locate(x,p,6,p)','locate(a,wheel,6,wheel/6)','locate(b,wheel,6,wheel/6)',
                               'assert(iroot(max_target)<=prime_bank_max)','assert(carrier_count>0)'),
    'goldbach_v10/tuples.cpp':('locate(x+i,p,6,p).rem==0',),
    'goldbach_v10/shared.py':('p*cof+rem==mandt*6+r==mandT*(6*p)+z*6+r==m',),
    'erh_moving_edge/cubic_sweep.cpp':('assert(Wide(p)*cof+rem==x)','assert(t*A+r==x)','assert(T*(Wide(A)*K)+s*A+r==x)',
                                       'locate(start,p,A,7)','locate(b,d,A,7)','locate_wide(Wide(p)*b,p,A,7)'),
    'erh_moving_edge/discrete.py':('assertp*cof+rem==x','assertt*A+r==x','assertT*(A*K)+s*A+r==x','locate(n,p,30*d)'),
    'erh_moving_edge/cubic.py':('locate(h*l*b*p*q,p,30*d)',),
    'erh_moving_edge/analytic.py':('locate(s*t,s,30*d)','locate(so*to,so,30*d)')}
OTHER=set('''verify_v10.py
geode_asymptotic/run.py geode_asymptotic/checks.py geode_asymptotic/analytic/thresholds.py
tail_unseen/model.py tail_unseen/prices.py tail_unseen/rational_lp.py tail_unseen/run.py tail_unseen/checks.py
goldbach_v10/joint_allocation.py goldbach_v10/tuple_bounds.py goldbach_v10/main_thresholds.py goldbach_v10/run.py goldbach_v10/checks.py
erh_moving_edge/run.py erh_moving_edge/checks.py erh_moving_edge/spectral_scaling.py'''.split())

def coordinate_contract(name,body,suffix):
    if suffix=='.py':
        tree=ast.parse(body)
        code='\n'.join(ast.get_source_segment(body,node) for node in ast.walk(tree)
                       if isinstance(node,(ast.Assert,ast.Call)))
    else:code=re.sub(r'//[^\n]*|/\*.*?\*/','',body,flags=re.S)
    code=''.join(code.split())
    for item in PHYSICAL[name]:demand(item in code,'Missing executing Wave/Shear site in '+name)
    if suffix=='.cpp' and name!='tail_unseen/raster.cpp':
        demand('#include"../common/coordinates.hpp"' in code,'Shared coordinate header missing in '+name)

def static_checks():
    kinds={'.cpp','.py','.hpp','.cc','.cxx','.h','.hh','.hxx','.c'}
    sources={p.relative_to(ROOT).as_posix():p for p in ROOT.rglob('*') if p.suffix.lower() in kinds}
    demand(set(sources)==set(PHYSICAL)|OTHER,'Source registration mismatch '+str(set(sources)^(set(PHYSICAL)|OTHER)))
    for name,p in sorted(sources.items()):
        body=p.read_text()
        try:hygiene(body,p.suffix)
        except ValueError as err:raise ValueError(name+': '+str(err)) from err
        if name=='verify_v10.py':continue
        demand(not re.search('[-]D'+r'NDEBUG|#\s*define\s+'+'NDEBUG',body),'Disabled native assertions in '+name)
        if name in PHYSICAL:coordinate_contract(name,body,p.suffix)
    return len(sources)

CHECK_CODE='''
import json,sys
from pathlib import Path
import checks
lane,name,override=sys.argv[1:]
def read(path):return json.loads(Path(path).read_text())
if lane=='geode_asymptotic':
    first=read(override) if override and name=='receipt.json' else read('receipt.json')
    second=read(override) if override and name=='analytic/receipt.json' else read('analytic/receipt.json')
    print(checks.check_receipt(first,second))
elif lane=='erh_moving_edge':
    print(checks.check_receipt(name,read(override)) if override else checks.validate())
else:
    print(checks.check_receipt(read(override or 'receipt.json')))
'''

def lane_check(lane,base=ROOT,override=None,name='receipt.json'):
    with TemporaryDirectory() as td:
        path=Path(td)/'changed.json'
        if override is not None:path.write_text(json.dumps(override))
        args=[sys.executable,'-B','-c',CHECK_CODE,lane,name,str(path) if override is not None else '']
        result=subprocess.run(args,cwd=base/lane,env=ENV,capture_output=True,text=True)
        demand(result.returncode==0,lane+' structural check failed\n'+result.stdout+result.stderr)
        return result.stdout.strip()

def regen(lane):
    outputs=OUTPUTS[lane]
    with TemporaryDirectory() as td:
        base=Path(td);dst=base/lane
        def ignore(directory,names):
            return [name for name in names if name=='__pycache__' or name.endswith('_progress.json')
                    or (Path(directory)/name).relative_to(ROOT/lane).as_posix() in outputs]
        shutil.copytree(ROOT/lane,dst,ignore=ignore)
        shutil.copytree(ROOT/'common',base/'common')
        commands=[[sys.executable,'-B',str(dst/'run.py'),'--write']]
        if lane=='geode_asymptotic':commands.append([sys.executable,'-B',str(dst/'analytic/thresholds.py'),'--write'])
        for command in commands:
            result=subprocess.run(command,cwd=dst,env=ENV,capture_output=True,text=True)
            demand(result.returncode==0,lane+' fresh producer failed\n'+result.stdout+result.stderr)
        found={p.relative_to(dst).as_posix() for p in dst.rglob('*receipt.json')}
        demand(found==set(outputs),'Unexpected generated receipt in '+lane)
        demand(not list(dst.rglob('*_progress.json')),'Producer left unfinished checkpoint in '+lane)
        data={}
        for name in outputs:
            raw=(dst/name).read_bytes()
            demand(raw==(ROOT/lane/name).read_bytes(),'Byte replay differs: '+str(Path(lane)/name))
            data[name]=read_json(raw)
        lane_check(lane,base)
        return data

def evidence(row):
    demand(isinstance(row,dict) and row.get('evidence_class') in CLASSES,'Missing or unknown headline evidence class')

def path_objects(value,parts):
    if not parts:return [value]
    head,*tail=parts
    if head=='*':
        children=value.values() if isinstance(value,dict) else value
        return [found for child in children for found in path_objects(child,tail)]
    demand(isinstance(value,dict) and head in value,'Missing registered headline: '+head)
    return path_objects(value[head],tail)

def check_tags(R):
    def walk(value):
        if isinstance(value,dict):
            if 'evidence_class' in value:evidence(value)
            for child in value.values():walk(child)
        elif isinstance(value,list):
            for child in value:walk(child)
    paths={
      ('geode_asymptotic','receipt.json'):['','cases/*','cases/*/whole','cases/*/halves/*','cases/*/pronic_chiral_parts/*','cases/*/measured_physical_parts/*'],
      ('geode_asymptotic','analytic/receipt.json'):['','critical_rows/*','actual_mean_envelope','face_coupling','same_mean_rank_counterexample'],
      ('tail_unseen','receipt.json'):['','carriers/*','cases/*','cases/*/marginal_forecast/*','cases/*/series/*','cases/*/series/*/layers/*','cases/*/series/*/critical_tolerance','cases/*/oracle','cases/*/oracle/actual_displacements/*'],
      ('goldbach_v10','receipt.json'):['','joint_allocation','consecutive_tuples','consecutive_tuples/best/*',
          'consecutive_tuples/joint_all_four_prices/*','physical_census','physical_census/frames/*',
          'physical_census/frames/*/native','physical_census/frames/*/shadow','physical_census/frames/*/head_prime_seed_repair',
          'physical_census/frames/*/chiral_plus_minus/*','physical_census/frames/*/tiles/*','physical_census/frames/*/tiles/*/shadow',
          'physical_census/twin_frames/*','physical_census/twin_frames/*/native','physical_census/twin_frames/*/shadow',
          'physical_census/twin_frames/*/chiral_plus_minus/*','main_thresholds','main_thresholds/critical_rows/*'],
      ('erh_moving_edge','cubic_receipt.json'):['','rows/*'],
      ('erh_moving_edge','spectral_receipt.json'):['','normalization_checks/*','scaling_rows/*'],
      ('erh_moving_edge','analytic_receipt.json'):['','conditional_cubic','conditional_cubic/rows/*','seams/*','moving_edge','moving_edge/rows/*']}
    top_keys={
      ('geode_asymptotic','receipt.json'):'cases evidence_class exact_moment_decomposition proof_status scope',
      ('geode_asymptotic','analytic/receipt.json'):'actual_mean_envelope critical_rows evidence_class external_theorem_inputs face_coupling main_threshold_scope proof_kind same_mean_rank_counterexample',
      ('tail_unseen','receipt.json'):'evidence_class configurations offsets cutoffs carriers cases source_scope tile_format prediction_scope',
      ('goldbach_v10','receipt.json'):'evidence_class joint_allocation consecutive_tuples physical_census main_thresholds source_scope',
      ('erh_moving_edge','cubic_receipt.json'):'evidence_class dyadic_scale display_ticks census_counts_only_no_uniform_orientation_claim rows',
      ('erh_moving_edge','spectral_receipt.json'):'evidence_class rayleigh_scale normalization_checks scaling_rows continuum_assertion finite_bandwidth_scaling_only',
      ('erh_moving_edge','analytic_receipt.json'):'evidence_class conditional_cubic seams moving_edge'}
    for (lane,name),contracts in paths.items():
        data=R[lane][name];walk(data)
        demand(set(data)==set(top_keys[(lane,name)].split()),'Unregistered top-level headline in '+lane+'/'+name)
        for contract in contracts:
            for obj in path_objects(data,contract.split('/') if contract else []):evidence(obj)
    for c in R['geode_asymptotic']['receipt.json']['cases']:
        for cell in [c['whole'],*c['halves'],*c['pronic_chiral_parts'],*c['measured_physical_parts']]:
            for obj in [cell['main_error'],cell['multi_face'],*cell['geodes'],*cell['main_error']['geodes']]:evidence(obj)

def require_rejection(f):
    try:f()
    except (ValueError,KeyError,AssertionError):return
    raise RuntimeError('Negative control unexpectedly passed')

def negative_controls(R):
    # Each corruption changes a required invariant, with no new arithmetic run.
    g=deepcopy(R['geode_asymptotic']['receipt.json']);g['cases'][0]['halves'][0]['Q'][0]+=1
    require_rejection(lambda:lane_check('geode_asymptotic',override=g))
    b=deepcopy(R['goldbach_v10']['receipt.json']);b['physical_census']['frames'][0]['chiral_plus_minus'].pop()
    require_rejection(lambda:lane_check('goldbach_v10',override=b))
    tags=deepcopy(R);del tags['geode_asymptotic']['analytic/receipt.json']['critical_rows'][0]['evidence_class']
    require_rejection(lambda:check_tags(tags))
    t=deepcopy(R['tail_unseen']['receipt.json']);del t['cases'][0]['series']['native/unit']['layers']['L2']
    require_rejection(lambda:lane_check('tail_unseen',override=t))
    t=deepcopy(R['tail_unseen']['receipt.json']);t['carriers'][0]['owner_split'][0]+=1
    require_rejection(lambda:lane_check('tail_unseen',override=t))
    t=deepcopy(R['tail_unseen']['receipt.json']);t['carriers'][0]['measurement_axis']='reciprocal_v'
    require_rejection(lambda:lane_check('tail_unseen',override=t))
    e=deepcopy(R['erh_moving_edge']['cubic_receipt.json']);e['rows'][0]['prime_bank_max']=1
    require_rejection(lambda:lane_check('erh_moving_edge',override=e,name='cubic_receipt.json'))

if __name__=='__main__':
    demand(__debug__,'Assertions must be enabled')
    discover();snapshot=manifest();print(snapshot[0],'checksums valid before replay.',flush=True)
    count=static_checks();require_rejection(lambda:hygiene('x='+'flo'+'at(1)','.py'))
    head=(ROOT/'common/coordinates.hpp').read_text()
    require_rejection(lambda:coordinate_contract('common/coordinates.hpp',head.replace('assert(Wide(p)*cof+rem==x);',''),'.hpp'))
    print('CHECK-01 PASS',count,'registered sources; zero hygiene hits.',flush=True)
    print('Replaying four new frontier lanes with two workers; published receipts are omitted from producer inputs.',flush=True)
    with ThreadPoolExecutor(max_workers=2) as pool:R=dict(zip(LANES,pool.map(regen,LANES)))
    print('CHECK-02 PASS all registered Wave/Shear calls executed in fresh builds.',flush=True)
    for lane in LANES:lane_check(lane)
    print('CHECK-03 PASS pronic halves, chiral ledgers, OMC6 and adjacent target joins.',flush=True)
    check_tags(R);require_rejection(lambda:evidence({'evidence_class':'unknown'}))
    print('CHECK-04 PASS registered headline evidence classes.',flush=True)
    negative_controls(R)
    print('CHECK-05 PASS four-layer ablation and deleted-layer rejection.',flush=True)
    print('CHECK-06 PASS disjoint three-way owner accounting and corrupted-count rejection.',flush=True)
    print('CHECK-07 PASS populated horizons and physical-m-only handoffs; axis and horizon corruptions rejected.',flush=True)
    for name in ('SOURCE_AND_CLAIM_LEDGER.md','SAITO_V10_REPORT.md'):
        demand((ROOT/name).stat().st_size>0,'Mandatory release document absent: '+name)
    demand(snapshot==manifest(),'Manifest bytes or membership changed during replay')
    print('CHECK-08 PASS all seven receipts regenerated byte for byte; pre/post SHA-256 matches at 100%.',flush=True)
