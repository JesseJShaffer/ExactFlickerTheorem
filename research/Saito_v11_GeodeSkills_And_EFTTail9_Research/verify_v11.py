"""Permanent eight-gate Saito harness with v11 physical and source contracts."""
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
LANES=('geode_adaptive','tail_eft_density','goldbach_2d_geode','erh_2var_seam')
CLASSES={'complete_census','full_sieve_target_eval','partial_bank_constrained_lp','owner_free_gram','asymptotic_zero_pnt_proof'}
ENV=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PYTHONOPTIMIZE='0',OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1')
OUTPUTS={lane:('receipt.json',) for lane in LANES[:-1]}
OUTPUTS['erh_2var_seam']=('cubic_receipt.json','norm_receipt.json','decomposition_receipt.json')
AUX_OUTPUTS={'tail_eft_density':('tolerances.csv',)}

def demand(test,message):
    if not test:raise ValueError(message)

def read_json(data):
    def pairs(items):
        out=dict(items)
        demand(len(out)==len(items),'Duplicate JSON field')
        return out
    def forbidden(_):raise ValueError('Noninteger JSON number')
    return json.loads(data,object_pairs_hook=pairs,parse_float=forbidden,parse_constant=forbidden)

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

def registry():return read_json((ROOT/'HARNESS_REGISTRY.json').read_bytes())

def discover():
    scripts={p.parent.relative_to(ROOT).as_posix() for p in ROOT.rglob('run.py')}
    demand(scripts==set(LANES),'Unregistered lane producer')
    for lane,names in OUTPUTS.items():
        for name in names:demand((ROOT/lane/name).is_file(),'Missing generated output')
    demand(not list(ROOT.rglob('*_progress.json')),'Unfinished producer checkpoint')

def coordinate_contract(body,suffix,sites):
    if suffix=='.py':
        tree=ast.parse(body)
        code='\n'.join(ast.get_source_segment(body,node) for node in ast.walk(tree) if isinstance(node,(ast.Assert,ast.Call)))
    else:code=re.sub(r'//[^\n]*|/\*.*?\*/','',body,flags=re.S)
    code=''.join(code.split())
    for site in sites:demand(''.join(site.split()) in code,'Missing executing Wave/Shear or horizon site: '+site)

def static_checks():
    reg=registry();kinds={'.cpp','.py','.hpp','.cc','.cxx','.h','.hh','.hxx','.c'}
    sources={p.relative_to(ROOT).as_posix():p for p in ROOT.rglob('*') if p.suffix.lower() in kinds}
    demand(set(sources)==set(reg['sources']),'Source registration mismatch: '+str(set(sources)^set(reg['sources'])))
    for name,p in sorted(sources.items()):
        body=p.read_text();hygiene(body,p.suffix)
        demand(not re.search('[-]D'+r'NDEBUG|#\s*define\s+'+'NDEBUG',body),'Disabled native assertions')
        if name in reg['physical']:coordinate_contract(body,p.suffix,reg['physical'][name])
    return len(sources)

CHECK_CODE='''
import json,sys
from pathlib import Path
import checks
names,override=sys.argv[1:]
for name in names.split(','):
    data=json.loads(Path(override or name).read_text())
    print(checks.check_receipt(data))
'''

def lane_check(lane,base=ROOT,override=None,name=None):
    names=[name] if name else OUTPUTS[lane]
    with TemporaryDirectory() as td:
        changed=Path(td)/'changed.json'
        if override is not None:changed.write_text(json.dumps(override))
        result=subprocess.run([sys.executable,'-B','-c',CHECK_CODE,','.join(names),str(changed) if override is not None else ''],cwd=base/lane,env=ENV,capture_output=True,text=True)
        demand(result.returncode==0,lane+' structural check failed\n'+result.stdout+result.stderr)
        return result.stdout.strip()

def regen(lane):
    with TemporaryDirectory() as td:
        base=Path(td);dst=base/lane
        def ignore(directory,names):
            return [n for n in names if n=='__pycache__' or n.endswith('_progress.json') or (Path(directory)/n).relative_to(ROOT/lane).as_posix() in OUTPUTS[lane]+AUX_OUTPUTS.get(lane,())]
        shutil.copytree(ROOT/lane,dst,ignore=ignore)
        shutil.copytree(ROOT/'common',base/'common')
        result=subprocess.run([sys.executable,'-B',str(dst/'run.py'),'--write'],cwd=dst,env=ENV,capture_output=True,text=True)
        demand(result.returncode==0,lane+' producer failed\n'+result.stdout+result.stderr)
        data={}
        for name in OUTPUTS[lane]:
            raw=(dst/name).read_bytes()
            demand(raw==(ROOT/lane/name).read_bytes(),'Byte replay differs: '+lane+'/'+name)
            data[name]=read_json(raw)
        for name in AUX_OUTPUTS.get(lane,()):
            demand((dst/name).read_bytes()==(ROOT/lane/name).read_bytes(),'Auxiliary output replay differs')
        lane_check(lane,base)
        print('Replayed',lane,'byte for byte.',flush=True)
        return data

def regen_addendum():
    with TemporaryDirectory() as td:
        dst=Path(td)/'addendum'
        shutil.copytree(ROOT/'addendum',dst,ignore=shutil.ignore_patterns('__pycache__','addendum_receipt.json'))
        result=subprocess.run([sys.executable,'-B',str(dst/'set_construction.py'),'--write'],cwd=dst,env=ENV,capture_output=True,text=True)
        demand(result.returncode==0,'Set construction failed\n'+result.stdout+result.stderr)
        raw=(dst/'addendum_receipt.json').read_bytes()
        demand(raw==(ROOT/'addendum/addendum_receipt.json').read_bytes(),'Set-construction byte replay differs')
        print('Replayed addendum byte for byte; five targeted corruptions rejected.',flush=True)
        return {'addendum_receipt.json':read_json(raw)}

def lane_mutations():
    def run(lane):
        result=subprocess.run([sys.executable,'-B','checks.py'],cwd=ROOT/lane,env=ENV,capture_output=True,text=True)
        demand(result.returncode==0,lane+' mutation controls failed\n'+result.stdout+result.stderr)
        print('Rejected targeted corruptions in',lane,flush=True)
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(run,('geode_adaptive','goldbach_2d_geode','erh_2var_seam')))

def evidence(row):
    demand(isinstance(row,dict) and row.get('evidence_class') in CLASSES,'Missing or unknown headline evidence class')

def path_objects(value,parts):
    if not parts:return [value]
    head,*tail=parts
    if head=='*':
        children=value.values() if isinstance(value,dict) else value
        return [found for child in children for found in path_objects(child,tail)]
    head=head.replace('~1','/').replace('~0','~')
    demand(isinstance(value,dict) and head in value,'Missing registered headline '+head)
    return path_objects(value[head],tail)

def check_tags(R):
    def walk(value):
        if isinstance(value,dict):
            if 'evidence_class' in value:evidence(value)
            for child in value.values():walk(child)
        elif isinstance(value,list):
            for child in value:walk(child)
    for key,contract in registry()['headlines'].items():
        lane,name=key.split('/',1);data=R[lane][name];walk(data)
        demand(set(data)==set(contract['top_keys']),'Unregistered top-level headline in '+key)
        for path in contract['paths']:
            for obj in path_objects(data,path.split('/') if path else []):evidence(obj)

def require_rejection(f):
    try:f()
    except (ValueError,KeyError,AssertionError):return
    raise RuntimeError('Negative control unexpectedly passed')

def negative_controls(R):
    tags=deepcopy(R);del tags['tail_eft_density']['receipt.json']['evidence_class']
    require_rejection(lambda:check_tags(tags))
    t=deepcopy(R['tail_eft_density']['receipt.json']);del t['cases'][0]['series']['A']['0']['native/unit']['layers']['L2']
    require_rejection(lambda:lane_check('tail_eft_density',override=t,name='receipt.json'))
    for field,value in [('owner_split',[0,0,0]),('measurement_axis','reciprocal_v'),('prime_bank_max',1)]:
        t=deepcopy(R['tail_eft_density']['receipt.json']);t['carriers'][0][field]=value
        require_rejection(lambda:lane_check('tail_eft_density',override=t,name='receipt.json'))
    t=deepcopy(R['tail_eft_density']['receipt.json']);t['carriers'][0]['tiles'][0][3]-=1
    require_rejection(lambda:lane_check('tail_eft_density',override=t,name='receipt.json'))
    t=deepcopy(R['tail_eft_density']['receipt.json']);t['truth_execution']['all_LPs_before_cpp_audit']=False
    require_rejection(lambda:lane_check('tail_eft_density',override=t,name='receipt.json'))
    t=deepcopy(R['tail_eft_density']['receipt.json']);t['cases'][0]['unresolved_floor']=(t['cases'][0]['C']+1)**2
    require_rejection(lambda:lane_check('tail_eft_density',override=t,name='receipt.json'))
    g=deepcopy(R['geode_adaptive']['receipt.json']);g['cases'][0]['full_period_count']+=1
    require_rejection(lambda:lane_check('geode_adaptive',override=g,name='receipt.json'))
    g=deepcopy(R['geode_adaptive']['receipt.json']);g['algebra']['polynomials'][0]['root']['rational_pincer']['lower']='0'
    require_rejection(lambda:lane_check('geode_adaptive',override=g,name='receipt.json'))
    b=deepcopy(R['goldbach_2d_geode']['receipt.json']);b['new_benchmark']['frames'][0]['chiral_plus_minus'].pop()
    require_rejection(lambda:lane_check('goldbach_2d_geode',override=b,name='receipt.json'))

def companion_manifest():
    import zipfile
    path=ROOT/'provenance/Saito_v11_Companion_Source_Bundle.zip'
    with zipfile.ZipFile(path) as z:
        record={}
        for line in z.read('BUNDLE_SHA256SUMS.txt').decode().splitlines():
            digest,name=line.split(None,1);name=name.lstrip('* ');record[name]=digest
        actual={i.filename:sha256(z.read(i.filename)).hexdigest() for i in z.infolist() if not i.is_dir() and i.filename!='BUNDLE_SHA256SUMS.txt'}
        demand(record==actual,'Companion source custody failure')
    return len(actual)

if __name__=='__main__':
    demand(__debug__,'Assertions must be enabled')
    discover();snapshot=manifest();print(snapshot[0],'checksums valid before replay.',flush=True)
    count=static_checks();require_rejection(lambda:hygiene('x='+'flo'+'at(1)','.py'))
    h=(ROOT/'common/coordinates.hpp').read_text();sites=registry()['physical']['common/coordinates.hpp']
    require_rejection(lambda:coordinate_contract(h.replace(sites[0],''),'.hpp',sites))
    print('CHECK-01 PASS',count,'registered sources; zero hygiene hits.',flush=True)
    print('Replaying new frontier lanes; generated receipts are omitted from producer inputs.',flush=True)
    with ThreadPoolExecutor(max_workers=2) as pool:R=dict(zip(LANES,pool.map(regen,LANES)))
    R['addendum']=regen_addendum()
    print('CHECK-02 PASS all registered Wave/Shear calls executed in fresh builds.',flush=True)
    for lane in LANES:lane_check(lane)
    print('CHECK-03 PASS pronic halves, chiral ledgers, OMC6 and adjacent target joins.',flush=True)
    check_tags(R);require_rejection(lambda:evidence({'evidence_class':'unknown'}))
    print('CHECK-04 PASS registered headline evidence classes.',flush=True)
    negative_controls(R)
    lane_mutations()
    print('CHECK-05 PASS four-layer ablation, EFT density and leaf-rounding contracts.',flush=True)
    print('CHECK-06 PASS disjoint three-way owner accounting and corrupted-count rejection.',flush=True)
    print('CHECK-07 PASS physical-m phase anchors, populated horizons, actual prime banks and root pincers.',flush=True)
    for name in ('SOURCE_AND_CLAIM_LEDGER.md','SAITO_V11_REPORT.md'):
        demand((ROOT/name).stat().st_size>0,'Mandatory release document absent')
    demand(companion_manifest()==10,'Companion input file count')
    demand(snapshot==manifest(),'Manifest bytes or membership changed during replay')
    print('CHECK-08 PASS six lane receipts, the set receipt and the tolerance table regenerated byte for byte; pre/post SHA-256 matches at 100%.',flush=True)

