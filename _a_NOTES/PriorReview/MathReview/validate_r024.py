#!/usr/bin/env python3
"""R024 complete parent-object and R019C–R024 hash-chain integrity verifier."""
from pathlib import Path
import json,hashlib,copy
B=Path('/mnt/data');R=B/'5up_registry_r024_canonical';W=B/'r024_work';P=B/'5up_registry_r023_canonical/5UP_Goldbach_Living_Theorem_Registry_R023.json';J=R/'5UP_Goldbach_Living_Theorem_Registry_R024.json'
load=lambda p:json.loads(p.read_text())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
parent=load(P);current=load(J);v=load(R/'5UP_Goldbach_Registry_R024_Validation.json');d=load(R/'5UP_Goldbach_Registry_R024_Delta.json')
assert sha(P)==v['parent_sha256']==d['parent_sha256']==current['ancestry']['prev_registry_sha256']
assert sha(J)==v['registry_sha256']==d['registry_sha256']
assert len(parent['theorems'])==658 and len(parent['sources'])==139
assert current['theorems'][:658]==parent['theorems'] and current['sources'][:139]==parent['sources']
assert len(current['theorems'])==688 and len(current['sources'])==144
for k,t in enumerate(current['theorems'][658:],1):assert t['id']==f'GBC-R024-{k:04d}' and t['introduced_in']=='R024'
chain=[]
for prefix,name in [('r019_canonical','R019C'),('r020c_canonical','R020C'),('r021_canonical','R021'),('r022_canonical','R022'),('r023_canonical','R023'),('r024_canonical','R024')]:
  f=B/f'5up_registry_{prefix}'/f'5UP_Goldbach_Living_Theorem_Registry_{name}.json'
  assert f.is_file(),str(f)
  v0=load(f)
  if chain:assert v0['ancestry']['prev_registry_sha256']==chain[-1]['sha'],(name,v0['ancestry']['prev_registry_sha256'],chain[-1]['sha'])
  chain.append(dict(version=name,sha=sha(f),theorems=len(v0['theorems'])))

def verify(x):
 if x['theorems'][:658]!=parent['theorems'] or x['sources'][:139]!=parent['sources']:return False
 seen=set();sl=[s['id'] for s in x['sources']];source=set(sl)
 if len(sl)!=len(source):return False
 for t in x['theorems']:
  if t['id'] in seen or not set(t.get('dependencies',[]))<=seen or not set(t.get('sources',[]))<=source:return False
  seen.add(t['id'])
 return True
assert verify(current)
fail=[]
for change in ['mutate_inherited_theorem','mutate_inherited_source','duplicate_id','remove_dependency','remove_source','duplicate_source']:
 x=copy.deepcopy(current)
 if change=='mutate_inherited_theorem':x['theorems'][0]['statement']='TAMPER'
 if change=='mutate_inherited_source':x['sources'][0]['title']='TAMPER'
 if change=='duplicate_id':x['theorems'][-1]['id']=x['theorems'][-2]['id']
 if change=='remove_dependency':x['theorems'][-1]['dependencies'].append('NONEXISTENT')
 if change=='remove_source':x['theorems'][-1]['sources'].append('NONEXISTENT')
 if change=='duplicate_source':x['sources'][-1]['id']=x['sources'][-2]['id']
 assert not verify(x),change
 fail.append(change)
report=dict(status='PASS',revision='R024',parent_sha256=sha(P),registry_sha256=sha(J),parent_theorems_preserved=658,parent_sources_preserved=139,new_theorems=30,total_theorems=688,total_sources=144,dependency_edges=sum(len(t.get('dependencies',[])) for t in current['theorems']),ancestry_verified=[x['version'] for x in chain],ancestry_chain=chain,tamper_attempts_rejected=fail,lean_compiled=False,universal_margin_proved=False)
(W/'R024_Registry_Integrity.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='ancestry_chain'},indent=2))
