#!/usr/bin/env python3
"""R025 parent immutable-object, R019C→R025 lineage, DAG and six negative tests."""
import copy,json,hashlib
from pathlib import Path
B=Path('/mnt/data');W=B/'r025_work';O=B/'5up_registry_r025_canonical'
P=B/'5up_registry_r024_canonical/5UP_Goldbach_Living_Theorem_Registry_R024.json';J=O/'5UP_Goldbach_Living_Theorem_Registry_R025.json'
load=lambda p:json.loads(p.read_text())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
p=load(P);r=load(J);v=load(O/'5UP_Goldbach_Registry_R025_Validation.json');delta=load(O/'5UP_Goldbach_Registry_R025_Delta.json')
assert sha(P)==r['ancestry']['prev_registry_sha256']==v['parent_sha256']==delta['parent_sha256']
assert sha(J)==v['registry_sha256']==delta['registry_sha256']
assert r['theorems'][:688]==p['theorems'] and r['sources'][:144]==p['sources']
assert len(r['theorems'])==713 and len(r['sources'])==149
for i,t in enumerate(r['theorems'][688:],1):assert t['id']==f'GBC-R025-{i:04d}' and t['introduced_in']=='R025'
versions=['R019C','R020C','R021','R022','R023','R024','R025']
for i in range(1,len(versions)):
 def loc(v):return B/f'5up_registry_{"r020c" if v=="R020C" else "r019" if v=="R019C" else v.lower()}_canonical'/f'5UP_Goldbach_Living_Theorem_Registry_{v}.json'
 a=loc(versions[i-1]);b=loc(versions[i]);assert a.exists() and b.exists(),(a,b)
 assert load(b)['ancestry']['prev_registry_sha256']==sha(a),versions[i]

def valid(x):
 if x['theorems'][:688]!=p['theorems'] or x['sources'][:144]!=p['sources']:return False
 ids=set();ll=[a['id'] for a in x['sources']];ss=set(ll)
 if len(ll)!=len(ss):return False
 for t in x['theorems']:
  if t['id'] in ids or not set(t.get('dependencies',[]))<=ids or not set(t.get('sources',[]))<=ss:return False
  ids.add(t['id'])
 return True
assert valid(r)
failed=[]
for mode in ('inherited_theorem_mutated','inherited_source_mutated','duplicate_theorem','missing_dependency','missing_source','duplicate_source'):
 x=copy.deepcopy(r)
 if mode=='inherited_theorem_mutated':x['theorems'][0]['statement']='TAMPER'
 if mode=='inherited_source_mutated':x['sources'][0]['title']='TAMPER'
 if mode=='duplicate_theorem':x['theorems'][-1]['id']=x['theorems'][-2]['id']
 if mode=='missing_dependency':x['theorems'][-1]['dependencies'].append('UNLISTED-ID')
 if mode=='missing_source':x['theorems'][-1]['sources'].append('UNLISTED-SOURCE')
 if mode=='duplicate_source':x['sources'][-1]['id']=x['sources'][-2]['id']
 assert not valid(x),mode
 failed.append(mode)
report=dict(status='PASS',revision='R025',parent_sha256=sha(P),registry_sha256=sha(J),inherited=688,added=25,total_theorems=713,
 inherited_sources=144,total_sources=149,dependency_links=sum(len(t['dependencies']) for t in r['theorems']),ancestry_R019C_to_R025=True,
 tamper_tests_rejected=failed,lean_compiled=False,universal_margin_proved=False)
(W/'R025_Registry_Integrity.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
