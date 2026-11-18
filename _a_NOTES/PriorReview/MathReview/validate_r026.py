#!/usr/bin/env python3
"""R026 inherited content SHA and source/semantic DAG integrity, six red-team mutants."""
from pathlib import Path
import hashlib,copy,json
B=Path('/mnt/data');W=B/'r026_work';O=B/'5up_registry_r026_canonical'
P=B/'5up_registry_r025_canonical/5UP_Goldbach_Living_Theorem_Registry_R025.json'
J=O/'5UP_Goldbach_Living_Theorem_Registry_R026.json'
load=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
p=load(P);r=load(J);v=load(O/'5UP_Goldbach_Registry_R026_Validation.json');delta=load(O/'5UP_Goldbach_Registry_R026_Delta.json')
assert sha(P)==r['ancestry']['prev_registry_sha256']==v['parent_sha256']==delta['parent_sha256']
assert sha(J)==v['registry_sha256']==delta['registry_sha256']
assert r['theorems'][:713]==p['theorems'] and r['sources'][:149]==p['sources']
assert len(r['theorems'])==737 and len(r['sources'])==155
for i,t in enumerate(r['theorems'][713:],1):assert t['id']==f'GBC-R026-{i:04d}' and t['introduced_in']=='R026'
V=['R019C','R020C','R021','R022','R023','R024','R025','R026']
def loc(v):return B/f'5up_registry_{"r020c" if v=="R020C" else "r019" if v=="R019C" else v.lower()}_canonical'/f'5UP_Goldbach_Living_Theorem_Registry_{v}.json'
for n in range(1,len(V)):
 a=loc(V[n-1]);b=loc(V[n]);assert a.exists() and b.exists()
 assert load(b)['ancestry']['prev_registry_sha256']==sha(a),V[n]
def valid(x):
 if x['theorems'][:713]!=p['theorems'] or x['sources'][:149]!=p['sources']:return False
 ids=set();sources=[s['id'] for s in x['sources']];S=set(sources)
 if len(sources)!=len(S):return False
 for t in x['theorems']:
  if t['id'] in ids or not set(t.get('dependencies',[]))<=ids or not set(t.get('sources',[]))<=S:return False
  ids.add(t['id'])
 return True
assert valid(r)
failed=[]
for mode in ('inherited_theorem_mutated','inherited_source_mutated','duplicate_theorem','missing_dependency','missing_source','duplicate_source'):
 x=copy.deepcopy(r)
 if mode=='inherited_theorem_mutated':x['theorems'][0]['statement']='TAMPER'
 if mode=='inherited_source_mutated':x['sources'][0]['title']='TAMPER'
 if mode=='duplicate_theorem':x['theorems'][-1]['id']=x['theorems'][-2]['id']
 if mode=='missing_dependency':x['theorems'][-1]['dependencies'].append('MISSING-DEPENDENCY-ID')
 if mode=='missing_source':x['theorems'][-1]['sources'].append('MISSING-SOURCE-ID')
 if mode=='duplicate_source':x['sources'][-1]['id']=x['sources'][-2]['id']
 assert not valid(x),mode
 failed.append(mode)
report=dict(status='PASS',revision='R026',parent_sha256=sha(P),registry_sha256=sha(J),inherited=713,added=24,total_theorems=737,
 inherited_sources=149,total_sources=155,dependency_links=sum(len(t['dependencies']) for t in r['theorems']),ancestry_R019C_to_R026=True,
 tamper_tests_rejected=failed,lean_compiled=False,universal_margin_proved=False)
(W/'R026_Registry_Integrity.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
