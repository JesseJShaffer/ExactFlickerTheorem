#!/usr/bin/env python3
"""R027 append-only R019C-R027 chain, dependency DAG and six independent tamper tests."""
from pathlib import Path
import hashlib,json,copy
B=Path('/mnt/data');W=B/'r027_work';O=B/'5up_registry_r027_canonical'
P=B/'5up_registry_r026_canonical/5UP_Goldbach_Living_Theorem_Registry_R026.json'
J=O/'5UP_Goldbach_Living_Theorem_Registry_R027.json'
load=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
p=load(P);r=load(J);v=load(O/'5UP_Goldbach_Registry_R027_Validation.json');delta=load(O/'5UP_Goldbach_Registry_R027_Delta.json')
assert sha(P)==r['ancestry']['prev_registry_sha256']==v['parent_sha256']==delta['parent_sha256']
assert sha(J)==v['registry_sha256']==delta['registry_sha256']
assert len(r['theorems'])==761 and len(r['sources'])==160
assert r['theorems'][:737]==p['theorems'] and r['sources'][:155]==p['sources']
for i,t in enumerate(r['theorems'][737:],1): assert t['id']==f'GBC-R027-{i:04d}' and t['introduced_in']=='R027'
V=['R019C','R020C','R021','R022','R023','R024','R025','R026','R027']
def loc(rev):return B/f'5up_registry_{"r020c" if rev=="R020C" else "r019" if rev=="R019C" else rev.lower()}_canonical'/f'5UP_Goldbach_Living_Theorem_Registry_{rev}.json'
for i in range(1,len(V)):
 a,b=loc(V[i-1]),loc(V[i]);assert a.exists() and b.exists()
 assert load(b)['ancestry']['prev_registry_sha256']==sha(a),V[i]
def valid(x):
 if x['theorems'][:737]!=p['theorems'] or x['sources'][:155]!=p['sources']:return False
 ids=set();src=[s['id'] for s in x['sources']];S=set(src)
 if len(src)!=len(S):return False
 for t in x['theorems']:
  if t['id'] in ids or not set(t.get('dependencies',[]))<=ids or not set(t.get('sources',[]))<=S:return False
  ids.add(t['id'])
 return True
assert valid(r)
fail=[]
for mode in ('inherited_theorem_mutated','inherited_source_mutated','duplicate_theorem','missing_dependency','missing_source','duplicate_source'):
 x=copy.deepcopy(r)
 if mode=='inherited_theorem_mutated':x['theorems'][0]['statement']='TAMPER'
 if mode=='inherited_source_mutated':x['sources'][0]['title']='TAMPER'
 if mode=='duplicate_theorem':x['theorems'][-1]['id']=x['theorems'][-2]['id']
 if mode=='missing_dependency':x['theorems'][-1]['dependencies'].append('UNKNOWN-DAG')
 if mode=='missing_source':x['theorems'][-1]['sources'].append('UNKNOWN-SOURCE')
 if mode=='duplicate_source':x['sources'][-1]['id']=x['sources'][-2]['id']
 assert not valid(x),mode
 fail.append(mode)
rep=dict(status='PASS',revision='R027',parent_sha256=sha(P),registry_sha256=sha(J),inherited=737,added=24,total_theorems=761,inherited_sources=155,total_sources=160,dependency_links=sum(len(t.get('dependencies',[])) for t in r['theorems']),ancestry_R019C_to_R027=True,tamper_tests_rejected=fail,lean_compiled=False,universal_margin_proved=False)
(W/'R027_Registry_Integrity.json').write_text(json.dumps(rep,indent=2)+'\n')
print(json.dumps(rep,indent=2))
