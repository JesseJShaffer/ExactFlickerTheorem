#!/usr/bin/env python3
"""R022 exact-parent and dependency validation, plus tamper rejection."""
import copy,hashlib,json
from pathlib import Path
B=Path('/mnt/data');O=B/'5up_registry_r022_canonical';W=B/'r022_work'
P=B/'5up_registry_r021_canonical/5UP_Goldbach_Living_Theorem_Registry_R021.json'
J=O/'5UP_Goldbach_Living_Theorem_Registry_R022.json'
load=lambda p:json.loads(p.read_text())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
p=load(P);r=load(J);v=load(O/'5UP_Goldbach_Registry_R022_Validation.json');d=load(O/'5UP_Goldbach_Registry_R022_Delta.json')
assert sha(P)==r['ancestry']['prev_registry_sha256']==v['parent_sha256']==d['parent_sha256']
assert sha(J)==v['registry_sha256']==d['registry_sha256']
assert r['theorems'][:611]==p['theorems'] and r['sources'][:129]==p['sources']
assert len(r['theorems'])==634 and len(r['sources'])==134
for i,t in enumerate(r['theorems'][611:],1):assert t['id']==f'GBC-R022-{i:04d}' and t['introduced_in']=='R022'
for x,y in [(B/'5up_registry_r019_canonical/5UP_Goldbach_Living_Theorem_Registry_R019C.json',B/'5up_registry_r020c_canonical/5UP_Goldbach_Living_Theorem_Registry_R020C.json'),
            (B/'5up_registry_r020c_canonical/5UP_Goldbach_Living_Theorem_Registry_R020C.json',P),(P,J)]:
 assert load(y)['ancestry']['prev_registry_sha256']==sha(x),(x,y)

def valid(z):
 if z['theorems'][:611]!=p['theorems'] or z['sources'][:129]!=p['sources']:return False
 ids=set();ss=[s['id'] for s in z['sources']];sset=set(ss)
 if len(sset)!=len(ss):return False
 for t in z['theorems']:
  if t['id'] in ids or not set(t.get('dependencies',[]))<=ids or not set(t.get('sources',[]))<=sset:return False
  ids.add(t['id'])
 return True
assert valid(r)
reject=[]
for mode in ('inherited_theorem_changed','inherited_source_changed','duplicate_id','forward_reference','unknown_source','duplicate_source'):
 x=copy.deepcopy(r)
 if mode=='inherited_theorem_changed':x['theorems'][0]['statement']='tamper'
 elif mode=='inherited_source_changed':x['sources'][0]['title']='tamper'
 elif mode=='duplicate_id':x['theorems'][-1]['id']=x['theorems'][-2]['id']
 elif mode=='forward_reference':x['theorems'][-1]['dependencies']+=['BAD-ID']
 elif mode=='unknown_source':x['theorems'][-1]['sources']+=['BAD-SOURCE']
 elif mode=='duplicate_source':x['sources'][-1]['id']=x['sources'][-2]['id']
 assert not valid(x),mode
 reject.append(mode)
result=dict(status='PASS',revision='R022',parent_sha256=sha(P),registry_sha256=sha(J),inherited=611,new_records=23,total_theorems=634,inherited_sources=129,total_sources=134,dependency_links=sum(len(t.get('dependencies',[])) for t in r['theorems']),parent_chain='R019C→R020C→R021→R022 hashes verified; R001–R018 inherited R021 records unchanged',tamper_rejection=reject,lean_compiled=False,universal_margin_proved=False)
(W/'R022_Registry_Integrity.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
