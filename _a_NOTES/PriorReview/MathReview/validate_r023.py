#!/usr/bin/env python3
"""Append-only ancestry, exact metadata and negative tamper tests for R023."""
from pathlib import Path
import hashlib,json,copy
B=Path('/mnt/data');O=B/'5up_registry_r023_canonical';W=B/'r023_work'
P=B/'5up_registry_r022_canonical/5UP_Goldbach_Living_Theorem_Registry_R022.json';J=O/'5UP_Goldbach_Living_Theorem_Registry_R023.json'
load=lambda p:json.loads(p.read_text())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
p=load(P);r=load(J);v=load(O/'5UP_Goldbach_Registry_R023_Validation.json');d=load(O/'5UP_Goldbach_Registry_R023_Delta.json')
assert sha(P)==r['ancestry']['prev_registry_sha256']==v['parent_sha256']==d['parent_sha256']
assert sha(J)==v['registry_sha256']==d['registry_sha256']
assert r['theorems'][:634]==p['theorems'] and r['sources'][:134]==p['sources']
assert len(r['theorems'])==658 and len(r['sources'])==139
for i,t in enumerate(r['theorems'][634:],1):
 assert t['id']==f'GBC-R023-{i:04d}' and t['introduced_in']=='R023'
# Pinned canonical lineage from R019C rather than a partial root-only citation.
anc=[B/'5up_registry_r019_canonical/5UP_Goldbach_Living_Theorem_Registry_R019C.json',
 B/'5up_registry_r020c_canonical/5UP_Goldbach_Living_Theorem_Registry_R020C.json',
 B/'5up_registry_r021_canonical/5UP_Goldbach_Living_Theorem_Registry_R021.json',P,J]
for a,b in zip(anc,anc[1:]):assert load(b)['ancestry']['prev_registry_sha256']==sha(a),(a,b)
# A historical reported-added count mistake is catalogued, never retro-edited.
assert load(P.parent/'5UP_Goldbach_Registry_R022_Delta.json')['added']==22
assert len(p['theorems'])-len(load(anc[-3])['theorems'])==23

def valid(x):
 if x['theorems'][:634]!=p['theorems'] or x['sources'][:134]!=p['sources']:return False
 ids=set();ss=[t['id'] for t in x['sources']];S=set(ss)
 if len(ss)!=len(S):return False
 for t in x['theorems']:
  if t['id'] in ids or not set(t.get('dependencies',[]))<=ids or not set(t.get('sources',[]))<=S:return False
  ids.add(t['id'])
 return True
assert valid(r)
rejected=[]
for mode in ['inherited_theorem_changed','inherited_source_changed','duplicate_id','unknown_dependency','unknown_source','duplicate_source']:
 x=copy.deepcopy(r)
 if mode=='inherited_theorem_changed':x['theorems'][0]['statement']='TAMPER'
 elif mode=='inherited_source_changed':x['sources'][0]['title']='TAMPER'
 elif mode=='duplicate_id':x['theorems'][-1]['id']=x['theorems'][-2]['id']
 elif mode=='unknown_dependency':x['theorems'][-1]['dependencies'].append('INVALID-DEP')
 elif mode=='unknown_source':x['theorems'][-1]['sources'].append('INVALID-SRC')
 elif mode=='duplicate_source':x['sources'][-1]['id']=x['sources'][-2]['id']
 assert not valid(x),mode
 rejected.append(mode)
result=dict(status='PASS',revision='R023',parent_sha256=sha(P),registry_sha256=sha(J),inherited=634,new_records=24,total_theorems=658,inherited_sources=134,total_sources=139,dependency_links=sum(len(t.get('dependencies',[])) for t in r['theorems']),chain='R019C→R020C→R021→R022→R023 SHA-256 verified',inherited_R022_added_metadata_22_vs_actual_23=True,tamper_rejected=rejected,lean_compiled=False,universal_margin_proved=False)
(W/'R023_Registry_Integrity.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
