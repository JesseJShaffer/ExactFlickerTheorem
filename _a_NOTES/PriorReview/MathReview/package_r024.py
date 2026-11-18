#!/usr/bin/env python3
"""R024 inclusive SHA-manifest ZIP: immutable ancestry and replay inputs."""
from pathlib import Path
import hashlib,json,zipfile
B=Path('/mnt/data');W=B/'r024_work';R=B/'5up_registry_r024_canonical'
Z=B/'5UP_Goldbach_Registry_R024_Reproducibility_and_Source_Audit.zip'
paths=[]
for p in ['r019_canonical','r020c_canonical','r021_canonical','r022_canonical','r023_canonical','r024_canonical']:
 name={'r019_canonical':'R019C','r020c_canonical':'R020C','r021_canonical':'R021','r022_canonical':'R022','r023_canonical':'R023','r024_canonical':'R024'}[p]
 paths.append(B/f'5up_registry_{p}'/f'5UP_Goldbach_Living_Theorem_Registry_{name}.json')
paths.extend([*sorted(x for x in R.glob('*') if x not in paths),
 B/'r021_work/R021_Phase_Depth_Certificate_Grid.csv',
 B/'r022_work/R022_Cofactor_CRT_Capacity_Grid.csv',
 B/'r023_work/R023_Cubic_Cofactor_CRT_Slot_Grid.csv',
 B/'r023_work/5UP_R023_Cubic_Cofactor_Theorem_Handoff.md'])
paths.extend(sorted(x for x in W.glob('*') if x.is_file() and x.name!='R024_Zip_Integrity.json' and x.name!='R024_Primary_Audit_orig.json'))
paths=list(dict.fromkeys(paths))
assert all(p.is_file() for p in paths),[str(p) for p in paths if not p.exists()]
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
manifest=dict(revision='R024',parent='R023',status='PASS',parent_sha256=sha(B/'5up_registry_r023_canonical/5UP_Goldbach_Living_Theorem_Registry_R023.json'),registry_sha256=sha(R/'5UP_Goldbach_Living_Theorem_Registry_R024.json'),members=len(paths)+1,files=[dict(path=str(p.relative_to(B)),sha256=sha(p),bytes=p.stat().st_size) for p in paths],notes=['Six preserved parent/ancestor living registry snapshots','All R024 scripts and numerical raw data','No new Lean acceptance','No uniform Goldbach strict-margin theorem'])
with zipfile.ZipFile(Z,'w',zipfile.ZIP_DEFLATED,compresslevel=6) as z:
 for p in paths:z.write(p,str(p.relative_to(B)))
 z.writestr('R024_SHA256_Manifest.json',json.dumps(manifest,indent=2)+'\n')
with zipfile.ZipFile(Z) as z:
 assert z.testzip() is None and len(z.namelist())==manifest['members']
 for v in manifest['files']:
  assert hashlib.sha256(z.read(v['path'])).hexdigest()==v['sha256'],v['path']
report=dict(status='PASS',revision='R024',members=len(paths)+1,verified_content_hashes=len(paths),zip_sha256=sha(Z),zip_bytes=Z.stat().st_size,parent_sha256=manifest['parent_sha256'],registry_sha256=manifest['registry_sha256'])
(W/'R024_Zip_Integrity.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
