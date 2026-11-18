#!/usr/bin/env python3
"""Complete self-hashing reproducibility zip: pinned ancestry + R021/R022/R023 audit dependencies."""
from pathlib import Path
import json,hashlib,zipfile
B=Path('/mnt/data');O=B/'5up_registry_r023_canonical';W=B/'r023_work';C=B/'r022_work'
Z=B/'5UP_Goldbach_Registry_R023_Reproducibility_and_Source_Audit.zip'
parents=[B/'5up_registry_r019_canonical/5UP_Goldbach_Living_Theorem_Registry_R019C.json',B/'5up_registry_r020c_canonical/5UP_Goldbach_Living_Theorem_Registry_R020C.json',B/'5up_registry_r021_canonical/5UP_Goldbach_Living_Theorem_Registry_R021.json',B/'5up_registry_r022_canonical/5UP_Goldbach_Living_Theorem_Registry_R022.json']
parent_dependencies=[B/'r021_work/R021_Phase_Depth_Certificate_Grid.csv', C/'R022_Cofactor_CRT_Capacity_Grid.csv',C/'R022_Primary_Audit.json',C/'R022_Independent_Audit.json',C/'r022_cofactor_crt.py']
newfiles=[*sorted(O.glob('*')),*sorted(W.glob('*'))]
newfiles=[x for x in newfiles if x.is_file() and x.name not in ['package_r023.py','R023_Zip_Integrity.json']]
files=list(dict.fromkeys([*parents,*parent_dependencies,*newfiles,W/'package_r023.py']))
assert all(p.is_file() for p in files) and len(files)==len(set(files))
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
manifest=dict(revision='R023',status='PASS',parent_sha256=sha(parents[-1]),registry_sha256=sha(O/'5UP_Goldbach_Living_Theorem_Registry_R023.json'),content_file_count=len(files),archive_members=len(files)+1,files=[dict(path=str(p.relative_to(B)),sha256=sha(p),bytes=p.stat().st_size) for p in files],guards=['Lean staged and uncompiled','Goldbach universal positivity OPEN','All R019C–R022 ancestor registry hashes included','R022 added-count metadata discrepancy preserved, not edited'])
with zipfile.ZipFile(Z,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=7) as z:
 for p in files:z.write(p,str(p.relative_to(B)))
 z.writestr('R023_SHA256_Manifest.json',json.dumps(manifest,indent=2)+'\n')
with zipfile.ZipFile(Z) as z:
 assert z.testzip() is None and len(z.namelist())==manifest['archive_members']
 for x in manifest['files']:assert hashlib.sha256(z.read(x['path'])).hexdigest()==x['sha256']
rep=dict(status='PASS',zip_sha256=sha(Z),zip_bytes=Z.stat().st_size,members=manifest['archive_members'],verified_content_hashes=len(files),parent_sha256=manifest['parent_sha256'],registry_sha256=manifest['registry_sha256'])
(W/'R023_Zip_Integrity.json').write_text(json.dumps(rep,indent=2)+'\n')
print(json.dumps(rep,indent=2))
