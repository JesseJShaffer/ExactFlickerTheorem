#!/usr/bin/env python3
"""R026 SHA256 archive with source scripts, immutable ancestor chain and R025 dependencies."""
from pathlib import Path
import hashlib,json,zipfile
B=Path('/mnt/data');W=B/'r026_work';O=B/'5up_registry_r026_canonical'
Z=B/'5UP_Goldbach_Registry_R026_Reproducibility_and_Source_Audit.zip'
V=['R019C','R020C','R021','R022','R023','R024','R025']
anc=[B/f'5up_registry_{"r020c" if v=="R020C" else "r019" if v=="R019C" else v.lower()}_canonical'/f'5UP_Goldbach_Living_Theorem_Registry_{v}.json' for v in V]
files=[*anc,B/'5UP_Goldbach_Registry_R025_Reproducibility_and_Source_Audit.zip',
       B/'r025_work/r025_conductor_ledger.py',*sorted(O.glob('*')),
       *sorted(x for x in W.glob('*') if x.is_file() and x.name!='R026_Zip_Integrity.json')]
files=list(dict.fromkeys(files));assert all(p.is_file() for p in files)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
manifest=dict(status='PASS',revision='R026',parent='R025',parent_sha256=sha(anc[-1]),registry_sha256=sha(O/'5UP_Goldbach_Living_Theorem_Registry_R026.json'),
  content_files=[dict(path=str(p.relative_to(B)),sha256=sha(p),bytes=p.stat().st_size) for p in files],
  content_member_count=len(files),archive_members=len(files)+1,
  boundary=['Direct source/cofactor finite Mobius proof gives universally valid lower bound','216 finite positive targets are not a uniform theorem','R026 D-cutoff is not monotone; E128 counterexample included','Host Lean remains staged/uncompiled'])
with zipfile.ZipFile(Z,'w',zipfile.ZIP_DEFLATED,compresslevel=7) as z:
 for p in files:z.write(p,str(p.relative_to(B)))
 z.writestr('R026_SHA256_Manifest.json',json.dumps(manifest,indent=2)+'\n')
with zipfile.ZipFile(Z) as z:
 assert z.testzip() is None and len(z.namelist())==len(files)+1
 for v in manifest['content_files']:
  assert hashlib.sha256(z.read(v['path'])).hexdigest()==v['sha256'],v['path']
report=dict(status='PASS',revision='R026',zip_sha256=sha(Z),members=len(files)+1,verified_content_hashes=len(files),
 bytes=Z.stat().st_size,ancestor_registries=len(anc),parent_full_archive_embedded=True,lean_compiled=False,universal_margin_proved=False)
(W/'R026_Zip_Integrity.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
