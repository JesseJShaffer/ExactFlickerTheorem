#!/usr/bin/env python3
"""R025 append-only SHA-256 reproducibility bundle with full current dependency lineage."""
from pathlib import Path
import hashlib,json,zipfile
B=Path('/mnt/data');W=B/'r025_work';O=B/'5up_registry_r025_canonical'
Z=B/'5UP_Goldbach_Registry_R025_Reproducibility_and_Source_Audit.zip'
versions=['R019C','R020C','R021','R022','R023','R024']
anc=[B/f'5up_registry_{"r020c" if v=="R020C" else "r019" if v=="R019C" else v.lower()}_canonical'/f'5UP_Goldbach_Living_Theorem_Registry_{v}.json' for v in versions]
# R024 ZIP carries the parent's original validation and all R024 source dependencies.
files=[*anc,B/'5UP_Goldbach_Registry_R024_Reproducibility_and_Source_Audit.zip',
       *sorted(O.glob('*')), *sorted(x for x in W.glob('*') if x.is_file() and x.name!='R025_Zip_Integrity.json')]
files=list(dict.fromkeys(files))
assert all(p.is_file() for p in files),[str(p) for p in files if not p.is_file()]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
manifest=dict(status='PASS',revision='R025',parent='R024',parent_sha256=sha(anc[-1]),
 registry_sha256=sha(O/'5UP_Goldbach_Living_Theorem_Registry_R025.json'),
 content_files=[dict(path=str(p.relative_to(B)),sha256=sha(p),bytes=p.stat().st_size) for p in files],
 content_member_count=len(files),archive_members=len(files)+1,
 evidence_bounds=['Finite certificate arithmetic valid universally by direct Mobius proof','216 audited even targets are bounded','Native Lean adapter staged not compiled','Universal positive conductor cutoff remains OPEN'])
with zipfile.ZipFile(Z,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=8) as z:
 for p in files:z.write(p,str(p.relative_to(B)))
 z.writestr('R025_SHA256_Manifest.json',json.dumps(manifest,indent=2)+'\n')
with zipfile.ZipFile(Z) as z:
 assert z.testzip() is None and len(z.namelist())==len(files)+1
 for v in manifest['content_files']:assert hashlib.sha256(z.read(v['path'])).hexdigest()==v['sha256'],v['path']
report=dict(status='PASS',revision='R025',zip_sha256=sha(Z),members=len(files)+1,verified_content_hashes=len(files),bytes=Z.stat().st_size,
 ancestor_registries=len(anc),parent_full_archive_embedded=True,lean_compiled=False,universal_margin_proved=False)
(W/'R025_Zip_Integrity.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
