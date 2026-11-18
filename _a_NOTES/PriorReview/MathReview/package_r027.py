#!/usr/bin/env python3
"""R027 full manifests, immutable ancestor chain, R026 archive and arithmetic replay sources."""
from pathlib import Path
import hashlib,json,zipfile
B=Path('/mnt/data');W=B/'r027_work';O=B/'5up_registry_r027_canonical'
Z=B/'5UP_Goldbach_Registry_R027_Reproducibility_and_Source_Audit.zip'
V=['R019C','R020C','R021','R022','R023','R024','R025','R026']
anc=[B/f'5up_registry_{"r020c" if v=="R020C" else "r019" if v=="R019C" else v.lower()}_canonical'/f'5UP_Goldbach_Living_Theorem_Registry_{v}.json' for v in V]
files=[*anc,B/'5UP_Goldbach_Registry_R026_Reproducibility_and_Source_Audit.zip',B/'r025_work/r025_conductor_ledger.py',B/'r026_work/r026_boundary_tail.py',
      *sorted(O.glob('*')), *sorted(x for x in W.glob('*') if x.is_file() and x.name!='R027_Zip_Integrity.json')]
files=list(dict.fromkeys(files));assert all(p.is_file() for p in files)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
manifest=dict(status='PASS',revision='R027',parent='R026',parent_sha256=sha(anc[-1]),registry_sha256=sha(O/'5UP_Goldbach_Living_Theorem_Registry_R027.json'),content_files=[dict(path=str(p.relative_to(B)),sha256=sha(p),bytes=p.stat().st_size) for p in files],archive_members=len(files)+1,boundaries=['Signed finite-population inequality valid for all even E','216 positive tested target margins are only finite evidence','No Lean compilation or all-even strict-margin theorem','Earlier source and registry files unchanged'])
with zipfile.ZipFile(Z,'w',zipfile.ZIP_DEFLATED,compresslevel=7) as z:
 for p in files:z.write(p,str(p.relative_to(B)))
 z.writestr('R027_SHA256_Manifest.json',json.dumps(manifest,indent=2)+'\n')
with zipfile.ZipFile(Z) as z:
 assert z.testzip() is None and len(z.namelist())==len(files)+1
 for f in manifest['content_files']:
  assert hashlib.sha256(z.read(f['path'])).hexdigest()==f['sha256'],f['path']
rep=dict(status='PASS',revision='R027',zip_sha256=sha(Z),members=len(files)+1,verified_content_hashes=len(files),bytes=Z.stat().st_size,ancestor_registries=len(anc),parent_full_archive_embedded=True,lean_compiled=False,universal_margin_proved=False)
(W/'R027_Zip_Integrity.json').write_text(json.dumps(rep,indent=2)+'\n')
print(json.dumps(rep,indent=2))
