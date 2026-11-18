#!/usr/bin/env python3
"""R022 reproducibility ZIP: canonical ancestor hashes, mathematical sources, tests, handoff."""
from pathlib import Path
import zipfile,json,hashlib
B=Path('/mnt/data');W=B/'r022_work';O=B/'5up_registry_r022_canonical'
target=B/'5UP_Goldbach_Registry_R022_Reproducibility_and_Source_Audit.zip'
paths=[
 B/'5up_registry_r019_canonical/5UP_Goldbach_Living_Theorem_Registry_R019C.json',
 B/'5up_registry_r020c_canonical/5UP_Goldbach_Living_Theorem_Registry_R020C.json',
 B/'5up_registry_r021_canonical/5UP_Goldbach_Living_Theorem_Registry_R021.json',
 B/'r021_work/R021_Phase_Depth_Certificate_Grid.csv',
 *sorted(O.glob('*')),
 *sorted(p for p in W.glob('*') if p.is_file())]
paths=list(dict.fromkeys(paths));assert all(p.is_file() for p in paths)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
manifest=dict(revision='R022',date='2026-10-24',parent_sha256=sha(paths[2]),registry_sha256=sha(O/'5UP_Goldbach_Living_Theorem_Registry_R022.json'),content_files=len(paths),archive_members=len(paths)+1,
    evidence_boundaries={'arithmetic':'universal exact CRT counting identities and one-sided capacities','finite':'113 primary, 15 independent, 4 monotone cutoff scans','lean':'STAGED_UNCOMPILED','all_even_goldbach':'uniform strict inequality OPEN'},
    members=[dict(path=str(p.relative_to(B)),sha256=sha(p),size_bytes=p.stat().st_size) for p in paths])
with zipfile.ZipFile(target,'w',zipfile.ZIP_DEFLATED,compresslevel=7) as z:
 for p in paths:z.write(p,str(p.relative_to(B)))
 z.writestr('R022_SHA256_MANIFEST.json',json.dumps(manifest,indent=2)+'\n')
with zipfile.ZipFile(target) as z:
 assert z.testzip() is None and len(z.namelist())==manifest['archive_members']
 for x in manifest['members']:
  assert hashlib.sha256(z.read(x['path'])).hexdigest()==x['sha256'],x['path']
report=dict(status='PASS',archive=target.name,members=manifest['archive_members'],verified_content_hashes=len(paths),zip_bytes=target.stat().st_size,zip_sha256=sha(target),parent_registry_sha256=manifest['parent_sha256'],registry_sha256=manifest['registry_sha256'])
(W/'R022_Zip_Integrity.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
