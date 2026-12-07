from zipfile import ZipFile
from pathlib import Path
from hashlib import sha256
import json
ROOT=Path(__file__).resolve().parent
SPEC='d85a32219cf620381e74edce7e68e42075b1cca26dda82753ecd7150dc8ef002'
COMPANION='a04e0ef6400dbe70c1ee0e5c5b405314480b208412c3e8f20f6feb5ae83d3927'
def run():
    spec=(ROOT/'inputs/MISSION.md').read_bytes()
    bundle=ROOT/'inputs/Saito_v21_Companion_Resources_Bundle.zip'
    assert sha256(spec).hexdigest()==SPEC and sha256(bundle.read_bytes()).hexdigest()==COMPANION
    with ZipFile(bundle) as z:
        assert len(set(z.namelist()))==len(z.namelist())
        rows=[line.split('  ',1) for line in z.read('MANIFEST_SHA256.txt').decode().splitlines()]
        assert len(rows)==34 and {p for h,p in rows}==set(z.namelist())-{'MANIFEST_SHA256.txt'}
        for h,p in rows:
            assert not p.startswith('/') and '..' not in Path(p).parts and sha256(z.read(p)).hexdigest()==h
        assert spec==z.read(next(p for h,p in rows if p.startswith('mission/Saito_Cloud')))
    return dict(manifest_entries=len(rows),mission_sha256=SPEC,companion_sha256=COMPANION)
if __name__=='__main__':print(json.dumps(run(),sort_keys=True))
