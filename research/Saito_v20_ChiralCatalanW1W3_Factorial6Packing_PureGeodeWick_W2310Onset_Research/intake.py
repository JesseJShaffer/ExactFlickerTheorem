from pathlib import Path
from zipfile import ZipFile
from hashlib import sha256
import argparse,json
ROOT=Path(__file__).resolve().parent
SPEC='d353639d92b07cfcc6661e0f9c83910742b14e10f6ca5212b2e48375e610751c'
BUNDLE='46e8c3a03f5468bfbe9e8bc534bb621f31b6cfb55122982450e12ac8f0994831'
PARENT='d90492654043b6fa422b173a70cc5b4cce6ae3c7d7004f8ff0b51f216ee97ce5'
def h(b):return sha256(b).hexdigest()
def verify_zip(z,manifest):
    names=z.namelist();assert len(set(names))==len(names)
    assert all('..' not in Path(n).parts and not Path(n).is_absolute() for n in names)
    idx=z.read(manifest);prefix=manifest[:-len(manifest.split('/')[-1])]
    listed={}
    for row in idx.decode().splitlines():
        hash_,name=row.split(None,1);assert name not in listed and h(z.read(prefix+name))==hash_,name;listed[name]=hash_
    assert {prefix+n for n in listed}|{manifest}==set(names)
    return h(idx),len(listed)
def verify(parent=None):
    p=ROOT/'inputs';spec=next(p.glob('*.md'));bundle=next(p.glob('*.zip'))
    assert h(spec.read_bytes())==SPEC and h(bundle.read_bytes())==BUNDLE
    with ZipFile(bundle) as z:
        mh,mc=verify_zip(z,'MANIFEST_SHA256.txt');assert mc==27
        assert z.read('mission/'+spec.name)==spec.read_bytes()
    pin=json.loads((p/'PARENT.json').read_bytes());assert pin['sha256']==PARENT
    if parent is not None:
        pp=Path(parent);assert h(pp.read_bytes())==PARENT
        with ZipFile(pp) as z:
            pm=next(n for n in z.namelist() if n.count('/')==1 and n.endswith('/SHA256SUMS.txt'))
            ph,pc=verify_zip(z,pm);assert (ph,pc)==(pin['manifest_sha256'],2124)
    return {'spec_sha256':SPEC,'bundle_sha256':BUNDLE,'companion_manifest_sha256':mh,'companion_entries':mc,'parent':pin,'parent_rechecked':parent is not None}
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--parent');print(json.dumps(verify(a.parse_args().parent),indent=2))
