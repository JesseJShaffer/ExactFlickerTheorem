from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile

ROOT=Path(__file__).resolve().parent
PINS={
    'Saito_Cloud_Mission_v17_Legendre_ProspectiveCollar_SelbergGap_SignedWick_CubeTail.md':'088ad8def9baad4b2cbb44d943359de5279feef521d5506513e3f21c67432c52',
    'Saito_v17_Companion_Resources_Bundle.zip':'90f187be5f303d6dd759c67c40f743211557e085dd3337a7b1ecbdbaa4e78aae'}
def sha(data):return sha256(data).hexdigest()
def intake():
    base=ROOT/'intake'
    for name,h in PINS.items():
        assert sha((base/name).read_bytes())==h
    mission,bundle=PINS
    with ZipFile(base/bundle) as z:
        manifest=z.read('COMPANION_MANIFEST.txt')
        entries=[]
        for ln in manifest.decode().splitlines():
            if not ln.strip() or ln.startswith('#'):continue
            h,n,f=ln.split(None,2)
            value=z.read(f)
            assert sha(value)==h and len(value)==int(n),f
            entries.append(f)
        assert len(entries)==len(set(entries))==38
        assert sorted(z.namelist())==sorted(entries+['COMPANION_MANIFEST.txt'])
        assert z.read(mission)==(base/mission).read_bytes()
    if (base/'COMPANION_MANIFEST.txt').exists():
        assert manifest==(base/'COMPANION_MANIFEST.txt').read_bytes()
    return manifest
if __name__=='__main__':
    print('38/38 companion size and SHA-256 checks passed')
    (ROOT/'intake'/'COMPANION_MANIFEST.txt').write_bytes(intake())
