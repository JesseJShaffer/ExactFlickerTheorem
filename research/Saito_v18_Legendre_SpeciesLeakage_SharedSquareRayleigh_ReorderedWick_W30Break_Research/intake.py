from pathlib import Path
import hashlib
from zipfile import ZipFile
ROOT=Path(__file__).resolve().parent
SPEC='Saito_Cloud_Mission_v18_Legendre_SpeciesLeakage_SharedSquareRayleigh_ReorderedWick_W30Break.md'
BUNDLE='Saito_v18_Companion_Resources_Bundle.zip'
SPEC_PIN='3860f02ab9a3d599cf452f77a28f18711a3bc965834bffbdc071423a3fbf87a1'
BUNDLE_PIN='5dfa40bf2e2c6312199bc453c266a7f92dfed02627ad3346a1a024ee5a6385b1'
PARENT='fc619b6f96d41fd7db637021b31ab65cf8caf7a56a5e81c5c147d3e566970be1'
def digest(data):return hashlib.sha256(data).hexdigest()
def check():
    base=ROOT/'intake';sp=(base/SPEC).read_bytes();zb=(base/BUNDLE).read_bytes()
    assert digest(sp)==SPEC_PIN and digest(zb)==BUNDLE_PIN
    with ZipFile(base/BUNDLE) as z:
        manifest=z.read('COMPANION_MANIFEST.txt')
        assert (base/'COMPANION_MANIFEST.txt').read_bytes()==manifest
        rows=[row.split(None,2) for row in manifest.decode().splitlines() if row and not row.startswith('#')]
        assert len(rows)==26 and len(z.namelist())==27 and len(set(r[2] for r in rows))==26
        for h,l,name in rows:
            val=z.read(name); assert (len(val),digest(val))==(int(l),h)
        assert sp==z.read(SPEC)
        for name in ('governance/GEMINI.md','governance/geode_skills_SKILL.md'):
            assert (base/name).read_bytes()==z.read(name)
        parent= dict((n,h) for h,n in (x.split(None,1) for x in (base/'PARENT_SHA256SUMS.txt').read_text().splitlines()))
        assert len(parent)==1451
        for a,b in (('SAITO_V17_REPORT.md','SAITO_V17_REPORT.md'),('Saito_v17_SOURCE_AND_CLAIM_LEDGER.md','Saito_v17_SOURCE_AND_CLAIM_LEDGER.md'),('FORECAST_COMMITMENTS.txt','FORECAST_COMMITMENTS.txt'),('collar_COLLAR.md','collar/COLLAR.md'),('collar_verify.py','collar/verify.py'),('selberg_w2_joint.py','selberg_w2/joint.py'),('selberg_w2_spectral_post.py','selberg_w2/spectral_post.py'),('selberg_w2_spectral_forecast.py','selberg_w2/spectral_forecast.py'),('wick_w3_upgrades.py','wick_w3/upgrades.py'),('wheel_w4_nibble.hpp','wheel_w4/independent/nibble.hpp')):
            assert digest(z.read('v17_anchors/'+a))==parent[b]
        for _,_,p in rows:
            ss=p.removeprefix('v17_anchors/')
            if ss.startswith('receipt_'): assert digest(z.read(p))==parent['receipts/'+ss[8:]]
            if ss.startswith('blueprints/'):assert digest(z.read(p))==parent[ss]
    return 26
if __name__=='__main__':print(check(),'companion entries and v17 anchors')
