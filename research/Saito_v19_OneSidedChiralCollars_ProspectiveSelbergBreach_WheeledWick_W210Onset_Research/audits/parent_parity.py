from pathlib import Path
from zipfile import ZipFile
import json
ROOT=Path(__file__).resolve().parents[1]
def run(f2,allow_subset=False):
    archive=next((ROOT/'inputs').glob('*v18*.zip'))
    with ZipFile(archive) as z:
        member=next(k for k in z.namelist() if k.endswith('/forecasts/F2.json'))
        prior=json.loads(z.read(member))
    old={(r['N'],r['base']):[r['lo'],r['hi']] for r in prior['rows']}
    new={(r['N'],r['base']):r['ticks'] for r in f2 if r['collar']=='b1' and not r['moduli']}
    assert len(old)==36 and (allow_subset or new.keys()==old.keys())
    for k,v in new.items():assert old[k]==v
    return dict(evidence_class='CERTIFIED_FINITE',identical_endpoint_pairs=len(new),reference_member=member)
