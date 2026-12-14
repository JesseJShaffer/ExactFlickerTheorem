import sys
sys.set_int_max_str_digits(0)
import hashlib,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
def check():
    f=ROOT/'FORECAST_COMMITMENTS.txt';b=f.read_bytes()
    for i,line in enumerate(b.decode().splitlines(),1):
        h,p=line.split()
        assert p==f'forecasts/F{i}.json'
        data=(ROOT/p).read_bytes()
        assert hashlib.sha256(data).hexdigest()==h
        x=json.loads(data);assert x['target_label_queries']==0 and x['evidence_class']=='PROSPECTIVE_SEALED'
    assert i==8
    pin=ROOT/'inputs/FORECAST_SEAL.sha256'
    if pin.exists():assert hashlib.sha256(b).hexdigest()==pin.read_text().strip()
    return hashlib.sha256(b).hexdigest()
def save(name,data):
    (ROOT/'receipts'/name).write_text(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n')
