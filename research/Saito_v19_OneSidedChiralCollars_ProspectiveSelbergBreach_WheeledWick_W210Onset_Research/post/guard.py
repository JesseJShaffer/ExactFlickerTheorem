from pathlib import Path
from hashlib import sha256
import json
ROOT=Path(__file__).resolve().parents[1]
COMMIT='788e02d196fecda5d3623cf8ac057d50f74a4ec2d0030da022284fcdeaa065a6'
def check():
    b=(ROOT/'FORECAST_COMMITMENTS.txt').read_bytes()
    assert sha256(b).hexdigest()==COMMIT
    lines=b.decode().splitlines()
    assert len(lines)==8
    for i,row in enumerate(lines,1):
        h,p=row.split();assert p==f'forecasts/F{i}.json'
        data=(ROOT/p).read_bytes();assert sha256(data).hexdigest()==h and json.loads(data)['target_label_queries']==0
    return COMMIT
