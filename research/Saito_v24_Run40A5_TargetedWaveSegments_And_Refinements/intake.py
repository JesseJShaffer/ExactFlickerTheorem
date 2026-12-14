from hashlib import sha256
from pathlib import Path
ROOT=Path(__file__).resolve().parent
SEAL='ce16e4fc0a90acb68f6fba6a9c43b8497849eca82f5423760a3299f82ebb707e'
def check(root=ROOT):
    data=(root/'FORECAST_COMMITMENTS.txt').read_bytes()
    assert sha256(data).hexdigest()==SEAL
    items={line.split('  ')[1]:line.split('  ')[0] for line in data.decode().splitlines()}
    assert set(items)=={'inputs/MISSION.md',*('forecasts/W%d.txt'%n for n in range(1,5))}
    for p,h in items.items():assert sha256((root/p).read_bytes()).hexdigest()==h,p
