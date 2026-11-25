#!/usr/bin/env python3
"""Compare exact first-owner profiles against the separately decoded full
exponent support. This is a post-run consistency audit, not a producer."""
import gzip,csv,json
from pathlib import Path
from collections import defaultdict,Counter
P=Path(__file__).parent
maps=defaultdict(dict)
with gzip.open(P/'rsc_metadata.csv.gz','rt') as f:
    for r in csv.DictReader(f):
        key=(r['case'],r['H'],r['arm']);x=int(r['x']);maps[key][x]=(r['pseudo']=='PS_PA',int(r['LPF']))
checks=0
for r in csv.DictReader((P/'lag_ledger.csv').open()):
    E=int(r['E']);F=maps[(r['case'],r['H'],'F')];R=maps[(r['case'],r['H'],'R')];cnt=Counter()
    for i in range(int(r['i_lo']),int(r['i_hi'])):
        a=3+2*i;b=E-a
        if F[a][0] and not R[b][0]:cnt[R[b][1]]+=1
    actual=dict((int(p),int(n)) for p,n in (v.split(':') for v in r['owner_profile'].split(';') if v))
    assert cnt==actual
    checks+=1
(P/'owner_audit.json').write_text(json.dumps({'exact_owner_profile_checks':checks,'violations':0},indent=2)+'\n');print(checks)
