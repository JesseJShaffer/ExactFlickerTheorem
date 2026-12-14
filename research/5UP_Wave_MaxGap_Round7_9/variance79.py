#!/usr/bin/env python3
"""Descriptive post-open consecutive-shell variance; never used in forecasts."""
from pathlib import Path
from math import isqrt
import json
import subprocess
import sys
import time

ROOT=Path(__file__).resolve().parent

def run(exe,p,N):
    start=time.monotonic_ns();z=4*isqrt(N)+1;rows=[]
    for j in range(12):
        x=json.loads(subprocess.check_output([str(exe),'wide',str(N+j),'1',str(z)],timeout=24))
        pa=sum(v for i,v in enumerate(x['PA60']) if i%12==11)
        r=sum(v for i,v in enumerate(x['R60']) if i%12==11)
        rows.append({'N':N+j,'R11':r,'PA_R11':pa,'PA_total':x['PA']})
    stats=[]
    for k in (1,2,4,6):
        b=[sum(row['PA_R11'] for row in rows[i:i+k]) for i in range(0,12,k)]
        m=len(b);num=m*sum(t*t for t in b)-sum(b)**2
        stats.append({'bundle_size':k,'block_count':m,'variance_num':num,'variance_den':m*m*k*k,'bundle_totals':b})
    ans={'N_start':N,'fixed_head_cutoff':z,'postopen_only':True,'shells':rows,'variance':stats}
    out=ROOT/'receipts'/f'pass{p}'/f'variance_{N}_POSTOPEN.json';out.write_text(json.dumps(ans,sort_keys=True,separators=(',',':'))+'\n')
    timing={'N':N,'elapsed_ns':time.monotonic_ns()-start}
    (ROOT/'receipts'/f'timing_variance_pass{p}_{N}.json').write_text(json.dumps(timing,sort_keys=True)+'\n')
    return timing

if __name__=='__main__':
    exe=Path(sys.argv[1]);p=int(sys.argv[2]);N=int(sys.argv[3]);print(json.dumps(run(exe,p,N),sort_keys=True))
