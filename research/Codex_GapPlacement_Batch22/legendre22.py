"""Measure the entire open square shell from disjoint, chart-aligned source tiles."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
import hashlib
import math
import os
import subprocess

from common22 import PREVIOUS, WORK, build, receipt, sources
import json

ANCHORS = (210,840,2310,4620,30030,60060)
MASS_SCALE = 10**76

def partitions(s):
    # Each internal seam precedes an odd address one above a common chart multiple.
    freq=math.lcm(*ANCHORS)//2
    cuts=[0]
    for i in range(6_500_000_000,s,6_500_000_000):
        cuts.append(i-(i+s*s//2)%freq)
    cuts.append(s)
    return [(s,a,b) for a,b in zip(cuts,cuts[1:])]

def read_child(text):
    owners={};charts={}
    for line in text.splitlines():
        tag,*vs=line.split();v=list(map(int,vs))
        if tag=='O':owners[v[0]]=v[1:]
        elif tag=='A':charts[v[0],v[1]]=v[2:]
        else:raise ValueError('Unknown tile result')
    return owners,charts

def main():
    exe=build('legendre22');gaps=sources()
    old=json.loads((PREVIOUS.parent/'Codex_GapPlacement_Batch20'/'t1.json').read_text())['rows']
    def scan(job):
        s,a,b=job
        raw=subprocess.check_output([str(exe),str(s),str(a),str(b-a),str(gaps)])
        owners,charts=read_child(raw.decode())
        if sum(map(sum,owners.values()))!=b-a:raise ArithmeticError('Slot partition failed')
        for (A,l),v in charts.items():
            t,p,f2,f4,h2,q2,h4,q4=v
            if not 0<=f2<=f4<=p==owners[l][0] or not p<=h4<=h2 or not t:
                raise ArithmeticError('Predictive or owner ordering failed')
            if not (A*A*2 < s*s):raise ArithmeticError('Mass-to-count rounding not licensed')
        # Keep the authenticated tile receipt if a long whole-shell replay is interrupted.
        # Every ordinary run still regenerates all source pulses.
        save=WORK/f'shell-{s}-{a}-{b}.txt'
        part=save.with_suffix('.part')
        part.write_bytes(raw);part.replace(save)
        print('verified tile',s,a,b,flush=True)
        return job,owners,charts,hashlib.sha256(raw).hexdigest()
    jobs=[j for e in range(7,12) for j in partitions(10**e)]
    result={}
    with ThreadPoolExecutor(max_workers=int(os.environ.get('BATCH22_T1_WORKERS','4'))) as pool:
        for (s,a,b),owner,charts,digest in pool.map(scan,jobs):
            row=result.setdefault(s,dict(S=s,z=math.isqrt(s),sources_through=s,tiles=[],charts={},owners=[[0]*5 for _ in range(2)]))
            x,y=s*s+1+2*a,s*s+2*b-1
            row['tiles'].append([a,b,digest])
            for l,cs in owner.items():
                for j,c in enumerate(cs):row['owners'][l][j]+=c
            for (A,l),v in charts.items():
                key=f'{A}/{1+2*l}';c=row['charts'].setdefault(key,dict(sums=[0]*8,mass=[0]*3))
                c['sums']=[u+w for u,w in zip(c['sums'],v)]
                c['mass'][0]+=MASS_SCALE*v[2]//(y*y)
                c['mass'][1]+=MASS_SCALE*v[3]//(y*y)
                c['mass'][2]+=-( -MASS_SCALE*v[1]//(x*x))
    for i,row in enumerate(result.values()):
        if i<len(old) and [a[0] for a in row['owners']]!=[w['prime'] for w in old[i]['windows'][0]]:
            raise ArithmeticError('Complete counts disagree with independently archived whole shell')
        for c in row['charts'].values():
            _,p,l2,l4,*_=c['sums']
            c['capture']=[str(Fraction(l2,p)),str(Fraction(l4,p)),'1']
    receipt('legendre22',dict(mass_scale=MASS_SCALE,rows=list(result.values())))
if __name__=='__main__':main()
