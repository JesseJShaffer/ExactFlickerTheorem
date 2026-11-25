#!/usr/bin/env python3
"""Source-5 finite memory; actual local source clock cap, no fitted gaps."""
from run_renewal import *

def main():
    cfg={'full_reference':(3,10081,3,10081)}
    for H,d in [(120,24),(720,120),(5040,720),(5760,720),(6480,720),(7920,720)]:cfg[f'mid_{H}']=((H+3)//4,3*H//4+1,(H+3)//4,3*H//4+1)
    for H,d in [(25316040,120),(25316040,60),(25316040,30),(25316100,120)]:cfg[f'ext_{H}_{d}']=(d,720-d,H-720+3,H)
    rs=list(csv.DictReader((ROOT/'runs.csv').open()));out=[];summary=Counter();by=defaultdict(Counter)
    for r in rs:
        a,n=int(r['start']),int(r['length']);case=r['case'];_,hi=cfg[case][:2] if r['arm']=='lower' else cfg[case][2:];c=(hi-1-a)//6+1
        if a<=5:continue
        v=dict(case=case,arm=r['arm'],start=a,length=n,clip_cap=c,mod5=a%5);last=c
        for p in (5,7,11,13,17,19):
            if a>p:last=min(last,(-a*pow(6,-1,p))%p)
            assert n<=last
            v[f'cap{p}']=last;summary[f'exact{p}']+=n==last
        summary['runs']+=1;out.append(v)
    save('phase_gear.csv',out)
    # Current-target age bound by actual prime residues, both arms exclude 5.
    trows=list(csv.DictReader((ROOT/'targets.csv').open()));caps={0:3,1:4,2:5,3:6,4:2};count=0
    for r in trows:
        if r['case']=='full_reference':continue
        assert int(r['max_age'])<=caps[int(r['E'])%5];count+=1
    print('source caps',dict(summary),'target phase age checks',count)
    (ROOT/'gear_audit.json').write_text(json.dumps(dict(summary,age_checks=count),indent=2)+'\n')
if __name__=='__main__':main()
