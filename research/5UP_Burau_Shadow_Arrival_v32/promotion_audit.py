#!/usr/bin/env python3
"""Check same-header monotonicity and construct a powered-notch control."""
import csv,json,math
from pathlib import Path
from collections import Counter
ROOT=Path(__file__).parent
rows=list(csv.DictReader((ROOT/'deadline_intervals.csv').open()))
p={(x['E'],x['next_E']):x for x in rows if x['case']=='parent'}
q={(x['E'],x['next_E']):x for x in rows if x['case']=='promoted'}
assert p.keys()==q.keys()
checks=Counter();out=[]
for key,a in p.items():
    b=q[key];assert a['gap_steps']==b['gap_steps'] and a['shadow_word_counts']==b['shadow_word_counts']
    d=int(b['deadline_steps'])-int(a['deadline_steps']);assert d>=0
    checks['matched']+=1;checks['strict']+=d>0;checks['repaired']+=int(a['slack'])<0<=int(b['slack'])
    out.append(dict(E=key[0],next_E=key[1],family=a['family'],gap_steps=a['gap_steps'],old_deadline=a['deadline_steps'],new_deadline=b['deadline_steps'],increase=d,old_slack=a['slack'],new_slack=b['slack']))
with (ROOT/'promotion_deadlines.csv').open('w',newline='') as f:
    w=csv.DictWriter(f,fieldnames=list(out[0]));w.writeheader();w.writerows(out)
# CRT countermodel: arbitrarily many consecutive unit-rail positions may all
# be powered shadows; no claim that these are consecutive PRIME gap endpoints.
ps=[5,7,11,13,17];res=[1]+[-6*i for i in range(len(ps))];ms=[6]+[p*p for p in ps];M=math.prod(ms)
b=sum(r*(M//m)*pow(M//m,-1,m) for r,m in zip(res,ms))%M+M
assert b%6==1 and all((b+6*i)%(p*p)==0 for i,p in enumerate(ps))
receipt=dict(checks=checks,minimum_increase=min(r['increase'] for r in out),powered_notch_example=[dict(x=b+6*i,p=p,cofactor=(b+6*i)//(p*p)) for i,p in enumerate(ps)])
(ROOT/'promotion_audit.json').write_text(json.dumps(receipt,indent=2)+'\n');print(receipt)
