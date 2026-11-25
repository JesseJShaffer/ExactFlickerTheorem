#!/usr/bin/env python3
"""Revisit v25's 7! consecutive resets, no larger physical scale.
Construct exact PA source masks once; prospective certificates use only
previous masks plus the fixed known lower arm. Verify against the new mask.
"""
from fractional import seed,pulse
from collections import Counter,defaultdict
import numpy as np
import csv,json,time,math
from pathlib import Path
ROOT=Path(__file__).parent
E0=25281602;COUNT=60000;E1=E0+2*(COUNT-1);HIST=(1,2,4,8,12,24,48)
PREF={0:(5,7),2:(7,7),4:(5,11),6:(7,11),8:(1,7),10:(5,5)}
R={1,5,7,11}
def pack(a):return int.from_bytes(np.packbits(a,bitorder='little').tobytes(),'little')
def native(x,P):
    live=x>=2
    for p in P:
        if p*p>int(x.max()):break
        live &= ~((x>=p*p)&(pulse(x,p)==1))
    return live
def check(x,live,P):
    # independently mark exact multiples on ascending integer raster
    l=int(x.min());u=int(x.max());z=np.ones(u-l+1,dtype=bool)
    for p in P:
        if p*p>u:break
        f=max(p*p,((l+p-1)//p)*p)
        if f<=u:z[f-l::p]=False
    z[:max(0,2-l)]=False
    assert np.array_equal(live,z[x-l])
def write(name,rows):
    if not rows:return
    with (ROOT/name).open('w',newline='') as f:w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
def main():
    P=seed(5039);rows=[];failures=[];summ=[];audit=[];start=time.monotonic()
    for label,L,U in [('parent',120,600),('child',60,660),('promoted',120,4920)]:
        a0=L|1;A=np.arange(a0,U,2,dtype=np.int64);low=native(A,P);check(A,low,P);F=pack(low)
        B=np.arange(E1-a0,E0-int(A[-1])-1,-2,dtype=np.int64);assert len(B)==COUNT+len(A)-1 and B.max()<5040**2
        up=native(B,P);check(B,up,P);V=pack(up);unit=pack(np.isin(A%12,list(R)));F &= unit
        eligible={e:pack(np.isin(A%12,list(R))&np.isin((e-A)%12,list(R))) for e in range(0,12,2)}
        pref={e:pack((A%12==PREF[e][0])&((e-A)%12==PREF[e][1])) for e in range(0,12,2)}
        safe={e:pack(np.isin((e-A)%12,[5,7,11])) for e in range(0,12,2)}
        old=[];S=defaultdict(Counter);raw=Counter()
        for t in range(COUNT):
            E=E0+2*t;e=E%12;K=F&eligible[e];P0=Q0=0;available=min(max(HIST),t//3)
            # Only old pair masks here. Transport previous upper endpoint to
            # lower index i+3h because E-E_old=6h. No new upper lookup.
            pred={}
            for h in range(1,available+1):
                m=old[t-3*h];P0|=m;Q0|=m<<(3*h)
                if h in HIST:
                    cross=P0&Q0&K;known=F&Q0&K;pred[h]=(cross,known)
            actual=K&(V>>(COUNT-1-t));old.append(actual)
            raw.update(targets=1,full_zero=int(actual==0),safe_zero=int((actual&safe[e])==0),preferred_zero=int((actual&pref[e])==0))
            for h,(cross,known) in pred.items():
                assert cross&~actual==0 and known&~actual==0
                z=S[e,h];z.update(targets=1,actual_positive=int(bool(actual)),cross_positive=int(bool(cross)),known_arm_positive=int(bool(known)),cross_zero_positive=int(bool(actual) and not cross),known_arm_zero_positive=int(bool(actual) and not known),cross_witnesses=cross.bit_count(),known_arm_witnesses=known.bit_count(),W=actual.bit_count())
                if h in (4,12,48) and actual and not cross:
                    failures.append(dict(case=label,E=E,family=f'E{e:02}',h=h,W=actual.bit_count(),known_arm=known.bit_count(),a=a0+2*((actual&-actual).bit_length()-1)))
            if t>=144 and (not pred[4][0] or not pred[12][0] or not pred[48][0]):
                rows.append(dict(case=label,E=E,family=f'E{e:02}',W=actual.bit_count(),**{f'cross_h{h}':pred[h][0].bit_count() for h in HIST},**{f'known_arm_h{h}':pred[h][1].bit_count() for h in HIST}))
        if label=='parent':assert raw['full_zero']==15 and raw['safe_zero']==431 and raw['preferred_zero']==1099
        for (e,h),z in sorted(S.items()):summ.append(dict(case=label,family=f'E{e:02}',history=h,**z))
        by=defaultdict(Counter)
        for (e,h),z in S.items():by[h].update(z)
        audit.append(dict(case=label,original=raw,by_history=by));print(label,raw,{h:(z['cross_zero_positive'],z['known_arm_zero_positive']) for h,z in by.items()},flush=True)
    write('stress_species.csv',summ);write('stress_unresolved.csv',failures);write('stress_binding.csv',rows);(ROOT/'stress_audit.json').write_text(json.dumps(dict(results=audit,seconds=time.monotonic()-start),indent=2)+'\n')
if __name__=='__main__':main()
