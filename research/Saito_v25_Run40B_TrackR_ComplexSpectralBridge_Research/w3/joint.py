"""Full physical surplus versus the two exact translation means."""
import gzip
import json
from pathlib import Path
from fractions import Fraction as F
import struct
import numpy as np
from spectrum import Phase,ROW,S,DEN,NAMES,HEADS,interval,signed_root,make_smooth

def analyze(raw,medium,out):
    last=raw.stat().st_size//ROW.size+1;ph=Phase(last);smooth=make_smooth(last)
    rough=np.memmap(medium,mode='r',dtype='<u4').reshape(-1,5)
    assert len(rough)==last-1
    with (out.parent/'medium.i32d.gz').open('wb') as f:
        with gzip.GzipFile(filename='',fileobj=f,mode='wb',mtime=0,compresslevel=1) as g:
            for j in range(5):
                d=np.diff(rough[:,j].astype('<i4'),prepend=np.int32(0)).astype('<i4')
                v=d.view('u1').reshape(-1,4)
                for b in range(4):g.write(v[:,b].tobytes())
    stats=[[{'defined':0,'zero_mean':0,'physical_positive':0,'deep_physical_min':None,
             'witnesses':{},'sup_abs_z2_upper_scaled':{},'abs_threshold_4':0,'uncertain_threshold_4':0} for _ in HEADS] for _ in NAMES]
    with raw.open('rb') as f:
        for i,row in enumerate(ROW.iter_unpack(f.read())):
            n=row[0]
            for k,w in enumerate(row[1:6]):
                R=int(rough[i,k]);j=ph.pi[min(w,n)];m0=w*ph.dlo[j];m1=w*ph.dhi[j]
                for h,(c0,c1) in enumerate(ph.charges(n,w)):
                    charge=row[6+4*k+h];floor=R-charge;s=stats[k][h]
                    s['physical_positive']+=floor>0
                    if n>=100000 and (s['deep_physical_min'] is None or floor<s['deep_physical_min']['floor']):
                        s['deep_physical_min']={'N':n,'R':R,'C':charge,'floor':floor}
                    if c1==0:s['zero_mean']+=1;continue
                    assert c0>0
                    s['defined']+=1
                    lo=floor*S-(m1-c0);hi=floor*S-(m0-c1)
                    bottom=0 if lo<=0<=hi else min(abs(lo),abs(hi))
                    top=max(abs(hi),abs(lo))
                    zl=bottom*bottom*DEN//(c1*S);zu=top*top*DEN//(c0*S)+1
                    s['abs_threshold_4']+=zl>16*DEN
                    s['uncertain_threshold_4']+=zl<=16*DEN<zu
                    neg=hi<0
                    tags=['negative' if neg else 'positive']
                    if n>=100000:tags.append('deep')
                    for tag in tags:
                        u=s['sup_abs_z2_upper_scaled'];t=s['witnesses']
                        if zu>u.get(tag,-1):u[tag]=zu
                        if tag not in t or zl>t[tag]['pincer_z2_scaled'][0]:
                            t[tag]={'N':n,'width':w,'R':R,'C':charge,'margin':floor,
                                    'translation_margin':interval(m0-c1,m1-c0),'signed_Z':signed_root(zl,zu,neg),
                                    'pincer_z2_scaled':[zl,zu], 'smooth31_center':smooth[n]==smooth[n+1]==1}
    out.write_text(json.dumps({'shells':[2,last],'normalization':'((R-C)-(R*-C*))/sqrt(C*); C* positive only',
         'squared_scale':DEN,'directed_precision':112,'rows':{k:dict(zip(HEADS,v)) for k,v in zip(NAMES,stats)}},indent=2,sort_keys=True)+'\n')
if __name__=='__main__':
    import sys
    analyze(*map(Path,sys.argv[1:4]))
