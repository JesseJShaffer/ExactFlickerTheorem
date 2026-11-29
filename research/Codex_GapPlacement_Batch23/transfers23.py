"""Replay six Exact Species transfer groups and certified Band-2 bank stages."""
from fractions import Fraction
from math import factorial, gcd, isqrt
import json
import numpy as np
from gold_factors23 import ranges, narrow_clips, SHIFTS
from native23 import HERE, OLD, WORK, receipt
from widths23 import Sheets


def harmonic(stage22, n):
    stages = [[hi,str(Fraction(lam,10**18)),'source sum'] for _,hi,_,lam,_ in stage22]
    base = factorial(n)
    for upper in (isqrt(base//2),isqrt(base+max(SHIFTS)+10)):
        left = stages[-1][0]
        while left < upper:
            right = min(2*left,upper)
            r = [v for v in range(210) if gcd(v,210)==1]
            count = sum((right-v)//210-(left-v)//210 for v in r)
            bound = Fraction(2*count,left+1)
            stages.append([right,str(bound),'210 coprime upper sum'])
            left=right
    assert all(Fraction(cap)<=Fraction(1,2) for _,cap,_ in stages)
    return stages


def run(n, stages, records):
    spans=ranges(n)
    src=Sheets(WORK/f'narrow{n}.bin',spans)
    species=Sheets(WORK/f'narrow{n}_species.bin',spans,dtype='u1')
    rows=[]
    for native,r,d,A,lo,hi,g in narrow_clips(n):
        E=factorial(n)+r;F=E+d
        l=src.get(lo,hi);old=src.get(E-hi,E-lo)[::-1];up=src.get(F-hi,F-lo)[::-1]
        s=species.get(lo,hi).astype('int64');t=species.get(E-hi,E-lo)[::-1].astype('int64')
        v=species.get(F-hi,F-lo)[::-1].astype('int64');m=slice(g,-g)
        held=(l[m]==0)&(old[m]==0);win=(l[m]==0)&(up[m]==0)
        lane=(lo%4+2*np.arange(len(l)))%4
        side=4*(lane==3)+2*((E%4-lane)%4==3)+((F%4-lane)%4==3)
        assert np.array_equal(s==1,l==0) and np.array_equal(t==1,old==0) and np.array_equal(v==1,up==0)
        def tensor(x,y,z,sign):
            k,count=np.unique(((x*16+y)*16+z)*8+sign,return_counts=True)
            return list(zip(k.tolist(),count.tolist()))
        groups=[tensor(s[m][sel],t[m][sel],v[m][sel],side[m][sel]) for sel in
                (held&win,held&~win,~held&win,~held&~win)]
        groups.extend([tensor(s[:g],t[:g],15,side[:g]),tensor(s[-g:],15,v[-g:],side[-g:])])
        assert sum(c for grp in groups for _,c in grp)==len(l)
        assert sum(c for idx in (0,2) for _,c in groups[idx])==records[native,r,d,A]
        live=np.ones(len(win),bool);stage_rows=[]
        for q in [29]+[s[0] for s in stages]:
            left=(l[m]==0)|(l[m]>q);right=(up[m]==0)|(up[m]>q)
            size=int(live.sum());lc=int((live&left).sum());uc=int((live&right).sum())
            cc=int((live&~left&~right).sum())
            live &= left&right
            k=int(live.sum());assert k==lc+uc-size+cc
            stage_rows.append([size,lc,uc,lc-k,cc,k])
        assert np.array_equal(live,win)
        rows.append([native,r,d,A,groups,stage_rows])
    return dict(n=n,stages=stages,species_sheet_digests=species.hashes,rows=rows)


if __name__=='__main__':
    archive=json.loads((OLD/'gold22.json').read_bytes())['factorials'][-1]['stages']
    bank=json.loads((HERE/'gold23.json').read_bytes())['rows']
    out=[]
    for n in (23,24,25):
        records={(v['native'],v['rail'],v['d'],v['A']):v['reserve'] for v in bank if v['n']==n}
        out.append(run(n,harmonic(archive,n),records))
    receipt('transfers23',dict(levels=out,groups=['held to winning','held to losing','other to winning',
            'other to losing','exit','enter'],tensor_key='8*(256*lower+16*old+new)+4*l_minus+2*o_minus+n_minus; absent 15'))
