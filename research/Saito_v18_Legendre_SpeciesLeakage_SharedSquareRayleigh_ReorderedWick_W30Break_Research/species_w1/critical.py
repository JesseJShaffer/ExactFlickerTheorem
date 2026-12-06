"""Exact small/all prime-head threshold under the zero-target equality."""
from atlas import *
from cert import prep,evaluate,wpath

def run():
    seal();rows=[]
    for spec in json.loads((HERE/'incidence_index.json').read_bytes()):
        n,w=spec['N'],spec['W']
        if n<1024 or w==30:continue
        k0=spec['first_zero'];assert k0
        ph=physical(n,w);st=stats(n,ph)
        counts={'small':st[1][0],'all':st[0][1]}
        for k in sorted({4,k0}):
            data=prep(n,w,k)
            if k<k0:
                z=json.loads(wpath(n,w,k,0).read_bytes());lo,up=evaluate(data,0,z)
                assert 0<lo==up
                rows.append(dict(N=n,W=w,k=k,roles=['BUF4'],incidence_minimum=str(lo),
                    disposition='positive before cap; no critical multiplier with zero at equality'))
                continue
            roles=(['first_zero'] if k==k0 else [])+(['BUF4']if k==4 else [])
            r=dict(N=n,W=w,k=k,roles=roles,denominators={m:str(t)for m,t in counts.items()})
            for mode in ('small','all'):
                z=json.loads(wpath(n,w,k,'tau'+mode).read_bytes())
                lo,up=evaluate(data,0,z,mode)
                if up is None:
                    # Any existing exact zero-law gives a feasible upper for the calibration LP.
                    opts=[]
                    for ref in spec['cases']:
                        if ref['family']!='BUF' or ref['parameter']>k:continue
                        law=law_read(ref)
                        if law.get(-1,0):continue
                        alt={'x':{str(s):str(t)for s,t in law.items()}}
                        l2,u2=evaluate(data,0,alt,mode);opts.append(u2)
                    assert opts;up=min(opts)
                d=counts[mode];assert d>0 and lo==up
                r[mode]=dict(lower=str(lo/d),upper=str(up/d),exact=lo==up,mass_lower=str(lo),mass_upper=str(up))
            rows.append(r)
    dump(ROOT/'receipts/w1_tau.json',dict(evidence_class='RETROSPECTIVE_CONTROL',rows=rows,
          definition='minimize specified prime-head mass at target=0 and divide by physical prime-head mass; exact weak and strict endpoints determined by compactness'))
if __name__=='__main__':run()
