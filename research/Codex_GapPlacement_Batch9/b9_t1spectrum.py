"""Complete upper-interval PA/K/N census, including addresses outside the donor bank."""
from b9_common import *
from b9_t1b import field
from b8_species import SCALES
from b8_goldbach import targets
from b9_t1a import shape,DELTA
def jobs():
    for s in SCALES:
        rows=[]
        for _,e in targets([s]):
            last=(e//2-1)|1
            rows.append((e,e-last,e-5))
        yield 'half',s,rows
    for N in (11,12,13):
        A,_,L,R=shape(N,DELTA)
        yield 'anchor',N,[(e,e-R,e-L) for e in range(A+2,A+DELTA+1,2)]

def build(mode='native'):
    data=[]
    for kind,scale,rows in jobs():
        lo=min(r[1] for r in rows);hi=max(r[2] for r in rows)
        low,cls,raw,meta,truth=field(lo,hi,mode)
        bounds=sorted({(x-lo)//2 for _,l,h in rows for x in (l,h+2)})
        hist={};a=0;acc=np.zeros(20,np.int64)
        for b in bounds:
            if b>a:
                # Count population bins without materialising an integer array spanning the full half.
                for j in range(a,b,2_000_000):
                    end=min(b,j+2_000_000)
                    acc[:4]+=np.bincount(cls[j:end],minlength=4)
                    acc[4:]+=np.bincount(raw[j:end],minlength=16)
            hist[b]=acc.copy();a=b
        census=[]
        for e,l,h in rows:
            d=hist[(h+2-lo)//2]-hist[(l-lo)//2]
            assert sum(d[:4])==sum(d[4:])==(h-l)//2+1 and d[0]==d[4]
            census.append([e,l,h,*map(int,d)])
        data.append(dict(kind=kind,scale=scale,physical_field=meta,census=packed(np.array(census,np.int64))))
        print('upper spectrum',mode,scale,flush=True)
    return data
def audit(frozen):
    assert frozen==build('audit')
    parent=json.loads((ROOT/'t1b_prospective.json').read_bytes())
    n=0
    for g,full in zip(frozen,parent,strict=True):
        records=[r for r in full['rows'] if r['cuts']]
        for v,row in zip(unpack(g['census']),records,strict=True):
            assert int(v[0])==row['E'] and int(v[3])==row['OMC'][2]
            n+=1
    return dict(soundness_violations=0,complete_upper_intervals=n,verified_species_identities='PA + K + N = cardinality')
