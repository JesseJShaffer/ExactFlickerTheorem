"""Exact prospective reducers. The only external objects they consume are proof proposals."""
from selector import *
from parent_resource import old_standard
from uniform_test import test as uniform_test
import argparse
import tempfile
NB=(128,256,512,1024,2048,4096,8192,16384,32768)
BASE=(1,2,6,30)
def write(p,data):
    p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(data,separators=(',',':'),sort_keys=True)+'\n')
def directed(a,b):
    assert a<=b
    return [ticks(a),-ticks(-b)]
def geom(n):
    return [('b1',()),('p2',()),('p2',(4,8))]+([('b1',(4,8)),('p3',()),('p3',(4,8)),('p2',(4,8,9))] if n<=4096 else [])
def f2(n,discover=False):
    old={b:old_standard(n,b) for b in BASE};out=[]
    for kind,mods in geom(n):
        data=design(n,kind,mods)
        for b in BASE:
            result,p=solve(n,b,kind,mods,data,discover)
            lo,hi=[F(k,T)for k in result['budget_abs_ticks']]
            gl,gu=old[b];H=hnorm(n,b,tuple(divisor_amp(n,b)[1].values()))
            result.update(old_G_over_H=directed(gl/H,gu/H),gap_over_H=directed((lo-gu)/H,(hi-gl)/H),ratio=directed(lo/gu,hi/gl))
            out.append(result)
    by={(r['base'],r['collar'],tuple(r['moduli'])):r['ticks']for r in out}
    for b in BASE:
        # Nested supports and additional equality rows have opposite monotonicity.
        assert by[b,'p2',(4,8)][1]>=by[b,'p2',()][0]
        if n<=4096:
            assert by[b,'p2',(4,8,9)][1]>=by[b,'p2',(4,8)][0]
            assert by[b,'p3',(4,8)][1]>=by[b,'p3',()][0]
            assert by[b,'b1',(4,8)][1]>=by[b,'b1',()][0]
            for m in ((),(4,8)):assert by[b,'p3',m][0]<=by[b,'p2',m][1]
    return out
def grid(n,b):return n<=8192 or b in (6,30)
def gather(folder,ids):
    parts={f:[] for f in ids}
    for n in NB:
        for f in ids:
            p=folder/f'{f}-{n}.json'
            parts[f].extend(json.loads(p.read_text()))
    for f,rows in parts.items():
        write(ROOT/'forecasts'/f'{f}.json',dict(target_label_queries=0,evidence_class='PROSPECTIVE_SEALED',scale=66,rows=rows))
if __name__=='__main__':
    import sys
    ap=argparse.ArgumentParser();ap.add_argument('--cells',nargs='*',type=int,default=NB);ap.add_argument('--part',choices=['F2','G','gather'],required=True);ap.add_argument('--parts',type=Path,required=True);ap.add_argument('--discover',action='store_true');args=ap.parse_args()
    if args.part=='gather':gather(args.parts,('F2','F3','F4'))
    elif args.part=='F2':
        for n in args.cells:write(args.parts/f'F2-{n}.json',f2(n,args.discover));print('F2',n,flush=True)
    else:
        from frontier import gtables
        for n in args.cells:
            rows,openings=gtables(n,args.parts,args.discover)
            write(args.parts/f'F3-{n}.json',rows);write(args.parts/f'F4-{n}.json',openings);print('G',n,flush=True)
