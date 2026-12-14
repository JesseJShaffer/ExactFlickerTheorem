from forecast import *
from tempfile import TemporaryDirectory
import subprocess
def run():
    h=json.loads((ROOT/'receipts/w3_census.json').read_bytes())['rows'];g=json.loads((ROOT/'receipts/w3_geodes.json').read_bytes())['rows']
    payload=''.join(f"{r['X']} {r['d']} {len(H)-1} "+' '.join(map(str,H))+'\n' for r in g for H in [h[str(r['X'])]['hist'][str(r['d'])]])
    with TemporaryDirectory() as td:
        exe=Path(td)/'root_opt';subprocess.run(['g++','-O3','-std=c++17',str(ROOT/'w3/root_opt.cpp'),'-o',str(exe)],check=True)
        bounds={spacing:subprocess.check_output([exe,'5',str(spacing)],input=payload,text=True) for spacing in (2,1,0)}
    parsed={}
    for spacing,raw_output in bounds.items():
        for line in raw_output.splitlines():
            x,d,k,a,b,n,*roots=map(int,line.split());hist=h[str(x)]['hist'][str(d)]
            raw=F(sum(c*geode(roots,r) for r,c in enumerate(hist)),geode(roots,0));assert raw==F(a,b)
            v=-(-raw.numerator//raw.denominator)
            orig=next(t for t in g if t['X']==x and t['d']==d)['adaptive'][(k-5)//2]
            assert v>=orig['lb']
            if spacing<2:assert raw>=F(parsed[x,d,k,spacing+1]['exact_optimum_normalized'])
            parsed[x,d,k,spacing]=dict(spacing=spacing,X=x,d=d,degree=k,exact_optimum_normalized=str(raw),integer_bound=v,lexicographic_first_winner=roots,
                 root_configurations=n,dominance_first_cap=max(2,len(hist)-2))
    dump(ROOT/'receipts/w3_unbounded_roots.json',dict(evidence_class='CERTIFIED_FINITE',class_definition='No upper bound on starts. Three minimum separations: 2 = native disjoint pairs, 1 = adjacent starts allowed, 0 = repeated starts also allowed.',rows=list(parsed.values())))
if __name__=='__main__':run()
