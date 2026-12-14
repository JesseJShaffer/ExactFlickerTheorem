"""Facewise regressions and a physical small-period check for the CRT joins."""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
import json
import sys
from face_glue import envelope,components,interval,partition
from math import lcm


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('--sets',type=Path,required=True,help='Prior set-refactor blocks directory.')
    p.add_argument('--output',type=Path,required=True)
    args=p.parse_args()
    sys.path[:0]=[str(args.sets.resolve()),str((args.sets/'receiver').resolve())]
    from crest_fibers import envelope as original
    from block_frontier import load_banks
    modes=[('single',1),('single',7),('pair',1),('triple',1),('square',1),('square',7)]
    tests=face_tests=0
    for a,b in product((-2,1),(1,3)):
        W=2310; head=6;p,q=5,7
        ds=[d for d in range(1,W+1) if W%d==0]
        nums={d:a*((d+1)%3)+b*((d+2)%5)-3 for d in ds[:-1]}
        nums[W]=-sum(v*(W//d) for d,v in nums.items())
        bank={'period':W,'denominator':1,'numerators':nums}
        physical=[sum(v*(j//d) for d,v in nums.items()) for j in range(W)]
        for shape in ('single','pair','triple','square'):
            for sep in (1,p,p*q):
                out=envelope(bank,head,p,q,shape,sep)
                assert out['numerator_lower']<=min(physical)<=max(physical)<=out['numerator_upper'];tests+=1
                if shape=='square' and sep==p*q:
                    assert [out['numerator_lower'],out['numerator_upper']]==[min(physical),max(physical)]
                src=components(bank,head)
                for family in partition(src,p,q,shape):
                    lx,ux,_,_=interval(src,family,head,sep)
                    g=len(lx[0])
                    seen={}
                    for j in range(head*lcm(*family)):
                        r=j%head
                        y=sum(src[t][0][(r-j%t)%head]-src[t][1]*(j%t) for t in family)
                        key=(r,j%g)
                        if key in seen:
                            a0,b0=seen[key];seen[key]=(min(a0,y),max(b0,y))
                        else:
                            seen[key]=(y,y)
                    assert len(seen)==head*g
                    for (r,z),(mn,mx) in seen.items():
                        assert (mn,mx)==(lx[r][z],ux[r][z])
                        face_tests+=1
    bank=load_banks()[223092870]
    old=original(bank,30)
    def key(x): return (x['numerator_lower'],x['numerator_upper'])
    out=[envelope(bank,30,7,11,shape,sep) for shape,sep in modes]
    assert key(out[0])==key(old)
    def refines(i,j):
        a,b=key(out[i]);c,d=key(out[j]);return a<=c<=d<=b
    assert all(refines(i,j) for i,j in [(0,1),(0,2),(0,3),(1,5),(2,4),(3,4),(4,5)])
    for x in out:
        print(x['partition'],x['separator'], x['numerator_lower']/x['denominator'], x['numerator_upper']/x['denominator'],x['affine_cells'],flush=True)
    data={'small_exact_oracle_tests':tests,'conditional_face_extrema_pairs_checked':face_tests,'profiles':out}
    args.output.write_text(json.dumps(data,indent=2)+'\n')


if __name__=='__main__':
    main()
