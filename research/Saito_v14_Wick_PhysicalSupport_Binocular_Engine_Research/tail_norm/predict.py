"""Source-only prediction for three closed banks. No target-census imports."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path
import argparse
import json
import os
import subprocess
import tempfile
from scenario import additional_fits,HERE,BASES,OFFSETS,threshold,encoded,optimized,rays,scores,sampled
from prices import bit_table

def collect():
    table=' '.join(map(str,bit_table()))+'\n'
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'geometry'
        subprocess.run(['c++','-O3','-march=native','-std=c++17',str(HERE/'geometry.cpp'),'-o',str(exe)],check=True)
        configs=[(n0,t) for n0 in BASES for t in OFFSETS]
        def run(cfg):
            n0,t=cfg;n=n0+t
            cmd=table+f'{n} {threshold(n)} {n0}\n'
            return subprocess.check_output([exe],input=cmd,text=True).strip().splitlines()
        with ThreadPoolExecutor(max_workers=int(os.environ.get('SAITO_TAIL_WORKERS','4'))) as pool:
            outcomes=list(pool.map(run,configs))
    result=[]
    for (n0,t),lines in zip(configs,outcomes):
        for line in lines:
            a=list(map(int,line.split()));n,W,C,P,h,raw,sem,sentinel=a[:8];x=a[8:80];sp=a[80:];assert len(sp)==48
            pre=[x[i:i+6:2] for i in range(0,len(x),6)]
            lost=[x[i+1:i+6:2] for i in range(0,len(x),6)]
            tail=[[v-y for v,y in zip(row,rm)] for row,rm in zip(pre,lost)]
            assert n==n0+t and len(tail)==12 and sum(r[0] for r in lost)==sem
            assert h==(n*n+2*n)//(W+1)**2<P**2
            result.append(dict(evidence_class='CERTIFIED_FINITE',n=n,offset=t,base=n0,W=W,C=C,P=P,h=h,source_sentinel=sentinel,unknown_slots=0,case_chebyshev_h=h,raw_incidences=raw,ordered_semiprimes=sem,pre=pre,removed=lost,tail=tail,species_mod12=sp,rail=sampled(n0,t)))
    fits=[]
    for n0,W in ((BASES[0],60060),(BASES[0],65536),(BASES[1],120120)):
        mem=sorted((r for r in result if r['base']==n0 and r['W']==W),key=lambda r:r['offset'])
        x,y=rays(mem[0]['tail'])
        vec=[(a-x,b-y) for a,b in (rays(r['tail']) for r in mem[1:])]
        fit=optimized(vec);t=Fraction(fit['native_weight'])
        cond={str(r['offset']):[] for r in mem[1:]}
        for mix in (Fraction(1),Fraction(0),Fraction(37,103),t):
            a,lo,hi=scores(mem[0]['tail'],mix)
            for r in mem[1:]:
                b,u,v=scores(r['tail'],mix)
                cond[str(r['offset'])].append([str(b-a),str(u-hi),str(v-lo)])
        fits.append(dict(base=n0,W=W,**fit,projections=['native','parity','v12_37_103','native_maximin'],scores=cond,input_offsets=list(OFFSETS[1:]),evidence_class='CERTIFIED_FINITE'))
    return dict(evidence_class='CERTIFIED_FINITE',shells=result,optimizers=fits,case_count=len(result),source_coordinate='j,v,q,b',target_direct_queries=0)

if __name__=='__main__':
    args=argparse.ArgumentParser();args.add_argument('--write',action='store_true');opts=args.parse_args()
    from fits import forecasts
    p=additional_fits(collect());p["target_label_queries"]=0;p["tail_multiray"]=forecasts(p["shells"]);data=encoded(p);dest=HERE/'prospective.json'
    if opts.write:dest.write_bytes(data)
    else:assert dest.read_bytes()==data
