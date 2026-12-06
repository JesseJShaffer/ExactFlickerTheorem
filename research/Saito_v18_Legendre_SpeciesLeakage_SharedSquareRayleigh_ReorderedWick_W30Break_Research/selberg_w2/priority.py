"""Verify every stored exact BUF1 primal/dual from a regenerated legal-head universe."""
import sys,json
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent/'primal_extra'))
from tight import *
def run(cached=False):
    rows=[]
    for n in (128,256,512,1024,2048,4096,8192,16384,32768):
        model=None if cached else assemble(n,'buf1')
        for b in (1,2,6,30):
            if not (HERE/'basis_seeds'/f'{n}_{b}_buf1.dat').exists():continue
            r=json.loads((HERE/'bounds'/f'{n}_{b}_buf1.json').read_bytes()) if cached else process(n,b,model);rows.append(dict(N=n,base=b,lo=int(r['lower_tick66']),hi=int(r['upper_tick66']),profiles=r['total_profiles'],rows=r['full_required_primal_equalities'],target_label_queries=0))
    assert len(rows)==36 and all(r['hi']-r['lo']==1 for r in rows)
    dump(ROOT/'forecasts/F2.json',dict(forecast='F2',evidence_class='PROSPECTIVE_SEALED',target_label_queries=0,logarithm='190-bit dyadic atanh with geometric remainder',rows=rows,one_tick=sum(r['hi']-r['lo']<=1 for r in rows)))
if __name__=='__main__':run()
