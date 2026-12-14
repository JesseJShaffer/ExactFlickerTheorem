"""Human-inspectable matched-head main and separate raw/centered absolute budgets."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json
from basis import Case
from trees import decode,Price,digest_add
HERE=Path(__file__).resolve().parent

def entry(row):
    a=Case(row['N'],row['window'],row['M'],row['R']);refs=row['trial_subtrees']
    selected={max(p for p in a.ps if p<=min(53,a.n))}
    cutoffs={refs['raw_opt']['raw']['z'],refs['raw_opt']['wick']['z'],row['best_wick_cutoff']}
    for x in cutoffs:
        selected.update([max((p for p in a.ps if p<=x),default=a.ps[0]),next((p for p in a.ps if p>x),a.ps[-1])])
    out={}
    for name,t in refs.items():
        co=decode(t['coefficient_set_bits']);s=Price(a);s.change(1,1);r=0;signed=a.W
        h=sha256();samples=[];bench=[0,0,0]
        for p in a.ps:
            for d in a.groups[p]:
                if d not in co:continue
                s.change(d,1);r+=a.ratio[d]*a.raw[d];signed+=a.sgn[d]*a.hit[d]
            for value in (s.main,r,s.centerloss):digest_add(h,value)
            bench[0 if s.centerloss<r else 1 if s.centerloss==r else 2]+=1
            if p in selected:
                norm=a.P*a.W
                samples.append({'p':p,'canonical_main':str(F(s.main,norm)),
                   'raw_L1':str(F(r,norm)),'centered_L1':str(F(s.centerloss,norm)),
                   'raw_net':str(F(s.main-r,norm)),'centered_net':str(F(s.margin,norm)),
                   'physical_divisor_score':str(F(signed,a.W))})
        out[name]={'prefix_count_wick_smaller_equal_larger':bench,'all_prefix_budget_sha256':h.hexdigest(),'matched_heads':samples}
    return {'N':a.n,'Q':a.Q,'window':a.name,'M':a.M,'R':a.R,'trees':out}
def main():
    f=HERE/'prospective.json';pred=json.loads(f.read_bytes())
    r={'evidence_class':'CERTIFIED_FINITE','target_label_queries':0,'prospective_sha256':sha256(f.read_bytes()).hexdigest(),
       'rows':[entry(t)for t in pred['cutoffs']]}
    (HERE/'budgets.json').write_text(json.dumps(r,sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
