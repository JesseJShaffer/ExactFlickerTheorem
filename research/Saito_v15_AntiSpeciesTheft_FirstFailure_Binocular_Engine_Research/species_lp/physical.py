"""Directed post-opening target counts from physical species caps and sealed true-log duals."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json
from check import basis_dual,pricing,ray_price,decode,bounds,T
from specmodel import SpecModel
from groups import partition

HERE=Path(__file__).resolve().parent
PLAIN=(4,5,12,31,8,74,132,387,421,1230,2635)
def ceil(x):
    return -((-x.numerator)//x.denominator)
def result(y0,v,num,fees,log_pair,n):
    # Every smooth or mixed column is already priced at most zero after the caps.
    # The target enters only divisor row 1 and carries ln(N²) total charge.
    Rmax=F(2*n+1,n)
    gap=num-fees+min(v,F())*Rmax
    factor=y0+v*(log_pair[1] if v>=0 else log_pair[0])
    if gap>0:
        assert factor>0
        return ceil(gap/factor),bounds(gap,gap)
    return 0,bounds(gap,gap)
def all_prices(n):
    certificates=[]
    for path in sorted((HERE/'witnesses').glob(str(n)+'_physical_*.json')):
        m=decode(path);doc=json.loads(path.read_bytes())
        if 'basis' not in doc:continue
        y0,v,ww,num=pricing(m,basis_dual(m,doc))
        unit={d:ww[m.band[d]] for d in range(2,n+1)}
        certificates.append((path,y0,v,unit,num))
    return certificates

def audit_family(row,family,certificates):
    n=row['N'];data=row['families'][family]
    C=F(data['common_C_ticks'][1],T)
    log_pair=[F(v,T)for v in row['L_log_ticks']]
    hypotheses={'common_C_ticks':data['common_C_ticks'],'group_load_ticks':{g:q['load_ticks']for g,q in data['groups'].items()}}
    lower={'common':data['common_lower'],'individual':data['exact_group_lower']}
    tests=[]
    if n==64:
        m=SpecModel(n,'physical',family)
        doc=json.loads((HERE/'controls'/'64_physical_T2_Theta.json').read_bytes())
        y0,v,num=ray_price(m,doc)
        v0,gap=result(y0,v,num,0,log_pair,n)
        assert v0<=row['P']
        tests.append({'witness':'64_physical_T2_Theta','physical_null_face':'infeasible_without_any_cap','charge_coefficient':str(v),'common':v0,'individual':v0,'gap_ticks':gap})
    parts=partition(n,family)
    assert set(parts)==set(data['groups'])
    # A dual obtained in any source family can be repriced on physical groups.
    # A cell's maximum coefficient dominates each nonnegative weighted charge in it.
    if certificates:
        h={name:sum((F(2*n,d) for d in ds),F()) for name,ds in parts.items()}
    for path,y0,v,unit,num in certificates:
        prices={name:max(unit[d] for d in ds) for name,ds in parts.items()}
        fees0=sum(w*h[tag]*C for tag,w in prices.items())
        fees1=sum(w*F(data['groups'][tag]['charge_ticks'][1],T) for tag,w in prices.items())
        assert fees0>=fees1-F(1,T)*sum(prices.values())
        common,gap=result(y0,v,num,fees0,log_pair,n)
        individual,mgap=result(y0,v,num,fees1,log_pair,n)
        assert 0<=common<=row['P'] and 0<=individual<=row['P']
        tests.append({'witness':path.stem,'charge_coefficient':str(v),'common':common,
          'individual':individual,'common_gap_ticks':gap,'individual_gap_ticks':mgap,
          'witness_sha256':sha256(path.read_bytes()).hexdigest()})
    if n in (128,256,512):assert any(t['witness'].endswith('_unit') for t in tests)
    dual={k:max((t[k]for t in tests),default=None) for k in lower}
    final={k:max([lower[k]]+[t[k]for t in tests]) for k in lower}
    assert final['individual']==row['P']
    return {'cap_measurements':hypotheses,'charge_only_lower':lower,'strongest_tested_dual_lower':dual,
            'combined_lower':final,'certificates':tests}
def main():
    post=HERE.parent/'ceiling_pven'/'receipt.json';pred=HERE/'prospective.json'
    forecast=json.loads(pred.read_bytes())
    assert forecast['target_label_queries']==0
    census={r['N']:r for r in json.loads(post.read_bytes())['rows']};rows=[]
    for i,plain in enumerate(PLAIN):
        n=1<<(i+5);r=census[n]
        certificates=all_prices(n)
        b={s:audit_family(r,s,certificates)for s in ('GlobalSpec','Dyad5Spec')}
        rows.append({'N':n,'v14_plain_common_lower':plain,'census_P':r['P'],'families':b})
    out={'evidence_class':'CERTIFIED_FINITE','stage':'post_opening','rows':rows,
      'forecast_sha256':sha256(pred.read_bytes()).hexdigest(),'ceiling_receipt_sha256':sha256(post.read_bytes()).hexdigest(),
      'residual_control':'all 0 <= R < 2 + 1/N; every dual uses its worst signed charge contribution'}
    (HERE/'physical.json').write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
