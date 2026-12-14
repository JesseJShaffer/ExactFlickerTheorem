"""Executable adversarial controls for all five requested coding-artifact checks."""
from pathlib import Path
import json
import sys
from math import gcd
from fractions import Fraction as F
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'collar'))
from receiver import interval,rows,divisors
from hygiene import check
def read(f):return json.loads((ROOT/f).read_bytes())
def run():
    models=read('receipts/selberg_majorants.json')['rows']
    assert len(models)==252 and all('method' in r and 'trivial_B_over_H_reference_ticks_2^-66' in r for r in models)
    assert all(not any(k in r['method'].lower() for k in ('fallback','trivial','reference')) for r in models)
    ns=(128,216,256,512,1024,2048,4096,8192,16384,32768)
    collars=0; tiny={}
    for n in ns:
        for w in ((2,6,30) if n<=4096 else (2,6)):
            for k,ps in (('SYM',(2,4,8,16,32,64,128)),('BUF',(1,2,4,8,16,32))):
                for p in ps:
                    lo,hi,_=interval(n,k,p)
                    assert lo>=n and hi>=n*n+2*n
                    collars+=1
            law=rows(n,w);example=None
            for prime in (3,5,7):
                s=prime**3
                if s>n or gcd(s,w)!=1 or s not in law:continue
                ds=divisors(s)
                if all(d in law for d in ds) and all(s%v==0 for d in ds for v in range(d,2*n+1,d) if law.get(v)==law[d]):
                    example=s;break
            if example:tiny[f'{n}/{w}']=example
    assert tiny['32768/6']==125 and tiny['32768/2']==27
    pos=read('receipts/position_post.json')['rows'];loc=read('receipts/lucas_relaxation.json')['rows']
    assert len(pos)==len(loc)==30
    effective=sum(r['two_active_position_rows']>0 for r in pos)
    for r in pos:
        raw,on=r['runs']
        assert not raw['toggle'] and on['toggle']
        assert on['installed_rows']-raw['installed_rows']==r['two_active_position_rows']
        assert raw['exact_primal']==raw['exact_dual']==on['exact_primal']==on['exact_dual']
        assert r['invalid_cross_owner_rows']==0
    assert all(r['on_optimum']==2 and r['off_optimum']==3 for r in loc if r['unique_rows'])
    packing=read('receipts/packing.json')
    assert {r['W'] for r in packing['rows']}=={2,6,30,34,55,89,144,210,2310,30030} and packing['brute_parity']==7680
    assert all(r['first_possible_cover'][1] is None or r['first_possible_cover'][2] is None or r['first_possible_cover'][1]<=r['first_possible_cover'][2] for r in packing['rows'])
    canary=read('receipts/rounding_canaries.json'); assert canary['sqrt2_precision_floor_and_binary64_error'][3][2]=='7134'
    c=read('receipts/selberg_parallelogram.json');u,v=map(F,c['defect']);assert u<=v<0
    wh=read('receipts/wheel_independent.json');assert wh['mismatches']==0 and wh['matched_dense_rows']==154045
    assert read('receipts/wick_independent.json')['disagreements']==0
    x={'selberg_majorant_cells_with_distinct_reference':len(models),'fractional_and_linear_collars_with_lower_endpoint_at_least_N':collars,
       'abstract_OMEGA3_tiny_mixed_profile_examples':tiny,'positional_lp_model_pairs':len(pos),'positional_physical_models_with_extra_nonempty_rows':effective,
       'projected_models_with_changed_optimum':sum(r['unique_rows']>0 for r in loc),'wheel_IE_bruteforce_equalities':7680,
       'irrational_canary_precisions':len(canary['sqrt2_precision_floor_and_binary64_error']),'parallelogram_defect':[str(u),str(v)],
       'blueprint_source_lines':check(),'native_compiler_validation':'Lean toolchain unavailable; static scan only'}
    (ROOT/'receipts'/'artifact_audit.json').write_text(json.dumps(x,sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':run()
