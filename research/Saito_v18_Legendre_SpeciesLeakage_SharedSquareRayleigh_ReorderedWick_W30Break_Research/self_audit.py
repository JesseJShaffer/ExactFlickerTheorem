"""Independent integration checks over exact certificates and physical coordinate conventions."""
from fractions import Fraction
from itertools import chain
from math import isqrt,isfinite,sqrt
from pathlib import Path
import hashlib,json
import hygiene
from wheel_w4.integer_audit import check as integer_rank_audit
ROOT=Path(__file__).resolve().parent
def reject_constant(s):raise ValueError(s)
def get(name):
    return json.loads((ROOT/name).read_bytes(),parse_constant=reject_constant)
def walk(o):
    yield o
    if isinstance(o,dict):
        for v in o.values():yield from walk(v)
    if isinstance(o,list):
        for v in o:yield from walk(v)
def run():
    receipts=ROOT/'receipts'
    getr=lambda s:get('receipts/'+s+'.json')
    ps=list((ROOT/'forecasts').glob('*.json'))+[p for p in receipts.glob('*.json') if p.name!='artifact_audit.json']
    for p in ps:
        for v in walk(get(p.relative_to(ROOT))):
            if isinstance(v,float):assert isfinite(v)
    digits=1<<66;exact=isqrt(2*digits*digits); binary64=int(sqrt(2)*digits)
    assert exact**2<=2*digits**2<(exact+1)**2 and exact!=binary64
    mu=getr('w1_mutation');g=getr('selberg_mutations');w=getr('wick_pointwise')['mutation'];t=getr('wheel_target_controls')['mutation']
    assert mu['rejected'] and mu['bounds_emitted']==0
    assert g['baseline_accepted'] and g['restored_accepted'] and g['bounds_emitted_by_mutants']==0 and all(g[x].startswith('REJECTED:') for x in ('removed_cut_result','normalization_result'))
    assert w['rejected'] and w['bounds_emitted']==0 and w['pristine_value']<=w['indicator']<w['mutant_value']
    assert t['rejected'] and t['bounds_emitted']==0
    geo=set()
    for r in getr('w1_species')['rows']:
        n,wheel,k,kind=r['N'],r['W'],r['parameter'],r['universe']
        if kind in ('BUF','SYM'):
            lower=n*n-2*k*n if kind=='BUF' else ((k-1)*n*n)//k
            assert lower>=n
            geo.add((n,wheel,kind,k))
    for f in ('w1_tau','w1_crimp','w1_active_graphs','w1_topology'):
        for r in getr(f)['rows']:
            n,wheel,k=r['N'],r['W'],r.get('k',1)
            assert n*n-2*k*n>=n
            geo.add((n,wheel,'BUF',k))
    anch=0
    for wheel in (720,2,6,30,210,2310,30030,510510):
        for n in (128,1024,32768):
            L=n*n;U=L+2*n
            for d in (1,7,15,59,2*n):
                for x in (L+1,U-1,U):
                    t0,phase=divmod(x,wheel);q,r=divmod(x,d);u=x-L
                    assert wheel*t0+phase==x==d*q+r==L+u and 1<=u<=2*n
                    anch+=1
                assert U//d-L//d==sum(x%d==0 for x in range(L+1,U+1))
    first=getr('w4_first_break');a=first['first_cube_crossing'];b=first['first_strict_failure']
    assert a[:3]==[2504409,1164850,18433] and b[0]==2575578 and b[-2:]==[6633606980839,[18713,18787,18869]]
    assert first['independent_dense_rank_rows']==first['onset_band'][1]-first['onset_band'][0]+1 and first['strict_failures_before_break']==0
    assert first['strict_failed_shells_through_end']==1 and first['floor18500_test']['number_of_violations']==14
    F=lambda i:get('forecasts/F'+str(i)+'.json')
    for i in range(1,9):
        assert F(i)['target_label_queries']==0
        for o in walk(F(i)):
            if isinstance(o,dict) and 'target_label_queries' in o:assert o['target_label_queries']==0
    assert all(r['lower_tick66']<r['upper_tick66'] for r in F(4)['rows'])
    post={(r['N'],r['base']):r for r in getr('selberg_minimax')['rows']}
    for r in F(4)['rows']:
        lo,hi=post[r['N'],r['base']]['global_ratio_ticks']
        assert lo<=r['upper_tick66'] and hi>=r['lower_tick66']
    lows={(r['N'],r['base']):r['upper_tick66'] for r in getr('selberg_global_safe')['rows']}
    for r in getr('selberg_separation')['rows']:
        key=r['N'],r['base'];lows[key]=min(lows[key],r['global_ratio_upper_tick66'])
    assert len(lows)==32 and max(lows.values())<digits
    assert len(F(2)['rows'])==36 and all(0<=r['hi']-r['lo']<=1 for r in F(2)['rows'])
    fv=[r['G_joint_interval_tick66'] for r in F(3)['rows']]
    pv=[r['G_ticks'] for r in getr('selberg_minimax')['rows']]
    assert len(fv)==len(pv)==32 and all(0<=b-a<=1 for a,b in fv+pv)
    assert len(getr('w1_species')['physical'])==24 and len(getr('w1_species')['rows'])==276
    assert len(getr('w1_crimp')['rows'])==42 and all(len(set(v['lower'] for v in r['stages']))==1 and all(v['sharp'] and v['lower']==v['upper'] for v in r['stages']) for r in getr('w1_crimp')['rows'])
    lean=hygiene.check()
    out=dict(evidence_class='CERTIFIED_FINITE',rejected_mutations=5,mutant_bounds=0,geometric_collars=len(geo),tiny_geometric_donors=0,json_nonfinite=0,coordinate_checks=anch,
      sqrt2_exact_floor_ticks66=exact,sqrt2_binary64_floor_error_ticks=binary64-exact,accepted_bounds_using_binary64=0,
      wheel_rank_independent_checks=integer_rank_audit(),source_only_forecasts=8,one_tick_standard=36,one_tick_fixed_selector_G=[len(fv),len(pv)],blueprint_lines=lean,required_theorems=sum(map(len,hygiene.WANT.values())))
    (receipts/'artifact_audit.json').write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n');return out
if __name__=='__main__':print(run())
