"""Rebuild the v16 release receipts with a sealed source-only stage and a fresh post stage."""
import json,re,sys
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
from hashlib import sha256
from forecast_stage import ROOT,digest,forecasts,install,execute,many
M='mission/Saito_Cloud_Mission_v16_PrimorialSelbergPillars_WickChains_FibonacciGears.md'
C='mission/Saito_v16_Companion_Resources_Bundle.zip'
PINS=('ce4ec7999afd17a0428c1aab66236d1cd4021dbc37e3f41961d34ae13093eb25','c91575490b09443d150d661f34c791d8fee96b9eeac790de2d21a168ecae2e94')
TOKENS=('sorry','admit','omega','lia','decide','native_decide','bv_decide','axiom','maxRecDepth','maxHeartbeats','Real','Complex','ℝ','ℂ')
def manifested():
    refs={}
    for line in (ROOT/'SHA256SUMS.txt').read_text().splitlines():
        h,n=line.split('  ',1);assert re.fullmatch('[0-9a-f]{64}',h) and n not in refs;refs[n]=h
    files=list(ROOT.rglob('*'))
    assert not any(p.is_symlink() or p.name=='__pycache__' for p in files)
    assert {str(p.relative_to(ROOT)):digest(p) for p in files if p.is_file() and p!=ROOT/'SHA256SUMS.txt'}==refs
    return refs
def intake():
    assert tuple(digest(ROOT/n) for n in (M,C))==PINS
    with ZipFile(ROOT/C) as z:
        assert z.testzip() is None
        b=z.read('COMPANION_MANIFEST.txt')
        assert b==(ROOT/'mission/COMPANION_MANIFEST.txt').read_bytes()
        pins=[l.split(None,1) for l in b.decode().splitlines()]
        assert len(pins)==len(set(n for _,n in pins))==40
        assert sorted(z.namelist())==sorted([n for _,n in pins]+['COMPANION_MANIFEST.txt'])
        assert all(sha256(z.read(n)).hexdigest()==h for h,n in pins)
def forbidden(s):
    return any(w.casefold() in s.casefold() for w in TOKENS) or bool(re.search(r'^\s*import\s+Mathlib\s*$',s,re.M))
def blueprints():
    for token in TOKENS:assert forbidden('/- '+token+' -/')
    assert forbidden('-- lia') and forbidden('import Mathlib\n')
    wanted={'PrimorialPillarPurePvenConservationBridge','SelbergPillarExactFactorizationBridge','WickMultiShellAndLucasSquareChainBridge','StagewiseLPFDiscrepancyAndMergedBandBridge'}
    ps=list(ROOT.rglob('*.lean'));assert len(ps)==4 and {p.stem for p in ps}==wanted
    for p in ps:
        t=p.read_text();assert p.parent==ROOT/'blueprints' and not forbidden(t) and len(t.splitlines())<150,p
        lines=[ln for ln in t.splitlines() if ln.startswith('import ')]
        assert lines and all(re.fullmatch(r'import Mathlib\.[\w.]+',ln) for ln in lines) and 'theorem ' in t
def main():
    assert not sys.flags.optimize
    refs=manifested();intake();blueprints();notes=[]
    def note(s):print(s,flush=True);notes.append(s)
    with TemporaryDirectory(prefix='v16_sealed_room_') as td:
        room=Path(td);seals=forecasts(room)
        assert seals==(ROOT/'FORECAST_COMMITMENTS.txt').read_text()
        assert not any((room/n).exists() for n in ('gears/physical.py','selberg/post.py','wick_chains/physical.py','gearpost/replay.py','gearpost/equality/replay.py','gearpost/refined.py'))
        note('G-V16-1 PASS | Both pinned inputs and 40/40 companion hashes matched. All prospective receipts reproduced and sealed before post staging.')
        # The verifier models an explicit capabilities boundary by copying post sources only here.
        names=[n for n in refs if n.startswith(('gears/','selberg/','wick_chains/')) and n.endswith(('.py','.cpp','.dat','.bits'))]
        certify_inputs={n for n in refs if n.startswith('gearpost/gearcert_') and n.endswith('.json')}
        assert len(certify_inputs)==8
        names+=sorted(certify_inputs)+[n for n in refs if n.startswith('gearpost/') and n.endswith(('.py','.dat'))]
        install(room,names)
        many(room,[['gearpost/replay.py'],['gearpost/equality/replay.py'],['gearpost/refined.py'],['gears/physical.py'],['gears/artifact_check.py'],['selberg/component_post.py'],['selberg/post.py'],['wick_chains/engine.py'],['wick_chains/plateau.py']])
        many(room,[['gearpost/compare.py'],['wick_chains/wing_ceiling.py'],['wick_chains/physical.py']])
        deriv={n for n in refs if n.endswith(('.json','.csv')) and not n.startswith('pillar_lp/witnesses/') and n not in certify_inputs}
        for n in sorted(deriv):
            assert (room/n).is_file() and digest(room/n)==refs[n],n
        def doc(n):return json.loads((room/n).read_bytes())
        lp=doc('pillar_lp/prospective.json')
        assert lp['denominator']==2**66
        lookup={(q['N'],q['W']):q for q in lp['rows']}
        for n in (128,144,216,256,512,1024):
            for w in (2,6):
                q=lookup[n,w]
                req={'Charge','Global','Heron2','Heron3','Heron4','PW','Fib','Lucas','Dyad'}
                assert req<={z['family']for z in q['cases'] if z['other'] is None}
                assert all(any(z['family']==f and z['other']=='21/20' for z in q['cases']) for f in ('Global','Heron2','Heron3','Heron4'))
                assert len(q['positive_target_endpoints'])>=2
                assert all(v['target_mass_lower_ticks']>0 for v in q['positive_target_endpoints'])
                for z in q['cases']:
                    if 'Cstar_ticks' in z:
                        a,b=z['Cstar_ticks'];assert 0<=b-a<=1
                    else:assert z['Cstar']=='infinity'
        note('G-V16-2 PASS | Pillar cap optima or exact separating rays, positive-target endpoints, four-wheel source counts and physical censuses matched.')
        se=doc('selberg/prospective.json');assert len(se['rows'])==len(doc('selberg/quotient_audit.json')['rows'])==24
        assert {(q['N'],q['W'])for q in se['rows']}=={(2**k,w) for k in range(7,16) for w in ((1,2,6)if k<=12 else (1,2))}
        assert max(q['best_safe_over_H_lower'] for q in doc('selberg/quotient_audit.json')['rows'])==627977764
        assert all(q['max_period']<=2*q['N']for q in doc('selberg/quotient_audit.json')['rows'])
        assert sum(q['mixed_equalities']for q in doc('selberg/physical.json')['rows'])==186019
        note('G-V16-3 PASS | Exact Selberg weights, full and support-safe charges, three mixed-source caps and the independent physical identity matched.')
        ch=doc('wick_chains/chains.json')['rows'];assert len(ch)==290 and len(doc('wick_chains/wing_ceiling.json')['rows'])==6
        assert all(q['max_lower_D']<=q['Q'] for q in ch)
        assert sorted(q['upper_cutoff'] for q in doc('wick_chains/plateau.json')['rows'])==[672,880]
        wp=doc('wick_chains/physical.json')
        assert wp['totals']==[583885125,266751396,53335124,52768256,527724]
        for q in doc('wick_chains/wing_ceiling.json')['rows']:assert q['achieved']<=q['upper']<880
        note('G-V16-4 PASS | All 290 supported chain configurations, per-slot signed debits and single-shell optimum certificates matched.')
        rough=doc('gears/pillar_forecast.json'); assert all(set(q['pillars'])=={'2','6','30','210'} for q in rough['rows'])
        assert rough['rows'][-1]['pillars']['2']['cap_models']['Global']['count_lower']==3104
        assert len(doc('gears/packing_forecast.json')['rows'])==10
        physical=doc('gears/physical.json'); rows={t['N']:t for t in physical['rows']}
        assert len(rows)==26 and rows[32768]['P']==3115
        largest=rows[32768]['wheel']
        assert largest['2']['tail_semiprimes_over_total']==[[2831,2965],[2195,2195]]
        assert largest['6']['tail_semiprimes_over_total']==[[1872,1872],[2195,2195]]
        assert sum(w.get('stages',0)for r in rows.values() for w in r['wheel'].values())==27059
        with ZipFile(ROOT/C) as z:
            base=json.loads(z.read('v16_recon/saito_v16_preflight_calibration.json'))['w4_stagewise_lpf']
        assert len(base)==5 and sum(r['tail_gt90_total']for r in base)==334
        for old in base:
            now=rows[old['N']]['wheel']['2']
            assert (now['stages'],now['quantiles'],now['P'])==(old['stages_verified'],old['bulk_quantiles_r'],old['P_true'])
            assert now['tail_semiprimes_over_total'][0]==[old['tail_gt90_semiprimes'],old['tail_gt90_total']]
        high=doc('pillar_lp/extended_forecast.json')['rows'];assert len(high)==8
        assert all(set(r['families'])=={'Fib','Lucas','Dyad','Heron3'} for r in high)
        gp=doc('gearpost/bounds.json')['rows']
        assert {(r['N'],r['W'])for r in gp}=={(n,w)for n in (4096,8192,16384,32768)for w in (2,6)}
        for r in gp:
            assert r['charge_excess_lower_floor']>0 and set(r['cap_upper_ticks'])=={'Fib','Lucas','Dyad','Heron3'}
            old=next(x for x in high if (x['N'],x['W'])==(r['N'],r['W']))
            assert all(old['families'][f]['necessary_lower_ticks']<=v for f,v in r['cap_upper_ticks'].items())
        import csv
        comparison=list(csv.DictReader((room/'gearpost/comparison.csv').open()))
        assert len(comparison)==32 and all(int(q['Cstar_lower_ticks'])<=int(q['Cstar_upper_ticks']) for q in comparison)
        assert all(q['resolution']=='exactly B/H' for q in comparison if int(q['N'])<=8192 and q['family']!='Heron3')
        assert all(int(q['Cstar_upper_ticks'])<2*2**66 for q in comparison if q['N']=='32768' and q['family']=='Heron3')
        note('G-V16-5 PASS | All 32 extended LPs have finite constructive bounds. Gear censuses, stage recurrences, tail audits, packing floors and Lucas tests reproduced.')
        note('G-V16-6 PASS | Four narrow Run 33 blueprints passed the literal lia, forbidden-token, type, import and length checks, including comments.')
        for line in seals.splitlines():
            h,n=line.split('  ',1);assert digest(room/n)==h
    assert manifested()==refs
    note(f'G-V16-7 PASS | Every derived JSON/CSV receipt regenerated and all {len(refs)} manifested payloads matched before and after fresh replay.')
    assert (ROOT/'Saito_v16_CLEAN_REPLAY.txt').read_text().splitlines()==notes
if __name__=='__main__':main()
