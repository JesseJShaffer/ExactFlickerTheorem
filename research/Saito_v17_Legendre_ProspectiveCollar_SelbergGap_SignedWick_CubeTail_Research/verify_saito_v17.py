"""Independently reprice certificate inputs and compare regenerated receipts in a blank directory."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import os
import shutil
import subprocess
import sys
from archive import checksums,files,pack,NAME
from forecast_room import commitment,digest
from hygiene import check
from intake_check import intake
from seal_forecasts import collar_sources,selberg_sources

ROOT=Path(__file__).resolve().parent
ENV=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',MKL_NUM_THREADS='1',PYTHONHASHSEED='0',PYTHONWARNINGS='ignore:Unrecognized options detected')

def generated(s):
    return (s.startswith(('receipts/','forecasts/','selberg_w2/primal_extra/bounds/','selberg_w2/primal_extra/physical_laws/'))
            or s in {'FORECAST_COMMITMENTS.txt','wheel_w4/dense.csv','wheel_w4/independent/cube_catalog.csv',
                     'selberg_w2/identifiability.json','collar/bridge_results.json','collar/unit_bridge.json',
                     'collar/gear_coverage.json','collar/cap_checks.json','collar/ladder_summary.json','collar/buffer_critical.json','collar/precision_results.json','collar/gear_optimum_results.json'})
def execute(work,cmd):
    subprocess.run([sys.executable,'-B',*cmd],cwd=work,env=ENV,check=True,stdout=subprocess.DEVNULL)
def install(work,names):
    for s in sorted(set(names)):
        p=work/s;p.parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(ROOT/s,p)
def reports(work):
    lines=[]
    def doc(s):return json.loads((work/s).read_bytes())
    def line(x):lines.append(x)
    line('COMMAND | python -B verify_saito_v17.py --archive ../'+NAME+'.zip')
    line('INTAKE PASS | Both input pins, internal mission copy, and all 38 companion payload sizes and hashes verified.')
    line('FORECAST SEAL PASS | Eight forecast files reproduced in isolated source-and-certificate rooms before post-stage source installation.')
    assert len(doc('forecasts/F1.json')['cells'])==24 and len(doc('forecasts/F3.json')['rows'])==21 and len(doc('forecasts/F4.json')['rows'])==20
    line('G-V17-2 | Eight zero-query commitments reproduced. The original unrestricted F4 point quantity is underidentified by the allowed marginal model; the sealed forecast is an enclosure.')
    counts=doc('collar/ladder_summary.json')['counts']
    assert len(doc('collar/ladder_summary.json')['cells'])==378
    line(f'W1 | 378 exact incidence minima. Zero-residual exact or directed counts: {json.dumps(counts,sort_keys=True)}. Gear and bridge laws repriced.')
    assert len(doc('receipts/selberg_majorants.json')['rows'])==252 and len(doc('receipts/selberg_spectral.json')['rows'])==28
    sharp=doc('receipts/selberg_sharp_bounds.json')
    line(f'W2 | 252 majorant lower bounds; 252 retrospective primal upper bounds; {sharp["one_tick"]} optima enclosed in one tick. 28 unrestricted generalized ratios and negative restricted margin Hessians repriced.')
    line('G-V17-3 PARTIAL | Endpoints and reported feasible certificates repriced exactly. A matching tight optimum is not available for every requested majorant or gear LP.')
    native=doc('receipts/wheel_independent.json')
    assert native['matched_dense_rows']==154045 and not native['mismatches']
    assert native['nibble_all_rows_equal']==native['matched_dense_rows']
    assert native['nibble_bits_per_admissible_address']==4 and native['nibble_slots_per_uint64']==16
    assert len(doc('receipts/collar_mutation.json')['mutations'])==2
    assert doc('receipts/selberg_mutation.json')['corrupted_verifier_exit']==1
    line('MUTATION CONTROLS PASS | Original W1 and W2 witnesses accepted; altered W1 primal, altered W1 dual, and one-numerator-unit W2 perturbation rejected.')
    line('G-V17-4 PASS | All 154045 rows match the independent prime-product receiver with bitset and four-bit storage. All 149969 W6 shells checked. Independent Wick prefix, chain, and post checks matched.')
    audit=doc('receipts/artifact_audit.json')
    assert audit['fractional_and_linear_collars_with_lower_endpoint_at_least_N']==351
    line('G-V17-5 | Five artifact checks passed for SYM/BUF collars. The separate abstract OMEGA3 law explicitly admits tiny clones; the blanket version fails on that control.')
    line(f'G-V17-6 PASS (STATIC) | Four narrow exact-arithmetic Lean blueprints, 15 required public theorem names, {check()} source lines. No prohibited token. Lean elaboration untested.')
    line('G-V17-7 PASS | Report, ledger, forecasts, witness sources, verification code, and clean replay transcript supplied.')
    return lines
def transcript(work,derived):
    lines=reports(work)
    payload_count=sum(s not in ('SHA256SUMS.txt','Saito_v17_CLEAN_REPLAY.txt') for s,_ in files(work))+1
    lines.append(f'G-V17-1 PASS | All {len(derived)} generated files match byte-for-byte. All {payload_count} manifested payloads are checked; the ZIP builder uses sorted names, fixed dates, permissions and compression.')
    text='\n'.join(lines)+'\n'
    return text

def main(archive,building=False):
    assert not sys.flags.optimize
    intake();check()
    if not building:assert checksums(ROOT)==(ROOT/'SHA256SUMS.txt').read_text()
    distribution=dict(files(ROOT))
    derived={s for s in distribution if generated(s)}
    with TemporaryDirectory(prefix='v17_blank_replay_') as td:
        work=Path(td)/NAME;work.mkdir()
        build_cache=Path(td)/'build-cache'
        build_cache.mkdir()
        ENV['TMPDIR']=str(build_cache)
        tiny=['forecast_room.py','seal_forecasts.py','wick_w3/forecast.py','wick_w3/wick.cpp','wheel_w4/packing.py','wheel_w4/threshold_forecast.py']
        install(work,tiny+collar_sources()+selberg_sources())
        assert not (work/'intake').exists() and not (work/'wheel_w4/dense.cpp').exists()
        execute(work,['seal_forecasts.py'])
        assert commitment(work)==(ROOT/'FORECAST_COMMITMENTS.txt').read_text()
        # Post and control inputs become visible only after the matching seal.
        install(work,[s for s in distribution if s not in derived])
        for sub in ('receipts','selberg_w2/primal_extra/bounds','selberg_w2/primal_extra/physical_laws'):
            (work/sub).mkdir(exist_ok=True,parents=True)
        def runlist(commands):
            for cmd in commands:execute(work,cmd)
        def w1_w2():
            execute(work,['selberg_w2/replay_forecasts.py'])
            execute(work,['selberg_w2/grid_replay.py'])
            with ThreadPoolExecutor(2) as pool:
                w1=pool.submit(runlist,[['collar/replay.py'],['collar/precision.py'],['collar/gear_optimum_verify.py'],['collar/preflight_compare.py']])
                runlist([['selberg_w2/replay.py','--grid-already-replayed'],['selberg_w2/prime_gap.py']])
                w1.result()
        lanes=[
            [['wick_w3/run.py']],
            [['wheel_w4/census.py'],['wheel_w4/independent/compare.py'],['wheel_w4/crossing_spots.py']],
            [['wheel_w4/packing.py'],['wheel_w4/lucas_relaxation.py'],['wheel_w4/positional_post.py'],['wheel_w4/phase_onset.py'],['wheel_w4/chiral_comparison.py'],['artifact_sweep.py'],['collar/check_widths.py'],['collar/mutation_control.py']]
        ]
        with ThreadPoolExecutor(len(lanes)+1) as ex:
            jobs=[ex.submit(w1_w2), *[ex.submit(runlist,lane) for lane in lanes]]
            for job in jobs:job.result()
        execute(work,['self_audit.py'])
        actual={s for s,_ in files(work) if generated(s)}
        assert actual==derived,('missing',derived-actual,'unexpected',actual-derived)
        for s in sorted(derived):assert digest(work/s)==digest(ROOT/s),s
        text=transcript(work,derived)
        if building:(ROOT/'Saito_v17_CLEAN_REPLAY.txt').write_text(text)
        else:assert (ROOT/'Saito_v17_CLEAN_REPLAY.txt').read_text()==text
        if archive:
            rebuilt=Path(td)/'repacked.zip';pack(work,rebuilt)
            assert digest(rebuilt)==digest(archive),'archive digest mismatch'
            print('ZIP rebuild MATCH  '+digest(rebuilt))
        print(text,end='')
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--archive',type=Path)
    parser.add_argument('--build-transcript',action='store_true',help='Release engineering only, prior to manifest generation.')
    args=parser.parse_args();main(args.archive,args.build_transcript)
