"""Independent exact repricing of the original asymmetric wall benchmark and partial spill control."""
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import json,runpy,subprocess
from zipfile import ZipFile
from geode import g,two
from certify import verify
from run import ROOT,check_commit,save

def run():
    check_commit()
    with ZipFile(ROOT/'inputs/Saito_v22_5_Companion_Resources_Bundle.zip') as z,TemporaryDirectory() as tmp:
        pref='02_geode_helpc_prototype/'
        expected=json.loads(z.read(pref+'geode_helpc_prototype_benchmark.json'))['bench2_feasible_merit20_1m_sweep']['corridor_2502']
        script=Path(tmp)/'source.py';script.write_bytes(z.read(pref+'08_geode_helpc_merit20_hunter.py'))
        source=runpy.run_path(str(script))
        c=source['build_merit_feasible_corridor'](53,[],[17,19,23],400,1201,1299,Fraction(20),10_000_000)
        assert [c['L'],c['R'],c['M_crt_digits'],c['M_crt_bits'],c['preflight']['max_admissible_k']]==[1201,1301,47,155,67672845]
        exe=Path(tmp)/'bench'
        subprocess.run(['g++','-std=c++17','-O3',str(ROOT/'w3/bench.cpp'),'-lgmpxx','-lgmp','-o',exe],check=True)
        args=[c['M_crt'],c['r0'],c['L'],c['R']]+c['unsealed_offsets']
        raw=subprocess.check_output([exe],input=' '.join(map(str,args)),text=True).splitlines()
        dual,hits,clean,truncated,full=map(int,raw[0].split());hist=list(map(int,raw[1].split()))
        assert len(hist)==256 and sum(hist)==65536
        t=dict(left_exact=sum(hist[:16]),dual_exact=hist[0],geode_violations=0)
        for d in (5,6,7):
            n=sum(v*g(d,j//16) for j,v in enumerate(hist));den=d*(d+1)//2
            t['left_g'+str(d)+('_lb' if d%2 else '_ub')]=-((-n)//den) if d%2 else n//den
        t['dual_p5_2d_lb']=-((-sum(v*two(i//16,i%16) for i,v in enumerate(hist)))//9)
        assert t==expected['geode_tile_sample']
        assert dual==205539 and hits==expected['dual_prp_hits'] and truncated==expected['top_hits'][0]['realized_delta']
        out=dict(evidence_class='POST_OPENING_PROTOTYPE_REPRICING',L=c['L'],R=c['R'],delta=2502,M_digits=47,M_bits=155,
                r0=c['r0'],M=c['M_crt'],max_admissible_k_merit20=67672845,trials=1000000,
                M_constraints='original design used minimum k=10000000; maximum admissible k is below 100000000',
                paired_unstruck_wall_count=dual,dual_strong_PRP_pairs=hits,provisional_complete_voids=clean,
                archived_truncated_64_per_worker_max_subgap_signal=truncated,
                all_workers_uncapped_max_subgap_signal=full,published_high_merit_gap_endpoint_count=0,
                source='Bundled Python design, independent C++/GMP computations of screens, all wall hits and subgap filter signals; timing is machine-dependent.',
                geode_sample_65536=t,
                artifact='Original benchmark passes allow_outward=False. Its Rust spill branch also requires <=64 uncovered interior offsets plus an XOR of endpoint bank masks; this corridor has 245. Each worker retained only its first 64 wall hits before ranking. Uncapped and capped signal lengths above are diagnostics, with no endpoint prime assertion.')
    control_path=ROOT/'w3/partial_spill_control.json'
    if control_path.is_file():
        control=json.loads(control_path.read_bytes());verify(control['cert']);p,q=control['cert']['p'],control['cert']['q']
        row=json.loads((ROOT/'forecasts/F3_LIMBS.json').read_bytes())['corridors'][0]
        X=row['r0']+control['k']*row['M'];assert [p-X,q-X]==control['production_ray_coordinates']
        assert [p+2-X,q-2-X]==control['inner_dead_walls'] and -row['L']<p-X<q-X<row['R']
        out['partial_strip_control']={key:control[key] for key in ['k','nominal_delta','production_ray_coordinates','inner_dead_walls']}
        out['partial_strip_control']['certified_width']=q-p
    save(ROOT/'receipts/w3_benchmark.json',out)
    print('W3 prototype: 1,000,000 physical trials; {} dual preliminary wall pairs; bounded versus complete ranked signals {} / {}.'.format(hits,truncated,full))
if __name__=='__main__':run()
