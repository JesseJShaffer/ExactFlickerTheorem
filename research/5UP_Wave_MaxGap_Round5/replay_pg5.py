#!/usr/bin/env python3
"""Replay all prospective PG5 forecasts, or the selected short audit suite."""
import argparse,subprocess,sys,tempfile,hashlib,json
from pathlib import Path
D=Path(__file__).resolve().parent
main_args=['PREFIX_1680_FORECAST.json','HANDOFF_1680_PROFILE_FORECAST.json','STRETCH_1680A_FORECAST.json','STRETCH_1680B_FORECAST.json','STRETCH_3360_FORECAST.json']
commands=[
('PILOT_FORECAST.json','31a_pilot_structural_subwave.py',['--cases','210:0:1:511:-1','840:0:1:2047:-1','1680:0:1024:2047:944','--max-band','128']),
('PREFIX_1680_FORECAST.json','31_structural_subwave.py',['--cases','1680:0:1:1023:944','--max-band','128','--profiles']),
('HANDOFF_1680_PROFILE_FORECAST.json','31_structural_subwave.py',['--cases','1680:0:1024:2047:944','--max-band','128','--profiles']),
('STRETCH_1680A_FORECAST.json','31_structural_subwave.py',['--cases','1680:0:2048:4095:944','--max-band','128','--profiles']),
('STRETCH_1680B_FORECAST.json','31_structural_subwave.py',['--cases','1680:0:4096:6719:944','--max-band','128','--profiles']),
('STRETCH_3360_FORECAST.json','31_structural_subwave.py',['--cases','3360:0:3358:4607:2200','--max-band','128','--profiles']),
('RECOVERED_MATCHED_BANDS_FORECAST.json','31_structural_subwave.py',['--cases','840:0:16:31:-1','840:0:32:63:-1','1260:0:32:63:-1','--max-band','128']),
('SUBWAVE_HANDOFF_FORECAST.json','32_fiber_cut_and_receivers.py',['--forecasts',*main_args]),
('FIBER_CUT_FORECAST.json','32_fiber_cut_and_receivers.py',['--cut']),
('MATCHED_COMPRESSION_FORECAST.json','33_matched_compression_and_transfer.py',['--matched','round4_baselines/SPARSE_840_RECEIPT_FORECAST.json','round4_baselines/SPARSE_1260_RECEIPT_FORECAST.json']),
('CACHED_PROFILE_FORECAST.json','33_matched_compression_and_transfer.py',['--cache']),
('SINGLETON_COARSENED_FORECAST.json','33_matched_compression_and_transfer.py',['--coarsen']),
('TRANSFER_SMALL_FORECAST.json','33_matched_compression_and_transfer.py',['--transfer','oppermann:1000:1000:32','oppermann:10000:10000:48','pronic:10000:840:48','pronic:100000:1680:48']),
('TRANSFER_1M_FORECAST.json','33_matched_compression_and_transfer.py',['--transfer','pronic:1000000:5040:48']),
('TRANSFER_1M_WIDE_FORECAST.json','33_matched_compression_and_transfer.py',['--transfer','pronic:1000000:5040:128']),
('CYCLIC_PHASE_FORECAST.json','34_cyclic_and_joint_square_phase.py',[]),
('MARKED_FIBER_FORECAST.json','36_marked_fiber_rank.py',[]),
]
quick={'RECOVERED_MATCHED_BANDS_FORECAST.json','SUBWAVE_HANDOFF_FORECAST.json','CACHED_PROFILE_FORECAST.json','SINGLETON_COARSENED_FORECAST.json','CYCLIC_PHASE_FORECAST.json'}
def main():
    p=argparse.ArgumentParser();p.add_argument('--full',action='store_true');p.add_argument('--out',type=Path,default=D/'REPLAY_RECEIPT.json');a=p.parse_args();results={}
    with tempfile.TemporaryDirectory() as tmp:
        for name,script,args in commands:
            if not a.full and name not in quick:continue
            target=Path(tmp)/name
            z=subprocess.run([sys.executable,'-B',str(D/script),*args,'--out',str(target)],cwd=D,check=True,capture_output=True,text=True)
            expected=(D/name).read_bytes();actual=target.read_bytes();assert expected==actual,name
            results[name]=hashlib.sha256(actual).hexdigest();print('REPLAY PASS',name,flush=True)
    a.out.write_text(json.dumps(dict(schema='PG5_REPLAY',full=a.full,byte_identical=len(results),forecasts=results),indent=2,sort_keys=True)+'\n')
if __name__=='__main__':main()
