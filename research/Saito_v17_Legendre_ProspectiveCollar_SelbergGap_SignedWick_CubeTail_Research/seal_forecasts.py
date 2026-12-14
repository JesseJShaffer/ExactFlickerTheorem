from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import shutil
import json
import tempfile
from forecast_room import ROOT,run_traced,commitment,seal

def install(work,sources):
    for rel in set(sources):
        src=ROOT/rel
        dest=work/rel
        dest.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(src,dest)
def collar_sources():
    src=['collar/'+x for x in ('forecasts.py','receiver.py','verify.py','verify_forecast_inputs.py','raw_refine.py','heron_forecast.py','logs_v16.py','generate.cpp','exact_solve.cpp','heron_raw_budget.json','refined_raw_budget.json')]
    for n in (512,1024,2048,4096,8192,32768):
        for w in (2,6):
            src += [f'collar/witnesses/{n}_{w}_{key}.json' for key in ('SYM_16','BUF_4')]
    names=[name for name in src if '/witnesses/' in name]
    for name in names:
        o=json.loads((ROOT/name).read_bytes())
        while 'zero_from' in o:
            ref='collar/witnesses/'+o['zero_from']
            src.append(ref)
            o=json.loads((ROOT/ref).read_bytes())
    return src
def run_lane(entries,src,compare=True):
    with tempfile.TemporaryDirectory(prefix='v17_forecast_') as td:
        work=Path(td)
        for part in ('forecasts','receipts'): (work/part).mkdir()
        install(work,src)
        for script in entries:run_traced(work,script)
        got={}
        for f in (work/'forecasts').glob('F*.json'):
            if compare and (ROOT/'forecasts'/f.name).exists():assert f.read_bytes()==(ROOT/'forecasts'/f.name).read_bytes(),f.name
            got[f.name]=f.read_bytes()
        return got
def run_basic():
    tasks=[
        (['collar/verify_forecast_inputs.py','collar/forecasts.py'],collar_sources()),
        (['wick_w3/forecast.py'],['wick_w3/forecast.py','wick_w3/wick.cpp']),
        (['wheel_w4/packing.py','wheel_w4/threshold_forecast.py'],['wheel_w4/packing.py','wheel_w4/threshold_forecast.py'])]
    with ThreadPoolExecutor(3) as pool:
        result=[pool.submit(run_lane,*t) for t in tasks]
        return {k:v for r in result for k,v in r.result().items()}
def selberg_sources():
    return ['selberg_w2/'+n for n in ('exact.py','caps.py','spectral_forecast.py','replay_forecasts.py','forecast_witnesses.dat')]
def run_full():
    got=run_basic()
    got.update(run_lane(['selberg_w2/replay_forecasts.py'],selberg_sources()))
    assert len(got)==8
    (ROOT/'forecasts').mkdir(exist_ok=True)
    for name,data in got.items():
        dest=ROOT/'forecasts'/name
        if dest.exists():assert dest.read_bytes()==data
        else:dest.write_bytes(data)
    seal()
    return commitment(ROOT)
if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--basic',action='store_true')
    args=parser.parse_args()
    if args.basic:print(sorted(run_basic()))
    else:print(run_full(),end='')
