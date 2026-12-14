import csv,io,subprocess,tempfile,sys
from pathlib import Path
from packing import ROOT,write
sys.path.insert(0,str(ROOT))
from forecast_room import commitment
def main():
    assert commitment(ROOT)==(ROOT/'FORECAST_COMMITMENTS.txt').read_text()
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'spots'
        subprocess.run(['g++','-O3','-std=c++17',str(Path(__file__).with_suffix('.cpp')),'-o',str(exe)],check=True)
        rows=[{k:int(v) for k,v in r.items()} for r in csv.DictReader(io.StringIO(subprocess.check_output([exe],text=True)))]
    write(ROOT/'receipts'/'w30_model_spots.json',dict(evidence_class='RETROSPECTIVE_CONTROL',selection='seven spot checks at the precommitted model scale; does not identify an earliest integer',rows=rows))
if __name__=='__main__':main()
