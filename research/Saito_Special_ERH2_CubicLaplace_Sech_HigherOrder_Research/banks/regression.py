"""Re-run the original K2 optimizer, witnesses and continuous-exclusion decisions."""
import json,sys,shutil,subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
HERE=Path(__file__).resolve().parent
def run(out):
    raw=json.loads((HERE/'bank.json').read_bytes())
    with TemporaryDirectory()as t:
        stage=Path(t)
        with ZipFile(HERE.parent/'mission'/'Saito_ERH2_Special_Companion_Bundle.zip')as z:
            for n in z.namelist():
                if n.startswith('erh1_baseline/') and ('/pole_engine/'in n or '/prefix_horizon/'in n):
                    z.extract(n,stage)
        src=stage/'erh1_baseline'/'pole_engine'
        reference=json.loads((src/'operators.json').read_bytes())['rows']
        records={}
        for z in reference:
            d=z['D'];x=z['X'];key=f'{d},0,{x}';r=raw['records'][key]
            records[key]=dict(r,moments=[m[:11]for m in r['moments']])
        (src/'bank.json').write_text(json.dumps(dict(records=records,edges=raw['edges'])))
        subprocess.run([sys.executable,'-B',str(HERE/'regress_rows.py'),str(src),str(out.resolve())],check=True)
if __name__=='__main__':run(Path(sys.argv[1])if len(sys.argv)>1 else HERE/'regression.json')
