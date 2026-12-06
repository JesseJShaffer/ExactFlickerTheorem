"""Replay only the new v11 two-variable, D643 and archived-chart analyses."""
from pathlib import Path
import json,sys,time
import cubic,norm_forms,spectral_decompose

HERE=Path(__file__).resolve().parent
OUTPUTS=('cubic_receipt.json','norm_receipt.json','decomposition_receipt.json')

def main():
    write='--write' in sys.argv
    for name,producer in zip(OUTPUTS,(cubic.generate,norm_forms.generate,spectral_decompose.generate)):
        start=time.monotonic();result=producer()
        payload=json.dumps(result,sort_keys=True,separators=(',',':'))+'\n'
        path=HERE/name
        if write:path.write_text(payload)
        else:assert payload==path.read_text(),name
        print('Replayed',name,'seconds',int(time.monotonic()-start),flush=True)
    (HERE/'cubic_progress.json').unlink(missing_ok=True)
    from checks import check_all
    check_all()

if __name__=='__main__':main()
