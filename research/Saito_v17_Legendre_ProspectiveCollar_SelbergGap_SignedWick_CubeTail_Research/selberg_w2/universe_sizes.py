"""Count physical-model matrix dimensions by prime-prefix blocks without materializing it."""
import subprocess, tempfile
from exact import *

def main():
    by={}
    for r in json.loads((ROOT/'receipts/selberg_majorants.json').read_text())['rows']:
        if r['raw_profiles_enumerated'] is not None:by[r['N'],r['collar']]=r['raw_profiles_enumerated']
    records=[]
    with tempfile.TemporaryDirectory() as t:
        exe=Path(t)/'sizes'
        src=Path(__file__).with_name('universe_sizes.cpp')
        subprocess.run(['g++','-std=c++17','-O3',str(src),'-o',str(exe)],check=True)
        for n in (128,256,512,1024,2048,4096,8192,16384,32768):
            body=subprocess.check_output([str(exe),str(n)],text=True)
            for line in body.splitlines():
                nn,kind,nx,nnz=map(int,line.split())
                collar=f'sym{kind}' if kind>0 else f'buf{-kind}'
                assert nn==n and nnz>=nx
                if (n,collar) in by:assert by[n,collar]==nx
                records.append({'N':n,'collar':collar,'admissible_head_profiles':nx,'nonzero_divisor_incidences':nnz,
                                'literal_count_crosscheck':(n,collar) in by,
                                'int64_plus_float64_entry_bytes':16*nnz,'target_label_queries':0})
    dump(ROOT/'receipts'/'selberg_universe_sizes.json',{'evidence_class':'CERTIFIED_FINITE','dimension_note':'The storage estimate applies to a conventional 64-bit sparse array. Ordered head-prime blocks and symbolic pointwise pricing avoid materializing that array.','rows':records})
if __name__=='__main__':main()
