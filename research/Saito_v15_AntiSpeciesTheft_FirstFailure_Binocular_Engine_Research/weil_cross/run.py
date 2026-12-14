"""Regenerate the six-conductor crossovers, strip certificates, and machine-readable grids."""
import argparse,csv,io,json,subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
from arithmetic import source_rows,table_text
from spectral import DGRID,CGRID,build_row,RAY,S
from strip import chart

HERE=Path(__file__).resolve().parent

def run(write):
    def put(name,data):
        p=HERE/name
        if write:p.write_bytes(data)
        else:assert p.read_bytes()==data,name
    def grid(d,rows):
        output=io.StringIO(newline='')
        w=csv.writer(output,lineterminator='\n');w.writerow(['sigma_minus_half_times_40','t_times_20','transform_low_times_2pow55','transform_high_times_2pow55'])
        w.writerows(rows);put(f'strip_grid_{d}.csv',output.getvalue().encode())
    def encode(v):return (json.dumps(v,sort_keys=True,separators=(',',':'))+'\n').encode()
    table=table_text();rows=[]
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/'power_bank'
        subprocess.run(['c++','-O3','-std=c++17',str(HERE/'power_bank.cpp'),'-o',str(exe)],check=True)
        for d in DGRID:
            bank,audit=source_rows(exe,d,table)
            rows.append(build_row(d,bank,audit))
    legacy=[[r['D'],r['bank_sha256'],r['W'],r['gram'],
             [[t['c'],t['minimum']] for t in r['charged'] if t['c'] in ('1/8','1/4','1/2','1')]]
            for r in rows if r['D'] in (1007,1451)]
    reference=sha256(encode(legacy)).hexdigest()
    assert reference=='69d7ef13bafdbd3554d3a5753038b082dc16e6a3f57e76477c2f9a29a13c08fb'
    first={}
    for j,c in enumerate(CGRID):
        first[str(c)]=next((r['D'] for r in rows if r['charged'][j]['minimum'][1]<0),None)
    for r in rows:assert r['uncharged_lower']['minimum'][0]>0 and r['uncharged_upper']['minimum'][0]>0
    ds=[r for r in rows if r['D'] in (1451,1723)]
    pick0=next(t for t in ds[0]['charged'] if t['c']=='1/2')
    pick1=min(ds[1]['charged'],key=lambda r:r['minimum'][1])
    assert all(pick1 is c or pick1['minimum'][1]<c['minimum'][0] for c in ds[1]['charged'])
    strips=[chart(r,t,grid) for r,t in zip(ds,[pick0,pick1])]
    result={'evidence_class':'CERTIFIED_FINITE','matrix_and_price_denominator':S,'spectral_denominator':RAY,
            'v14_shared_banks_lags_and_eight_tests_sha256':reference,'sector_order':['reversal_symmetric','reversal_antisymmetric'],'D_first_on_ladder':first,
            'rows':rows,'strips':strips}
    put('receipt.json',encode(result))

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args();run(args.write)
