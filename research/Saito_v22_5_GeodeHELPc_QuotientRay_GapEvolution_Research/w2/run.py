"""Rebuild the complete v22.5 tile grid and independently check the original receiver."""
import csv
from fractions import Fraction
from hashlib import sha256
from math import prod
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import symbolic

ROOT=Path(__file__).resolve().parents[1]
HORIZONS=[2**e for e in (20,24,26,28)]

def digest(p):return sha256(p.read_bytes()).hexdigest()
def seal_check():
    for name,h in [('FORECAST_COMMITMENTS.txt','b4d105ef290cf5491186e90f82c7f25a9e6ac77032a9e33a93278dc50748a8c4'),
                   ('FORECAST_SUPPLEMENT.txt','8394a07840c64aa7a39582b038b7d3c46dcdcb2e658f5e8d93a9a09fc2c6d56a')]:
        p=ROOT/name;assert digest(p)==h
        for line in p.read_text().splitlines():
            expected,rel=line.split('  ');assert digest(ROOT/rel)==expected
def build(src,out):
    subprocess.run(['g++','-std=c++17','-O3','-march=native',str(src),'-o',str(out)],check=True)
def save(p,d):
    p.write_text(json.dumps(d,sort_keys=True,separators=(',',':'))+'\n')

def parse_native(data):
    rows={}
    for line in data.splitlines():
        h,z,model,total,intervals,changed,*floors=map(int,line.split())
        assert len(floors)==800
        rows[h,z,model]=dict(total=total,intervals=intervals,changed=changed,floors=floors)
    assert len(rows)==60
    return rows

def original(path,h,z):
    text=subprocess.check_output([str(path),str(h),str(z),'64','32','1600'],text=True).splitlines()
    meta=next(csv.DictReader(text[:2]))
    rows={int(r['g']):int(r['floor']) for r in csv.DictReader(text[2:])}
    return meta,rows
def guard_profiles(h,z):
    ps=symbolic.primes(z);q=next(p for p in symbolic.primes(64) if p>z)
    def ranks(phase):
        head=[p for p in ps if phase%p]
        first=[q*prod(head[:j]) for j in range(1,len(head)+1)]
        return dict(minimum_owner_times_head_product_by_rank=first,
                    first_impossible_rank=next((j for j,v in enumerate(first,1) if v>h-1),None),
                    supported_rank_upper=sum(v<=h-1 for v in first))
    return dict(H=h,z=z,shell_N=symbolic.isqrt(h-1),shell_U=h-1,
                unmasked=ranks(1),anchored_210=ranks(210))
def execute():
    seal_check()
    with TemporaryDirectory() as td:
        d=Path(td);exe=d/'moments';build(Path(__file__).with_name('moments.cpp'),exe)
        data=subprocess.check_output([str(exe)],text=True);rows=parse_native(data)
        zpath=ROOT/'inputs/Saito_v21_5_Gap_Evolution_Research.zip'
        with ZipFile(zpath) as bundle:
            path=next(n for n in bundle.namelist() if n.endswith('/tiles/tile_bound.cpp'))
            parent=d/'control.cpp';parent.write_bytes(bundle.read(path))
        control=d/'control';build(parent,control)
        h0=1000000
        for z in symbolic.HEADS:
            summary,floors=original(control,h0,z)
            assert [floors[g] for g in range(2,1601,2)]==rows[h0,z,0]['floors']
            assert int(summary['certificate_intervals'])==rows[h0,z,0]['intervals']
        _,baseline=original(control,2**26,47)
        assert baseline[540]==67108325 and rows[h0,19,0]['floors'][56]==111317
    parityrows=[];records=[];guards=[]
    for h in HORIZONS:
        for z in symbolic.HEADS:
            modes=[rows[h,z,i] for i in range(3)];exact,raw4,raw6=modes
            for mode in modes[1:]:
                assert all(x<=y for x,y in zip(mode['floors'],exact['floors']))
            assert raw6['floors']==exact['floors']
            f=exact['floors'][269]
            parityrows.append(dict(H=h,z=z,exact_dt_floor_g540=f,geode_u6_dt_floor_g540=raw6['floors'][269],retention_pct=100))
            cc=dict(H=h,z=z,full_tiles=h//32-1,raw4_changed_width_floors=sum(x!=y for x,y in zip(raw4['floors'],exact['floors'])),
                    raw6_changed_width_floors=sum(x!=y for x,y in zip(raw6['floors'],exact['floors'])),models={})
            for name,mode in zip(['phase210_G1_G3_exact','unmasked_U4','unmasked_U6'],modes):
                cc['models'][name]=dict(tile_debit_sum=mode['total'],forcing_intervals=mode['intervals'],changed_tile_debits=mode['changed'],
                                    floor_g540=mode['floors'][269],floor_g1586=mode['floors'][792],
                                    all_even_first_incidence_floors=mode['floors'])
            records.append(cc);guards.append(guard_profiles(h,z))
    audit=symbolic.oracle();assert all(r['anchored_U6']==r['exact'] for r in audit['queries'])
    result=dict(evidence_class='POST_SEAL_EXACT_TILE_MOMENTS_AND_REFERENCE',floor_widths='g=2,4,...,1600',
        tile_rule='[32i,32i+64) within [0,H); eligible prime head endpoints retained; P(g) clipped at H-g+1',
        exact_reference='Every 32-slot debit compared to independent physical owner/cofactor enumeration. Independent parent floor engine matched five controls.',
        G5_phase_mask=210,integer_rounding='per q and per original complete physical tile, after mask extraction',
        rows=records,impossible_product_guards=guards,
        gap_guards={'GAP-GUARD-PRODUCT':'A head face with q times P exceeding H-1 has zero mass. Nonzero unrestricted full-period main terms must be cancelled by the residual interval. See first_impossible_rank by cell.',
                    'GAP-GUARD-TILE-OUTPUT':'Exact arbitrary-tile moment queries are sublinear in the height at fixed head, but enumerating all stride-32 tiles costs at least their linear output count.',
                    'GAP-GUARD-RAW-U6':'First excess at width-64 head z=19, height 223092870, rank-eight cofactor 9699690, q=23. Retention of the first-incidence floor is unchanged on the tested grid.'},
        baseline_ref_z47_h2p26_g540=baseline[540],original_control_g114=rows[h0,19,0]['floors'][56],
        original_full_floor_control_widths=3200,oracle=audit)
    parity=dict(p540_dt64_floor_ge=baseline[540],h1m_z19_cell64_stride32_g114_floor=rows[h0,19,0]['floors'][56],
                geode_u6_sublinear_dt_rows=parityrows,gap_guards=list(result['gap_guards']))
    (ROOT/'receipts').mkdir(exist_ok=True);save(ROOT/'receipts/w2.json',result);save(ROOT/'receipts/dt_parity_64.json',parity)
    print('W2 exact 16-cell grid, 12,800 equal raw-U6 width floors, 3,200 parent controls, 54 direct arbitrary-tile queries.')
if __name__=='__main__':execute()
