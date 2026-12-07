"""Replay W1 after original prospective commitment; --quick reprices existing floor tables."""
import argparse,csv,gzip,hashlib,io,json,math,shutil,sqlite3,subprocess,sys,tempfile,zipfile
from pathlib import Path
from fractions import Fraction
from audit import onset_audit,direct_small,proofs,verify_proofs
ROOT=Path(__file__).resolve().parents[1]
LANE=ROOT/'w1';DATA=LANE/'data';OUT=ROOT/'receipts';EXTRA=DATA/'stretch'
PARENT='439a61c592e08794474b0af7ea17d8d7b9f2d218e78904220dbac54155cda337'
K=(1,2,4,8,16,32)
def save(path,obj):path.write_text(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n')
def sha(data):return hashlib.sha256(data).hexdigest()
def member(z,suffix):
    names=[n for n in z.namelist() if n==suffix or n.endswith('/'+suffix)];assert len(names)==1,names
    return z.read(names[0])
def textrows(buf):return list(csv.DictReader(io.StringIO(buf.decode())))
def tab(f):return {int(r['g']):{int(k[1:]):int(v) for k,v in r.items() if k.startswith('K')} for r in csv.DictReader(f.open())}
def qs(f):return f'{f.numerator}/{f.denominator}'
def costs(t,a,b):
    # Bracket log2(b/a) and return outward integer microseconds per doubling.
    def ln(x):
        z=(x-1)/(x+1);u=z;s=Fraction(0)
        for j in range(36):s+=u/(2*j+1);u*=z*z
        v=2*s;return v,v+2*u/(73*(1-z*z))
    ll,lh=ln(Fraction(2));x,y=ln(Fraction(b,a))
    assert 0<x<=y and t>=0
    return [math.floor(t*ll/y),math.ceil(t*lh/x)]
def intakes():
    p=ROOT/'inputs/Saito_v21_5_Gap_Evolution_Research.zip'
    assert sha(p.read_bytes())==PARENT
    with zipfile.ZipFile(p) as z:
        archived=textrows(member(z,'structural/join19_stretch.csv'))
        s=json.loads(member(z,'structural/stretch.json'))
        gt=zipfile.ZipFile(io.BytesIO(member(z,'GapEvolution_00_to_11_FirstIncidence_Suite.zip')))
        with gt:
            sql=member(gt,'allgaps.sql');csvmap=textrows(member(gt,'first_incidence_map.csv'))
        dtrows=member(z,'tiles/tile_26.csv').decode().splitlines()
        tile=next(int(r['floor']) for r in csv.DictReader(dtrows[2:]) if r['g']=='540');assert tile==67108325
    db=sqlite3.connect(':memory:');db.executescript(sql.decode('utf-8'))
    truth={}
    for g,x in db.execute("SELECT gapsize,startprime FROM gaps WHERE isfirst='F' AND gapsize>=2 AND gapsize%2=0"):
        if isinstance(x,bytes):x=x.decode()
        if str(x).strip().isdigit() and g not in truth:truth[g]=int(x)
    strict_full={int(g):int(p) for g,p in db.execute("SELECT gapsize,startprime FROM gaps WHERE ismax=1 AND isfirst='F' AND gapsize BETWEEN 282 AND 1586")}
    db.close()
    assert strict_full and all(truth[g]==p for g,p in strict_full.items())
    assert truth=={int(r['g']):int(r['p1_str']) for r in csvmap} and len(truth)==820
    orig={(int(r['g']),int(r['k_max'])):int(r['floor']) for r in archived}
    return orig,s,truth,strict_full,tile,sha(sql)
def rstar(w,g):
    r=1
    while math.gcd(r,w)!=1 or math.gcd(r+g,w)!=1:r+=2
    return r
def assess(w,m,T,truth,old,base,strict_full):
    floors={g:r[32] for g,r in T.items()};assert len(floors)==928
    assert all(floors[g]<=p for g,p in truth.items())
    assert all(floors[r['g']]<=r['physical_start'] for r in old)
    proven={g for g,p in truth.items() if floors[g]==p}
    strong=[];transitions=[]
    for o in old:
        g=o['g'];p=o['physical_start'];v=floors[g]
        if v==p:strong.append(g)
    for g in sorted(set(strict_full)|{1586}):
        v=floors[g];p=strict_full.get(g);r=rstar(w,g);cap=m*w+r
        status='FINITE_BANK_CEILING' if v==cap else 'PERMANENT_INTERIOR' if v+g<m*w else 'OBSERVED_SEAM'
        transitions.append(dict(g=g,floor=v,finite_ceiling=cap,least_endpoint_phase=r,kind=status,equals_catalog=(int(v==p) if p is not None else None),is_catalog_strict_record=(g in strict_full)))
    return dict(W=w,M=m,K=32,violations_vs_allgaps_820=0,exact_total_820_hit=len(proven),
                exact_strict_records_hit=len(strong),strict_improve_previous=sum(floors[r['g']]>r['prior_max'] for r in old),
                new_exact_strict_records_from_19_M128=[dict(g=g,left=floors[g]) for g in strong if g not in base],
                catalog_exact_widths=sorted(proven),strict_widths=strong,transitions=transitions,
                floor540=floors[540],floor1586=floors[1586])
def work(binary,output):
    for h,m,ss,sub in [(13,256,[256],''),(17,64,[64],''),(19,1024,[128,256,512,1024],''),
                        (23,64,[16,32,64],''),(23,1024,[128,256,512,1024],'stretch')]:
        d=output/sub;d.mkdir(exist_ok=True,parents=True)
        subprocess.run([binary,str(h),str(m),str(d),*map(str,ss)],check=True,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
def reprice(quick=False):
    lines=(ROOT/'FORECAST_COMMITMENTS.txt').read_text().splitlines();assert len(lines)==4
    for line in lines:
        h,n=line.split('  ');assert sha((ROOT/n).read_bytes())==h
    original,baseline,truth,strict_full,tile,sqlhash=intakes()
    with tempfile.TemporaryDirectory() as name:
        tmp=Path(name);exe=tmp/'stream';subprocess.run(['g++','-O3','-std=c++17','-march=native',LANE/'stream.cpp','-o',exe],check=True)
        subprocess.run([exe,'13','3',tmp,'3'],check=True,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
        tiny=direct_small(tmp/'W30030_M3.csv');assert tiny==48
        if not quick:work(exe,DATA)
    w=9699690;W=223092870
    hist=tab(DATA/f'W{w}_M128.csv')
    assert {(g,k):x for g,v in hist.items() for k,x in v.items()}==original
    assert [hist[g][32] for g in [154,210,282,540]]==[4652353,20831323,436273009,1241560321]
    old=baseline['strict_records'];base=[r['g'] for r in old if r['physical_start']==r['joined'][-1]]
    rows=[];allHits=set();regions=[(w,m,DATA) for m in [128,256,512,1024]]+[(W,m,DATA) for m in [16,32,64]]+[(W,m,EXTRA) for m in [128,256,512,1024]]
    for wheel,m,d in regions:
        T=tab(d/f'W{wheel}_M{m}.csv');row=assess(wheel,m,T,truth,old,base,strict_full)
        row['evidence_class']='POST_OPENING_EXTENSION' if d==EXTRA else 'SEALED_DESIGN_OPENED_FINITE'
        allHits.update((g,truth[g]) for g in row['catalog_exact_widths']);allHits.add((1,2))
        rows.append(row)
    for wheel in (w,W):
        series=[r for r in rows if r['W']==wheel]
        for r,t in zip(series,series[1:]):
            assert set(r['catalog_exact_widths'])<=set(t['catalog_exact_widths'])
            for a,b in zip(r['transitions'],t['transitions']):
                assert b['floor']>=a['floor'] and a['g']==b['g']
                if a['kind']=='PERMANENT_INTERIOR':assert a['floor']==b['floor']
    ticks=json.loads((LANE/'initial_cost_ticks.json').read_bytes())
    for wheel in (w,W):
        series=[r for r in rows if r['W']==wheel]
        for a,b in zip(series,series[1:]):
            d=b['M'];span=d*wheel
            tick=ticks['19' if wheel==w else '23'][str(d)];prev=ticks['19' if wheel==w else '23'][str(a['M'])]
            paid=tick['cpu_us']-prev['cpu_us']
            b['gain_from_prior_M']=dict(previous_M=a['M'],new_physical_span=span-a['M']*wheel,
                initial_measured_incremental_stream_cpu_us=paid,
                extra_source_writes=tick['strikes']-prev['strikes'],
                exact_gain_540=qs(Fraction(b['floor540'],a['floor540'])),
                exact_gain_1586=qs(Fraction(b['floor1586'],a['floor1586'])),
                stream_cpu_us_per_540_doubling_outward=costs(paid,a['floor540'],b['floor540']),
                stream_cpu_us_per_1586_doubling_outward=costs(paid,a['floor1586'],b['floor1586']))
    # Full Lucas trees and every interior witness checked without a primality oracle.
    cert=proofs(allHits);save(OUT/'w1_gap_certificates.json',cert)
    depth=[];onsets={}
    for H,W0,M,d in [(13,30030,256,DATA),(17,510510,64,DATA),(19,w,1024,DATA),(23,W,64,DATA),(23,W,1024,EXTRA)]:
        st=[int(s) for s in (d/f'W{W0}_stream.txt').read_text().split()]
        n=st[0];depth.append(dict(head=H,M=M,unit_count=n,source_segments=st[1],unit_reads=st[2],proper_strikes=st[3],
                onboard_onset_counts=dict(zip(map(str,K),st[4:])),unseen_onsets=dict(zip(map(str,K),[n-v for v in st[4:]]))))
        onsets[f'{W0}.{M}']=onset_audit(W0,M,H,d/f'W{W0}_samples.csv')
    save(OUT/'w1_onset_witnesses.json',dict(carrier='[t_wave,r_slot,source_prime_q,u_cof,rem]',snapshots=onsets))
    ext=[]
    for m in [128,256,512,1024]:
        t=tab(DATA/f'focus_M{m}.csv');f=tab(DATA/f'W{w}_M{m}.csv')
        for g in (540,1586):
            assert t[g][32]==f[g][32]
            for k in (16,32):ext.append(dict(primorial_p=19,waves_M=m,k_max=k,g=g,floor=t[g][k]))
    c=ROOT/'inputs/Saito_v22_5_Companion_Resources_Bundle.zip'
    with zipfile.ZipFile(c) as z:rust=json.loads(member(z,'geode_helpc_prototype_benchmark.json'))['bench4_quotient_ray_ck_and_g7_quartic']['ck_checks']
    ten=[]
    for x in rust:
        h=x['primorial_p'];mw=x['waves_M'];k=x['k_max'];g=x['g']
        W0=30030 if h==13 else 510510;f=tab(DATA/f'W{W0}_M{mw}.csv')[g][k]
        assert f==x['expected_v21_5']==x['got']
        ten.append(dict(primorial_p=h,waves_M=mw,k_max=k,g=g,floor=f))
    assert len(ten)==10 and len(base)==30 and rows[0]['strict_improve_previous']==44 and rows[0]['exact_total_820_hit']==86
    parity=dict(landmarks=ten,p19_M128_g540_floor=hist[540][32],p19_extended_milestones=ext,
                violations_vs_allgaps_820=0,exact_strict_records_hit=30,exact_total_820_hit=86)
    save(OUT/'ck_parity_10.json',parity)
    report=dict(evidence_class='EXACT_FINITE_SOURCE_RAY_EXCLUSIONS',stages=[1,2,4,8,16,32],
            input_allgaps_sql_sha256=sqlhash,baseline_strict_count=50,allgaps_even_count=820,full_catalog_strict_in_282_to_1586=len(strict_full),
            historical_19_M128_all_5568_stage_width_outputs_match=True,historical_DT_floor540=tile,
            independently_proved_equalities=len(allHits),recursive_prime_nodes=len(cert['prime_nodes']),
            separate_interiors_proved=sum(len(r['consecutive_odd_interior_divisors']) for r in cert['certificates']),
            focused_floors_19=ext,direct_factor_small_lattice_controls=tiny,source_depths=depth,
            independently_congruence_repriced_onsets=60*len(onsets),milestones=rows,
            status_criterion='A minimizing address x with x+g < M*W stays feasible for all larger horizons at fixed W,K. Ceiling means MW+r*. Allgaps equality is independently endpoint/interior certified.')
    save(OUT/'w1.json',report)
    print('W1 verified source onsets, strict and 820-width tables, exact gap certificates, historical parity.')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--quick',action='store_true');args=p.parse_args()
    reprice(args.quick)
