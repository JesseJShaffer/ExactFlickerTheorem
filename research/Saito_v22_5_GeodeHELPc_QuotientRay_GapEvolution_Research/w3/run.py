"""Replay the prospective four-corridor frontier and independently reprice every phase shortlist."""
import argparse,concurrent.futures,hashlib,json,os,struct,subprocess,tempfile
from pathlib import Path
from corridors import plan,DELTAS,K,primes
from geode import run as geodes
from certify import certify
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'receipts'/'w3.json'
CPU=ROOT/'w3'/'cpu_observation.json'
def sha(d):return hashlib.sha256(d).hexdigest()
def check_commit():
    for name in ('FORECAST_COMMITMENTS.txt','FORECAST_SUPPLEMENT.txt'):
        for line in (ROOT/name).read_text().splitlines():
            h,path=line.split();assert sha((ROOT/path).read_bytes())==h
    assert sha((ROOT/'FORECAST_COMMITMENTS.txt').read_bytes())=='b4d105ef290cf5491186e90f82c7f25a9e6ac77032a9e33a93278dc50748a8c4'
    assert sha((ROOT/'forecasts/F3_LIMBS.json').read_bytes())=='b8b6b613d1dd71293b6308ec5340acaec52458762fb0427183462cd3c57b9a61'
def save(path,value):path.write_text(json.dumps(value,indent=2,sort_keys=True)+'\n')
def one(pair):
    tmp,c,search,independent=pair
    d=c['delta'];run=tmp/str(d);raw=tmp/(str(d)+'.rows');cpu=tmp/(str(d)+'.cpu')
    run.write_text(' '.join(map(str,[K,d,c['L'],c['R'],c['locks'][-1][0],c['M'],c['r0']]+c['live_offsets']))+'\n')
    subprocess.run([search,run,raw,cpu],check=True)
    nativebits=(tmp/(str(d)+'.rows.accepted')).read_bytes();ref=tmp/(str(d)+'.audit')
    audit=subprocess.check_output([independent,run,ref],text=True).strip().split()
    assert ref.read_bytes()==nativebits
    rows=raw.read_text().splitlines()
    trials,kept,ksum,deep,nvoid,nfixed,nspill,trunc=map(int,rows[-1].split()[1:])
    assert rows[-1].startswith('S ') and [str(kept),str(ksum)]==audit and len(nativebits)==4*kept and K==trials
    prov=[]
    for line in rows[:-1]:
        tag,k,a,b,fixed=line.split();assert tag=='V'
        k,a,b,fixed=map(int,(k,a,b,fixed))
        x=c['M']*k+c['r0'];cert=certify(x+a,x+b)
        prov.append(dict(k=k,physical_center=x,spilled=not fixed,certificate=cert))
    ks=[x[0] for x in struct.iter_unpack('<I',nativebits)]
    assert len(ks)==kept and sum(ks)==ksum and all(x<y for x,y in zip(ks,ks[1:]))
    samples=[]
    bank=primes(8192)
    for kn in sorted(set(ks[:1]+ks[len(ks)//2:len(ks)//2+1]+ks[-1:])):
        X=kn*c['M']+c['r0'];arms=[]
        for off in c['live_offsets'][:8]:
            n=X+off
            q=next(q for q in bank if n%q==0);u,rem=divmod(n,q)
            assert q>c['locks'][-1][0] and q<=n//q and rem==0
            t,r=divmod(n,c['M']);assert q*u+rem==t*c['M']+r==n
            arms.append(dict(offset=off,n=n,source=q,t_wave=t,r_slot=r,u_cof=u,rem=rem))
        samples.append(dict(k=kn,arms=arms))
    return (dict(delta=d,trials=trials,k_range_inclusive=[1,K],M=c['M'],r0=c['r0'],L=c['L'],R=c['R'],physical_limbs=c['limbs'],
                 merit20_exp_floor=c['merit20_max_left'],max_admissible_k=c['max_admissible_k'],M_digits=len(str(c['M'])),
                 closed_odd_offsets=d//2-1-len(c['live_offsets']),uncovered_odd_offsets=len(c['live_offsets']),
                 eight_strip_offsets=c['live_offsets'][:8],strip_candidates=kept,accepted_k_sum=ksum,accepted_k_le32_sha256=sha(nativebits),
                 confirmed_full_accepted_k_stream_equality=True,cofactor_witnesses=samples,
                 discovery_calls_remaining_interior=deep,provisional_full_voids=nvoid,fixed_wall_endpoint_calls=nfixed,
                 spill_endpoint_calls=nspill,truncated_walks=trunc,certified_frontier_hits=prov,tile_certificates=geodes(c)),
            list(map(int,cpu.read_text().split())))
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=3);ap.add_argument('--record-original-cpu',action='store_true')
    args=ap.parse_args();assert 1<=args.jobs<=3
    check_commit()
    rows=json.loads((ROOT/'forecasts/F3_LIMBS.json').read_bytes())['corridors']
    plans=[]
    for old in rows:
        c=plan(old['delta'])
        for k in ('delta','r0','M','L','R','max_admissible_k'):assert old[k]==c[k]
        assert old['physical_limb_count']==c['limbs'] and old['interior_uncovered_offsets']==sorted(c['live_offsets'])
        plans.append(c)
    assert [c['delta'] for c in plans]==list(DELTAS)
    with tempfile.TemporaryDirectory() as t:
        t=Path(t);exe=t/'search';aud=t/'audit'
        avx=any(' avx2 ' in l for l in Path('/proc/cpuinfo').read_text().splitlines())
        for out,cpp,extra in [(exe,'search.cpp',['-mavx2'] if avx else []),(aud,'audit.cpp',[])]:
            subprocess.run(['g++','-O3','-std=c++17',*extra,str(ROOT/'w3'/cpp),'-lgmpxx','-lgmp','-o',out],check=True)
        assert subprocess.check_output([exe,'--controls'],text=True).strip()=='fixed 1 spill 1 control gap 14'
        with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
            out=list(pool.map(one,[(t,c,exe,aud) for c in plans]))
        imported=json.loads((ROOT/'w3/partial_spill_control.json').read_text())
        verified=imported['cert'];p,q=verified['p'],verified['q']
        from certify import verify
        verify(verified)
        center=(p+q)//2;rad=(q-p)//2
        partial=subprocess.check_output([exe,'--partial-control'],input=' '.join(map(str,[center,rad-2,rad-2])),text=True).split()
        assert list(map(int,partial))==[0,-rad,rad]
    control=certify(113,127)
    result=dict(evidence_class='SEALED_DESIGN_THEN_FILTERED_FRONTIER_SEARCH',corridors=[x[0] for x in out],
        proper_source_bank='CRT sources to wheel head, dynamic proper factors to 8192. Dynamic non-strike has no prime interpretation. Discovery uses GMP preliminary tests; a published gap requires recursive order and interior witnesses.',
        square_cutoff='Every factor admitted as a proper divisor is <= isqrt(physical address). No finite screening limit certifies a prime.',
        geode_tile_window='First, middle and last 256 k of each corridor; ranks on intended left/right physical walls for prime sources <=8192. Lower bounds concern paired finite-bank-clear slots.',
        partial_strip_control=dict(k=imported['k'],nominal_delta=imported['nominal_delta'],
              true_gap_width=q-p,fixed_policy_eligible=False,spill_policy_eligible=True,
              offsets=imported['production_ray_coordinates'],full_certificate='w3/partial_spill_control.json',
              selection='post-opening short subinterval on the physical 2502 ray selected for feasible complete factorization, excluded from frontier yields'),
        independent_positive_control=dict(center=120,fixed_walls=[113,127],spill_walls=[115,125],actual_spill=[113,127],verified_gap=control),
        CPU_policy='Both policies pay the common physical L2 strip plus remaining-interior search cost. The variable cost is endpoint walking. When no void reaches either policy, no relative performance ranking follows.')
    OUT.parent.mkdir(exist_ok=True);save(OUT,result)
    if args.record_original_cpu:
        assert not CPU.exists()
        save(CPU,dict(time_unit='process_cpu_nanoseconds',clock='CLOCK_PROCESS_CPUTIME_ID',avx2=avx,cores=args.jobs,
                      includes='primary C++ scanner only; excludes compilation, verifier, and artifact writing external to scanner',
                      columns=['delta','common','fixed_extra','spill_extra'],rows=[[r['delta'],*timing] for r,timing in out]))
    timings=json.loads(CPU.read_bytes())
    gates=[]
    for (r,_),t in zip(out,timings['rows']):
        assert r['delta']==t[0]
        from fractions import Fraction
        speed=Fraction(10**9*r['trials'],sum(t[1:]))
        gates.append(dict(delta=r['delta'],L=r['L'],R=r['R'],walls_odd_coprime=True,
              M_digits=r['M_digits'],M_bits=r['M'].bit_length(),max_addr_limbs=r['physical_limbs'],
              max_admissible_k_merit20=r['max_admissible_k'],trials_swept=r['trials'],
              trials_per_sec=f'{speed.numerator}/{speed.denominator}',top_certified_gap=None))
    save(ROOT/'receipts/merit20_feasible_gate.json',dict(corridors=gates))
    print('W3: {} trials; {} deeper evaluations; {} provisional full voids.'.format(sum(r['trials'] for r,t in out),sum(r['strip_candidates'] for r,t in out),sum(r['provisional_full_voids'] for r,t in out)))
if __name__=='__main__':main()
