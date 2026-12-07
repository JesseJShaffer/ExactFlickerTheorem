"""Independent held-out pricing, post-opening physical census and matched controls."""
import sys,json,hashlib,subprocess,gzip,tempfile,io
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter,defaultdict
from math import isqrt,gcd
import numpy as np
from w1_post.species import primes,locations,features,NAMES
ROOT=Path(__file__).resolve().parents[1]
RX=ROOT/'receipts'
def jt(p):return json.loads(p.read_bytes())
def save(p,v):p.write_text(json.dumps(v,sort_keys=True,separators=(',',':'))+'\n')
def rat(f):return str(f.numerator)+'/'+str(f.denominator)
def floor(f):return f.numerator//f.denominator
def ceil(f):return -floor(-f)
def logsmall(x):
    y=(x-1)/(x+1);v=y;s=Q(0);k=26
    for i in range(k):s+=v/(2*i+1);v*=y*y
    return 2*s,2*s+2*v/((2*k+1)*(1-y*y))
LN2=logsmall(Q(2)); SCALE=10**14
def log_bracket(x):
    k=x.numerator.bit_length()-x.denominator.bit_length()
    power=Q(2)**k
    if power>x:k-=1;power/=2
    r=x/power
    assert 1<=r<2
    a,b=logsmall(r)
    if k>=0:a,b=a+k*LN2[0],b+k*LN2[1]
    else:a,b=a+k*LN2[1],b+k*LN2[0]
    return floor(a*SCALE),ceil(b*SCALE)
def metrics(pairs):
    vals=[log_bracket(x/y) for x,y in pairs]
    ab=[(max(0,a,-b),max(abs(a),abs(b))) for a,b in vals]
    return {'n':len(vals),'MAE':[rat(Q(sum(t[i] for t in ab),SCALE*len(ab))) for i in (0,1)],
        'signed_min':[rat(Q(min(t[i] for t in vals),SCALE)) for i in (0,1)],
        'signed_max':[rat(Q(max(t[i] for t in vals),SCALE)) for i in (0,1)]}
def controls(target,exclude,primes_file,X):
    data=np.memmap(primes_file,dtype='<u8',mode='r')
    # The census extends beyond X, so its final in-domain left endpoint
    # has its true successor available even when that successor exceeds X.
    count=int(np.searchsorted(data,X,side='right'))
    assert count<len(data) and data[count-1]<=X<data[count]
    high_coverage=jt(primes_file.parent/'high_coverage.json')
    assert high_coverage['lo']<=X+1 and high_coverage['listed_missing']==[]
    assert hashlib.sha256((primes_file.parent/'high_controls.tsv').read_bytes()).hexdigest()==high_coverage['controls_sha256']
    candidates=defaultdict(list)
    for line in (primes_file.parent/'high_controls.tsv').read_text().splitlines():
        if not line.strip():continue
        w,p=map(int,line.split());assert p>X
        candidates[w].append(p)
    out={};coverage={}
    for p,g in target:
        lo=max(2,(p+1)//2);hi=2*p
        assert hi+g <= high_coverage['hi']
        arr=[]
        if lo<=X:
            a=int(np.searchsorted(data[:count],lo))
            b=min(count,int(np.searchsorted(data[:count],min(hi,X),side='right')))
            for ix in range(a,b,1<<19):
                end=min(ix+(1<<19),b);L=data[ix:end];U=data[ix+1:end+1]
                hits=L[(U-L)==g]
                arr.extend(int(h) for h in hits if int(h) not in exclude)
        if hi>X:
            span=high_coverage['targets'][str(g)]
            assert span[0]<=lo and hi<=span[1]
            arr.extend(x for x in candidates[g] if lo<=x<=hi and x not in exclude)
        arr=sorted(set(arr),key=lambda x:(abs(x-p),x))
        out[p]=arr[:10]
        coverage[p]=dict(scale_band=[lo,hi],certified_left_endpoint_search=[[lo,hi]],
                         searched_entire_scale_band=True,eligible_nonrecord_controls=len(arr),
                         found=len(out[p]))
    return out,coverage

def phases(w,g):
    from w1.phase import carrier
    unit,pre,rs=carrier(w)
    rv=[pre[r+g]-pre[r+1] for r in rs if unit[(r+g)%w]]
    return Q(rv.count(min(rv)),len(rv))

def main(prime_map,table):
    seal=ROOT/'FORECAST_COMMITMENTS.txt'
    for line in seal.read_text().splitlines():
        h,name=line.split();assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==h
    frozen=hashlib.sha256(seal.read_bytes()).hexdigest()
    f1={r['g']:r for r in jt(ROOT/'forecasts/F1.json')['rows']};f2={r['g']:r for r in jt(ROOT/'forecasts/F2.json')['rows']}
    f1[1]=dict(L_min_det=2,wheels=[])
    census=jt(RX/'census.json');first={int(g):int(p) for g,p in census['first'].items()};X=int(census['X'])
    es=jt(table)['events'];strict=[e for e in es if e['type']=='new']
    assert len(strict)==50 and len(es)==71
    for e in strict:
        p,g=e['left_prime'],e['prime_gap_step']
        if g in first:assert first[g]==p
        else:first[g]=p
    assert all(f1[g]['L_min_det']<=p for g,p in first.items())
    targets=sorted(((p,g) for g,p in first.items()))
    excluded={e['left_prime'] for e in es}|set(first.values())
    high_coverage=jt(prime_map.parent/'high_coverage.json')
    excluded.update(high_coverage.get('additional_record_starts',[]))
    excluded.update(int(r[0]) for r in high_coverage['other_record_ties'])
    bank=primes(isqrt(max(p+g for p,g in targets)*2)+360)
    repeat_targets=sorted((e['left_prime'],e['prime_gap_step']) for e in es if e['type']!='new')
    all_targets=targets+repeat_targets
    con,cov=controls(all_targets,excluded,prime_map,X)
    schedule={(p,g) for p,g in targets}|{(e['left_prime'],e['prime_gap_step']) for e in es}
    schedule|={(x,g) for p,g in all_targets for x in con[p]}
    ev_by_p={e['left_prime']:e for e in es};stats={};audits=Counter()
    with (RX/'w1_w2_physical_locations.jsonl.gz').open('wb') as raw:
        with gzip.GzipFile(filename='',mode='wb',fileobj=raw,mtime=0,compresslevel=6) as out:
            for p,g in sorted(schedule):
                rows=locations(p,g,bank);v=features(p,g,rows,bank);stats[p]=v
                for r in rows:
                    out.write((json.dumps([p,g,*r],separators=(',',':'))+'\n').encode())
                if p in ev_by_p:
                    e=ev_by_p[p]
                    assert len(rows)-2==e['odd_composite_slots']
                    for a,b in [('pure_P2','pure_P2'),('pure_P3_plus','pure_P3_plus'),('square_backbone','SQ_backbone_population'),('cube_sources','C_source_population'),('odd_squares','odd_perfect_squares'),('wheel210_energy_gain','wheel210_to_final_energy_gain')]:
                        assert v[a]==e[b],(p,a,v[a],e[b])
                    for stage in e['wheel_stages']:
                        sw=v['wheel_stages'][str(stage['wheel'])]
                        assert sw['open_slots']==stage['interior_candidates'] and sw['energy']==stage['energy']
                    assert v['lpf_histogram']=={int(q):n for q,n in e['LPF_histogram'].items()}
                    assert v['pseudo_model_A_counts'].get(1,0)==e['pseudo_A_rank1_count']
                    assert v['pseudo_model_B_counts'].get(1,0)==e['pseudo_B_rank1_count']
                    audits['events']+=1;audits['odd_interior']+=len(rows)-2;audits['endpoints']+=2
    assert audits['odd_interior']==6533
    record_rows=[]
    for e in strict:
        p,g=e['left_prime'],e['prime_gap_step'];v=stats[p];R=f1[g]
        cols={r['W']:r for r in R['wheels']}
        record_rows.append(dict(g=g,p_first=p,L_min_det=R['L_min_det'],
            **{'U_W'+str(w):cols[w]['U'] if g>1 else 0 for w in (6,30,210)},
            p_first_mod_30=p%30,p_first_mod_210=p%210,
            exact_species_counts_14=v['exact_species_counts_14'],pseudo_model_B_counts=v['pseudo_model_B_counts']))
    save(RX/'w1_records.json',dict(records_50=record_rows,record_verifications=dict(audits),
        status='Event coordinates and factors were recomputed from the complete square-cutoff source. The independent high_global_search receipt verifies global record chronology through the final listed left endpoint.',
        census_and_record_floors=[dict(g=g,p_first=p,L_min_det=f1[g]['L_min_det'],ratio=rat(Q(p,f1[g]['L_min_det'])),
          square_floor_and_lift=[[r['W'],r['square_only'],r['L_min_det']-r['square_only']] for r in f1[g]['wheels']]) for p,g in targets]))
    # Compare matched features against the entire local convex range; preserve ties
    # and every exact numerator so a different test can be applied independently.
    alignment=defaultdict(Counter);expected=defaultdict(Q);cohorts=[];repeat_cohorts=[];features_summary=defaultdict(Counter)
    def scalars(v):
        d={k:v[k] for k in ('pure_P2','pure_P3_plus','square_backbone','cube_sources','odd_squares','square_distance','wheel210_energy_gain')}
        d.update({'species/'+k:x for k,x in v['exact_species_counts_14'].items()})
        d['pseudo_B_rank1']=v['pseudo_model_B_counts'].get(1,0)
        if v['pockets']:
            _,side,x,y=v['pockets'][-1];d['pocket_index']=side
            d['pocket_fraction']=Q(x,y)
        return d
    for p,g in all_targets:
        is_repeat=p in ev_by_p and ev_by_p[p]['type']!='new'
        arows=[]
        for c in f1[g]['wheels']:
            w=c['W'];r=p%w;o=sum(gcd(p+i,w)==1 for i in range(1,g))
            gr='repeat' if is_repeat else ('record' if p in ev_by_p else 'other_first');admit=gcd(w,p)==gcd(w,p+g)==1
            if admit:
                score=alignment[str(w)+'/'+gr];score['n']+=1;score['left_unit_min']+=int(o==c['U']);score['admissible_min']+=int(o==c['min_endpoint_admissible'])
                expected[str(w)+'/'+gr]+=phases(w,g)
            arows.append([w,r,o,c['U'],c['min_endpoint_admissible'],int(admit)])
        cs=con[p];values=scalars(stats[p]);diff={}
        for k,x in values.items():
            vv=[scalars(stats[c])[k] for c in cs if k in scalars(stats[c])]
            if vv:
                d='below' if x<min(vv) else ('above' if x>max(vv) else 'inside')
                diff[k]=dict(position=d,mean_difference=rat(Q(x)-sum(map(Q,vv),Q(0))/len(vv)))
                if len(vv)==10 and not is_repeat:features_summary[k][d]+=1
        (repeat_cohorts if is_repeat else cohorts).append(dict(p=p,g=g,controls=cs,search=cov[p],alignment=arows,comparisons=diff))
    held=[(Q(f2[g]['p_hat']),p) for p,g in targets if g>154]
    strict_h=[(Q(f2[g]['p_hat']),p) for p,g in targets if g>154 and p in ev_by_p]
    save(RX/'w2_metrics.json',dict(seal=frozen,evidence_class='POST_OPENING_PHYSICAL',
        historical_comparator=jt(ROOT/'forecasts/F2.json')['historical_comparator'],
        signed_error='ln(p_hat/p_first)',log_unit_ticks=SCALE,pooled_holdout=metrics(held),
        strict_records_holdout=metrics(strict_h),each_holdout=[dict(p=p,g=g,log_ticks=log_bracket(Q(f2[g]['p_hat'])/p)) for p,g in targets if g>154],
        control_target_count=len(targets),complete_ten=sum(len(con[p])==10 for p,g in targets),
        controls_found=sum(len(con[p]) for p,g in targets),complete_band_shortages=sum(len(con[p])<10 and cov[p]['searched_entire_scale_band'] for p,g in targets),
        truncated_band_shortages=sum(len(con[p])<10 and not cov[p]['searched_entire_scale_band'] for p,g in targets),
        alignment=dict(alignment),uniform_admissible_phase_expected_matches={k:rat(v) for k,v in expected.items()},
        matched_comparisons_on_ten_controls=dict(features_summary),cohorts=cohorts,repeat_cohorts=repeat_cohorts,
        note='One control gap of width 1 cannot exist elsewhere. Other exact scale shortages are reported per width. Distinct matched signals refer to the measured cohorts only.'))
    save(RX/'w2_anatomy.json',dict(location_fields=['left','width','integer','factor_pairs','species','k_j0_l_shared_B','R_S_C','Asq_T','model_A_rank','model_B_rank','lpf','gpf','wave_slot_cofactor_rem'],
        scalar_definitions='nearest-square distance is from left prime to nearest prime square; pockets contain the actual left prime in half-open ranges; energy gain is sum 2*left_step*right_step along the increasing deletion order.',
        gap_features={str(p):v for p,v in stats.items()}))
    print('W1/W2: checked',len(targets),'first widths,',dict(audits),'; complete ten-control cohorts',sum(len(con[p])==10 for p,g in targets),flush=True)
if __name__=='__main__':main(Path(sys.argv[1]),Path(sys.argv[2]))
