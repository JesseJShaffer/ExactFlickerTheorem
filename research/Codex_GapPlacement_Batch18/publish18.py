"""Validate canonical payloads, run independent arithmetic checks, and publish the batch tables."""
from core18 import *
import csv
from collections import Counter
import gmpy2 as gp

def require(name, condition, checks):
    checks[name]=bool(condition)
    if not checks[name]:
        raise ArithmeticError(name)

def independent_census():
    """Compare the native divisor-column screen with direct Kronecker divisor sums."""
    hi=1003
    size=60
    h=np.array([1+d%19 for d in range(hi+1)],np.int32)
    def squarefree(a):
        return all(a%(j*j) for j in range(2,math.isqrt(a)+1))
    fund=np.array([d>=3 and (d%4==3 and squarefree(d) or d%4==0 and d//4%4 in (1,2) and squarefree(d//4)) for d in range(hi+1)],np.uint8)
    weights=np.array([[(37*j)%99,(23*j)%53] for j in range(1,size+1)],np.int64)
    thresholds=np.array([800,490],np.int64)
    flags=np.zeros(hi+1,np.uint8)
    ptr=ctypes.c_void_p;i=ctypes.c_int
    lib=kernel('b18_census')
    lib.init_masks.argtypes=[i];lib.init_masks.restype=None;lib.init_masks(size)
    native=lib.census_bin
    native.argtypes=[i,i,i,ptr,ptr,ptr,ptr,ptr,ctypes.c_int64];native.restype=None
    for lo in range(3,hi+1,37):
        native(lo,min(lo+36,hi),size,weights.ctypes.data,thresholds.ctypes.data,h.ctypes.data,fund.ctypes.data,flags.ctypes.data,13)
    direct=np.zeros_like(flags)
    for d0 in np.flatnonzero(fund):
        d=int(d0);w=6 if d==3 else 4 if d==4 else 2
        rr=[sum(gp.kronecker(-d,b) for b in range(1,n+1) if n%b==0) for n in range(1,size+1)]
        for k in range(2):
            if w*(13+sum(int(v)*int(c) for v,c in zip(weights[:,k],rr)))>=int(h[d])*int(thresholds[k]):
                direct[d]|=1<<k
    assert np.array_equal(flags,direct)
    hist=Counter(map(int,direct[fund>0]))
    assert len(hist)==4
    return dict(conductors=int(fund.sum()),N=size,flag_histogram=dict(hist))

def union_time(spans):
    elapsed=0;end=0
    for a,b in sorted(spans):
        elapsed+=max(0,b-max(a,end));end=max(end,b)
    return elapsed

def run():
    checks={};ck=lambda name,test:require(name,test,checks)
    spec=sha((D/'prospective_batch18_spec.json').read_bytes())
    ck('frozen_spec',spec==(D/'prospective_batch18_spec.sha256').read_text().split()[0])
    tracks={};spans={};rows=[]
    def emit(track,series,case,metric,val):
        rows.append([track,series,case,metric,val])
    eng={'t1':['t1.py'],'t2':['t2.py'],'t4':['t4.py','b18_caps.cpp','fibres18.py','b18_factors.cpp'],
         't3':['t3.py','screen18.py','b18_screen.cpp','boundary18.py','abel18.py','b18_abel.cpp','census18.py','b18_census.cpp','b18_point.cpp','propagation18.py','strength18.py','interval18.py','weil18.py','weil_function18.py']}
    for track in ('t3','t1','t2','t4'):
        paths=[track,'t3_strength','t3_propagation'] if track=='t3' else [track,'t4_fibres'] if track=='t4' else [track]
        parts={};cpu=0;spans[track]=[]
        for name in paths:
            first,replay=[read(D/f'{name}_{mode}.json') for mode in ('first','replay')]
            digest=sha((D/(name+'.json')).read_bytes())
            ck(name+'_both_receipts',first['sha256']==replay['sha256']==digest)
            if name==track:
                ck(name+'_recorded_sources',first['sources']==replay['sources'] and all(sha((R/p).read_bytes())==v for p,v in first['sources'].items()))
                ck(name+'_prospective_identity',first['spec']==replay['spec']==spec)
            for run in first,replay:
                cpu+=run['cpu'];spans[track].append((run['start'],run['end']))
            parts[name]=dict(sha256=digest,first_wall=first['wall'],replay_wall=replay['wall'],first_cpu=first['cpu'],replay_cpu=replay['cpu'])
        lines=sum(sum(bool(v.strip()) and not v.lstrip().startswith(('#','//')) for v in (D/f).read_text().splitlines()) for f in eng[track])
        tracks[track]=dict(sha256=parts[track]['sha256'],byte_identical=True,accepted_runs=parts,cpu=cpu,
                           active_wall=union_time(spans[track]),attributed_lines=lines,attributed_files=eng[track])
    sums={f:sum(t[f] for t in tracks.values()) for f in ('active_wall','cpu','attributed_lines')}
    summed_wall=union_time([p for group in spans.values() for p in group])
    for name,t in tracks.items():
        t['shares']={k:t[k]/v for k,v in sums.items()}
    ck('serialized_track_groups',abs(summed_wall-sums['active_wall'])<.01)
    ck('allocation',min(tracks['t3']['shares'].values())>=.65 and max(tracks['t4']['shares'][f] for f in ('cpu','active_wall'))<.15)
    t3=read(D/'t3.json');ss=t3['screen'];c=t3['census'];r=ss['records'];f=t3['weil']['frames'];u=t3['weil']['legacy']
    e=read(D/'t3_strength.json');p=read(D/'t3_propagation.json')
    ck('census_cardinality',ss['fundamental']==c['count']==sum(ss['desert_hist'].values())==3039632 and c['cap']==10**7)
    ck('census_refinements',c['flagged']==[len(c['details']),0] and len(set(z['D'] for z in c['details']))==6511 and all(0<z[k][0]<=z[k][1] for z in c['details'] for k in ('M0','M2')))
    direct=independent_census()
    ck('independent_Kronecker_divisor_columns',direct['conductors']>300)
    # Cross-check six refined endpoints with a separate positive-coefficient implementation.
    from boundary18 import endpoints
    from screen18 import character
    pts=sorted(c['details'],key=lambda z:z['M0'][0])
    sampled=[pts[j] for j in (0,1,25,100,len(pts)//2,len(pts)-1)]
    ps=primes(251).astype(np.int64)
    for z in sampled:
        d=z['D'];prime=int(ps[np.flatnonzero(character(-d,ps)!=-1)[0]])
        endpoint=endpoints(dict(D=d,h=z['h'],w=6 if d==3 else 4 if d==4 else 2,P=prime))
        for k,(a,b),unused in endpoint['endpoints'][:2]:
            l,u0=z['M'+str(k)];ck(f'direct_point_{d}_{k}',max(a,l)<=min(b,u0))
    ck('point_to_ray',p['at_cap'][0]>0 and p['counter'][1][1]<0 and p['grid_min']>0 and p['grid_cells']>5000)
    ck('champion_endpoint_and_abel_gates',len(r)==len(e)==70 and sum(z['D']>485347 for z in r)>=50 and all(z['boundary']['gate'] and z['abel']['combined']>0 for z in r) and [z['D'] for z in r]==[z['D'] for z in e])
    ck('collar_and_projectors',all(z['mass']['certified_from']<=5 and all(a['primitive_sums'][0]<=a['primitive_sums'][1] for a in z['full_mask_heads']) for z in e))
    for row,ext in zip(r,e):
        case=str(row['D'])
        for k,v,unit in row['boundary']['endpoints']:
            emit('T3','ordinary',case,'M'+str(k)+' interval / 1e9',str(v))
        for label,values in ext['continuous'].items():
            emit('T3','depth',case,label+' continuum',values[0]['k'])
            if len(values)>1:emit('T3','depth',case,label+' collar',values[1]['k'])
        emit('T3','depth',case,'direct collar',ext['mass']['certified_from'])
        emit('T3','Abel',case,'L(s)/s lower / 1e9',row['abel']['combined'])
    ck('legacy_same_span',len(u)==39 and all(x['full'][0]>0 and all(v[0]>0 for v in x['directions']) for x in u) and sum(z['H']==12252240 and z['C']==0 for z in u)==9)
    ck('multidimensional_forms',len(f)==2560 and len({(z['disc'],z['shape'],z['b'],z['M'],z['H']) for z in f})==len(f) and all(0<z['full']['lower']<=z['full']['upper'] for z in f))
    ck('zero_tail',sum(z['C']==0 for z in f)==2240)
    for z in u:
        emit('T3','legacy Weil',str([z[k] for k in ('disc','shape','dt','H')]),'full lower / 1e12',z['full'][0])
    for z in f:
        emit('T3','Weil',str([z[k] for k in ('disc','shape','b','M','H')]),'full lower / 1e12',z['full']['lower'])
    t=read(D/'t1.json')
    ck('switch_decomposition',all(sum(a['delta_by_stage'])-a['saving']==a['value']-z['anchors']['210']['value'] for z in t['charts'] for a in z['anchors'].values()))
    ck('terminal_pincer',all(v['width']==v['sum_gaps'] and v['before'][0]==v['m']-1 and v['at'][:2]==[v['m']]*2 and v['width']<=v['pincer_envelope'] for z in t['strips'] for v in z['records']))
    for z in t['charts']:
        for a,v in z['anchors'].items():emit('T1','whole shell',str([z['S'],a]),'DP cost',v['value'])
    for z in t['strips']:
        for v in z['records']:emit('T1','strip',str([z['S'],v['m']]),'onset',v['width'])
    t=read(D/'t2.json')
    ck('parent_gains',all(sum(a*b for a,b in v['gains'])==v['fine_floor']-v['coarse'] and v['min_parents']==0 and v['fine_floor']<=z['wins'] for z in t['refinement'] for v in z['refinements']))
    for z in t['refinement']:
        for v in z['refinements']:emit('T2','refinement',str([z['X'],z['alpha'],v['fine'],v['wide']]),'minimum parent fraction',v['fraction'])
    for z in t['gates']:
        for v in z['channels']:
            for m,period,s,v2,floor,actual in v['proper']:
                ck(f'gate_{z["q"]}_{v["D"]}_{m}',floor<=actual and m*period==v['D'] and 1<m<v['D'])
        for i,v in enumerate(z['portfolios']):
            ck(f'portfolio_{z["q"]}_{i}',v['total']==math.lcm(*v['periods']) and v['surplus']==v['floor']-v['loss'] and v['floor']<=v['exact_min'])
            emit('T2','portfolio',str([z['q'],v['periods']]),'surplus',v['surplus'])
    t=read(D/'t4.json')
    ck('shift_rows',len(t['rows'])==480 and len(t['old_sheets'])==96)
    for k,z in enumerate(t['rows']):
        n,l,u0,vv,nn,w=z['next_read']['OMC']
        A=z['next_read'];lad=A['clipped_ladder']
        ok=(vv==l-w and nn==n-l-u0+w and w==A['F']-A['SQ']-A['P2'] and A['modelB']==A['F']-2*A['SQ'] and lad[-1]==lad[0]-lad[1]-lad[2]+lad[3])
        ok &= sum(v for _,v in z['owners'])==z['B'] and all(z['d']%p for p,v in z['owners']) and z['H']-z['B']+z['R']+z['J']==z['new']==w
        for y,h,raw,cap,ratio0 in z['caps']:
            ok &= h==sum(v for p,v in z['owners'] if p<=y) and z['B']<=h+cap<=h+raw and Q(ratio0)==Q(h+cap,z['H'])
        ck('physical_shift_'+str(k),ok)
        emit('T4','shift',str([z['n'],z['A'],z['E'],z['d']]),'actual; predictive blocking',z['blocking']+'; '+z['caps'][-1][-1])
    physical=read(D/'t4_fibres.json')
    ck('uncompressed_tensor_carriers',len(physical['segments'])==49 and len(physical['windows'])==576 and all(sum(n for k,n in z['tensor'])==z['width']//2 and all(t>=f>0 for t,f in z['ticks']) for z in physical['windows']))
    for z in physical['windows']:
        emit('T4','tensor',str([z['segment'],z['E'],z['A']]),'physical threshold pulses',sum(a for a,b in z['ticks']))
    ck('bilateral_full_period',all(T-2*S+J==surv for _,rs in t['ladders'] for mod,T,S,J,surv,ratio0 in rs))
    for track,v in tracks.items():emit(track.upper(),'custody','first + replay','CPU seconds',round(v['cpu'],4))
    emit('T3','exhaustive','D <= 10000000','fundamental discriminants',c['count'])
    emit('T3','exhaustive','D <= 10000000','unresolved',0)
    with (D/'batch18_summary.csv').open('w',newline='') as out:
        writer=csv.writer(out);writer.writerow(['track','series','case','metric','value']);writer.writerows(rows)
    inputs={str((folder/file).relative_to(R)):sha((folder/file).read_bytes()) for folder,files in [
        (B14,['t1_prospective.json']),(B16,['t1.json','batch16_audit.json']),(B17,['batch17_audit.json','t1.json','t2.json','t3.json','t4.json'])] for file in files}
    sources={p.name:sha(p.read_bytes()) for p in sorted([*D.glob('*.py'),*D.glob('*.cpp')])}
    audit=dict(tracks=tracks,byte_identical=True,soundness_violations=sum(not v for v in checks.values()),failed_checks=[k for k,v in checks.items() if not v],check_count=len(checks),checks=checks,
        independent_divisor_check=direct,independent_endpoint_conductors=[z['D'] for z in sampled],source_manifest=sources,input_receipts=inputs,spec_sha256=spec,
        summary_sha256=sha((D/'batch18_summary.csv').read_bytes()),summary_rows=len(rows),accepted_cpu=sums['cpu'],active_wall_union=summed_wall,
        allocation_basis='accepted first/replay process CPU and track-wise union of wall intervals; engineering proxy counts attributed nonblank noncomment lines; common harness, publication, and development time excluded')
    (D/'batch18_audit.json').write_bytes(enc(audit))
    print('Passed',len(checks),'checks;',len(rows),'summary rows.',[(k,v['shares']) for k,v in tracks.items()])

if __name__=='__main__':run()

