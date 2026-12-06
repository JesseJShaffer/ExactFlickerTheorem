"""Exact physical-shell moments, original grid slivers and directed main prices."""
from math import comb, isqrt
from pathlib import Path
import json
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SCALE = 1 << 80
TAG = 'complete_census'

def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def coefficients(d):
    t = d * (d + 1) // 2
    return [t * (-1) ** k for k in range(d - 1)] + [(-1) ** (d - 1) * (t - 1), (-1) ** d * d * (d - 1) // 2]

def apply(a, b):
    return sum(x * y for x, y in zip(a, b))

def combine(rows):
    return [sum(values) for values in zip(*rows)]

def summarize(q, owners=None):
    m = [sum(value * choose(r, k) for r, value in enumerate(q)) for k in range(8)]
    geodes = []
    for d in (3, 4, 5, 6, 7):
        t = d * (d + 1) // 2
        value = apply(coefficients(d), m)
        defect = sum(choose(r - 1, d - 2) * (r - d) * (r - d - 1) // 2 * q[r] for r in range(1, len(q)))
        assert value == t * q[0] + (-1) ** d * defect
        enclosure = -(-value // t) if d % 2 else value // t
        assert enclosure <= q[0] if d % 2 else q[0] <= enclosure
        geodes.append(dict(evidence_class=TAG, d=d, denominator=t, numerator=value,
                           integer_enclosure=enclosure, exact_rank_defect=defect))
    b1 = 3*m[1]-6*m[2]+9*m[3]-12*m[4]+14*m[5]-12*m[6]
    b2 = m[2]-3*m[3]+6*m[4]-10*m[5]
    assert b1 <= 3*q[1] and b2 <= q[2]
    coupled = apply(coefficients(3), m) + b2
    assert coupled <= 6*q[0]
    out = dict(evidence_class=TAG, Q=q, M=m, K=q[0], geodes=geodes,
               Q1_cutter_numerator_over_3=b1, Q2_cutter_numerator=b2,
               cubic_plus_Q2_cutter_numerator_over_6=coupled,
               cubic_plus_Q2_cutter_integer_lower=-(-coupled//6))
    if owners is not None:
        assert len(owners) == 3 and sum(owners) == m[1]
        out['first_owner_split'] = owners
    return out

def price_interval(value, length, phi, wheel, elo, ehi, chiral=False):
    den = wheel * SCALE * (2 if chiral else 1)
    main = [[length*phi*a, length*phi*b] for a,b in zip(elo,ehi)]
    error = [[observed*den-b, observed*den-a] for observed,(a,b) in zip(value['M'],main)]
    geodes=[]
    for d in (3,4,5,6,7):
        cs=coefficients(d)
        ml=sum(c*main[k][0 if c>=0 else 1] for k,c in enumerate(cs))
        mh=sum(c*main[k][1 if c>=0 else 0] for k,c in enumerate(cs))
        actual=apply(cs,value['M'])
        el,eh=actual*den-mh,actual*den-ml
        geodes.append(dict(evidence_class=TAG,d=d,main_numerators=[ml,mh],
                            error_numerators=[el,eh],actual_numerator=actual,
                            main_positive=ml>0,absolute_error_below_main=max(abs(el),abs(eh))<ml))
    return dict(evidence_class=TAG,kind='canonical_CRT_density_main',
                denominator=den,physical_interval_length=length,
                main_moment_numerators=main,error_moment_numerators=error,geodes=geodes)

def distinct_cap(head,endpoint):
    factors=[];product=1;p=head+1
    while product<=endpoint:
        if all(p%q for q in range(2,isqrt(p)+1)):
            factors.append(p);product*=p
        p+=1
    return len(factors)-1,factors,product

def add_multi_face(row,d):
    h=3;m=row['M'];q=row['Q']
    assert d>h and all(v==0 for v in q[d+1:]) and d-h<len(m)
    coefficients=[(-1)**k*(choose(d-k,h+1)+k*choose(d-k,h)) for k in range(d-h+1)]
    ordinary=apply(coefficients,m)
    faces=[(r-1)*choose(d-r,h+1-r)*q[r] for r in range(2,h+2)]
    den=choose(d,h+1)
    assert ordinary+sum(faces)==den*q[0]
    row['multi_face']=dict(evidence_class=TAG,rank_cap=d,face_depth=h,denominator=den,
                          ordinary_numerator=ordinary,positive_face_numerators=faces,
                          exact_total=ordinary+sum(faces),scope='exact measured faces; separate uniform face suppliers required')

def build():
    with tempfile.TemporaryDirectory() as temp:
        exe=Path(temp)/'shell'
        subprocess.run(['c++','-O3','-std=c++17','-Wall','-Wextra','-Werror',str(HERE/'shell.cpp'),'-o',str(exe)],check=True)
        raw=subprocess.check_output([str(exe)],text=True)
    cases=[]
    for group in raw.split('END\n'):
        if not group.strip():continue
        lines=group.splitlines();n,w,head,phi,lo,hi,a,b,carrier_count,source_count,moving=map(int,lines[0].split()[1:])
        assert isqrt(hi-1)<=n and carrier_count>0
        assert bool(moving)==(n*n>w**3)
        prices=[];cells=[];tiles=[]
        for line in lines[1:]:
            kind,*values=line.split();values=list(map(int,values))
            if kind=='PRICE':prices.append(values)
            elif kind=='CELL':
                half,part,chi,*data=values
                q,owners=data[:17],data[17:]
                cells.append((half,part,chi,q,owners))
            elif kind=='TILE':
                t,left,right,*data=values
                assert len(data)==68 and left<right
                assert left==max(lo,t*w) and right==min(hi,(t+1)*w)
                tiles.append([t,left,right,*data])
            else:raise AssertionError(kind)
        assert len(prices)==8 and [x[0] for x in prices]==list(range(8))
        elo=[x[1] for x in prices];ehi=[x[2] for x in prices]
        q=combine([c[3] for c in cells]);owners=combine([c[4] for c in cells])
        whole=summarize(q,owners)
        assert sum(q)==carrier_count
        whole['main_error']=price_interval(whole,2*n,phi,w,elo,ehi)
        seam=n*n+n
        strata=[]
        for half,part,chi,qc,oc in cells:
            hleft,hright=(lo,seam+1) if half==0 else (seam+1,hi)
            pleft,pright=((lo,a),(a,b),(b,hi))[part]
            left=max(hleft,pleft);right=max(left,min(hright,pright))
            item=summarize(qc,oc)
            item.update(half=half,part=('left_sliver','complete_tiles','right_sliver')[part],chiral_mod4=(1,3)[chi],
                        physical_interval=[left,right])
            item['main_error']=price_interval(item,right-left,phi,w,elo,ehi,True)
            strata.append(item)
        halves=[]
        for half in (0,1):
            rows=[c for c in cells if c[0]==half]
            item=summarize(combine([c[3] for c in rows]),combine([c[4] for c in rows]))
            item.update(half=half,physical_interval=[lo,seam+1] if half==0 else [seam+1,hi])
            item['main_error']=price_interval(item,n,phi,w,elo,ehi)
            halves.append(item)
        measured_parts=[]
        for part in range(3):
            rows=[c for c in cells if c[1]==part]
            item=summarize(combine([c[3] for c in rows]),combine([c[4] for c in rows]))
            left,right=((lo,a),(a,b),(b,hi))[part]
            item.update(part=('left_sliver','complete_tiles','right_sliver')[part],physical_interval=[left,right])
            item['main_error']=price_interval(item,right-left,phi,w,elo,ehi)
            measured_parts.append(item)
        assert whole['M']==combine([p['M'] for p in measured_parts])==combine([h['M'] for h in halves])
        tile_sum=[0]*17
        for row in tiles:
            for cell in range(4):
                tile_sum=[x+y for x,y in zip(tile_sum,row[3+17*cell:3+17*(cell+1)])]
        assert tile_sum==whole['Q']
        cap,cap_factors,cap_product=distinct_cap(head,hi-1)
        for row in [whole,*halves,*strata,*measured_parts]:add_multi_face(row,cap)
        geometric_full=sum(left==t*w and right==(t+1)*w for t,left,right,*_ in tiles)
        assert geometric_full==(b-a)//w
        cases.append(dict(evidence_class=TAG,N=n,W=w,head_prime=head,phi_W=phi,
                          coordinate_axis='physical_m',max_target=hi-1,prime_bank_max=n,
                          carrier_count=carrier_count,source_count=source_count,
                          physical_interval=[lo,hi],pronic_seam=seam,
                          moving_tail_populated=bool(moving),horizon_integer_comparison=[n*n,w**3],
                          aligned_complete_tile_interval=[a,b],aligned_complete_tile_count=(b-a)//w,
                          original_phase_sliver_lengths=[a-lo,hi-b],
                          reciprocal_source_price_scale=SCALE,reciprocal_source_sums_bounds=list(zip(elo,ehi)),
                          distinct_rank_cap=cap,first_forbidden_distinct_source_factors=cap_factors,
                          first_forbidden_distinct_source_product=cap_product,
                          whole=whole,halves=halves,pronic_chiral_parts=strata,measured_physical_parts=measured_parts,
                          physical_tile_schema=['tile_index','physical_m_start_inclusive','physical_m_end_exclusive',
                                                'Q0_to_Q16_lower_Wplus','Q0_to_Q16_lower_Wminus',
                                                'Q0_to_Q16_upper_Wplus','Q0_to_Q16_upper_Wminus'],
                          physical_tiles=tiles))
    assert len(cases)==16
    for n in (1000000,1000001,6000000,6000001):assert len({c['whole']['K'] for c in cases if c['N']==n})==1
    assert next(c for c in cases if c['N']==1000000 and c['W']==30030)['whole']['K']==72413
    return dict(evidence_class=TAG,scope='all_16_requested_physical_square_shell_head_pairs',
                exact_moment_decomposition='M_k=canonical_CRT_density_Main_k+Err_k; both rational terms enclosed at integer scale; measured tiles reported separately',
                proof_status='written_proof_and_exact_integer_replay',cases=cases)

if __name__=='__main__':
    data=build();path=HERE/'receipt.json';encoded=json.dumps(data,sort_keys=True,indent=2)+'\n'
    if '--write' in sys.argv:path.write_text(encoded)
    else:assert path.read_text()==encoded
    print('16 physical shell/head censuses, complete original-phase tiles, all pronic/chiral moments and directed main/error prices verified.')
