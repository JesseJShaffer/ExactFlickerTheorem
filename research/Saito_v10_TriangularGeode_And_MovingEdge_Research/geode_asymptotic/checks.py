"""Fail-closed structural and arithmetic checks for the v10 geode lane."""
from math import comb, isqrt

def require(value,message):
    if not value:raise ValueError(message)

def check_receipt(data,analytic):
    require(data['evidence_class']=='complete_census','Geode census tag')
    require(analytic['evidence_class']=='asymptotic_zero_pnt_proof','Geode analytic tag')
    cases=data['cases']
    expected={(n,w) for n in (1000000,1000001,6000000,6000001) for w in (2310,30030,510510,9699690)}
    require(len(cases)==16 and {(c['N'],c['W']) for c in cases}==expected,'Geode request matrix')
    for c in cases:
        require(c['evidence_class']=='complete_census' and c['coordinate_axis']=='physical_m','Geode physical axis')
        require(c['carrier_count']>0 and isqrt(c['max_target'])<=c['prime_bank_max'],'Geode source horizon')
        n,w=c['N'],c['W'];lo,hi=c['physical_interval'];a,b=c['aligned_complete_tile_interval']
        require(lo==n*n+1 and hi==n*n+2*n+1,'Geode physical endpoints')
        require(a==min(hi,((lo+w-1)//w)*w) and b==max(a,(hi//w)*w),'Geode original phase')
        require(c['aligned_complete_tile_count']==(b-a)//w and c['original_phase_sliver_lengths']==[a-lo,hi-b],'Geode tile/sliver count')
        require(c['moving_tail_populated']==(n*n>w**3),'Geode moving horizon flag')
        require(c['horizon_integer_comparison']==[n*n,w**3],'Geode horizon arithmetic')
        rows=[c['whole'],*c['halves'],*c['pronic_chiral_parts'],*c['measured_physical_parts']]
        require(len(c['halves'])==2 and len(c['pronic_chiral_parts'])==12 and len(c['measured_physical_parts'])==3,'Missing geode split')
        for row in rows:
            require(row['evidence_class']=='complete_census','Missing geode cell tag')
            q,m=row['Q'],row['M']
            require(m==[sum(v*comb(r,k) for r,v in enumerate(q) if r>=k) for k in range(8)],'Geode moment reconstruction')
            require(row['K']==q[0] and len(row['first_owner_split'])==3 and sum(row['first_owner_split'])==m[1],'Geode owner conservation')
            require(min(row['first_owner_split'])>=0,'Negative owner count')
            price=row['main_error'];den=price['denominator']
            require(price['evidence_class']=='complete_census' and den>0,'Geode main/error tag')
            for actual,(ml,mh),(el,eh) in zip(m,price['main_moment_numerators'],price['error_moment_numerators']):
                require(ml<=mh and [el,eh]==[actual*den-mh,actual*den-ml],'Geode exact main/error decomposition')
        total=c['whole']['Q']
        for key in ('halves','pronic_chiral_parts','measured_physical_parts'):
            require(total==[sum(v) for v in zip(*(r['Q'] for r in c[key]))],'Geode split cardinality')
        tile_q=[0]*17
        for t,left,right,*values in c['physical_tiles']:
            require(len(values)==68 and left==max(lo,t*w) and right==min(hi,(t+1)*w),'Geode physical tile addresses')
            for chi in range(4):
                tile_q=[v+u for v,u in zip(tile_q,values[17*chi:17*(chi+1)])]
        require(tile_q==total,'Geode tile histogram sum')
    roots=analytic['critical_rows']
    require([r['d'] for r in roots]==list(range(3,32,2)),'Geode general degree table')
    for row in roots:
        require(row['evidence_class']=='asymptotic_zero_pnt_proof' and row['scope']=='canonical_full_bank_CRT_density_main_only','Geode threshold scope')
        lo,hi=row['lambda_critical_numerators']
        require(lo<=hi<=lo+1,'Geode root enclosure width')
    return {'census_cases':len(cases),'critical_degrees':len(roots),'physical_tile_count':sum(len(c['physical_tiles']) for c in cases)}
