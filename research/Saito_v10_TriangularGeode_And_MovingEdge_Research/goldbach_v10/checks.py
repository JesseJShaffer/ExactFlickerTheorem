"""Fail-closed structural checks for the complete Goldbach v10 receipt."""
from copy import deepcopy
from fractions import Fraction as F
from math import comb,isqrt
from pathlib import Path
import json

CLASSES={'complete_census','full_sieve_target_eval','partial_bank_constrained_lp','owner_free_gram','asymptotic_zero_pnt_proof'}
OMC_KEYS=('window','P_low','P_up','A_miss','CC','W')

def tagged(row,kind):
    assert row['evidence_class']==kind

def cell(x):
    tagged(x,'complete_census')
    w,pl,pu,miss,cc,k=x['OMC6']
    assert min(x['OMC6'])>=0 and pl==k+miss and k==pl+pu-w+cc
    q=x['Q'];m=x['M'];owner=x['owner_split']
    assert len(q)==20 and len(m)==8 and len(owner)==3
    assert min(q+owner)>=0 and sum(q)==w and q[0]==k
    for j in range(8):assert m[j]==sum(comb(r,j)*n for r,n in enumerate(q) if r>=j)
    assert sum(owner)==m[1]
    fs=[]
    for d in (3,5,7):
        t=d*(d+1)//2
        f=t*sum((-1)**j*m[j] for j in range(d-1))+(-1)**(d-1)*(t-1)*m[d-1]+(-1)**d*d*(d-1)//2*m[d]
        assert f<=t*k
        fs.append(f)
    assert fs==x['geode_numerators']
    if 'bivariate_moments' in x:
        b=x['bivariate_moments']
        assert len(b)==8 and all(len(row)==8 for row in b)
        for j in range(8):assert sum(b[i][j-i] for i in range(j+1))==m[j]

def sum_cells(rows,target):
    for row in rows:cell(row)
    for key in ('OMC6','Q','M','owner_split','geode_numerators'):
        assert [sum(row[key][i] for row in rows) for i in range(len(target[key]))]==target[key]

def check_receipt(data):
    tagged(data,'asymptotic_zero_pnt_proof')
    assert set(data)=={'evidence_class','joint_allocation','consecutive_tuples','physical_census','main_thresholds','source_scope'}
    joint=data['joint_allocation'];tagged(joint,'asymptotic_zero_pnt_proof')
    assert F(joint['factorial_error'])==F(82302627,400000000000)
    assert F(joint['h'])==F(1,6) and F(joint['union_width'])==F(5,6)
    bands=joint['upper_prime_bands']
    assert len(bands)==2 and F(bands[0]['lower_exclusive'])==F(7,6)
    assert bands[0]['upper_inclusive']==bands[1]['lower_exclusive'] and F(bands[1]['upper_inclusive'])==2
    assert sum(F(b['width']) for b in bands)==F(5,6)
    exact=F(joint['exact_dual_lower']);prior=F(joint['prior_single_pin_upper'])
    assert exact>prior==F(83168,10**6)
    assert F(joint['strict_lower_millionths'],10**6)<exact
    assert F(joint['exact_gain_over_prior'])==exact-prior
    assert joint['head']==199 and joint['threshold_ticks']==52790
    assert joint['adjacent_covariance_used_in_single_target_bound'] is False
    t=data['consecutive_tuples'];tagged(t,'asymptotic_zero_pnt_proof')
    keys={f'{r}/{h}/{cut}' for r in (6,8,10,12) for h in ('1/2000','1/6') for cut in ('0','7/10')}
    assert set(t['best'])==keys==set(t['joint_all_four_prices']) and t['profiles']==32
    for collection in ('best','joint_all_four_prices'):
        for k,row in t[collection].items():
            tagged(row,'asymptotic_zero_pnt_proof')
            assert F(row['lower_certificate'])>F(row['strict_lower_millionths'],10**6)>0
            assert F(row['pin'])<=1-F(row['h'])
            assert row['r'] in (6,8,10,12) and row['edge_weight_over_four'] in (1,2,3,4)
    for p,vals in t['local_lags_1_to_11'].items():
        p=int(p);assert len(vals)==11
        for lag,v in enumerate(vals,1):assert F(v)==(F(1,(p-1)**3) if lag%p==0 else -F(1,(p-1)**4))
    c=data['physical_census'];tagged(c,'complete_census')
    assert c['max_target']==37785034 and isqrt(c['max_target'])<=c['prime_bank_max']
    assert c['proper_source_strokes']>=c['step2_odd_source_zero_persistence_checks']>0
    assert {(x['E'],x['W']) for x in c['frames']}=={(e,w) for e in (37785032,37785034) for w in (30030,510510)}
    for row in c['frames']:
        tagged(row,'complete_census');assert row['axis']=='physical_m'
        cell(row['native']);cell(row['shadow']);cell(row['head_prime_seed_repair'])
        assert row['native']['Q'][0]==row['shadow']['Q'][0]
        assert row['carrier_count']==row['shadow']['OMC6'][0]>0
        assert len(row['chiral_plus_minus'])==2
        sum_cells(row['chiral_plus_minus'],row['shadow'])
        assert len(row['mod12_rail_counts'])==12 and sum(row['mod12_rail_counts'])==row['carrier_count']
        assert row['complete_grid_tiles']*row['W']+row['terminal_physical_span']==row['E']//2
        tiles=row['tiles'];assert len(tiles)==(row['E']//2+row['W']-1)//row['W']
        for j,tile in enumerate(tiles):
            tagged(tile,'complete_census')
            assert tile['tile']==j and tile['lo']==max(3,j*row['W'])
            assert tile['hi_exclusive']==min(row['E']//2,(j+1)*row['W'])
            w,pl,pu,miss,cc,k=tile['native_OMC6']
            assert pl==k+miss and k==pl+pu-w+cc
        sum_cells([tile['shadow'] for tile in tiles],row['shadow'])
        assert [sum(tile['native_OMC6'][i] for tile in tiles) for i in range(6)]==row['native']['OMC6']
        assert len(row['adjacent_00_01_10_11'])==4 and sum(row['adjacent_00_01_10_11'])==row['adjacent_shared_count']
        if row['E']==37785032:assert row['adjacent_shared_count']==1 and row['adjacent_00_01_10_11']==[0,1,0,0]
        else:assert row['adjacent_shared_count']==0
    assert {row['W'] for row in c['twin_frames']}=={30030,510510}
    for row in c['twin_frames']:
        tagged(row,'complete_census');cell(row['native']);cell(row['shadow'])
        assert row['shadow']['OMC6'][0]>0 and row['shadow']['Q'][0]==row['native']['Q'][0]
        sum_cells(row['chiral_plus_minus'],row['shadow'])
    a=data['main_thresholds'];tagged(a,'asymptotic_zero_pnt_proof')
    assert a['actual_physical_remainder_control_proved'] is False
    assert a['scope']=='canonical_full_bank_marked_CRT_density_main_only'
    assert [row['d'] for row in a['critical_rows']]==[3,5,7]
    for row in a['critical_rows']:
        tagged(row,'asymptotic_zero_pnt_proof')
        low,high=row['alpha_2D_numerators'];assert 0<low<high<row['denominator']//2
    def walk(x):
        if isinstance(x,dict):
            if 'evidence_class' in x:assert x['evidence_class'] in CLASSES
            for v in x.values():walk(v)
        elif isinstance(x,list):
            for v in x:walk(v)
    walk(data)
    return True

def negative_controls(data):
    def rejected(change):
        broken=deepcopy(data);change(broken)
        try:check_receipt(broken)
        except (AssertionError,KeyError,IndexError):return
        raise AssertionError('Mutated Goldbach receipt was accepted')
    rejected(lambda x:x['physical_census']['frames'][0]['shadow']['owner_split'].__setitem__(0,0))
    rejected(lambda x:x['physical_census']['frames'][0]['chiral_plus_minus'].pop())
    rejected(lambda x:x['physical_census']['frames'][0]['tiles'][1].__setitem__('lo',0))
    rejected(lambda x:x['joint_allocation'].__setitem__('exact_dual_lower','0'))
    rejected(lambda x:x['consecutive_tuples']['best'].pop(next(iter(x['consecutive_tuples']['best']))))
    return True

if __name__=='__main__':
    data=json.loads((Path(__file__).resolve().parent/'receipt.json').read_text())
    check_receipt(data);negative_controls(data)
    print('Goldbach receipt: OMC6, chiral, tiles, owner, source horizon, dual and tuple checks passed; five corruptions rejected.')
