"""Structural certificate checks supplementing the complete arithmetic replay."""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import json

HERE=Path(__file__).resolve().parent
def validate(receipts=None):
    replacements=receipts or {}
    def read(name):return replacements[name] if name in replacements else json.loads((HERE/name).read_text())
    c=read('cubic_receipt.json')
    assert [r['D'] for r in c['rows']]==[427,907,1007,1483,2683,5923]
    for r in c['rows']:
        assert r['evidence_class']=='complete_census'
        assert r['axis']=='physical_m' and r['rank_upper_bound']==1
        assert isqrt(r['max_target'])<=r['prime_bank_max'] and r['carrier_count']>0
        assert r['source_frames']>0 and len(r['chiral_cells'])==16 and len(r['physical_octants'])==16
        s=r['first_owner_split']
        assert sum(s[k] for k in ('earlier_owner','LPF_eq_q_composite_cofactor','LPF_eq_q_prime_cofactor'))==s['raw_hits']
        assert s['raw_hits']==sum(x[0] for x in r['chiral_cells'])
        assert r['full_pair_census']==(r['D']==427)==r['full_carrier_covered']
        for key,p,q,lifts in r['physical_octants']:
            assert r['D']**2<p<q and p*q<=r['D']**6 and len(lifts)==8
            for h,l,b,T,s,rem,cof,mod in lifts:
                x=h*l*b*p*q;A=30*r['D']
                assert p*cof+mod==x and (T*7+s)*A+rem==x and T*(A*7)+s*A+rem==x
        assert r['ratio_ticks'][0]<=r['ratio_ticks'][1]
    assert c['rows'][0]['ratio_ticks'][0]>0
    g=read('spectral_receipt.json');den=g['rayleigh_scale']
    assert len(g['normalization_checks'])==5 and len(g['scaling_rows'])==35
    for r in g['normalization_checks']+g['scaling_rows']:
        assert r['evidence_class']=='owner_free_gram' and r['all_sign_decisions']=='integer_Bareiss'
        assert r['normalization']=='Run38_D_kor_arch0'
        h=r['horizon'];assert isqrt(h['max_target'])<=h['prime_bank_max'] and h['carrier_count']>0
        assert h['axis']=='physical_m' and h['wave_shear_checked']==h['carrier_count']
        assert len(r['rayleigh_dyadic30'])==4
        assert all(0<a<b and b-a==1 for a,b in r['rayleigh_dyadic30'])
        assert r['rho_dyadic30']==[den-min(x[1] for x in r['rayleigh_dyadic30']),den-min(x[0] for x in r['rayleigh_dyadic30'])]
        assert r['strict_contraction'] and r['rho_dyadic30'][1]<den
        assert r['arch_quadrature']['analytic_majorants_proved']
    # The source prints rounded endpoints; pad their last displayed digits.
    old=json.loads((HERE/'inherited_spectral_checks.json').read_text())['rows']
    for r,source in zip(g['normalization_checks'],old):
        assert r['D']==source['D']
        for pair,pincer in zip(r['rayleigh_dyadic30'],source['pincers']):
            lo,hi=map(lambda t:F(t,den),pair)
            assert lo<=F(pincer['hi_dec'])+F(1,10**9)
            assert hi>=F(pincer['lo_dec'])-F(1,10**9)
    a=read('analytic_receipt.json')
    assert len(a['conditional_cubic']['rows'])==5 and len(a['seams'])==8
    for r in a['conditional_cubic']['rows']:
        assert r['strict_conditional'] and r['lower_margin_ticks']>0>r['upper_margin_ticks']
    for r in a['seams']:
        assert r['st_minus_one']<r['rough_head'] and r['odd_st_minus_one']<r['rough_head']
        assert isqrt(r['max_target'])<=r['prime_bank_max'] and r['carrier_count']>0
    assert not a['conditional_cubic']['uniform_orientation_premise_discharged']
    assert not a['moving_edge']['signed_arithmetic_supplier_proved']
    return {'lane':'v10-T4','new_full_cubic_censuses':1,'explicit_deeper_prefixes':5,
            'spectral_scaling_charts':35,'normalization_checks':5,
            'uniform_orientation_open':True,'moving_edge_signed_supplier_open':True}

def check_receipt(name,data):
    """Validate one replacement receipt; the other two use immutable local bytes."""
    assert name in ('cubic_receipt.json','spectral_receipt.json','analytic_receipt.json')
    return validate({name:data})

if __name__=='__main__':print(validate())
