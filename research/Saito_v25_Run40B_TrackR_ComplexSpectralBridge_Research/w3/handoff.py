"""Reprice the exact rational/integer Run 40A handoff quantities."""
import json
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
HERE=Path(__file__).resolve().parent
INPUT=HERE.parent/'inputs'/'companion'/'02_attack_path1_verified_handoffs'
def obj(pattern):return json.loads(next(INPUT.glob(pattern)).read_text(),parse_float=F)
def certsqrt(x,digits=8):
    scale=10**digits
    z=isqrt(x.numerator*scale*scale//x.denominator)
    return [str(F(z,scale)),str(F(z+(z*z*x.denominator<x.numerator*scale*scale),scale))]
def source_pair(a):return F(a['lo_rat']),F(a['hi_rat'])
def min_other_squares(t,n):
    q,r=divmod(t,n)
    return (n-r)*q*q+r*(q+1)**2
def solve(mat,rhs):
    n=len(mat)
    a=[list(map(F,row))+[F(y)] for row,y in zip(mat,rhs)]
    for i in range(n):
        r=next(r for r in range(i,n) if a[r][i])
        a[r],a[i]=a[i],a[r]
        d=a[i][i];a[i]=[t/d for t in a[i]]
        for j in range(n):
            if i==j:continue
            t=a[j][i];a[j]=[x-t*y for x,y in zip(a[j],a[i])]
    return [r[-1] for r in a]
def det(m):
    m=[list(r) for r in m];prev=1
    for k in range(len(m)-1):
        p=m[k][k];assert p>0
        for i in range(k+1,len(m)):
            for j in range(k+1,len(m)):
                v=m[i][j]*p-m[i][k]*m[k][j]
                assert v%prev==0;m[i][j]=v//prev
        prev=p
    return m[-1][-1]
def run():
    b=obj('*receipt*w2*')['results']['Sub_W2C_F7_F13_and_Qpd_mod_p_bareiss_pd_gram']
    leg=[]
    for row in b['scale_gram_table']:
        x=row['window_net_carries'];m=len(x);tot=sum(x);e=sum(j*j for j in x)
        assert e==row['quad_raw_energy'] and m*(m*e-tot*tot)==row['quad_cent_M2']
        mean_st=F(row['window_mean_stage2_resid_dec']);v=F(m*e-tot*tot,m*m)
        vscale=v/mean_st;t=isqrt(e)
        while t*t+min_other_squares(tot-t,m-1)>e:t-=1
        assert max(x)<=t
        head=row['shell_N_clear_minus_raw_headroom']
        leg.append({'N':row['N'],'shells':m,'mean':str(F(tot,m)),'variance':str(v),'energy':e,
                    'sqrtM_L2_pointwise':certsqrt(F(e)),'centered_sigma_over_sqrt_mean_stage2':certsqrt(vscale),
                    'sqrtM_single_shell_centered_ratio':certsqrt(m*vscale),
                    'improvement_factor_in_variance_to_get_sqrtM_sigma_lt_sqrt_mean_stage2':str(m*vscale),
                    'moment_only_integer_upper':t,'observed_max':max(x),'base_shell_headroom':head,
                    'conditional_base_shell_floor_from_window_moments':head-t})
    gold=obj('*receipt*w1*')['results']['sub_w1b_catalan_chiral_p2_and_phase_transition']
    t=next(r for r in gold['targets_18_catalan_p2'] if r['E']==518400)
    l,u=source_pair(t['lvl2_f34_catalan_cap'])
    hl,hu=source_pair(t['exact_catalan_higher_ratio']);pl,pu=source_pair(t['exact_catalan_p2_ratio'])
    old=obj('CROSSCHECK_R40A5_S24.json')['w2_goldbach_post_v23_refinements']['anchored_tail_p2_share_at_23_primorial']
    if isinstance(old,str):old=json.loads(old,parse_float=F)
    go={'E':518400,'A':t['A_bisect'],'q_min_sq':t['q_min_sq'],'level2_cap':list(map(str,(l,u))),
        'level2_P2_margin_to_one':str(1-u),'exact_P2_share':list(map(str,(pl,pu))),
        'exact_higher_species_share':list(map(str,(hl,hu))),
        'minimum_winner_weight_share_using_imported_higher_mass':str(1-u-hu),
        'P2_distance_below_half_at_23_primorial':list(map(str,(F(1,2)-F(old[1]),F(1,2)-F(old[0])))),
        'E_518400_weight':'local Run40A anchored Catalan frame; separate from the 23# tilted Saito v24 frame'}
    c=obj('*receipt*w3*')['results']['Sub_W3B_t5_return_transfer_and_bareiss_pd_gram']['multi_anchor_coupled_gram_and_bareiss_pd']
    G=c['gram_7x7_cousin_exact_int'];assert G==[list(r) for r in zip(*G)]
    minors=[det([r[:k] for r in G[:k]]) for k in range(1,len(G)+1)]
    assert all(x>0 for x in minors)
    Q=sum(map(sum,G));y=solve(G,[1]*len(G));den=sum(y);weights=[r/den for r in y]
    assert sum(weights)==1 and sum(weights[i]*G[i][j]*weights[j] for i in range(7) for j in range(7))==1/den
    anchors=24;L1=c['L1_anchor_sum_abs_J_tot']
    assert Q==c['Q_coupled_1T_G_1']
    twin={'gram_leading_minors':minors,'raw_all_ones_energy':Q,'raw_norm':certsqrt(F(Q)),
          'generic_aggregate_upper':certsqrt(F(anchors*Q)),'anchors':anchors,'observed_anchor_L1':L1,
          'energy_must_be_below_to_beat_L1_via_raw_CS':str(F(L1**2,anchors)),
          'minimum_energy_drop_for_strict_integer_bound':Q-((L1**2-1)//anchors),
          'observed_signed_aggregate_abs':c['abs_signed_aggregate_J'],'GLS_unit_sum_weights':list(map(str,weights)),
          'GLS_minimum_energy':str(1/den),'GLS_unit_sum_norm':certsqrt(1/den),'equal_unit_sum_norm':certsqrt(F(Q,49))}
    return {'legendre':leg,'goldbach':go,'mod24':twin,'provenance':'Input-frame linear algebra. No unmeasured Gram entries supplied.'}
if __name__=='__main__':(HERE/'HANDOFF.json').write_text(json.dumps(run(),sort_keys=True,indent=2)+'\n')
