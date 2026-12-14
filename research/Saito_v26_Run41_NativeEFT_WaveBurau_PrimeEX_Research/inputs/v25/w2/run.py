"""Replay the W2 computations in this directory. Imported inputs remain immutable."""
from fractions import Fraction as F
from pathlib import Path
import json
import harmonic
import native_lane
import obstruction
HERE=Path(__file__).resolve().parent

def emit(name,data):
    (HERE/name).write_text(json.dumps(data,indent=2)+'\n')

def character_lift():
    S=1<<96;end=1<<20
    anchors=harmonic.SHARED
    # Full Catalan's alternating series is paired with directed arithmetic; classify the head first.
    cuts=sorted({a-1 for a in anchors}|{end})
    prefix={};lo=0;hi=0;n=1;preceding={}
    for cut in cuts:
        while n<=cut:
            tick,rem=divmod(S,n*n)
            if n%4==1:lo+=tick;hi+=tick+bool(rem)
            else:lo-=tick+bool(rem);hi-=tick
            n+=2
        prefix[cut]=(lo,hi,n)
    a,b,n=prefix[end];bound=(S+n*n-1)//(n*n)
    global_l=F(a,S);global_u=F(b+bound,S)
    assert n%4==1 # one-sided alternating remainder
    for a in anchors:
        lo,hi,n=prefix[a-1];assert n%4==1
        # Validate the actual three characters on all reduced rails, using shifted representatives.
        def klein(k):
            x=1 if k%4==1 else -1;y=1 if k%3==1 else -1
            return x,y,x*y
        for r in [1,5,7,11]: assert klein(a+r)==klein(r)
        preceding[a]={'head':harmonic.full_decimal(F(lo,S),F(hi,S)),
                      'tail':harmonic.full_decimal(global_l-F(hi,S),global_u-F(lo,S)),
                      'head_share':harmonic.full_decimal(F(lo,S)/global_u,F(hi,S)/global_l)}
    return {'common_modulus':12,'shared_anchors':anchors,'chi_by_rail_in_order_1_5_7_11':{
        'chi_m4':[1,1,-1,-1],'chi_m3':[1,-1,1,-1],'chi_p12':[1,-1,-1,1]},
        'Catalan_odd_integer_series_outward':harmonic.full_decimal(global_l,global_u),
        'unweighted_odd_series_head_and_tail':preceding,'squared_reciprocal_full_cut':end,
        'raw_odd_conductor_counterexample':{'D':163,'W':6,'A':978,'residue':1,'shifted_residue':979,'chi_m4':[1,-1]},
        'common_period_for_all_three_and_chiD':'lcm(12,abs(D),W)'}

def main():
    measure=harmonic.run();emit('HARMONIC.json',measure)
    native=native_lane.run();emit('NATIVE_MARGINS.json',native)
    obs=obstruction.run(native);emit('OBSTRUCTION.json',obs)
    emit('BAND_BISECTION.json',character_lift())
    guards=[
      'The full D^6 minimum and ratio refer only to eight completed bands; all eleven hard-conductor bands are truncated. Per-row scopes and counts are in HARMONIC.json.',
      'The 3.3501 factor prices a centered Kurama Tail 9 radius at a=8192. Its transfer coefficient onto a signed Dedekind form remains unidentified.',
      'A=lcm(abs(D),W) can be 2 mod 4. Full joint lifts use lcm(12,abs(D),W), and retain the unlifted A.',
      'At D=100003 the all-prefix five-ray and continuous-family no-go concerns uniform central or entire-real-pair sufficient margins. The old comparable continuous-scale cover runs through 250M. Positive witnesses at a specified beta are serialized separately.',
      'At D=1451 the alternative strip-positive packet at c=1/2 has positive target-pair margin. The historical 15-dimensional signed pencil retains a negative eigenvalue and strip lobe.',
      'Uniform split harmonic mass over unbounded D remains open. A nonempty finite prefix supplies only a lower bound on each incomplete band.']
    peer={'joint_anchors_lcm_D_Ws_tested':[str(x) for x in harmonic.SHARED],
          'anchored_bisection_before_catalan_zero_trap':True,
          'klein4_characters_lifted':['chi_m4','chi_m3','chi_p12'],
          'hard_conductors_evaluated':harmonic.HARD,
          'kurama_tail9_contraction_factor_imported':'3.3501',
          'inert_100003_erh_guard_18_status':'Five fixed rays: all-prefix full-real-pair margin <= -0.360692905. Continuous K1/K2/K3/SECH1/USINH for a>=1 and all admitted high K4 Pell scales, plus the fixed subthreshold hybrid: all-prefix convex cone <= -0.002429007. Other low scales retain finite controls; a given beta uses its own margin.',
          'split_harmonic_mass_h_D2_to_D6_min_tested':'['+', '.join(measure['full_measured_minimum'])+'] (8 complete full bands; |D|=3)',
          'split_harmonic_mass_vs_log3_ratio_min':'['+', '.join(measure['full_measured_minimum_over_log3'])+'] (8 complete full bands; |D|=3)',
          'uniform_all_D_c0_positive_proved':False,'w2_guards':guards}
    emit('PEER.json',peer)

if __name__=='__main__':main()
