"""Exact analytic beyond-prefix price for the inert conductor and conditional crossover thresholds."""
from pathlib import Path
from fractions import Fraction as F
from math import factorial
import json
HERE=Path(__file__).resolve().parent

def nthroot(n,e):
    lo=0;hi=1
    while hi**e<=n:hi*=2
    while lo+1<hi:
        m=(lo+hi)//2
        if m**e<=n:lo=m
        else:hi=m
    return lo

def tail_price(X,a,poly):
    # The dyadic-cell coefficient h(u) is at most exp(-a*u) times poly(a*u), u>=log X.
    t=a-F(1,2)
    # C rational with X^-t <= 1/C and (2^-t)^j <= (3/4)^j.
    C=nthroot(X**t.numerator,t.denominator)
    assert C**t.denominator<=X**t.numerator<(C+1)**t.denominator
    assert (F(3,4)**t.denominator)*2**t.numerator >= 1
    logX=F(20 if X<=250000000 else 24)
    assert sum(logX**k/factorial(k) for k in range(60))>X
    assert sum(F(7,10)**k/factorial(k) for k in range(7))>2
    log2=F(7,10)
    # Geometric sums of 1, j, j^2 for r=3/4. These bound the nonnegative polynomial.
    G0,G1,G2=4,12,84
    p0,p1,p2,*cubic=poly
    b=p0*G0+p1*a*(G0*logX+G1*log2)+p2*a*a*(G0*logX**2+2*G1*logX*log2+G2*log2**2)
    if cubic:
        b+=cubic[0]*a**3*(G0*logX**3+3*G1*logX**2*log2+3*G2*logX*log2**2+876*log2**3)
    return 4*log2*b/C

def run(native):
    D=100003;X=D*D;bt=F(1,10**9)
    base=next(r['packets'] for r in native if r['D']==D and r['X']==X)
    a=F(19,20);mu=F(857453,10**6)
    caps={'K2K3_subthreshold':(1-mu)*tail_price(X,a,(1,1,0))+mu*tail_price(X,a,(1,1,F(1,3))),
          'K3':tail_price(X,F(1),(1,1,F(1,3))),
          'K4_Pell':tail_price(X,F(33,25),(1,1,F(2,5),F(1,15))),
          'SECH1':tail_price(X,F(1),(2,0,0)),
          'USINH':tail_price(X,F(11,10),(0,4,0))}
    data={}
    for k,v in caps.items():
        cents=F(base[k]['central_ticks'][1])*bt+v
        pairs=F(base[k]['real_pair_ticks'][1])*bt+v
        assert cents<0 and pairs<0 and 0<v<F(1,10)
        data[k]={'tail_upper':str(v),'tail_upper_outward_1e9':(v/bt).__ceil__(),
                 'all_prefix_central_margin_upper':str(cents),'all_prefix_central_ceiling_1e9':(cents/bt).__ceil__(),
                 'all_prefix_real_pair_margin_upper':str(pairs),'all_prefix_real_pair_ceiling_1e9':(pairs/bt).__ceil__()}
    covers=json.loads((HERE/'native/cover100003.json').read_text())
    cv=[]
    for r in covers:
        cells=0;ups=[]
        for f,row in r['families'].items():
            assert not row['unresolved'];seq=row['admissible_interval_cover']
            assert all(F(b)==F(c) for (_,b,_),(c,_,_) in zip(seq,seq[1:]))
            cells+=len(seq);ups.extend(s[-1] for s in seq)
            if row['tail_upper'] is not None:ups.append(row['tail_upper'])
        assert max(ups)<0
        cv.append({'multiplicity':r['multiplicity'],'X':r['X'],'cells':cells,'maximum_upper_ticks':max(ups),'scale':10**9})
    cr=json.loads((HERE/'native/crossover1451.json').read_text());z=cr['charged']
    wl,wh=z['W'];pl,ph=z['pair'];dl,dh=z['D0'];s=cr['spectral_denominator']
    assert wh<pl and z['minimum'][1]<0
    # δ added to normalized quadratic form on all vectors; exact intervals for old minimal eigenvalue.
    min_shift=[F(-z['minimum'][1],s),F(-z['minimum'][0],s)]
    loss=[F(pl-wh,dh),F(ph-wl,dl)]
    shrink=[F(pl-wh,pl),F(ph-wl,ph)]
    # The original certified continuous-cell bounds stop at 250M. At every
    # larger cutoff add a common envelope at the smallest scale in each family.
    P=250000000
    specs={'K1':(F(1),(1,0,0)),'K2':(F(1),(1,1,0)),'SECH1':(F(1),(2,0,0)),
           'USINH':(F(1),(0,4,0)),'K3':(F(1),(1,1,F(1,3))),
           'K4':(F(13,10),(1,1,F(2,5),F(1,15)))}
    def K3(a,x):return F(8,3)*a**5/(a*a-x*x)**3
    continuous={}
    for family,(a0,poly) in specs.items():
        cap=tail_price(P,a0,poly)
        bymode={}
        for mode in covers:
            rays=mode['families'][family];n=mode['multiplicity']
            selected=[(F(l),F(r),F(v)*bt) for l,r,v in rays['admissible_interval_cover'] if F(r)>a0]
            bounds=[]
            for l,r,v in selected:
                upper=v+cap
                if family=='K3' and n==2 and l==1 and r==F(65,64):
                    def pole_gap(a):return 2*(K3(a,0)-K3(a,F(1,2)))
                    upper=min(upper,F(data['K3']['all_prefix_real_pair_margin_upper'])+pole_gap(r)-pole_gap(l))
                assert upper<0,(family,n,l,r,upper)
                bounds.append(upper)
            assert rays['tail_upper'] is not None
            bounds.append(F(rays['tail_upper'])*bt+cap)
            assert max(bounds)<0
            bymode[n]={'upper_margin_1e9':(max(bounds)/bt).__ceil__(),'finite_cells_used':len(selected)}
        continuous[family]={'domain':'entire admitted Pell branch' if family=='K4' else 'a >= 1',
                            'geometric_tail_bound_from_250M':str(cap),'central_and_pair_by_multiplicity':bymode}
    return {'tail_method':'Binomial dyadic von Mangoldt upper envelope; normalized nonnegative convex/conic mixtures preserve sign.',
            'beyond_D2_by_fixed_ray':data,'normalized_cone_pair_upper_ticks':max(row['all_prefix_real_pair_ceiling_1e9'] for row in data.values()),
            'archived_continuous_scale_cover':cv,'all_prefix_continuous_scale_bounds':continuous,'crossover_1451':{'c':'1/2',
            'spectral_shift_to_zero_interval':[str(x) for x in min_shift],
            'specific_vector_normalized_deficit_interval':[str(x) for x in loss],
            'uniform_fraction_of_pair_charge_to_remove_for_this_vector':[str(x) for x in shrink],
            'vector':z['vector'],'archived_first_negative_strip_sample':cr['strip']['first_negative_sigma_t']},
            'kurama':{'reported_factor':'3.3501','wheel_change':[6,2310],'physical_a':8192,
                      'source_quantity':'max centered tail radius over n in the Legendre carrier',
                      'dedekind_transfer_established':False}}

if __name__=='__main__':
    ns=json.loads((HERE/'NATIVE_MARGINS.json').read_text())
    (HERE/'OBSTRUCTION.json').write_text(json.dumps(run(ns),indent=2)+'\n')
