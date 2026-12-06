"""Joint projection for the period-six positive-drift family on unfrozen j."""
from fractions import Fraction as F
from prices import BITS,W
from cofactor_poly import partial_labels
PAR=(1,-1,1,-1,1,-1) # -a_2(r)
def width(a,b,ledger,c):
    lo=hi=0
    for r,w in enumerate(c):
        old=a['g'][r][ledger][2]
        new=b['g'][r][ledger][2]
        lo+=min(0,w)*new-max(0,w)*old
        hi+=max(0,w)*new-min(0,w)*old
    return lo,hi
def summarize(lo,hi,den):
    assert lo<=hi
    return {'exact_endpoints_with_common_denominator':[lo,hi,den],
            'outward_whole_units':[lo//den,-(-hi//den)]}
def interval(base,cols):
    lo=hi=base
    for v in cols:
        lo+=min(0,v)
        hi+=max(0,v)
    return lo,hi
def pair(a,b):
    empty=[0]*8
    coords=sorted(set(a['cofs'])|set(b['cofs']))
    bmax=max(coords)
    stages=(307,397,432)
    labels={}
    for C in stages:
        mask=partial_labels(C,bmax)
        labels[C]=([u for u in coords if not mask[u] and u<(C+1)**2],
                   [u for u in coords if not mask[u] and u>=(C+1)**2])
    result={}
    for k,unit in enumerate(('unit','bits')):
        # Response at the same cofactor and physical addresses; old debit minus new.
        cols={u:(a['cofs'].get(u,empty)[6+k]-b['cofs'].get(u,empty)[6+k],
                 a['cofs'].get(u,empty)[1+2*k]-b['cofs'].get(u,empty)[1+2*k]) for u in coords}
        prices=1 if k==0 else BITS
        def delta(ledger,c):
            return sum((b['g'][r][ledger][k]-a['g'][r][ledger][k])*w for r,w in enumerate(c))
        def e(ledger,c):
            return width(a,b,ledger,c) if k else (0,0)
        zp,zw=delta(2,PAR),delta(2,W)
        by={}
        for n,d in ((0,1),(1,2),(37,66),(1,1)):
            coeff=[d*i+n*j for i,j in zip(PAR,W)]
            # Check the actual denominator-balance and all six signed residues.
            assert all(coeff[r]==-(d+n)+2*(d+n)*(r%2==0)+3*n*(r%3==0)-6*n*(r==0) for r in range(6))
            den=(d+n)*prices;actual=delta(1,coeff)
            ae=e(1,coeff);ce=e(2,coeff);pe=e(2,PAR);we=e(2,W)
            visible=[]
            for C in stages:
                forced,unknown=labels[C]
                p0=zp+sum(cols[u][0] for u in forced)
                w0=zw+sum(cols[u][1] for u in forced)
                l,h=interval(d*p0+n*w0,(d*cols[u][0]+n*cols[u][1] for u in unknown))
                pl,pu=interval(p0,(cols[u][0] for u in unknown))
                wl,wu=interval(w0,(cols[u][1] for u in unknown))
                sl,su=d*pl+n*wl,d*pu+n*wu
                lower=l+ce[0];upper=h+ce[1]
                sep_lo=sl+d*pe[0]+n*we[0];sep_hi=su+d*pe[1]+n*we[1]
                assert sl<=l<=actual<=h<=su and sep_lo<=lower<=actual+ae[0]<=actual+ae[1]<=upper<=sep_hi
                visible.append(dict(C=C,
                   joint=summarize(lower,upper,den),independent=summarize(sep_lo,sep_hi,den),
                   shared_label_only_width_saved_numerator=(su-sl)-(h-l),
                   pricing_width_saved_numerator=d*(pe[1]-pe[0])+n*(we[1]-we[0])-(ce[1]-ce[0]),
                   shared_label_surrogate_lower_gain_numerator=l-sl,
                   shared_label_surrogate_upper_gain_numerator=su-h,
                   fixed_signed_surrogate_numerator=d*p0+n*w0,
                   unresolved_cofactor_count=len(unknown)))
            by[str(F(n,d))]=dict(signed_slack_weights_numerators=coeff,weight_denominator=d+n,
                actual=summarize(actual+ae[0],actual+ae[1],den),stages=visible)
        result[unit]=by
    return result
