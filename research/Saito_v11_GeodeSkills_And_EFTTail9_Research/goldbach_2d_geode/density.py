"""Directed scalar type-allocation certificates with deeper heads and band weights."""
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from shared import P,E,TAG,local,up

def weights():
    h=F(1,6);l=F(7,6);c=F(4,3);u=F(2)
    def g(x):return 2*h*(1-E)-2*E*(2-x)
    assert l==1+h and g(l)>0
    out=[]
    for w1,w2 in ((F(1),F(1)),(F(1,4),F(1)),(F(1,2),F(1)),(F(3,4),F(1)),
                  (F(1),F(1,4)),(F(1),F(1,2)),(F(1),F(3,4))):
        D=w1*(c-l)+w2*(u-c)
        integral=w1*(c-l)*(g(l)+g(c))/2+w2*(u-c)*(g(c)+g(u))/2
        price=u*w2*g(u)+l*w1*g(l)+E*(w1*(c*c-l*l)+w2*(u*u-c*c))+c*abs(w2-w1)*g(c)
        m=(integral-E*price)/(h*D)
        s=4*(D+E*(u*w2+l*w1+c*abs(w2-w1)))/D
        assert m>0 and s>0
        out.append(dict(evidence_class=TAG,weights=[str(w1),str(w2)],weighted_width=str(D),
            mean_lower=str(m),type_supply_upper=str(s),theta_variation_price=str(price)))
    assert F(out[0]['mean_lower'])==F(1597596851349991344314677,800000000000000000000000)
    assert F(out[0]['type_supply_upper'])==F(2001563749913,500000000000)
    return out

def heads(targets,grid):
    rows={grid:1};period=1;C=F(1)
    targets=set(targets)
    for p in P:
        if p>max(targets):break
        C*=F(p*(p-2),(p-1)**2);period*=p
        nxt={a:(p-1)*w for a,w in rows.items()}
        for a,w in rows.items():
            z=(a*(p-1)+p-3)//(p-2)
            nxt[z]=nxt.get(z,0)+w
        rows=nxt
        if p in targets:
            hist={}
            for a,w in rows.items():
                z=(a*C.numerator+C.denominator-1)//C.denominator
                hist[z]=hist.get(z,0)+w
            assert sum(hist.values())==period
            yield p,sorted(hist.items()),period

def call_upper(hist,period,B,grid,z0):
    variance=local(B)[0];VQ=10**16;SQ=10**8;v=up(variance,VQ)
    total=0
    for z,w in hist:
        dz=z-z0
        radicand=VQ*dz*dz+v*z*z
        root=isqrt(radicand)+1
        assert (root-1)*(root-1)<=radicand<root*root
        premium=root-SQ*abs(dz)
        assert premium>=0
        total+=w*(2*SQ*max(dz,0)+premium)
    call=F(total,period*2*grid*SQ)
    return call,dict(evidence_class=TAG,tail_variance_upper=str(variance),
        tail_variance_tick_denominator=VQ,tail_variance_ticks=v,
        weighted_call_numerator=total,weighted_call_denominator=period*2*grid*SQ,
        call_upper=str(call))

def enclose(value):
    q=10**15
    return [value.numerator*q//value.denominator,-((-value.numerator*q)//value.denominator)]

def sweep(B,grid,hist,period,thresholds,profiles):
    state=sha256()
    for a,w in hist:state.update(f'{a}:{w}\n'.encode())
    rows=[]
    for z0 in sorted(set(thresholds)):
        call,certificate=call_upper(hist,period,B,grid,z0)
        values=[]
        for profile in profiles:
            m=F(profile['mean_lower']);s=F(profile['type_supply_upper'])
            values.append((m-s*call)/F(16*z0,grid))
        rows.append(dict(evidence_class=TAG,B=B,grid=grid,threshold_ticks=z0,
            threshold=str(F(z0,grid)),directed_head_cells=len(hist),head_period=period,
            head_histogram_sha256=state.hexdigest(),certificate=certificate,
            profile_lower_certificates=[str(v) for v in values],
            uniform_lower_enclosure=enclose(values[0]),enclosure_denominator=10**15))
    return rows

def derive():
    profiles=weights();rows=[];grid=160000
    coarse=[up(F(n,2000),grid) for n in range(2630,2641)]
    for B,hist,period in heads((199,251,307),grid):
        rows+=sweep(B,grid,hist,period,coarse,profiles)
    best=max(rows,key=lambda row:F(row['profile_lower_certificates'][0]))
    B=best['B'];grid=320000
    centre=up(F(best['threshold']),grid)
    fine=[centre+i*16 for i in range(-10,11)]
    for head,hist,period in heads((B,),grid):
        assert head==B
        rows+=sweep(B,grid,hist,period,fine,profiles)
    winners=[]
    for index,profile in enumerate(profiles):
        winner=max(rows,key=lambda row:F(row['profile_lower_certificates'][index]))
        value=F(winner['profile_lower_certificates'][index])
        winners.append(dict(evidence_class=TAG,profile=index,weights=profile['weights'],B=winner['B'],
            grid=winner['grid'],threshold=winner['threshold'],exact_lower=str(value),
            enclosure=enclose(value),enclosure_denominator=10**15))
    winner=max(winners,key=lambda row:F(row['exact_lower']))
    prior=F(83176073534,10**12)
    assert F(winner['exact_lower'])>prior
    assert F(min(fine),grid)<F(winner['threshold'])<F(max(fine),grid)
    return dict(evidence_class=TAG,h='1/6',factorial_error=str(E),
        upper_prime_bands=[['7/6','4/3'],['4/3','2']],profiles=profiles,
        parameter_probes=rows,profile_winners=winners,best=winner,
        audit_certified_lower=str(prior),improvement_over_audit_lower=str(F(winner['exact_lower'])-prior),
        scalar_model='mean lower, per-type supply upper, pointwise Selberg cap; no full species allocation claim',
        period_axis='physical_midpoint_residue',
        orientation='g>(1+h)X >= M; a=2M-g<M<g; positive lower arm',
        admissible_weight_range=['0','1'],
        result_kind='attained directed lower bounds, not an exhaustive optimum or a density ceiling',
        scope='asymptotic represented-midpoint density on (X,7X/6]; no effective onset')

if __name__=='__main__':
    import json
    print(json.dumps(derive(),sort_keys=True,indent=2))
