"""Exact, solver-independent checking of large-head primal and dual certificates."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json
from windows import primes_to

HERE=Path(__file__).resolve().parent

def verify(archives, base):
    from support import budgets,supported
    results={}; cache={}
    for row in archives:
        n,Q,w,kind=(row[k] for k in ('n','Q','name','kind'));tag=(n,Q,w)
        if tag not in cache:cache[tag]=budgets(n,Q,w)
        available,stats,den=cache[tag];allpr=primes_to(n);bi=1 if kind=='integer_ceiling' else 2
        theta=next(t for t in [x if '/' in x else x+'/1' for x in base['theta_grid']] if (lambda a,b: Q**b<=(2*n)**a<(Q+1)**b)(*map(int,t.split('/'))) )
        loc=f'{n}/{theta.replace("/","_")}/{w}';which=f'{loc}/{kind}';orig=base['LP_head_frontiers'][which]
        lower=max(base['supported_cutoff_results'][loc]['Rosser'][kind]['last_prime'],max((p for p in orig['unrestricted_optimality_proved_at_heads'] if F(base['full_LP_at_sampled_heads'][f'{which}/{p}']['objective'])>0),default=1))
        upper=orig['exclusion_begins_at'];upper_method='universal canonical law';objective=None
        if 'lower' in row:
            cert=row['lower'];p=cert['prime'];small=[q for q in available if q<=min(p,isqrt(Q))];big=[q for q in available if isqrt(Q)<q<=p];bit={q:1<<i for i,q in enumerate(small)}
            weights={int(k[1:]):F(v) for k,v in cert['model'].items()};assert all(k.startswith('l') for k in cert['model']) and 1 not in weights
            terms=[]
            for d,fs in supported(sorted(small+big),Q):
                if d in weights:terms.append((d,sum(bit[q] for q in fs if q in bit),max((q for q in fs if q not in bit),default=0)))
            assert {d for d,_,_ in terms}==set(weights)
            assert all(weights.get(q,0)<=-1 for q in small+big)
            for code in range(1,1<<len(small)):
                val=1;increments={}
                for d,mask,large in terms:
                    if code&mask!=mask:continue
                    if large:increments[large]=increments.get(large,0)+weights[d]
                    else:val+=weights[d]
                assert val+sum(max(0,x) for x in increments.values())<=0
            objective=1+sum((v*stats[d][0]-abs(v)*stats[d][bi])/den for d,v in weights.items());assert objective>0
            lower=max(lower,p)
        if 'upper' in row:
            cert=row['upper'];p=cert['prime'];small=[q for q in available if q<=min(p,isqrt(Q))];big=[q for q in available if isqrt(Q)<q<=p];bits={q:1<<i for i,q in enumerate(small)}
            estimates={k:F(v) for k,v in cert['model'].items()};sm={};large={q:{} for q in big}
            for k,v in estimates.items():
                assert v>0
                if k.startswith('s'):sm[int(k[1:])]=v
                else:
                    assert k.startswith('c');q,mask=map(int,k[1:].split('_'));large[q][mask]=v
            assert all(0<=mask<1<<len(small) for mask in sm) and sum(sm.values())==1
            for q,v in large.items():assert all(0<=value<=sm.get(mask,0) for mask,value in v.items())
            assert sum(v.get(0,0) for v in large.values())>=sm.get(0,0)
            # The small atoms and large conditional submasses admit a joint law
            # supported on nonempty sets. Extend all further labels independently.
            # The check below covers every supported D across all future heads.
            for d,fs in supported(available,Q):
                old=[q for q in fs if q<=p];mask=sum(bits[q] for q in old if q in bits);bigs=[q for q in old if q not in bits];future=[q for q in fs if q>p]
                assert len(bigs)<=1
                m=large[bigs[0]] if bigs else sm
                marginal=sum((v for s,v in m.items() if s&mask==mask),F(0))
                for q in future:marginal/=q
                assert abs(marginal-F(1,d))<=F(stats[d][bi],den)
            upper=min(upper,p);upper_method='extendible exact probability intervals'
        assert lower<upper
        fully=next(q for q in allpr if q>lower)==upper
        assert row['best_prime']==lower and row['upper_prime']==upper and row['exact']==fully
        results[which]={'evidence_class':'CERTIFIED_FINITE','strictly_positive_at_prime':lower,
            'largest_positive_integer_z_at_least':next(q for q in allpr if q>lower)-1,
            'universal_exclusion_from_prime':upper,'maximum_integer_z_exact':upper-1 if fully else None,
            'upper_method':upper_method,'supplemental_positive_objective':str(objective) if objective is not None else None}
    return results
