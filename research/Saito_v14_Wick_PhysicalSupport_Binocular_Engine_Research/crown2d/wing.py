"""Compare supported exact-EM lower and upper prices at every head prefix."""
from fractions import Fraction as F
from math import isqrt,prod
from pathlib import Path
import json
from geometry import pieces,primes_to,supported
from sieves import observed_selberg,selberg_robust_path,cut_record,price_table,selberg_upper,selberg,tree_prices


def scan(n,R):
    Q=2*n
    ps=primes_to(n);den=prod(ps);peak=R**3
    terms=tuple(supported(ps,Q))
    ext=price_table(n,pieces(n,'crown',R),terms,den)
    wa=price_table(n,pieces(n,'wings',R),terms,den)
    lo=list(tree_prices(ps,Q,ext,False));hi=list(tree_prices(ps,Q,wa,True))
    forced=list(tree_prices(ps,Q,wa,True,force_root=True))
    sval=[];path=[];current=None;best=None
    for p in ps:
        if p<=isqrt(Q):
            current=selberg_upper(Q,p,wa,den)
            best,t=selberg_robust_path(Q,p,wa,den)
            assert best<=current
        sval.append(current*den);path.append(best*den)
    cases={'extended':lo,'upper_all_eligible_roots':[v-u for v,u in zip(lo,forced)],'upper_subtree':[v-u for v,u in zip(lo,hi)],
           'upper_selberg':[v-u for v,u in zip(lo,sval)],
           'upper_selberg_robust_path':[v-s for v,s in zip(lo,path)],
           'best_of_two':[v-min(t,s) for v,t,s in zip(lo,hi,path)]}
    last=max(p for p in ps if p<=isqrt(Q))
    ints,sc,expanded,G=selberg(Q,last)
    direct_squares=0;bs=pieces(n,'wings',R)
    from geometry import mass
    used={a*prod(p for p in fb if a%p) for a,fa in supported(primes_to(last),isqrt(Q))
           for b,fb in supported(primes_to(last),isqrt(Q))}
    phys=observed_selberg(Q,last,{d:mass(n,bs,d) for d in used})
    ppath=[s if p<last else min(s,den*phys['corrected']) for p,s in zip(ps,path)]
    cases['best_selberg_including_observed']=[v-w for v,w in zip(lo,ppath)]
    cases['best_of_two']=[v-min(t,s) for v,t,s in zip(lo,hi,ppath)]
    selected=[p for i,p in enumerate(ps) if hi[i]<(hi[i-1] if i else wa[1][0])]
    assert phys['actual']<=F(sum(v*mass(n,bs,d) for d,v in expanded.items()),sc*sc)
    for b in bs:
        for u in range(b.lo,b.hi+1):
            m=n*n+u
            v=sum(a for d,a in ints.items() if m%d==0)
            direct_squares+=b.value(u)*v*v
            assert v*v>=sc*sc*int(all(m%p for p in ps if p<=last))
    from geometry import mass
    assert direct_squares==sum(v*mass(n,bs,d) for d,v in expanded.items())
    return {'N':n,'R':R,'Q':Q,'complete_head_prefixes':len(ps),'wing_head':last,
            'upper_subtree_last_improving_prime':max(selected,default=None),
            'observed_full_space_optimum':str(phys['actual']),'observed_weights_EM_upper':str(phys['corrected']),
            'observed_gram_free_rank':phys['rank'],'max_retained_selberg_D':max(expanded),'selberg_rank':len(ints),
            'selberg_canonical_price_per_mass':str(1/G),
            'physical_weighted_square':str(F(direct_squares,sc*sc)),
            'upper_selberg_price_at_saturation':str(sval[-1]/den),
            'upper_subtree_price_at_saturation':str(F(hi[-1],den)),
            'all_eligible_root_price':str(F(forced[-1],den)),
            'forced_last_root_increment':str(F(forced[ps.index(last)]-forced[ps.index(last)-1],den)),
            'selberg_robust_path_saturation_t':str(t),'robust_selberg_price':str(path[-1]/den),
            'cutoffs':{name:cut_record(v,ps,n,den,peak) for name,v in cases.items()}}


def produce():
    old=json.loads(Path(__file__).with_name('v13_reference.txt').read_bytes())
    rows=[]
    for n in (128,256,512,1024,2048,4096,8192):
        for R in (n//8,n//4,n//2):
            row=scan(n,R)
            ref=old['rows'][str(n)]
            row['v13_cutoffs']={'W0':ref['W0'],'W1':ref['W1'],**ref['wings'][str(R)]}
            rows.append(row)
    return {'evidence_class':'CERTIFIED_FINITE','rows':rows}


if __name__=='__main__':
    Path(__file__).with_name('w2a.json').write_text(json.dumps(produce(),sort_keys=True,separators=(',',':'))+'\n')
