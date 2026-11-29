"""Conductor-adaptive thresholds, wheel collars, physical phase/variance rates."""
from common20 import *
from balls16 import I,iv,pt,outer,ends
from itertools import combinations
def run():
    z=read(HERE/'t3_adaptive.json');ref=read(HERE/'t3_refinement.json')['rows']
    fine={(v['D'],v['medium'],v['label'],v['model']):v for v in ref}
    rows=[];cuts={}
    for key,e in [('log',0),('1/8',F(1,8)),('1/4',F(1,4)),('1/3',F(1,3))]:
        if not e:cuts[key]=['1/4','1/4'];continue
        low=F(1,4);high=F(2)
        for j in range(64):
            v=(low+high)/2
            d=pt(v)*(1-iv.ln(4*pt(v)))-pt(F(1,4))+pt(e)
            a,b=ends(d)
            if a>0:low=v
            else:assert b<0;high=v
        cuts[key]=list(map(str,[low,high]))
    collars={}
    for W in (1,2,6,30,210):
        primes=[p for p in (2,3,5,7) if W%p==0]
        # multiplier at sigma=1 and exact one-sided signed Mellin correction terms for every k.
        terms=[[math.prod(ss),(-1)**len(ss)] for i in range(len(primes)+1) for ss in combinations(primes,i)]
        collars[W]=dict(terms=terms,pole_multiplier=str(sum(F(s,d*d) for d,s in terms)),variable_sigma='1/2 < sigma < 1',
            subtract='sum mu(d) d^(-2 sigma) * integral_0^(2 log d) exp((sigma-1/2)t) M_o,k(exp(-t)) dt')
    for r in z['rows']:
        D=r['D'];twopi=2*iv.pi/iv.sqrt(I(D));maxK=len(r['critical'])-1
        # Under a<=tau the normalized debit tail at order j <= c*9/(sqrt(x)*2^j).
        # Sum normalized orders after maxK via the geometric series. Include factor two for J.
        upper=outer(2*(iv.pi**2/6)*iv.sqrt(iv.pi)*9/(2*iv.sqrt(twopi)*2**maxK))[1]
        for key,t in r['tests'].items():
            code=(D,r['medium'],r['label'],key);f=fine.get(code)
            k=f['first'] if f else t['first_proved'];assert f or k==t['first_possible']
            prod=r['critical'][k+1:];slo=2*sum(a for a,b in prod);sup=upper+2*sum(b for a,b in prod)
            jlo=max(slo,r['J'][k][0]);jhi=min(sup,r['J'][k][1]);assert jlo<=jhi
            rows.append(dict(D=D,medium=r['medium'],model=key,label=r['label'],first=k,
                c_inf_numerator=max(0,k-1),c_upper_numerator=k,denominator='log(D)',normalized_J=[jlo,jhi]))
    twins=read(HERE/'t2.json')['rows'];etas=[];previous={}
    for row in twins:
        for r in row['records']:
            for k,c in enumerate(r['carriers']):
                key=(tuple(r['conductors']),r['p'],k)
                if key in previous:
                    old=previous[key];slope=1-iv.ln(pt(F(c['V'],old['V'])))/(2*iv.ln(pt(F(c['N'],old['N']))))
                    etas.append(dict(q=row['q'],conductors=r['conductors'],p=r['p'],carrier=k,secant_eta=outer(slope)))
                previous[key]=c
    return dict(high_depth_boundaries=cuts,critical=rows,collar=collars,secant_eta=etas)
if __name__=='__main__':save('laws.json',run())
