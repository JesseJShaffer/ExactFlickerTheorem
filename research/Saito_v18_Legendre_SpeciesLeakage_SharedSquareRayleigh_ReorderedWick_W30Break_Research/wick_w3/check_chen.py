"""Independently expand the committed quotient polynomials into supported divisors."""
from common import *
from itertools import combinations
from math import gcd,isqrt,prod
@cache
def factors(n):
    f=[];v=n
    for d in range(2,isqrt(n)+1):
        while v%d==0:f.append(d);v//=d
    if v>1:f.append(v)
    return f
@cache
def charge(n,d):
    assert 0<d<=2*n
    m=n*n;r=(-m-1)%d+1
    a=2*n; count=(a-r)//d+1
    h=(n-r)//d+1
    t=count*r+d*count*(count-1)//2
    sq=count*r*r+r*d*count*(count-1)+d*d*count*(count-1)*(2*count-1)//6
    return (count,n*(2*h*r+d*h*(h-1)+(count-h)*a-t),a*t-sq)
def upper(n,p,k,data):
    tag=data[0];Q=2*n;terms={1:Fraction(1)}
    if tag=='plain':pass
    elif tag=='G2':
        so=data[1];assert len(set(so))==len(so) and all(factors(j)==[j] and j<=n for j in so)
        terms.update({s:Fraction(-2,3) for s in so})
        terms.update({a*b:Fraction(1,3) for a,b in combinations(so,2)})
        assert min(3-2*r+r*(r-1)//2 for r in range(len(so)+1))>=0
    else:
        assert tag=='Selberg'
        _,v,E,lam=data
        assert v>=1 and max(E)<=n and len(E)==len(set(E)) and E[0]==1 and len(lam)==len(E)
        vs=factors(v);assert len(set(vs))==len(vs)
        coef=dict(zip(E,map(Fraction,lam)));assert coef[1]==1
        square={}
        for e,x in coef.items():
            for f,y in coef.items():
                h=e*f//gcd(e,f);square[h]=square.get(h,0)+x*y
        terms={}
        # Every collapsed coefficient includes the exact IE coefficient from
        # each subset of v. All underlying head factors are smaller than the
        # unseen cofactor. At that cofactor the selector has weight one.
        for r in range(len(vs)+1):
            for subs in combinations(vs,r):
                d=prod(subs);sg=(-1)**r
                for h,x in square.items():
                    assert gcd(h,d)==1
                    terms[d*h]=terms.get(d*h,0)+sg*x
    bound=sum(v*charge(n,p*d)[k]for d,v in terms.items())
    unit=n if k==1 else 1
    assert bound>=0
    return int(bound//unit)*unit
def main():
    cert=json.loads((ROOT/'receipts/wick_chen_certificates.json').read_bytes())['rows'];f=json.loads((ROOT/'forecasts/F7.json').read_bytes());proofsum=0
    assert sha256(json.dumps(cert,separators=(',',':'),sort_keys=True).encode()).hexdigest()==f['support_digest']
    counts={}
    for case in cert:
        n=case['N'];items=case['quotient_slice_certificates'];candidates=sorted(p for p,b,l in items)
        z=min(s['z']for r in f['rows'] if r['N']==n for s in r['shapes'])
        assert candidates==[p for p in range(z+1,n+1) if factors(p)==[p]]
        for p,bounds,selected in items:
            assert all(upper(n,p,k,sel)==b for k,(b,sel) in enumerate(zip(bounds,selected)))
            proofsum+=3
        for row in f['rows']:
            if row['N']!=n:continue
            for j,s in enumerate(row['shapes']):
                v=sum(bs[j]for p,bs,_ in items if p>s['z'])
                assert v==s['U_P2'] and s['prime_lower']==s['L']-v
        counts[str(n)]=len(items)
    dump(ROOT/'receipts/wick_chen_reprice.json',dict(evidence_class='CERTIFIED_FINITE',target_label_queries=0,
        verified_weighted_caps=proofsum,prime_slices=counts,total_target_positive=sum(s['prime_lower']>0 for r in f['rows']for s in r['shapes'])))
if __name__=='__main__':main()
