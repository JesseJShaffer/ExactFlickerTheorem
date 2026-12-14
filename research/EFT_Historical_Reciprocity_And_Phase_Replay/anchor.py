"""Full historical E=4194306 anchor, with row-local adaptive credit cutoffs.
Supply count is a historical input, not a newly established symbolic supply bound.
Forecast uses clipped cofactor masks; independent prime sieve opens afterwards.
"""
import json
from fractions import Fraction
from collections import Counter
import run as r

M=2097153;E=2*M;H=M-1;SUPPLY=140336
CUTS=[31,97,251,499,659,661,769,997]
UNIT=[1,5,7,11,13,17,19,23]

def curves():
    bank=r.primes(r.root(H));qs=[q for q in bank if 5<=q<=max(CUTS)]
    rows=[]
    assert E%3==0 # no owner-3 exact-aligned exception needed
    for p in bank:
        if p<5 or E%p==0:continue
        hi=H//p;n=(hi-p)//2+1
        if n<=0:continue
        rails=[z for z in UNIT if (E-p*z)%24 in UNIT]
        z=0
        for t in rails:z|=r.mask_rail(n,p,2,t,24)
        prev=[q for q in bank if 3<q<p];short=[q for q in prev if q*q<=hi]
        for q in short:z &= ~r.mask_rail(n,p,2,0,q)
        J=z.bit_count();union=0;caps={};costs={}
        for i,q in enumerate(qs,1):
            if p!=q:
                hiq=min(hi,(E-q*q)//p)
                v=r.mask_rail(n,p,2,E*r.bez(p,q)[1]%q,q)&r.interval_mask(n,0,(hiq-p)//2)
                union|=z&v
            if q in CUTS:caps[q]=J-union.bit_count();costs[q]=i
        rows.append(dict(p=p,hi=hi,J=J,mask_bits=n,prior=len(prev),contracted=len(short),caps=caps,costs=costs))
    return rows

def choose(rows,weighted=False):
    # Greedy rate optimization on precomputed curves. Discovery cost is not hidden.
    cs=[CUTS[0]]*len(rows);total=sum(a['caps'][cs[i]] for i,a in enumerate(rows));steps=0
    while total>=SUPPLY:
        best=None
        for i,a in enumerate(rows):
            old=cs[i]
            for c in CUTS:
                if c<=old:continue
                gain=a['caps'][old]-a['caps'][c];cost=a['costs'][c]-a['costs'][old]
                if weighted:cost*=a['mask_bits']
                if gain:
                    candidate=(Fraction(gain,cost),gain,-cost,-i,-c)
                    if best is None or candidate>best:best=candidate
        if best is None:break
        _,gain,_,ni,nc=best;i=-ni;c=-nc
        total-=gain;cs[i]=c;steps+=1
    return dict(cap=total,floor=SUPPLY-total,cutoffs=cs,histogram=dict(Counter(cs)),source_checks=sum(a['costs'][cs[i]] for i,a in enumerate(rows)),width_weighted_checks=sum(a['costs'][cs[i]]*a['mask_bits'] for i,a in enumerate(rows)),choices=steps)

def main():
    rows=curves();uniform={c:dict(cap=sum(a['caps'][c] for a in rows),floor=SUPPLY-sum(a['caps'][c] for a in rows),source_checks=sum(a['costs'][c] for a in rows),width_weighted_checks=sum(a['costs'][c]*a['mask_bits'] for a in rows)) for c in CUTS}
    assert uniform[31]['cap']==254394 and uniform[97]['cap']==201620 and uniform[661]['cap']==140269
    adapt=choose(rows);adapt_width=choose(rows,True)
    out=dict(E=E,M=M,archive_supply=SUPPLY,rows=rows,uniform=uniform,adaptive=adapt,adaptive_width=adapt_width,prior_checks=sum(a['prior'] for a in rows),contracted_prior_checks=sum(a['contracted'] for a in rows),discovery_source_checks=uniform[max(CUTS)]['source_checks'],forecast_uses_reflected_primality=False)
    (r.ROOT/'ANCHOR_FORECAST.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
    # Independent segmented prime oracle, only after the exact capacity forecast.
    sieve=bytearray(b'\1')*(E+1);sieve[:2]=b'\0\0'
    for q in r.primes(r.root(E)):
        sieve[q*q:E+1:q]=b'\0'*((E-q*q)//q+1)
    supply=sum(sieve[M+1:E-2]);wins=sum(sieve[x] and sieve[E-x] for x in range(3,M,2))
    assert supply==SUPPLY and wins==28047
    bank=r.primes(r.root(H));valid=[q for q in bank if 5<=q<=max(CUTS)]
    for i,a in enumerate(rows):
        p=a['p'];hi=a['hi'];n=hi-p+1
        good=bytearray(b'\1')*n
        for q in bank:
            if q>=p:break
            off=(-p)%q
            if off<n:good[off:n:q]=b'\0'*((n-1-off)//q+1)
        ks=[k for k in range(p,hi+1) if good[k-p] and (E-p*k)%6 in (1,5)]
        assert len(ks)==a['J']
        # Compute first reflected proper strike from independent prime sieve source bank.
        first=[]
        for k in ks:
            y=E-p*k;first.append(next((q for q in valid if q*q<=y and y%q==0),0))
        for c in CUTS:assert sum(not q or q>c for q in first)==a['caps'][c]
    out['independent_reference']={'supply':supply,'actual_strict_witnesses':wins,'checked_rows':len(rows),'checked_caps':len(rows)*len(CUTS)}
    (r.ROOT/'ANCHOR.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
    print('ANCHOR',uniform,'prior',out['prior_checks'],out['contracted_prior_checks'],'adaptive', {k:v for k,v in adapt.items() if k!='cutoffs'},'weighted', {k:v for k,v in adapt_width.items() if k!='cutoffs'},'reference',out['independent_reference'],flush=True)
if __name__=='__main__':main()
