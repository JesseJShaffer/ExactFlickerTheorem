"""Post-seal physical-frequency validation on eleven square shells."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
import json
from model import HERE,primes_to,powers
from logs import log_interval,SCALE
from verify_case import bracket,T
from functools import cache
@cache
def ln(a,b=1):
    x,y=log_interval(a,b);return F(x,SCALE),F(y,SCALE)
def cut(a):return -((-a.numerator)//a.denominator)
def analyze(n):
    L=n*n;Q=2*n;U=L+Q;k=n.bit_length()-1;ps=primes_to(n);rem=list(range(L+1,U+1))
    small=[F(0),F(0)]
    for p in ps:
        val=sum(U//h-L//h for h in powers(p,U))
        l,h=ln(p);small[0]+=val*l;small[1]+=val*h
        for i in range((-L-1)%p,Q,p):
            while rem[i]%p==0:rem[i]//=p
    base=ln(L);B=[Q*base[0]-small[1],Q*base[1]-small[0]]
    cs=Counter();smooth=prime=0
    for u,q in enumerate(rem,1):
        if q==1:smooth+=1
        elif q==L+u:prime+=1
        else:
            d=(L+u)//q;assert 1<d<=n<q;cs[d]+=1
    assert sum(cs.values())+smooth+prime==Q
    # Fixed precision ticks keep harmonic and count prices compact at the largest N.
    fine=1<<105
    def out(v):return [F(v[0].numerator*fine//v[0].denominator,fine),F(cut(v[1]*fine),fine)]
    bands=[]
    for j in range(1,k):
        a=1<<j;b=(2*a-1 if j<k-1 else n);cnt=sum(cs[d]for d in range(a,b+1));wt=[F(0),F(0)];psize=[F(0),F(0)];hh=[F(0),F(0)]
        for d in range(a,b+1):
            lo,hi=ln(L,d)
            for i,x in enumerate((lo,hi)):wt[i]+=cs[d]*x
            cap=out((F(Q,d)/hi,F(Q,d)/lo));hprice=out((F(Q,d),F(Q,d)))
            for i in range(2):psize[i]+=cap[i];hh[i]+=hprice[i]
        rate=[wt[0]/hh[1],wt[1]/hh[0]]
        bands.append(dict(band=[a,b],mixed=cnt,weighted=wt,rate=rate,hh=hh,count_rate=[F(cnt)/psize[1],F(cnt)/psize[0]]))
    H=[sum(r['hh'][i]for r in bands)for i in (0,1)]
    C=[max(r['rate'][i] for r in bands)for i in (0,1)]
    Ct=[max(r['count_rate'][i] for r in bands)for i in (0,1)]
    T0=[B[0]/H[1],B[1]/H[0]];assert C[1]<T0[0]
    G=[B[0]-C[1]*H[1],B[1]-C[0]*H[0]]
    net=[G[0]/base[1],G[1]/base[0]]
    sharp=[(B[0]-sum(r['weighted'][1] for r in bands))/base[1],(B[1]-sum(r['weighted'][0] for r in bands))/base[0]]
    assert 0<cut(net[0])<=cut(sharp[0])<=prime
    return {'N':n,'prime_truth':prime,'mixed_plus_smooth':[sum(cs.values()),smooth],'actual_Ctheta':bracket(*C),'actual_Ccnt':bracket(*Ct),
            'max_theta_bands':[r['band'] for r in bands if r['rate'][1]>=C[0]],'scalar_necessary_Cstar_lower_interval':bracket(*T0),
            'all_physical_mixed_bands_satisfy_uniform_Ctheta':True,'lower_count_uniform':cut(net[0]),'uniform_count_interval_before_ceiling':bracket(*net),
            'lower_count_using_individual_theta_caps':cut(sharp[0]),'entire_smooth_residual_range':True,'a_priori_R_upper':str(F(2*n+1,n)),
            'bands':[{'band':r['band'],'counts':r['mixed'],'Ctheta_ticks':bracket(*r['rate']),'Ccnt_ticks':bracket(*r['count_rate'])}for r in bands]}
def main():
    ref=(HERE/'prospective.json').read_bytes();h=json.loads(ref);rows=[analyze(1<<k)for k in range(5,16)]
    for r in rows:
        opts=[v for v in h['rows'] if v['N']==r['N'] and v['moments']=='physical' and v['cap']=='Theta']
        for v in opts:
            if 'Cstar_ticks' in v:assert r['actual_Ctheta'][1]<v['Cstar_ticks'][0]
        r['LP_thresholds_checked']=len(opts)
    (HERE/'physical.json').write_text(json.dumps({'evidence_class':'CERTIFIED_FINITE','forecast_sha256':sha256(ref).hexdigest(),'dyadic_denominator':T,'rows':rows},separators=(',',':'),sort_keys=True)+'\n')
if __name__=='__main__':main()
