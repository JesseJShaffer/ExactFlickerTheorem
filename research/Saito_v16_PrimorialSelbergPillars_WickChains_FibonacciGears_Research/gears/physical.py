"""Post-opening segmented factorization, independent slot sieve and exact stage/tail ledgers."""
import csv,json
from collections import Counter
from fractions import Fraction as F
from math import gcd,isqrt,prod
from pathlib import Path
from common import NS,WS,FIB,head
from prices import SCALE as A,log_interval
HERE=Path(__file__).resolve().parent
def read(n):return json.loads((HERE/n).read_bytes())['rows']
def bounds(x):
    return [x.numerator*A//x.denominator,-((-x.numerator*A)//x.denominator)]
def real_pair(x):
    return [hex(x.numerator),hex(x.denominator)]
def segment(n):
    l=n*n
    re=list(range(l+1,l+2*n+1));fac=[[] for _ in re];head_primes=head(n)
    prime=bytearray([1])*(2*n)
    for p in head_primes:
        start=(-l-1)%p
        prime[start::p]=bytes(len(prime[start::p]))
        for i in range(start,len(re),p):
            e=0
            while re[i]%p==0:
                e+=1;re[i]//=p
            fac[i].append((p,e))
    for i,f in enumerate(fac):
        if re[i]>1:f.append((re[i],1))
        assert prod(p**e for p,e in f)==l+i+1
        assert (len(f)==1 and f[0][1]==1)==bool(prime[i])
    return fac,sum(prime)
def central_factors(m,f):
    ds=[1];root=isqrt(m)
    for p,e in f:
        base=tuple(ds)
        for j in range(1,e+1):
            h=p**j
            ds.extend(s*h for s in base if s*h<=root)
    y=max(ds);z=m//y
    assert y*z==m and y<=root<z and y*y<m<z*z
    return y,z
def statistic_z(n,p):
    ll,lh=log_interval(n)
    xl=n*A*A//lh;xh=-((-n*A*A)//ll)
    yl=isqrt(xl*A);yh=isqrt(xh*A)+1
    vals=[F((p*A-x)*A,y) for x in (xl,xh) for y in (yl,yh)]
    return [min(vals).__floor__(),max(vals).__ceil__()]
def summary(vals):
    n=len(vals);mean=sum(vals,F())/n
    return {'mean':bounds(mean),'population_variance':bounds(sum((x-mean)**2 for x in vals)/n)}
def interval_population(zs):
    n=len(zs)
    # Pair differences avoid subtracting two highly dependent second moments.
    lo=hi=0
    for i,(a,b) in enumerate(zs):
        for c,d in zs[:i]:
            l=a-d;h=b-c
            lo+=0 if l<=0<=h else min(l*l,h*h);hi+=max(l*l,h*h)
    return {'mean':[sum(v[0]for v in zs)//n,-(-sum(v[1]for v in zs)//n)],
            'population_variance':[lo//(n*n*A),-(-hi//(n*n*A))]}
def direct_lucas(n,w,fs):
    lo=n*n;Q=2*n;vis=[gcd(lo+i+1,w)==1 for i in range(Q)]
    triples=events=0
    for j in range(1,len(FIB)-4):
        a,b=FIB[j:j+2];last=2*(a+3*b)
        if last>=Q:break
        for middle in (2*b,4*b):
            for i in range(Q-last):
                if not(vis[i] and vis[i+middle] and vis[i+last]):continue
                triples+=1
                # gcd of the actual endpoints gives the common source divisors directly.
                m=lo+i+1;g=gcd(m,m+middle)
                for p,_ in fs[i]:
                    if p>n or g%p:continue
                    assert (m+last)%p!=0
                    events+=1
    return [triples,events]
def main():
    pillars={r['N']:r for r in read('pillar_forecast.json')}
    stages={(r['N'],r['W']):r for r in read('stage_forecast.json')}
    packs={r['N']:r for r in read('packing_forecast.json')}
    results=[];variance={};groups={'Fibonacci':set(FIB[11:23]),'Dyadic':{1<<k for k in range(7,16)}}
    with (HERE/'stages.csv').open('w',newline='') as sof,(HERE/'terminal_tail.csv').open('w',newline='') as tof:
        sw=csv.writer(sof,lineterminator='\n');tw=csv.writer(tof,lineterminator='\n')
        sw.writerow('N W r C T B prior_hits H S S_after phase_num prior_num delta_num r_times_S_after'.split())
        tw.writerow('N W m least_prime Omega Y_sq Z_sq above_q90 above_N_two_thirds'.split())
        for n in NS:
            l=n*n;fs,pc=segment(n);pred=pillars[n];lookup={}
            mixed=Counter()
            for i,f in enumerate(fs):
                m=l+i+1;p=f[-1][0]
                if p>n and p!=m:mixed[m//p]+=1
            assert {int(k):v for k,v in pred['mixed_counts'].items()}==mixed
            wheels={}
            for w in WS:
                selected=[i for i in range(2*n) if gcd(l+i+1,w)==1];pr=pred['pillars'][str(w)]
                assert len(selected)==pr['M'] and pc==pr['individual_charge_count']
                ex=Counter();owners=Counter();inc=Counter();rr=[0,0];smooth=0
                for i in selected:
                    f=fs[i];m=l+i+1
                    for p,e in f:
                        if p<=n:ex[p]+=e;inc[p]+=1
                    if f[0][0]<=n:owners[f[0][0]]+=1
                    if f[-1][0]<=n:
                        smooth+=1;t=log_interval(m,l);rr[0]+=t[0];rr[1]+=t[1]
                assert sum(owners.values())+pc==len(selected)
                assert ex=={int(p):e for p,e in pr['head_exponents'].items()}
                assert F(rr[1],A)<F(pr['R_strict_upper'])
                if w in (2,6):assert F(rr[1],A)<(F(1)if w==2 else F(2,3))+F(1,n)
                assert all(g['count_lower']<=pc for g in pr['cap_models'].values())
                rec=wheels[w]={'C':len(selected),'P':pc,'smooth':smooth,'R_ticks':rr}
                if (n,w) not in stages:continue
                S=C=len(selected);sd=sp=F();nrows=0
                for r,T,ph,_,_ in stages[n,w]['stages']:
                    assert T==inc[r]
                    H=owners[r];B=C-S;prior_hits=T-H
                    phase=r*T-C;prior=r*prior_hits-B;delta=r*H-S;after=S-H
                    assert ph==phase and delta==phase-prior and r*after==(r-1)*S-delta
                    sw.writerow([n,w,r,C,T,B,prior_hits,H,S,after,phase,prior,delta,r*after])
                    sd+=F(delta,r);sp+=F(prior,r);S=after;nrows+=1
                assert S==pc
                ranks=sorted(r for r,c in owners.items() for _ in range(c))
                # Companion uses inclusive empirical quantiles via its ceil-rank convention.
                qs={q:ranks[(q*len(ranks)+99)//100-1] for q in (50,75,90,95,99)}
                tails=[[0,0],[0,0]]
                for i in selected:
                    m=l+i+1;f=fs[i];r=f[0][0]
                    if r>n:continue
                    if i not in lookup:lookup[i]=central_factors(m,f)
                    y,z=lookup[i];omega=sum(e for _,e in f)
                    flags=(r>qs[90],r**3>n*n)
                    for k,flag in enumerate(flags):
                        if flag:tails[k][0]+=int(omega==2);tails[k][1]+=1
                    if any(flags):tw.writerow([n,w,m,r,omega,y,z,*map(int,flags)])
                z=statistic_z(n,pc)
                rec.update(stages=nrows,quantiles=qs,composites=len(ranks),tail_semiprimes_over_total=tails,
                    sum_delta_ticks=bounds(sd),sum_prior_ticks=bounds(sp),sum_delta_fraction_hex=real_pair(sd),
                    sum_prior_fraction_hex=real_pair(sp),prime_z_ticks=z)
                for kind,ns in groups.items():
                    if n in ns:variance.setdefault((w,kind),[]).append((sd,sp,z))
                if n in packs:
                    for model in packs[n]['models']:
                        if model['W']!=w:continue
                        for q,t,a,b in model['stage_bounds']:
                            assert owners[q]<=t-b<=t-a<=t
                    actual=direct_lucas(n,w,fs);target=packs[n]['lucas'][str(w)]
                    assert actual==[target['embedded_triples'],target['double_hits_escaping']]
                    rec['lucas_physical_counts']=actual
            results.append({'N':n,'P':pc,'wheel':wheels})
    vs={f'{w}/{kind}':{'count':len(v),'delta':summary([t[0]for t in v]),'prior':summary([t[1]for t in v]),'prime_z':interval_population([t[2]for t in v])} for (w,kind),v in variance.items()}
    (HERE/'physical.json').write_text(json.dumps(dict(evidence_class='CERTIFIED_FINITE',scale=A,rows=results,populations=vs),sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
