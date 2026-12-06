"""After opening, independently charge prime, mixed and smooth physical slots."""
from pathlib import Path
from arithmetic import *
from collections import Counter
import sys
HERE=Path(__file__).resolve().parent

def factor_interval(n):
    L=n*n;Q=2*n
    remaining=list(range(L+1,L+Q+1));fs=[[] for _ in range(Q)]
    # Independently remove complete prime powers on the physical address axis.
    for p in primes(isqrt(L+Q)):
        for i in range((-L-1)%p,Q,p):
            v=remaining[i];e=0
            while v%p==0:v//=p;e+=1
            assert e>0
            fs[i].append((p,e));remaining[i]=v
    true=0;mix=Counter();smooth=[]
    for i,v in enumerate(remaining):
        fac=fs[i]
        if v>1:fac.append((v,1))
        m=L+1+i
        product=1
        for p,e in fac:product*=p**e
        assert product==m
        if len(fac)==1 and fac[0][1]==1:true+=1
        elif fac[-1][0]>n:
            p,e=fac[-1];assert e==1 and 2<=m//p<=n
            mix[m//p]+=1
        else:smooth.append(i)
    assert true+sum(mix.values())+len(smooth)==Q
    return fs,true,mix,smooth

def square(fac,b,z,den,num):
    if any(b%p==0 for p,e in fac):return 0
    divisors=[1]
    for p,e in fac:
        if p<=z:divisors.extend([v*p for v in divisors if v*p<=z])
    return sum(num.get(d,0) for d in divisors)**2
def forensic(row,fs,P,xd,smooth,supp):
    n,b,z=(row[k] for k in ('N','W','z'))
    Q=2*n;L=n*n;den=int(row['weight_common_den']);unit=QLOG*den**2
    co=dict((r,int(v)) for r,v in row['lambda_numerators']);ps=primes(n)
    safe_idx={p:i for i,p in enumerate(ps)}
    k=[0]*len(ps);mw=0;smooth_mass=mixed_mass=prime_mass=0
    G=[[0,0]for _ in range(3)];R=[0,0];Rprof=Counter();Gprof=Counter()
    obs_d=Counter();prime_ok=mix_ok=0
    for i,fac in enumerate(fs):
        m=L+i+1;w=square(fac,b,z,den,co);mw+=w
        for p,e in fac:
            if p<=n:k[safe_idx[p]]+=w*e
        if len(fac)==1 and fac[0][1]==1:
            assert w==den**2;prime_ok+=1;prime_mass+=w
        elif fac[-1][0]>n:
            q,e=fac[-1];assert q>n and e==1
            d=m//q;obs_d[d]+=1
            assert w==square(fac[:-1],b,z,den,co)
            mix_ok+=1;g=0 if d<=z else (2 if len(fac[:-1])==1 and fac[0][1]==1 else 1)
            a,c=logquot(L,d)
            G[g][0]+=w*a;G[g][1]+=w*c;mixed_mass+=w
            for p,e in fac[:-1]:Gprof[p]+=w*e
        else:
            a,c=logquot(m,L);R[0]+=w*a;R[1]+=w*c;smooth_mass+=w
            for p,e in fac:Rprof[p]+=w*e
    assert obs_d==xd and P==prime_ok and len(smooth)==len(fs)-prime_ok-mix_ok
    assert F(mw,den**2)==F(*map(int,row['M']))
    assert k==list(map(int,row['K_log_numerators']))
    # Exact identity as a formal sum of log L and all head-prime logarithms.
    assert prime_mass+mixed_mass==mw-smooth_mass
    assert all(K==Rprof[p]+Gprof[p] for p,K in zip(ps,k))
    gl=sum(x[0] for x in G);gh=sum(x[1] for x in G)
    H=F(*map(int,row['H']));group=[F(*map(int,x))for x in row['H_groups']]
    lo=sum(x[0] for x in G)+P*den*den*logtick(L)[0]
    hi=sum(x[1] for x in G)+P*den*den*logtick(L)[1]
    cb=two(ps,k);bl=mw*logtick(L)[0]-cb[1];bh=mw*logtick(L)[1]-cb[0]
    assert lo<=bh+R[1] and hi>=bl+R[0] and R[0]>=0
    gvals=box(gl,gh,unit)
    for cand in row['mixed_caps'].values():
        assert all(c[1]>=box(*g,unit)[0] for c,g in zip(cand['by_band'],G))
        assert cand['over_H'][1]>=ratio(gl,gh,unit,H)[0]
    return dict(N=n,W=b,P=P,prime_equalities=prime_ok,mixed_equalities=mix_ok,
        smooth_wt=fpair(F(smooth_mass,den**2)),mixed_wt=fpair(F(mixed_mass,den**2)),
        G=gvals,G_over_H=ratio(gl,gh,unit,H),R=box(*R,unit),
        G_by_band=[box(*g,unit)for g in G],H_share_by_band=[box(f.numerator*H.denominator,f.numerator*H.denominator,f.denominator*H.numerator)for f in group],
        observed_G_over_band_H=[ratio(*g,unit,h) if h else None for g,h in zip(G,group)],
        exact_log_identity=True,safe_B_lower_over_H=supp['best_safe_over_H_lower'])
def main():
    sys.set_int_max_str_digits(0)
    fore=json.loads((HERE/'prospective.json').read_bytes());extra=json.loads((HERE/'quotient_audit.json').read_bytes())
    results=[];counts=[];last=None
    for row,y in zip(fore['rows'],extra['rows']):
        n=row['N']
        if last!=n:
            inp=factor_interval(n);fs,P,xd,s=inp;last=n
            counts.append(dict(N=n,P=P,smooth_count=len(s),mixed_quotient_counts=sorted(xd.items())))
        assert n==y['N'] and row['W']==y['W']
        results.append(forensic(row,*inp,y))
    out=dict(evidence_class='CERTIFIED_FINITE',scale=SHOW,rows=results,census=counts)
    (HERE/'physical.json').write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
