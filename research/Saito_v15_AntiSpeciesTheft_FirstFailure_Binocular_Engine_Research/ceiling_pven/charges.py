"""Exact prime-log charge vectors with directed rational bounds on every stated comparison."""
from fractions import Fraction as F
from functools import cache
from pathlib import Path
import json,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'species_lp'))
from groups import partition,species,NAMES
from arithmetic import log_interval,SCALE,primes_to
from census import shell
T=1<<66

def ceil(x):return -((-x.numerator)//x.denominator)
def tick(pair):return [int(pair[0]*T//1),ceil(pair[1]*T)]
def interval(a,b):return F(a,SCALE),F(b,SCALE)
def hpart(n,ds):
    q=2*n;hp=1<<120
    low=sum((q*hp)//d for d in ds)
    upper=sum(-((-q*hp)//d) for d in ds)
    return F(low,hp),F(upper,hp)
def primes_of_counts(n,selected,xs,head):
    # Exact product of the multipliers, stored as exponents of the head primes.
    selected=set(selected);out=[]
    for p in head:
        power=p;count=0
        while power<=n:
            count+=sum(xs[d] for d in range(power,n+1,power) if d in selected)
            power*=p
        if count:out.append([p,count])
    return out

def conservation(n):
    xs,vs,P,smooth=shell(n);L=n*n;Q=2*n
    low,high=log_interval(L)
    base=interval(low,high)
    lo=[0]*(n+1);hi=lo.copy()
    for d in range(2,n+1):
        ld,hd=log_interval(d)
        lo[d]=xs[d]*(low-hd);hi[d]=xs[d]*(high-ld)
    G=interval(sum(lo),sum(hi))
    K0=K1=0
    for p,e in vs.items():
        lp,hp=log_interval(p);K0+=e*lp;K1+=e*hp
    B=interval(Q*low-K1,Q*high-K0)
    R=(max(F(0),P*base[0]+G[0]-B[1]),P*base[1]+G[1]-B[0])
    assert R[0]>=0 and R[1]<base[0]
    exact={};families={}
    schemes=['GlobalSpec','Dyad5Spec']
    if n>=64 and not(n&(n-1)):
        schemes+=['Heron'+str(k) for k in (2,3,4,6)]
    for family in schemes:
        groups=partition(n,family)
        assert sorted(d for ds in groups.values() for d in ds)==list(range(2,n+1))
        grid={}
        for name,ds in groups.items():
            h=hpart(n,ds);g=interval(sum(lo[d]for d in ds),sum(hi[d]for d in ds))
            ratio=(g[0]/h[1],g[1]/h[0]);grid[name]={'h':h,'g':g,'ratio':ratio,'size':len(ds),'range':[ds[0],ds[-1]]}
            if family=='GlobalSpec':
                exact[name]={'L_exponent':sum(xs[d] for d in ds),'subtracted_prime_exponents':primes_of_counts(n,ds,xs,vs),'charge_ticks':tick(g)}
        H=tuple(sum(row['h'][j]for row in grid.values()) for j in (0,1))
        C=tuple(max(row['ratio'][j]for row in grid.values()) for j in (0,1))
        cap=(H[0]*C[0],H[1]*C[1])
        lower=max(0,ceil((B[0]-cap[1])/base[1]) if B[0]>=cap[1] else 0)
        slack=(max(F(0),cap[0]-G[1]+R[0]),cap[1]-G[0]+R[1])
        discounted=(B[0]-G[1])/base[1]
        assert ceil(discounted)==P and lower<=P
        assert (slack[1]<base[0] and lower==P) or (slack[0]>=base[1] and lower<P) or (lower==P==0)
        pp=[row['ratio'] for name,row in grid.items() if name.startswith('P_pven')]
        families[family]={'common_C_ticks':tick(C),'Pven_prime_max_ticks':tick(tuple(max(a[j]for a in pp) for j in (0,1)))if pp else None,
                          'common_lower':lower,'exact_group_lower':P,'slack_plus_R_ticks':tick(slack),
                          'recovers_P_before_zero_clamp':slack[1]<base[0],
                          'maximizer_groups':[name for name,row in grid.items()if row['ratio'][1]>=C[0]],
                          'groups':{name:{'members':v['size'],'first_last':v['range'],'load_ticks':tick(v['ratio']),'charge_ticks':tick(v['g'])} for name,v in grid.items()}}
    for name in NAMES:exact.setdefault(name,{'L_exponent':0,'subtracted_prime_exponents':[],'charge_ticks':[0,0]})
    return {'N':n,'P':P,'smooth_count':smooth,'mixed_count':sum(xs),'L_log_ticks':tick(base),'R_ticks':tick(R),'B_ticks':tick(B),'sum_G_ticks':tick(G),
            'nonzero_mixed_slices':[[d,xs[d]]for d in range(2,n+1)if xs[d]],'physical_head_valuations':[[p,e]for p,e in vs.items()if e],'exact_five_log_monomials':exact,'families':families}

def main():
    sizes=sorted(set(range(2,129))|{1<<k for k in range(5,16)})
    rows=[conservation(n)for n in sizes]
    out={'evidence_class':'CERTIFIED_FINITE','stage':'post_census','tick_denominator':T,'rows':rows,
         'exact_slack_expression':'R-Sum(G_a)+H*max_{j}G_j/H_j; H_j=2N sum_{d in group j}1/d; G_j=sum x_d ln(L/d). Mixed multiplier counts from exactly reproduced shell floor slices.',
         'distinct_N':len(sizes),'small_consecutive':127,'dyadic':11}
    (HERE/'receipt.json').write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
