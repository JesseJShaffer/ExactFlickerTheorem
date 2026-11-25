#!/usr/bin/env python3
"""Exact PA conditioned upper-tail capacities and +6 shared-address transport.
Finite audit; no upper exact PA/LPF labels used to produce bounds.
"""
from fractional import *
from itertools import combinations


def ray(E,u,p,L,U):
    hi=min(U,(E-u-p*p)//12)
    r=(E-u)*pow(12,-1,p)%p
    f=L+(r-L)%p
    return np.arange(f,hi+1,p,dtype=np.int64) if f<=hi else np.empty(0,np.int64)


def screen(E,us,i,P,z):
    """Exact lower PA known; upper early divisibility screen only. All endpoints > z."""
    keep=np.ones(len(i),bool)
    for u in us:
        x=E-(12*i+u); assert np.all(x>z)
        for p in P:
            if p>z:break
            keep &= (x%p!=0)
    return keep


def owner_marginal(E,u,i,bank,P,z):
    """Only proper clipped rays and occupied-screened donor positions.
    Post-cube tail hits are disjoint on each arm. Return count prefix and source counts.
    No upper prime label lookup, no pairwise CRT."""
    L=int(i[0]); U=int(i[-1]); counts=np.zeros(len(i),np.int64); sources=Counter()
    for p in P:
        if p<=z:continue
        if p*p>E-12*L-u:break
        ix=ray(E,u,p,L,U)-L;ix=ix[bank[ix]]
        if len(ix):counts[ix]+=1;sources[p]+=len(ix)
    assert counts.max(initial=0)<=1
    return counts,sources


def block_cap(counts,banksize,step):
    return sum(min(int(v[l:l+step].sum()) for v in counts) for l in range(0,banksize,step))


def macro_cap(E,i,u,counts):
    X=E//12; k=np.minimum(6,(12*i+u-1)//X)
    return sum(min(int(v[k==j].sum()) for v in counts) for j in range(7))


def evaluate(r,g,P):
    E,H=int(r['E']),int(r['H']);u,v=map(lambda s:int(s[1:]),r['lower_pair'].split('/'));z=int(r['cube_cut']);lo=max(3,E-H+1) if H else 3;M=E//2
    L=max(0,ceildiv(lo-u,12),ceildiv(lo-v,12));U=min((M-u)//12,(M-v)//12);i=np.arange(L,U+1,dtype=np.int64)
    a,b=12*i+u,12*i+v;x,y=E-a,E-b
    lower=g['PA'][a]&g['PA'][b]; bank=lower&screen(E,[u,v],i,P,z)
    A=int(bank.sum());assert A==int(r['joint_screened_donors'])
    # Raw CRT ceiling, then exact lower occupancy, then dense upper guard. Last is EXACT not a new bound.
    raw=low=screened=0;ps=[p for p in P if z<p<=math.isqrt(E-lo)]
    for p in ps:
        rp=(E-u)*pow(12,-1,p)%p
        for q in ps:
            if p==q:continue
            V=min(U,(E-u-p*p)//12,(E-v-q*q)//12)
            if V<L:continue
            rq=(E-v)*pow(12,-1,q)%q;m=p*q;rr=rp+p*((rq-rp)*pow(p,-1,q)%q);f=L+(rr-L)%m
            if f>V:continue
            ix=np.arange(f,V+1,m,dtype=np.int64)-L
            raw+=len(ix);low+=int(lower[ix].sum());screened+=int(bank[ix].sum())
    cs,sp=owner_marginal(E,u,i,bank,P,z);ct,sq=owner_marginal(E,v,i,bank,P,z)
    marg=min(int(cs.sum()),int(ct.sum()));macro=macro_cap(E,i,u,[cs,ct]);b16=block_cap([cs,ct],len(i),16);b4=block_cap([cs,ct],len(i),4)
    # Can compute all counts from floor rays; block width fixed as audit control, not an all-scale rule.
    actual=int((bank&~g['PA'][x]&~g['PA'][y]).sum());assert actual==screened==int(r['actual_double_fail'])
    assert raw==int(r['raw_CRT_cap']) and raw>=low>=screened and min(marg,macro,b16,b4)>=actual
    # Both upper products differ by <=10. Their full factor supports must be disjoint here.
    for j in np.flatnonzero(bank&~g['PA'][x]&~g['PA'][y]):
        assert not ({p for p,d in g['support'][x[j]]}&{p for p,d in g['support'][y[j]]})
    return dict(E=E,H=H,family=r['family'],pair=r['lower_pair'],z=z,cells=len(i),lower_occupied=int(lower.sum()),screened_supply=A,raw_CRT=raw,PA_conditioned_CRT=low,fully_conditioned_CRT=screened,marginal_cap=marg,macro_cap=macro,block16_cap=b16,block4_cap=b4,actual_double_fail=actual,marginal_good_floor=A-marg,macro_good_floor=A-macro,block16_good_floor=A-b16,block4_good_floor=A-b4)


def pair_step(E,H,u,v,g,P):
    assert v-u==6
    # Common physical lower carrier for E and E+6. Old reflected endpoints below H if clipped.
    lo=max(3,E+6-H+1) if H else 3;M=E//2
    L=max(0,ceildiv(lo-u,12),ceildiv(lo-v,12));U=min((M-u)//12,(M-v)//12)
    if U<L:return None
    i=np.arange(L,U+1,dtype=np.int64);a=12*i+u;b=a+6;x=E-a;z=cbrt(E+6)
    lower=g['PA'][a]&g['PA'][b]
    # Three distinct physical upper addresses: x-6,x,x+6. Middle is reused.
    bank=lower&screen(E,[v,u,u-6],i,P,z);A=int(bank.sum());
    # In this certificate, the three margins are computed independently, on SAME joint bank.
    c0,s0=owner_marginal(E,v,i,bank,P,z);c1,s1=owner_marginal(E,u,i,bank,P,z);c2,s2=owner_marginal(E+6,u,i,bank,P,z)
    # Triple windows overlap at one endpoint for adjacent cells, never on same parity of i.
    # At most floor(number of failed distinct upper addresses / 3) per disjoint parity.
    # Compute union capacity without upper prime labels: merge middle and adjacent reused endpoints.
    # Under odd rail j=(x-r)/6, all 3 are consecutive; neighboring centers 2 apart.
    # For a triple-failure family of k centers, the union has at least 2k+1 elements (if k>0).
    # Split center/endpoint capacities; count each physical endpoint once using congruence union.
    U0=set();M0=set()
    for j in np.flatnonzero(c0):U0.add(int(x[j]-6))
    for j in np.flatnonzero(c2):U0.add(int(x[j]+6))
    for j in np.flatnonzero(c1):M0.add(int(x[j]))
    assert not U0&M0
    unioncap=max(0,(len(U0)+len(M0)-1)//2)
    endcap=max(0,len(U0)-1)
    marg=min(int(c0.sum()),int(c1.sum()),int(c2.sum()));macro=macro_cap(E,i,u,[c0,c1,c2]);b16=block_cap([c0,c1,c2],len(i),16)
    # Separate block bound from interval length only, not observed triple failure status.
    cap=min(marg,unioncap,endcap,macro,b16)
    old=bank&~g['PA'][x-6]&~g['PA'][x];new=bank&~g['PA'][x]&~g['PA'][x+6];bad=old&new
    actual=int(bad.sum());assert actual<=cap
    # no common prime factor among three rough products (differences 6 and 12).
    union=set();factor_checks=0;total_mult=0;distinct_factor_min=6
    for j in np.flatnonzero(bad):
        vals=[int(x[j]+d) for d in (-6,0,6)];ss=[{p for p,d in g['support'][y]} for y in vals]
        assert all(g['Omega'][y]==2 for y in vals) and all(not p&q for p,q in combinations(ss,2))
        # Consecutive upper rails alternate; exactly one or two R1 addresses at most.
        assert sum(y%12==1 for y in vals)<=2
        assert sum(math.isqrt(y)**2==y for y in vals)<=1 # odd squares are 1 mod 8
        n=sum(map(len,ss));assert n>=5;
        if all(y%12!=1 for y in vals):assert n==6
        distinct_factor_min=min(distinct_factor_min,n)
        union.update(vals);factor_checks+=1;total_mult+=sum(int(g['Omega'][y]) for y in vals)
    if actual:assert len(union)>=2*actual+1
    # exact PA-PA counts are separate; earlier screen is diagnostic only.
    oldhits=bank&(g['PA'][x-6]|g['PA'][x]);newhits=bank&(g['PA'][x]|g['PA'][x+6]);assert int((oldhits|newhits).sum())==A-actual
    return dict(E=E,H=H,family=f'E{E%12:02}',next_family=f'E{(E+6)%12:02}',pair=f'R{u}/R{v}',z=z,lower_occupied=int(lower.sum()),screened_supply=A,old_double_fail=int(old.sum()),next_double_fail=int(new.sum()),triple_fail=actual,margin_cap=marg,macro_cap=macro,block16_cap=b16,distinct_upper_endpoint_cap=endcap,distinct_upper_union_cap=unioncap,coupled_cap=cap,good_over_two_targets_floor=A-cap,actual_good_over_two_targets=A-actual,distinct_failed_addresses=len(union),factor_disjoint_checks=factor_checks,factor_multiplicity=total_mult,min_distinct_factors=(distinct_factor_min if actual else 0))


def main():
    P=seed(5039);P8=promote(7,P);g=grid(40320,P8,40344);audit_grid(g)
    old=list(csv.DictReader((ROOT/'v27_joint.csv').open()));fixed=[evaluate(r,g,P8) for r in old];steps=[]
    for E,H in sorted({(int(r['E']),int(r['H'])) for r in old}):
        for u,v in combinations([u for u,b in lanes(E%12)],2):
            if v-u!=6:continue
            r=pair_step(E,H,u,v,g,P8)
            if r:steps.append(r)
    write(ROOT/'conditioned_capacity.csv',fixed);write(ROOT/'parent_step.csv',steps)
    summary=[]
    for e in range(0,12,2):
        F=[r for r in fixed if r['family']==f'E{e:02}'];S=[r for r in steps if r['family']==f'E{e:02}']
        summary.append(dict(family=f'E{e:02}',fixed_records=len(F),fixed_supply=sum(r['screened_supply'] for r in F),raw_CRT=sum(r['raw_CRT'] for r in F),PA_CRT=sum(r['PA_conditioned_CRT'] for r in F),marginal_cap=sum(r['marginal_cap'] for r in F),macro_cap=sum(r['macro_cap'] for r in F),block16_cap=sum(r['block16_cap'] for r in F),block4_cap=sum(r['block4_cap'] for r in F),actual_double_fail=sum(r['actual_double_fail'] for r in F),step_records=len(S),step_supply=sum(r['screened_supply'] for r in S),step_cap=sum(r['coupled_cap'] for r in S),step_actual_fail=sum(r['triple_fail'] for r in S)))
    write(ROOT/'species_summary.csv',summary)
    rec=dict(fixed_records=len(fixed),fixed_nonempty=sum(r['screened_supply']>0 for r in fixed),positive_raw=sum(r['screened_supply']>r['raw_CRT'] for r in fixed),positive_PA_CRT=sum(r['screened_supply']>r['PA_conditioned_CRT'] for r in fixed),**{f'positive_{k}':sum(r['screened_supply']>r[k] for r in fixed) for k in ('marginal_cap','macro_cap','block16_cap','block4_cap')},positive_exact=sum(r['screened_supply']>r['actual_double_fail'] for r in fixed),step_records=len(steps),step_nonempty=sum(r['screened_supply']>0 for r in steps),step_positive=sum(r['good_over_two_targets_floor']>0 for r in steps),step_actual_positive=sum(r['actual_good_over_two_targets']>0 for r in steps),step_actual_triple_fail=sum(r['triple_fail'] for r in steps),step_cap=sum(r['coupled_cap'] for r in steps),step_marginal=sum(r['margin_cap'] for r in steps),step_improved=sum(r['coupled_cap']<r['margin_cap'] for r in steps))
    (ROOT/'audit.json').write_text(json.dumps(rec,indent=2)+'\n');print(rec)
    for k in ('screened_supply','raw_CRT','PA_conditioned_CRT','fully_conditioned_CRT','marginal_cap','macro_cap','block16_cap','block4_cap','actual_double_fail'):print(k,sum(r[k] for r in fixed))
    print('steps',sum(r['screened_supply'] for r in steps),sum(r['old_double_fail'] for r in steps),sum(r['next_double_fail'] for r in steps),sum(r['actual_good_over_two_targets'] for r in steps));print(*summary,sep='\n')
if __name__=='__main__':main()
