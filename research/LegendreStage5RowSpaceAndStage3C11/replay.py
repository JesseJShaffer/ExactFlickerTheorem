"""P4-LEG-V355B. Rebuild everything from the generated source bank, with no reference reads."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
import json
from math import isqrt
from wave_rows import bank, Stage, pulse, placed, stage_three_waves
from weight_check import support, weights, grouped, stage5_band, dual


def upper(s,t,rows,G,lam):
    """Two regimes on the same physical wave pair, including the strict clipping at the top."""
    N=len(rows)
    L,U=t*s.W,(t+2)*s.W-1
    grouped_tri=small=large=Q(0)
    for m,v in lam.items():
        cnt=sum(pulse(m,b) for a,p,b in rows)
        err=v*(cnt-Q(N,m))
        grouped_tri+=abs(err)
        if m<=s.y:
            small+=err
        else:
            charge=0
            if m<(s.y+1)*(s.y+1):
                charge=sum(s.unit[(m*u)%s.W] for u in range((L-1)//m+1,U//m+1))
            assert cnt<=charge
            large+=max(v,0)*charge-v*Q(N,m)
    return N/G+min(N/G,grouped_tri,small+large)


def stage3(s,ps):
    stats,grid,hits=stage_three_waves(s,ps)
    counts={t:tuple(a+b for a,b in zip(stats[t],stats[t+1]))
            for t in range(1,s.end+1) if s.fresh(t)}
    margins={t:P-sp for t,(P,N,sp,d) in counts.items()}
    troughs={t for t,m in margins.items() if (t-1 not in margins or m<margins[t-1])
             and (t+1 not in margins or m<=margins[t+1])}
    assert len(counts)==50336 and len(troughs)==14294
    D=support(s.mid,11)
    G,w=weights(D)
    lam=grouped(D,w,G)
    assert set(D)=={1,11} and G==Q(11,10) and w[11]==-1 and dict(lam)=={1:1,11:-1}
    U=support(s.mid,37)
    H,v=weights(U)
    full=grouped(U,v,H)
    digest=sha256()
    slack_hist=Counter()
    raw_fail=[]
    double_fail=[]
    off={}
    for t,(P,N,sp,d) in counts.items():
        # Evaluate the exact signed branch, including the two other alternatives in the min.
        err=lam[11]*(d-Q(N,11))
        budget=min(N/G,abs(err),err)
        assert 0<=d<=N and N/G+budget==N-d and budget==err
        slack=P-N+d
        assert slack>0 and sp<=N-d
        slack_hist[slack]+=1
        if N>=P:
            raw_fail.append(t)
        if 2*N>=H*P:
            double_fail.append(t)
            gap=P-upper(s,t,grid[t]+grid[t+1],H,full)
            if gap<=0:
                off[t]=gap
        digest.update(f'{t},{P},{N},{sp},{d},{int(t in troughs)},{slack}\n'.encode())
    tight=[t for t,(P,N,_,d) in counts.items() if P-N+d==min(slack_hist)]
    fail_trough=sorted(troughs.intersection(off))
    assert min(slack_hist)==1 and tight==[54924,55568] and set(tight)<=troughs
    assert len(raw_fail)==4 and len(double_fail)==155 and len(troughs.intersection(double_fail))==133
    assert len(fail_trough)==13
    checks=sorted(set(tight).union(off,raw_fail))
    examples=[]
    for t in checks:
        rows,info=placed(s,t,ps)
        assert sorted(grid[t]+grid[t+1])==rows
        assert counts[t]==(info['blockPure'],len(rows),info['spill4'],sum(pulse(11,b) for a,p,b in rows))
        assert upper(s,t,rows,G,lam)==len(rows)-counts[t][3]
        if t in tight:
            info.update(div11=counts[t][3],slack=1)
            examples.append(info)
    return dict(stage=s.bounds(),starts=len(counts),troughs=len(troughs),placed_source_hits=hits,
                checked_by_both_routes=checks,per_start_sha256=digest.hexdigest(),
                EFT_ON=dict(cut=11,G=G,least_slack=min(slack_hist),least_trough_slack=min(counts[t][0]-counts[t][1]+counts[t][3] for t in troughs),
                            tight=tight,all_pass=sum(slack_hist.values()),trough_pass=len(troughs),
                            examples=examples,histogram=dict(slack_hist)),
                EFT_OFF=dict(cut=37,G=H,twice_main_fail=len(double_fail),
                             twice_main_trough_fail=len(troughs.intersection(double_fail)),
                             budget_fail=len(off),budget_fail_slacks=off,trough_fail=fail_trough,
                             unscreened_fail_starts=raw_fail))


def serialize(obj):
    if isinstance(obj,Q):
        return [obj.numerator,obj.denominator]
    raise TypeError(type(obj).__name__)


def reject(token):
    raise ValueError(token)


def main():
    assert __debug__
    ceiling=Stage(5,bank(420)).U
    ps=bank(isqrt(ceiling))
    stages={n:Stage(n,ps) for n in (3,4,5)}
    assert all(s.U<=ceiling for s in stages.values())
    band=stage5_band(stages[5])
    small=stage3(stages[3],ps)
    tests=[]
    for n,t in ((4,294800),(4,811944),(5,18306703)):
        s=stages[n]
        rows,info=placed(s,t,ps)
        cuts=(35,117,250) if n==4 else (91,317,412)
        info['dual']=[dual(rows,info,s,c) for c in cuts]
        tests.append(info)
    assert [(v['blockPure'],v['cap2Card'],v['spill4']) for v in tests]==[
        (230,72,50),(177,114,85),(2088,1210,730)]
    runs=[run for v in tests for run in v['dual']]
    out=dict(mission="P4-LEG-V355B-STAGE5-ROWSPACE-STAGE3-C11",all_checks_ok=True,
             rationals="[numerator, denominator]",stage5=band,stage3=small,physical=tests,
             m_abs_improves=sum(run['abs_inv_improves'] for run in runs),
             native_operator_receipts=dict(extendBankLead=len(ps),
                 active_band_patterns=sum(r['all_patterns'] for r in band['EFT_ON']),
                 cap2_triples=sum(v['cap2Card'] for v in tests),
                 labelled_slice_checks=sum(run['active'] for run in runs),
                 quotient_lift_checks=sum(run['quotient_lift_checks'] for run in runs),
                 freshGaps3=small['starts'],dualTrough3=small['troughs'],
                 placed_conditioned_hits=small['placed_source_hits']))
    encoded=json.dumps(out,sort_keys=True,default=serialize,allow_nan=False,indent=2)
    assert json.loads(encoded,parse_float=reject,parse_constant=reject)['all_checks_ok']
    print(encoded)


if __name__=='__main__':
    main()
