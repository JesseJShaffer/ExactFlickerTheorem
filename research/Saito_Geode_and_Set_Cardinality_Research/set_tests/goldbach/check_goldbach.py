"""Regression checks. Direct enumeration lives only in the independent small/one-row oracle."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from math import gcd, isqrt
from pathlib import Path
from quotas import ClearSet, Progression, Stats, evaluate, next_owners
from transport import domain, evaluate_transport

HERE=Path(__file__).resolve().parent


def trial_prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def literal_row(M,ell):
    a,b=domain(M,ell)
    return {k for k in range(a,b+1)
            if trial_prime(k) and gcd(2*M-ell*k,6)==1 and not trial_prime(2*M-ell*k)}


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    refs=json.loads((HERE/'reference.json').read_text())['rows']
    totals=[0]*4
    for ref in refs:
        M,ell=ref['M'],ref['ell']
        row=evaluate(M,ell)
        assert row['counts']==ref['counts'] and row['seeds']==ref['seeds'] and row['quota']==ref['quota']
        debits=json.dumps(row['debits'],separators=(',',':')).encode()
        assert sha256(debits).hexdigest()==ref['per_owner_sha256']
        frame=evaluate_transport(M,ell)
        fields=('retained','released','entered','old_only','new_only')
        assert [frame[k] for k in fields]==ref['turnover']
        totals=[v+x for v,x in zip(totals,row['counts'])]
    tiny=turns=0
    for M in range(2,161):
        for ell in next_owners(M,3):
            old=literal_row(M,ell)
            assert evaluate(M,ell)['quota']==len(old),(M,ell,'row')
            tiny+=1
            if ell<=isqrt(M):
                continue
            new=literal_row(M+1,ell)
            a0,b0=domain(M,ell)
            a1,b1=domain(M+1,ell)
            a,b=max(a0,a1),min(b0,b1)
            s={k for k in old if a<=k<=b}
            t={k for k in new if a<=k<=b}
            f=evaluate_transport(M,ell)
            assert [f[k] for k in fields]==[len(s&t),len(s-t),len(t-s),len(old-s),len(new-t)],(M,ell,'frame')
            turns+=1
    # A large translated starting point and 10^35 complete periods.
    heads=((2,(0,)),(3,(0,1)),(5,(1,3)),(7,(0,)),(11,(2,5)),(13,(1,4)))
    start=35*10**70+2
    stride=35
    cycles=10**35
    period=2*3*11*13
    mass=1*1*9*11
    tail_length=47
    length=cycles*period+tail_length
    stats=Stats()
    pred=ClearSet(heads,stats)
    total=pred.cardinality(Progression(start,stride,start+stride*(length-1)))
    tail=sum(all((start+stride*i)%p not in fs for p,fs in heads) for i in range(tail_length))
    assert total==cycles*mass+tail and stats.complete_periods_folded==cycles
    crt_cases=0
    for start0 in (-13,0,17):
        for delta in (1,2,5,7,11,22,35,210):
            for length0 in (0,1,2,101,501):
                ap=Progression(start0,delta,start0+delta*(length0-1))
                expected=sum(all((start0+i*delta)%p not in fs for p,fs in heads) for i in range(length0))
                assert pred.cardinality(ap)==expected
                crt_cases+=1
    h=20831323
    M_gap=h*h+1
    owners=next_owners(M_gap,3)
    assert owners==[20831533,20831557,20831593] and all(p>h+200 for p in owners)
    M_new=1000000007
    (ell,)=next_owners(M_new,1)
    extra=evaluate(M_new,ell)
    actual=len(literal_row(M_new,ell))
    assert extra['quota']==actual==1285
    out={'frozen_rows_matching_all_four_counts_all_r_slices_seeds_and_frame_turnover':len(refs),
         'totals':totals,'quota':sum(totals[:2])-sum(totals[2:]),
         'small_direct_row_checks':tiny,'small_frame_checks':turns,
         'noncoprime_CRT_and_clip_regressions':crt_cases,
         'arbitrary_width':{'start':str(start),'stride':stride,'period':period,
                            'complete_periods':str(cycles),'mass_per_period':mass,
                            'residual_length':tail_length,'residual_mass':tail,'exact_count':str(total)},
         'hardcoded_plus_200_failure':{'M':M_gap,'horizon':h,'next_three':owners},
         'out_of_sample_direct_crosscheck':{'M':M_new,'ell':ell,'interval':extra['interval'],
                                           'four_terms':extra['counts'],'quota':actual}}
    doc=json.dumps(out,indent=2)+'\n'
    if args.output:
        args.output.write_text(doc)
    else:
        print(doc,end='')


if __name__=='__main__':
    main()
