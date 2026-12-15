"""Read each physical slot by #171 / #088 / #026 and independently by columns."""
from bisect import bisect_right
from collections import Counter, defaultdict
from hashlib import sha256
import json
from math import isqrt, prod
from pathlib import Path
import sys

HOME = Path(__file__).resolve().parent
sys.path.insert(0, str(HOME.parent))
from replay import frozen, cube_root, pulse, registers
from rank_replay import collect
from stage_replay import report
from signed_replay import signed_checks
from root_replay import root_batch
from ladder_replay import ladder_batch
from complement_replay import complement_batch
from catalan_replay import catalan_batch
from phase_transport_replay import phase_batch


def lifted(U,p,q):
    a, b = divmod(U,q)
    d, c = divmod(a,p)
    rem = b + q*c
    assert rem < p*q and p*q*d+rem == U
    if d and not d&1:
        d -= 1
    return p*q*d, d, rem


def independent_columns(N, y, z, bank, clear):
    """Reverse short divisors. At the fourth-root cut use only the small bank."""
    X, U = N*N, N*N+2*N
    high_head = y == isqrt(N)
    source = defaultdict(list)
    if high_head:
        short = bank[:bisect_right(bank,y)]
        candidates = (p for p in range(y+1, N+1) if all(
            not pulse(k,p) for k in short))
    else:
        candidates = iter(bank[bisect_right(bank,y):bisect_right(bank,N)])
    for p in candidates:
        for u in range(X//p+1, U//p+1):
            x = p*u
            if x in clear:
                source[x].append(p)
    return source


def read(n, W, verify_grid=False):
    L,U = n*n,n*n+2*n
    z, s = cube_root(U),isqrt(n)
    bank = frozen(max(n,17))
    thresholds = sorted({n//(z+1),s})
    head = [p for p in bank if pulse(p,W)]
    assert prod(head)==W and W%2==0
    rows = {}
    planes = {y: defaultdict(Counter) for y in thresholds}
    events = {y: {} for y in thresholds}
    trace = {}
    for x,high,hits in collect(n,bank,pulse):
        if not all(not pulse(p,x) for p in head):
            continue
        assert x <= U and x > L
        assert all(pulse(p,x) for p in hits) and prod(prod([p]*e) for p,e in hits.items())==x
        k,j,_,ell,_,shared,B=registers(hits)
        rank,depth = k+j+ell-shared,k+2*B+3*ell
        tier = 'P-'+str(depth) if rank==depth else 'repeat-'+str(depth)+'/'+str(rank)
        f=[p for p,e in hits.items() for _ in range(e)]
        assert f==sorted(f)
        # All ordered cuts, including repeated factors.
        a = 1
        for i,p in enumerate(f[:-1],1):
            a *= p
            b = x//a
            assert prod([a]*depth) <= prod([U]*i)
            assert prod([L]*(depth-i)) < prod([b]*depth)
            assert (a<=n)==(b>n)
        assert (max(hits)>n)==(high>1)
        t,r=divmod(x,W)
        if min(hits)<=thresholds[0]:
            continue
        lo=[p for p in hits if p<=z]
        up=[p for p in hits if z<p<=n]
        rows[x]=(lo,up,depth,tier)
        for y in thresholds:
            if min(hits)<=y:
                continue
            S,T = len(lo),len(up)
            assert n < (y+1)*(z+1)
            assert (T<2 or S==1) and (S<2 or T<=1)
            gap = max(S-1,0) if T==0 else 0
            D = prod(prod([p]*hits[p]) for p in lo)
            m = sum(hits[p] for p in lo)
            low_only = max(S-1,0) if D <= n or D==x else 0
            assert low_only == gap
            if S>=2:
                assert U < D*(z+1)*(z+1)
                assert T == int(n<D<x)
                if n < (y+1)*(y+1)*(y+1):
                    assert m<=5 and (D<=n)==(m==2 and D<=n)
                    assert (D==x)==(m>=4)
            if U < D*(z+1)*(z+1):
                assert T == int(n<D<x)
            assert 1 + S*T + gap == (depth==1) + S + T
            if y==s:
                assert not gap and depth<=3
                if depth>1:
                    assert (depth==2)==(high>n)
            for p in lo:
                for q in up:
                    xx,d,rem = lifted(U,p,q)
                    assert n < p*q and x==xx and (p,q) not in events[y]
                    events[y][p,q]=x
                    if 'mixed' not in trace:
                        trace['mixed']=dict(x=x,wave=t,slot=r,p=p,q=q,cofactor=d,
                            endpoint=U,remainder=rem,bank=y,layer=tier)
            if x in (44113,44323,44137,125,343):
                trace[str(x)]=dict(wave=t,slot=r,lower=lo,upper=up,exterior=high,layer=tier,
                    factors=list(hits.items()),indexed=[k,j,ell,shared,B],cross=S*T)
            cell=planes[y][t]
            cell.update(dict(clear=1,lower=S,upper=T,cross=S*T,missed=gap,primes=int(depth==1)))
            cell[tier]+=1
            if low_only:
                cell['paid_'+('exterior' if D<=n else 'internal')+'_'+tier]+=low_only
            if S>=2:
                cell['resolved_two_lower']+=1
                cell['low_depth_'+str(m)]+=1
            if s>y and (D<=n or D==x) and low_only and tier not in trace:
                trace[tier] = dict(x=x,wave=t,slot=r,lower_product=D,cofactor=x//D,lower=lo,
                    valuations=[hits[p] for p in lo],multiplicity=m,credit=low_only)
    summaries={}
    for y in thresholds:
        clear={x for x,(lo,up,depth,tier) in rows.items() if not lo or lo[0]>y}
        source=independent_columns(n,y,z,bank,clear)
        assert all(source[x]==rows[x][0]+rows[x][1] for x in clear)
        if verify_grid:
            # All columns are generated from the unlabelled bank at the fourth-root cut.
            generated={(p,q):lifted(U,p,q)[0] for p in bank if y<p<=z
                       for q in bank if z<q<=n and lifted(U,p,q)[0] in clear}
            assert generated == events[y]
        total=Counter()
        for counts in planes[y].values():
            total.update(counts)
        assert total['cross']==len(events[y])
        for cell in [total,*planes[y].values()]:
            cell['OFF']=cell['clear']-cell['lower']-cell['upper']
            cell['ON']=cell['OFF']+cell['cross']
            assert cell['ON']+cell['missed']==cell['primes']
        summary=dict(total=total)
        if len(planes[y])<=5:
            summary['waves']=planes[y]
        summaries[y]=summary
    return dict(W=W,cube=z,heads=summaries,trace=trace)


def main():
    samples=[(11,6),(18,6),(30,30),(210,210),(2310,2310),
             (30030,30030),(510510,510510)]
    out={n:read(n,W,n<=2310) for n,W in samples}
    for n in range(2,151):
        read(n,2,True)
    stages=[report(n) for n in [3,4,5,6]]
    signed={n:signed_checks(n) for n in (210,2310,10007,30030,100003,510510)}
    catalan=catalan_batch()
    faces=complement_batch()
    phase=phase_batch()
    payload=dict(all_checks_ok=True,phase=phase,catalan=catalan,faces=faces,roots=root_batch(),ladder=ladder_batch(),signed=signed,stages=stages,first_shell=2,full_grid_through=150,
        native_operator_receipts={
            "phase_columns":sum(d["terms_checked"] for d in phase["scaled_rays"]),
            "complement_faces":sum(d["counts"]["ON_witnesses"] for d in faces),
            "catalan_two_lane_cells":sum(d["cells"] for d in catalan),
            "PrimeEX_physical_shell_rows":sum(2*n for n,W in samples)+sum(2*n for n in range(2,151)),
            "signed_joint_head_checks":len(signed),
            "mixed_quotient_double_wave_stages":len(stages),
            "reciprocal_screen_reads":sum(len(result["heads"]) for result in out.values())},
        operator_provenance={
           'phase':'phase_transport_replay.credited verifies signedChange by disjoint first labels, direct wOrthZ through 2310 and the short_credit_paid test. scaled_rays compares #163 clips with #088 placements and the lifted_head_gram energy. tower reads every power through b squared.',
           'faces':'complement_replay.paired uses pulse at both complementary divisors and independently clips each face. See face_count_swap.',
           'meter':'catalan_replay.catalan recovers counts by indexed #026 sign cells via catalanWeightQ_mul and catalan_card_bracket, then reads P-2 columns independently. OFF pools signed arms.',
           'cofactor':'#171 generated_pulse_read, #088 peel and #026 indexed RSC via collect and registers',
           'ordered':'reciprocal_ordered_power_cut at all ordered splits including repetitions',
           'on':'mixed_address_exact via #163 lifted_quotient_remainder_identity, crossed_wave_balance',
           'off':'same screened carrier counting sources without cross credit',
           'secondary':'short_pulse_proper from divisor columns and the fourth-root bank',
           'orders':'ladder_replay.simultaneous and branch compare #171 full PrimeEX against independent quotient clips. OFF bills the whole gap strike, ON keeps the residual exterior and the #026 trace. Verify composite_one_order, root_room, weighted_columns and exterior_cost.',
           'roots':'root_replay.rung and check read the ordered PrimeEX multiset, verify ordered_peel_envelope and positive_root_debit on the same addresses and preserve the wave, slot, first strike, and cofactor',
           'absorption':'lower-only full PrimeEX product D, verified against the disjoint mixed pair count',
           'repayment':'rectangle_account, upper_credit_or_unread and the F47 double-wave read in stage_replay.py',
           'signed':'signed_shell.shell reads all four bands. signed_columns.head_data independently swaps the axes',
           'joint':'signed_replay.coupled verifies total_head_change, adverse_energy_floor and middle_return_balance on the same addresses',
           'gram':'signed_replay.cofactor_energy computes every wOrthZ product on sheared clips and checks column_gram_limit',
           'references':{f:sha256((HOME.parent/f).read_bytes()).hexdigest()
                         for f in ['replay.py','rank_replay.py']}},shells=out)
    print(json.dumps(payload,sort_keys=True,indent=2))


if __name__=='__main__':
    main()
