"""Integer/Fraction replay of the twin-rail clock, covariance and closed cyclic histogram."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
import json
from math import prod
from pathlib import Path
import os
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "wake_lift.cpp"
SCALE = 10_000_000_000_000_000_000  # common denominator for outward rational bounds
THETA = F(13, 20)


def pulse(q, x):
    """#016, positive physical addresses."""
    return x//q - (x-1)//q


def bank_to(top):
    """#171 extendBankLead on frozen prefixes."""
    m, bank = 2, [2]
    while m < top:
        t = min(m*m, top)
        addition = [x for x in range(m+1, t+1)
                    if all(q*q > x or not pulse(q, x) for q in bank)]
        bank.extend(addition)
        m = t
    return tuple(bank)


def rat(x):
    return [x.numerator, x.denominator]


def rails(k):
    assert k >= 1
    return 6*k-1, 6*k+1


def exact_depth(x, p):
    e = 0
    while (x//p)*p == x:
        x //= p
        e += 1
    return e


def bitmap(A, factors):
    """Wave zero plus a full 100 translations, independently read by division."""
    B = A//6
    assert B*6 == A
    levels = {}
    for p in factors:
        pe, powers = p, []
        while pulse(pe, A):
            powers.append(pe)
            pe *= p
        levels[p] = powers
    assert prod(v[-1] for v in levels.values()) == A
    tests = frozen = plus_locks = over_boundary = 0
    for r in range(1, B+1):
        for side, slot in enumerate(rails(r)):
            for p, powers in levels.items():
                clipped = sum(pulse(d, slot) for d in powers)
                assert clipped == min(len(powers), exact_depth(slot, p))
                for t in range(101):
                    x = rails(t*B+r)[side]
                    assert x == t*A+slot
                    v = exact_depth(x, p)
                    assert min(len(powers), v) == clipped
                    tests += 1
                    if clipped < len(powers):
                        assert v == clipped
                        frozen += 1
                    if side and clipped >= 2:
                        assert pulse(p*p, x)
                        plus_locks += 1
                    over_boundary += v > len(powers)
    return dict(A=A, index_step=B, depths={p:len(v) for p,v in levels.items()},
                waves=101, clipped=tests, below_ceiling=frozen, upper_square_locks=plus_locks,
                above_visible_depth=over_boundary, mismatches=0)


def wake(primes):
    """GEM-03, both arms. Compound strikes keep ownership and quotient digits."""
    events = same = both = 0
    sample = None
    for k in range(1, 1001):
        arms = rails(k)
        S = {p:i for i,x in enumerate(arms) for p in primes if pulse(p, x)}
        assert len(S) == sum(pulse(p,x) for x in arms for p in primes)
        if not S:
            continue
        drag = prod(F(p,p-1) for p in S)
        assert drag > 1
        events += 1
        for p,i in S.items():
            slot, quo = k%p, k//p
            j = slot+p*(quo%30)
            assert 30*p*(quo//30)+j == k and j < 30*p
            assert j%p in ((p+1)//6,p-(p+1)//6)
            assert all(not pulse(p, x) for x in rails(k+1))
            both += 1
            for step in range(1, p):
                assert not pulse(p, rails(k+step)[i])
                same += 1
            assert pulse(p, rails(k+p)[i])
        if sample is None and len(S) >= 3 and len(set(S.values())) == 2 and all(arms[i]>p for p,i in S.items()):
            sample = dict(k=k, arms=arms, simultaneous_drag=rat(drag),
                owners=[dict(q=p,arm=i,t_wave=k//p,r_slot=k%p,x=arms[i],u_cof=arms[i]//p,
                             rem=arms[i]%p,lifted_slot=k%p+p*((k//p)%30)) for p,i in sorted(S.items())])
    assert sample
    return dict(nonempty_sets=events, both_free_at_one=both, same_arm_checks=same, example=sample)


def kernel(q, strikes):
    """#049 phase transport and #133 signed comb, checked against overlap cardinalities."""
    seq = [-sum(q*(i==j)-1 for j in strikes) for i in range(q)]
    assert sum(seq) == 0
    acc, trace, cov = 0, [], []
    for h in range(1,q+1):
        total = sum(val*seq[(k+h)%q] for k,val in enumerate(seq))
        hits = sum((k+h)%q in strikes for k in strikes)
        assert total == q*(q*hits-4)
        cov.append(F(total,q*q*q))
        acc -= total//q
        trace.append(acc)
    assert trace[-1] == 0
    return cov, trace


def laplace(cov,r):
    partial, power, values = F(0), F(1), []
    for c in cov:
        power *= r
        partial += power*c
        values.append(partial)
    return values, values[-2]/(1-power), values[-1]/(1-power)


def short_pairs(p, strikes, a):
    """Count conditional events on the open middle, including the full resonance control."""
    opened = set(range(p))-strikes
    n = p-2
    left = [opened & {(i+d)%p for i in strikes} for d in range(p)]
    right = [opened & {(i-d)%p for i in strikes} for d in range(p)]
    assert len(opened)==n
    for d in range(1,p):
        # Read the two arms again on positive indices to avoid wrap-around underflow.
        assert left[d]=={i for i in opened if any(pulse(p,x) for x in rails(p+i-d))}
        assert right[d]=={i for i in opened if any(pulse(p,x) for x in rails(p+i+d))}
    short = positive = 0
    for u in range(1,p):
        for v in range(1,p):
            L,R = left[u], right[v]
            num = n*len(L & R) - len(L)*len(R)
            positive += num>0
            if u==1 and v==1:
                check11 = F(num,n*n), F(n*len(opened-L-R),(n-len(L))*(n-len(R)))
            if u+v < a:
                assert not (L & R) and len(L)==len(R)==2
                assert num == -4
                assert F(n*len(opened-L-R),(n-len(L))*(n-len(R))) == 1-F(4,(p-4)*(p-4))
                short += 1
    assert short==(a-1)*(a-2)//2
    return dict(full=(p-1)*(p-1), short=short, positive_cov=positive,
                cov=rat(-F(4,n*n)) if short else None,
                ratio=rat(1-F(4,(p-4)*(p-4))) if short else None), check11


def local_replay(q):
    m = (q+1)//6
    a,b = 2*m, q-2*m
    strikes = {k%q for k in range(1,q+1) if any(pulse(q,x) for x in rails(k))}
    assert strikes=={m,q-m} and abs(3*a-q)==1 and q<4*a and 2*q<4*b
    cov, s = kernel(q, strikes)
    assert cov[0]==-F(4,q*q)
    assert s==[4*i-q*((a<=i)+(b<=i)+2*(q<=i)) for i in range(1,q+1)]
    low = min(s[:-1])
    assert low==min(4,4*a-q,4*b-2*q) and low>=1 and (q<17 or low==4)
    wrong, off = kernel(q,{0,1})
    assert 4<=q and off[0]==4-q<0
    rays=[]
    for r in (F(1,10), F(1,2), F(13,20), F(9,10), F(99,100)):
        terms, cut, full = laplace(cov,r)
        _, _, bad = laplace(wrong,r)
        assert max(terms)<0 and cut<0 and full<0
        assert (1-r)*sum(w*t for w,t in zip(s,successive(r,q))) == -q*q*terms[-1]
        if r==F(1,10):
            assert bad > 0
        if r==F(1,2):
            middle=[cut,full]
        rays.append(dict(r=rat(r),truncated=rat(cut),period=rat(full),wrong_span=rat(bad)))
    pairs, cv = short_pairs(q,strikes,a)
    control=[q,a,b,s[a-1],s[b-1],s[-1]]
    for x in [cov[0],*middle,*cv]:
        control.extend(rat(x))
    return dict(p=q, a=a, b=b, minimum=low, full_reset=s[-1], pairs=pairs,
                wrong_first=off[0], rays=rays), control


def successive(r,q):
    x=F(1)
    for _ in range(q):
        x*=r
        yield x


def direct_pairs(P):
    """Independent physical replay of every centre through p=19."""
    W = prod(P)
    slots = [k for k in range(1,W+1) if all(not pulse(q,6*k-1) and not pulse(q,6*k+1) for q in P)]
    gaps = [y-x for x,y in zip(slots,slots[1:]+[W+slots[0]])]
    return Counter(zip(gaps,gaps[1:]+gaps[:1]))


def fast_pairs(binary,P):
    raw = subprocess.check_output([binary],input=(" ".join(map(str,P))+"\n").encode())
    (W, base, resonant), *rows = [tuple(map(int,line.split())) for line in raw.splitlines()]
    assert W==prod(P) and base==prod(q-2 for q in P[:-2])
    pairs = {(x,y):n for x,y,n in rows}
    assert len(pairs)==len(rows)
    return pairs,resonant


def bracket(step, width):
    """Positive series. The omitted ratios after order 24 are at most step/25."""
    assert 0 < step < 1
    t = s = F(1)
    for j in range(1,25):
        t *= step/j
        s += t
    err = t*step/(25-step)
    a,b = int(SCALE*s), -((-SCALE*(s+err))//1)
    assert 0 < a <= b and b-a <= 2
    low, high = [SCALE],[SCALE]
    for _ in range(width):
        low.append(low[-1]*a//SCALE)
        high.append((high[-1]*b+SCALE-1)//SCALE)
    return low,high


def outward(a,b):
    assert a<=b
    return [SCALE*a.numerator//a.denominator, -((-SCALE*b.numerator)//b.denominator)]


def profile(P,hist,resonant):
    """Joint counts via exact finite sums. All indices use survival >= threshold."""
    q,W,n = P[-1],prod(P),prod(q-2 for q in P)
    assert sum(hist.values())==n and sum(x*c for (x,y),c in hist.items())==W
    assert all(hist.get((y,x))==c for (x,y),c in hist.items())
    K = max(x for x,y in hist)
    rev = range(K,0,-1)
    s2 = [[0]*(K+2) for _ in range(K+2)]
    for a in rev:
        for b in rev:
            s2[a][b] = hist.get((a,b),0)+s2[a+1][b]+s2[a][b+1]-s2[a+1][b+1]
    s1 = [row[1] for row in s2]
    assert s1[1]==n and sum(s1)==W
    # Each increment is enclosed at both endpoints. Check the finite algebra
    # separately on the lower grid with no interval subtraction.
    lo,hi = bracket(THETA*n/W, K)
    weights = [(0,0,0)]+[(lo[i]-hi[i-1],lo[i]-lo[i-1],hi[i]-lo[i-1]) for i in range(1,K+1)]
    assert all(0 < w[0] <= w[1] <= w[2] for w in weights[1:])
    A = sum((lo[x]-SCALE)*c for (x,y),c in hist.items())
    B = sum((hi[x]-SCALE)*c for (x,y),c in hist.items())
    assert A==sum(s1[a]*weights[a][1] for a in rev) and 0 < A <= B
    direct = n*sum((lo[x]-SCALE)*(lo[y]-SCALE)*c for (x,y),c in hist.items())-A*A
    maximum = F(0)
    pos,neg,far = [0]*3,[0]*3,[0]*3
    for a in rev:
        for b in rev:
            ratio = F(s2[a][b]*n,s1[a]*s1[b])
            if ratio>=maximum:
                maximum = ratio
                witness = [a,b,s2[a][b],s1[a],s1[b]]
            delta = n*s2[a][b]-s1[a]*s1[b]
            for j in range(3):
                u = weights[a][j]*weights[b][j]*delta
                if u>0:
                    pos[j]+=u
                    if a>=10 and b>=10:
                        far[j]+=u
                else:
                    neg[j]+=u
    assert direct==pos[1]+neg[1]
    low,high = pos[0]+neg[2],pos[2]+neg[0]
    assert low <= direct <= high < 0
    eff = outward(F(low,A*A), F(high,B*B))
    assert eff[1] < 0 and eff[1]-eff[0] < 100000000
    if q==37:
        assert witness==[40,48,9,1655408,127302] and resonant==9
        assert F(93071765,10000000)<maximum<F(93071775,10000000)
        assert -1195545*SCALE < eff[0]*10000000 <= eff[1]*10000000 < -1195535*SCALE
    return dict(p=q, count=n, period=W, width=K, maximum_Q=rat(maximum),
                maximum_at_A_B_S2_S1A_S1B=witness, resonant_at_40_48=resonant,
                mean=rat(F(W,n)), moment_scaled=outward(1+F(A,SCALE*n),1+F(B,SCALE*n)),
                beta_eff_scaled=eff, beta_plus_scaled=outward(F(pos[0],B*B),F(pos[2],A*A)),
                beta_minus_scaled=outward(F(neg[2],A*A),F(neg[0],B*B)),
                positive_both_ge_10_scaled=outward(F(far[0],B*B),F(far[2],A*A)),
                exact_grid_beta=rat(F(direct,A*A)), signed_grid_numerators=[neg[1],pos[1],direct],
                joint_gap_counts=[[x,y,hist[x,y]] for x,y in sorted(hist)])


def ladder(primes):
    records=[]
    with TemporaryDirectory(dir=HERE/".work/.lake") as tmp:
        binary = Path(tmp)/"wake_lift"
        subprocess.run(["g++","-std=c++20","-fopenmp","-O3","-march=native","-Wall","-Wextra",
                        "-Werror",str(SOURCE),"-o",str(binary)],check=True,env=dict(os.environ,TMPDIR=tmp))
        for j,q in enumerate(primes):
            if q>37:
                break
            P = primes[:j+1]
            if j<2:
                hist,resonant=direct_pairs(P),None
            else:
                hist,resonant=fast_pairs(binary,P)
                if q<=19:
                    assert hist==direct_pairs(P)
            records.append(profile(P,hist,resonant if q==37 else None))
    return records


def main():
    assert __debug__
    path = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else HERE/"receipt_twin_wake_bitmap.json"
    assert path.is_relative_to(HERE)
    (HERE/".work/.lake").mkdir(parents=True,exist_ok=True)
    bank = bank_to(101)
    primes = bank[2:]
    local,controls = zip(*(local_replay(q) for q in primes))
    assert len(local)==24
    stats = [bitmap(900,bank[:3]),bitmap(44100,bank[:4]),bitmap(720,bank[:3])]
    assert exact_depth(rails(4)[1],5)==2 and exact_depth(rails(4+5)[1],5)==1
    assert rails(46)[0]==275 and exact_depth(275,5)==2
    events = wake(primes)
    stages = ladder(primes)
    earlier = [d["pairs"] for d in local if 7<=d["p"]<=37]
    assert sum(d["full"] for d in earlier)==4324
    counts = dict(local_primes=len(local), negative_at_all_five=len(local),
        off_positive_at_one_tenth=sum(d["rays"][0]["wrong_span"][0]>0 for d in local),
        complete_pairs=sum(d["pairs"]["full"] for d in local),
        short_pairs=sum(d["pairs"]["short"] for d in local),
        earlier_short_pairs=sum(d["short"] for d in earlier),earlier_full_pairs=4324,
        depth_reads=sum(d["clipped"] for d in stats),negative_beta_stages=len(stages),
        peak_Q_37=stages[-1]["maximum_Q"],beta_37_scaled=stages[-1]["beta_eff_scaled"])
    result = dict(all_checks_ok=True,counts=counts,scale=SCALE,theta=rat(THETA),
        native_operator_receipts={
            "genPrimeAt_prefix_sources":len(bank),
            "visibleDepthExec_reads":counts["depth_reads"],
            "padicVal_wave_freeze_of_lt_reads":sum(s["below_ceiling"] for s in stats),
            "static_squareful_mu_zero_bitmap_upper":sum(s["upper_square_locks"] for s in stats),
            "lifted_quotient_remainder_identity_reads":events["both_free_at_one"],
            "same_arm_clock_releases":events["same_arm_checks"],
            "local_orthCombWeightInt_reads":2*sum(primes),
            "pointwise_163_mutual_exclusion_disjoint_pairs":counts["short_pairs"],
            "prefixS_nonterminal_checks":sum(q-1 for q in primes),
            "survival_tail_abel_cells":sum(row["width"]*row["width"] for row in stages)},
        operator_paths={
            "bank_to":"#171 frozen prefix extension, TwinWaveFunctions.TwinMinus / TwinPlus",
            "pulse":"#016 at physical x=6k-1,6k+1",
            "bitmap":"#021 visibleDepthExec, padicVal_wave_freeze_of_lt, twin_clipped_depth",
            "wake":"#163 lifted_quotient_remainder_identity, same_arm_clock, owner_returns",
            "local_replay":"#049 phase step, #133 orthCombWeightInt, twin_arc_spans_exact_laws",
            "short_pairs":"pointwise_163_mutual_exclusion_disjoint, short_pair_laws",
            "ladder":"two successive paired lifts on complete waves, independently through 19",
            "profile":"survival_tail_abel, beta_eff_split, finite grid and rational bounds"},
        EFT_ON=["addressed twin arms","true arc spans","weighted signed joint survival tails"],
        EFT_OFF=["bare W=30 at r=4, p=5","span one at 1/10","unweighted maximum Q"],
        controls=controls,control_order="q a b S_a S_b S_q followed by num den pairs C_1 cut_half full_half shortCov11 ratio11",
        physical_bitmap=stats, bare_W30_upper=[25,55],lower_repeated_example=[46,275,5,2],
        static_upper_example=dict(physical_step=900,index_step=150,t_wave=1,r=4,k=154,
                                  x=925,p=5,power=25,u_cof=37,rem=0),
        anti_shadow=events,local=local,cyclic_stages=stages,
        helper_sha256=sha256(SOURCE.read_bytes()).hexdigest())
    text=json.dumps(result,sort_keys=True,indent=2,ensure_ascii=False)+"\n"
    def reject(x):
        raise ValueError(x)
    json.loads(text,parse_float=reject,parse_constant=reject)
    path.write_text(text)
    print(json.dumps(counts,sort_keys=True))


if __name__=="__main__":
    main()
