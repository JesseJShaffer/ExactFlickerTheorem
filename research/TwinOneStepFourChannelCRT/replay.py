"""Recompute Survey 1 on the exact rational grid. No imported survey evaluator."""
from fractions import Fraction as F
import json
from collections import Counter
from physical_lift import PIN, inputs, columns, arcs, lift_checks

SCALE = int("1" + 40*"0")
TILTS = tuple(map(F, ("1/100","1/10","1/4","2/5","1/2","3/5","13/20")))
BETA = F(2,13)


def near(value, text):
    digits = len(text.split(".")[1])
    assert abs(value - F(text)) * (2*int("1"+digits*"0")) <= 1, (str(value)[:35], text)


def square(x):
    return x*x


def grid(tilt, width):
    # Exact Horner evaluation of the order-50 lower polynomial on one increment.
    h = F(1)
    for j in range(50, 0, -1):
        h = 1 + tilt*h/j
    step = (SCALE*h)//1
    g = [0]
    for _ in range(width):
        g.append((SCALE+g[-1])*step//SCALE - SCALE)
    return g


def wake(p, r, wrong=False):
    # Lag coefficient is overlap of the two strike sets minus independent mass.
    a, b = (1,p-1) if wrong else arcs(p)
    value, power = F(0), F(1)
    for i in range(1,p+1):
        power *= r
        multiplicity = 2 if i == p else int(i == a or i == b)
        value += power*F(p*multiplicity-4, p*p)
    floor_mass = F(4 if p >= 17 else 1,p*p)*(r-power)/(1-power)
    return value/(1-power), floor_mass


def moments(hist,g):
    left = sum(n*g[x] for (x,_),n in hist.items())
    right = sum(n*g[y] for (_,y),n in hist.items())
    raw = sum(n*g[x]*g[y] for (x,y),n in hist.items())
    N = sum(hist.values())
    assert left == right
    return F(left,N*SCALE), F(N*raw-left*right,square(N*SCALE))


def centered(hist,g,mean,N):
    a, b = mean.numerator, mean.denominator
    v = [t*b - SCALE*a for t in g]
    return F(sum(n*v[x]*v[y] for (x,y),n in hist.items()), N*square(SCALE*b))


def tails(hist):
    K = max(max(pair) for pair in hist)
    N = sum(hist.values())
    t = [[0]*(K+2) for _ in range(K+2)]
    for (x,y),n in hist.items():
        t[x][y] = n
    for x in range(K,0,-1):
        for y in range(K,0,-1):
            t[x][y] += t[x+1][y]+t[x][y+1]-t[x+1][y+1]
    assert t[1][1] == N
    return N,t


def abel(table, g, p, cov):
    N,t = table
    _, boundary = arcs(p)
    complete = positive_tail = 0
    for a in range(1,len(t)-1):
        for b in range(1,len(t)-1):
            term = (N*t[a][b] - t[a][1]*t[1][b])*(g[a]-g[a-1])*(g[b]-g[b-1])
            complete += term
            if a+b >= boundary and term > 0:
                positive_tail += term
    assert F(complete,square(N*SCALE)) == cov
    return F(positive_tail,square(N*SCALE))


def island(survey,stages):
    answers = {}
    for A,B in [(5,5),(5,6),(6,5)]:
        traj = survey["probe_2_zone_s_island_decay"]["detailed_trajectories"][f"({A},{B})"]
        last, cells = None, {}
        for ref in traj["stages"]:
            p = ref["p"]
            if p < 11:
                continue
            st = stages[p]
            n,t = tails(st["hist"])
            prod = F(t[A][1]*t[1][B],n*n)
            raw = F(t[A][B],n)-prod
            Q = (prod+raw)/prod
            assert n*t[A][B]-t[A][1]*t[1][B] == ref["delta"]
            near(Q,ref["Q"])
            g = grid(F(13,20)*n/st["period"],st["width"])
            E = square(moments(st["hist"],g)[0])
            mass = raw*(g[A]-g[A-1])*(g[B]-g[B-1])/(E*SCALE*SCALE)
            near(mass,ref["beta_cell_theta_13_20"])
            cells[p] = dict(delta=str(raw), product=str(prod), Q=str(Q), weighted=str(mass),
                            in_S=A+B < arcs(p)[0])
            if last:
                q0, d0, m0 = last
                assert (Q-1)/(q0-1) == (raw/d0)*(m0/prod)
                cells[p]["Q_ratio_factors"] = list(map(str,[(Q-1)/(q0-1),raw/d0,m0/prod]))
            last = Q,raw,prod
        assert len(cells) == 8
        shrink = F(cells[11]["weighted"])/F(cells[37]["weighted"])
        near(shrink,traj["cumulative_p11_to_p37"]["beta_cell_13_20_p11_over_p37_factor"])
        answers[f"{A},{B}"] = dict(stages=cells, normalized_decay=str(shrink))
    return answers


def span_tests(report):
    control = report["probe_4_eft_ablation_and_survey2_blueprint"]["eft_off_2_wrong_span_a_eq_1"]
    rows = []
    for ref in control["by_prime"]:
        p = ref["q"]
        on = wake(p,F(1,10))[0]
        off = wake(p,F(1,10),True)[0]
        assert on < 0 < off
        near(on,ref["F_EFT_ON_at_1_10"])
        near(off,ref["F_EFT_OFF_span1_at_1_10"])
        rows.append([p,str(on),str(off)])
    assert len(rows) == 11
    return rows

def evaluate(row, ref, s, bank, ind):
    p, q, theta = row["p_new"], row["p_old"], F(ref["theta"])
    Y, X = s[p], s[q]
    n = Y["count"]
    tilt = theta*n/Y["period"]
    g = grid(tilt, max(X["width"],Y["width"]))
    mx, cx = moments(X["hist"],g)
    my, cy = moments(Y["hist"],g)
    ex, ey = square(mx), square(my)
    ms = square(my-mx)
    cs = [centered(c,g,mx,n) for c in bank[p]]
    new = [centered(c,g,my,n) for c in bank[p]]
    assert sum(cs)-ms == cy == sum(new)
    gamma = square(F(p-2,p))
    zp = abel(tails(Y["hist"]),g,p,cy)
    old = ref["old_mean_plus_mshift_over_EY"]
    for i,k in enumerate(["ch0","ch1","ch2a","ch2b"]):
        near(cs[i]/ey,old[k])
        near(new[i]/ey,ref["new_mean_C_over_EY"][k])
        drift = sum((mx+my-F(g[x]+g[y],SCALE))*c for (x,y),c in bank[p][i].items())/n
        assert new[i]-cs[i] == (my-mx)*drift
    near(-ms/ey,old["mean_shift"])
    near((cy-zp-gamma*cx)/ey,ref["delta_main_gamma_nat_terms_over_EY"]["total"])
    rec = dict(p=p, theta=str(theta), old_per_EY=[str(x/ey) for x in cs],
               new0_per_EY=str(new[0]/ey), shift_per_EY=str(ms/ey),
               covariance_per_EY=str(cy/ey), zoneR_per_EY=str(zp/ey))
    if q < 17:
        return rec
    assert 0 < cs[2] <= ms and cs[3] < 0 and ex <= gamma*ey
    assert my > mx
    r = 1-F(n,Y["period"])
    f, L = wake(p,r)
    assert f <= -L < 0
    s_p = F(4,square(p-2))
    assert arcs(p)[0] > 2
    # u=v=1. Neighbor strikes are conditioned on the center's survival.
    span = arcs(p)[0]
    deleted = {span//2,p-span//2}
    live = set(range(p))-deleted
    left = {i for i in live if (i-1)%p in deleted}
    right = {i for i in live if (i+1)%p in deleted}
    assert F(len(left & right),len(live))-F(len(left)*len(right),square(len(live))) == -s_p
    cost = f/8-s_p/5
    main0 = cost+(cx-cy+zp)/ey
    main = cost+(gamma*cx-cy+zp)/ey
    # Strictly stronger than the original hmain, because it discards the remaining sink.
    contract = cost+(gamma*cx+zp-cs[0]-cs[1])/ey
    assert main == contract+(ms-cs[2]-cs[3])/ey
    p0 = L/8+s_p/5-zp/ey
    pay = p0+BETA*(1-gamma*ex/ey)
    cushion = BETA*(1-square(gamma))
    half_contract = contract-cost/2
    half_pay = pay - L/16 - s_p/10
    assert half_contract > 0 and half_pay > 0 and cushion > zp/ey
    assert half_contract == (gamma*cx+zp-cs[0]-cs[1])/ey + f/16-s_p/10
    assert half_pay == L/16+s_p/10+BETA*(1-gamma*ex/ey)-zp/ey
    assert pay >= p0+cushion and cushion >= F(4,13*p)
    assert min(main0,main,p0,pay) > 0
    iref = ind[p,theta]
    assert (F(iref["r"]), F(iref["tilt"])) == (r,tilt)
    assert main0 == F(iref["signed_slack_per_energy"]) and p0 == F(iref["payment_slack_per_energy"])
    off_floor = s_p/5-zp/ey
    assert off_floor == F(iref["without_floor_per_energy"])
    demoted = sum((bank[p][k] for k in (0,2,3)),Counter())
    m02,c02 = moments(demoted,g)
    off_merge = cost + (cx-c02+abel(tails(demoted),g,p,c02))/square(m02)
    assert off_merge < 0
    rec.update(ms_ratio=str(ms/cs[2]), main_ref=str(main0), main_nat=str(main),
               half_contract=str(half_contract), half_pay=str(half_pay), pay_ref=str(p0), pay_nat=str(pay), stronger_contract=str(contract),
               floor_removed=str(off_floor), channel1_removed=str(off_merge), reversed=c02>cx,
               cushion=str(cushion), margin_vs_R=str(cushion-zp/ey), energy_ratio=str(ex/ey),
               uniform_weight_ceiling=str((contract-cost)/(-cost)))
    return rec


def counterexample():
    # Valid abstract gap cycles at p=19. All mass is at threshold 7 in Y.
    p = 19
    pairs = Counter({(7,7):1,(7,1):1,(1,1):5,(1,7):1})
    g = [0]*7+[SCALE]
    x = Counter({(1,1):8})
    ex = square(moments(x,g)[0])
    mean, cov = moments(pairs,g)
    ey = square(mean)
    zp = abel(tails(pairs),g,p,cov)
    gamma = square(F(17,19))
    assert ex == 0 and ex <= gamma*ey and zp == ey == F(1,16)
    _, L = wake(p,F(1,2))
    rhs = ey*(BETA+L/8+F(4,5*289))
    assert zp > rhs
    return dict(E_X=str(ex), E_Y=str(ey), zoneRPos=str(zp), hpay_rhs=str(rhs))


def main():
    assert __debug__
    survey, stages, ind = inputs()
    raw = columns(survey)
    lifts = lift_checks(survey,stages,raw)
    iref = {(r["incoming"],F(r["theta"])):r for r in ind["post17"]}
    items = survey["probe_1_onestep_and_3channel_anatomy"]["part_1b_exact_3channel_full_period"]
    cells = [evaluate(step,ref,stages,raw,iref) for step in items for ref in step["by_theta"]]
    post = [c for c in cells if c["p"] >= 19]
    assert len(cells) == 43 and {(c["p"],F(c["theta"])) for c in post} == set(iref)
    assert len(post) == 35
    failures = [[c["p"],c["theta"]] for c in post if F(c["floor_removed"]) < 0]
    assert failures == [[19,"3/5"],[19,"13/20"]]
    assert sum(c["reversed"] for c in post) == 34
    witness = next(c for c in post if c["p"] == 19 and c["theta"] == "13/20")
    assert F(witness["old_per_EY"][0]) < 0 < F(witness["new0_per_EY"])
    near(F(witness["new0_per_EY"]),"0.010714")
    missed = [(c["p"],c["theta"]) for c in post if F(c["stronger_contract"]) < 0]
    assert missed == [(19,"1/100"),(19,"1/10"),(19,"1/4")]
    minima = {key:min(F(c[key]) for c in post) for key in (
        "main_ref","main_nat","pay_ref","pay_nat","ms_ratio","stronger_contract",
        "margin_vs_R","uniform_weight_ceiling","half_contract","half_pay")}
    for name,src in [("main_ref","hmain_slack_beta0_gamma1"),("main_nat","hmain_slack_beta0_gamma_nat"),
                     ("pay_ref","hpay_slack_beta0_gamma1"),("pay_nat","hpay_slack_beta_2_13_gamma_nat")]:
        near(minima[name], survey["headline_summary"]["uniform_ref_min_"+src])
    minima["slack_ratio"] = minima["pay_nat"]/minima["pay_ref"]
    near(minima["slack_ratio"],"36.9")
    ratios = [F(c["ms_ratio"]) for c in post]
    near(min(ratios),"1.15")
    near(max(ratios),"3.32")
    out = dict(mission="P4-TP-V337B-ONESTEP-CRT", survey_sha256=PIN, all_checks_ok=True,
               lifts=lifts, cells=cells, zone_islands=island(survey,stages), wrong_span=span_tests(survey),
               no_automatic_payment=counterexample(), off_floor_failures=failures,
               eft_off_drop_ch1_failures=35, max_shift_ratio=str(max(ratios)),
               missed_at_original_weights=missed, half_weight_passes=len(post),
               stronger_contract_passes=sum(F(c["stronger_contract"]) >= 0 for c in post),
               minima={k:str(v) for k,v in minima.items()},
               native_operator_receipts=dict(physical_lifts=5, open_center_balance=len(lifts),
                   unchanged_parent_triples=sum(c["parent"] for c in lifts if c["direct_enumeration"]),
                   all_lift_ch0_predictions=sum(c["parent"] for c in lifts),
                   four_channel_cells=len(cells), survival_abel_identity=len(cells)+len(post),
                   normalized_zone_cells=24, island_ratio_checks=21, onestep_reference_cells=len(post),
                   crossed_span_checks=11))
    print(json.dumps(out,indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
