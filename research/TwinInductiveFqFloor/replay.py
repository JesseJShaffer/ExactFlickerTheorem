"""P4-TP-INDUCTIVE-FQ. The reference intervals only enter comparisons."""
from fractions import Fraction as F
import json

from wake_replay import (LAB, WAVES, UNIT, TILTS, stages, physical_lifts, hist, clear,
                         text, digest, read, enclosed, arcs, local, matrix, evaluate)
from tilt_certificates import injection, interval_evidence


def check_local(bank, source, lab):
    actual = [local(p, st) for p,st in zip(bank, source["local"], strict=True)]
    single = lab["experiment_3_transfer_and_comb"]["part_3b_single_prime_exact_laws"]
    off = lab["experiment_4_eft_on_vs_off_ablation"]["eft_off_1_wrong_span_a_eq_1"]
    for x, ref in zip(actual, single):
        assert x["p"] == ref["q"] and x["prefix_mass"] == ref["sum_interior_prefixS"]
        for i,key in [(1,"F_q_at_1_2"),(3,"F_q_at_9_10")]:
            enclosed(F(x["rays"][i]["F"]), ref[key])
    for x, ref in zip(actual, off):
        assert x["p"] == ref["q"]
        for ray, tag in zip(x["rays"], ("1_10","1_2")):
            enclosed(F(ray["F"]), ref["F_EFT_ON_at_"+tag])
            enclosed(F(ray["wrong_span"]), ref["F_EFT_OFF_span1_at_"+tag])
    assert (len(actual),len(single),len(off)) == (24,11,10)
    return actual


def table_bank(bank, source):
    tables, W, n = {}, 1, 1
    direct = {p:(g,k) for p,g,k in physical_lifts(bank)}
    for p, st in zip(bank[:10],source["cyclic_stages"],strict=True):
        W, n = W*p, n*(p-2)
        assert p == st["p"] and (W,n) == (st["period"],st["count"])
        pairs = {(a,b):v for a,b,v in st["joint_gap_counts"]}
        assert len(pairs) == len(st["joint_gap_counts"])
        assert all(pairs.get((j,i)) == c for (i,j),c in pairs.items())
        if p in direct:
            assert hist(direct[p][0]) == pairs
        tables[p] = matrix(p,pairs)
        assert tables[p][:3] == (n,W,st["width"])
    return tables,direct


def cells(tables, lab):
    out = []
    values = {}
    base = lab["experiment_1_uniformity_sweep"]
    for p, t, z in zip(tables,base,lab["experiment_2_three_zone_abel"]["stages"],strict=True):
        n,w,k = tables[p][:3]
        assert p == t["p"] == z["p"] and (n,w,k) == (t["count"],t["period"],t["width"])
        assert arcs(p) == (z["a_p"], z["b_p"])
        for theta, ref, zone in zip(TILTS,t["cells"],z["by_theta"],strict=True):
            lam = theta*n/w
            assert theta == F(ref["theta"]) == F(zone["theta"]) and lam == F(ref["lambda"])
            row = evaluate(tables[p],lam)
            values[p,theta] = row
            assert row["beta_eff"] < 0 and ref["abel_grid_exact_zero_diff"]
            basic = ("M","beta_eff","gapCov","beta_minus","beta_plus")
            for field in basic:
                enclosed(row[field],ref[field])
            for tag, box in zone["zones"].items():
                pos, neg = row["zones"][tag+"+"], row["zones"][tag+"-"]
                enclosed(pos,box["pos"])
                enclosed(neg,box["neg"])
                enclosed(pos+neg,box["net"])
                enclosed(100*pos/row["beta_plus"] if row["beta_plus"] else 0,box["pct_of_beta_plus"])
                assert (row["counts"][tag+"+"],row["counts"][tag+"-"]) == (
                    box["pos_cell_count"],box["neg_cell_count"])
            out.append(dict(p=p, theta=text(theta), tilt=text(lam), split_error="0/1",
                            grid={key:text(row[key]) for key in basic},
                            zones={key:text(v) for key,v in row["zones"].items()},
                            counts=dict(row["counts"])))
    row = values[37,F(13,20)]
    z = row["zones"]
    assert row["S_positive"] == [[5,5],[5,6],[6,5]]
    s = 100*z["S+"]/row["beta_plus"]
    ratio = (z["R-"]+z["R+"])/z["R+"]
    assert round(s*100) == 7004 and round(ratio) == -3006
    return values,out,dict(s_percent=text(s), s_island=row["S_positive"],
                           r_net_over_positive=text(ratio), r_negative_over_positive=text(ratio-1))


def transitions(tables, values, lab):
    out = []
    early = []
    data = lab["experiment_3_transfer_and_comb"]["part_3a_one_step_transitions"]
    ps = list(tables)
    for p,q,s in zip(ps[:-1],ps[1:],data,strict=True):
        assert (p,q) == (s["p_prev"],s["p_curr"])
        n,w = tables[q][:2]
        for theta, ref in zip(TILTS,s["by_theta"],strict=True):
            lam = theta*n/w
            assert F(ref["lambda_n"]) == lam and F(ref["theta"]) == theta
            old = evaluate(tables[p],lam)
            new = values[q,theta]
            db = new["beta_eff"]-values[p,theta]["beta_eff"]
            dc = new["gapCov"]-old["gapCov"]
            enclosed(db,ref["delta_beta_eff"])
            enclosed(dc,ref["delta_gapCov_fixed_lam"])
            enclosed(old["beta_eff"],ref["beta_prev_at_fixed_lam"])
            enclosed(new["beta_eff"]-old["beta_eff"],ref["delta_beta_fixed_lam"])
            if p < 17:
                early.append([p,q,text(theta),text(db),text(dc)])
                continue
            assert db < 0 and dc < 0
            r,value,mass,short = injection(q,n,w)
            enclosed(value,s["F_p_curr_at_1_minus_inv_mu"])
            enclosed(short,s["shortCov_formula_p_curr"])
            # Same weights throughout. Signed budget beta=0, gamma=1.
            R = new["zones"]["R+"]
            main = -dc/new["energy"] + R + value/8 + short/5
            pay = mass/8-short/5-R
            assert main > 0 and pay > 0
            out.append(dict(old=p,incoming=q,theta=text(theta),tilt=text(lam),r=text(r),
                            delta_beta_fixed_theta=text(db),delta_gapCov_fixed_tilt=text(dc),
                            signed_slack_per_energy=text(main), payment_slack_per_energy=text(pay),
                            without_floor_per_energy=text(-short/5-R)))
    assert len(out) == 35 and len(early) == 28
    return out, early


def control(direct, lab):
    ref = lab["experiment_4_eft_on_vs_off_ablation"]["eft_off_2_clustered_two_regime_controls"]
    ref = ref["mod35_safe_period210"]
    gaps, k = direct[7]
    cluster = [35]*3+gaps*3
    for d in cluster:
        assert clear(5,k) and clear(7,k)
        k += d
    table = matrix(5,hist(cluster))
    assert table[:3] == (48,210,35)
    result = []
    for theta, test in zip(TILTS,ref["by_theta"],strict=True):
        assert F(test["theta"]) == theta
        row = evaluate(table,theta*48/210)
        for key in ("beta_eff","beta_minus","beta_plus","M"):
            enclosed(row[key],test[key])
        assert row["beta_eff"] > 2
        result.append(text(row["beta_eff"]))
    return result


def main():
    assert __debug__
    bank = stages(101)
    lab, source = read(LAB), read(WAVES)
    assert lab["source_receipt_sha256"] == digest(WAVES)
    assert int(lab["exp_scale"]) == UNIT and lab["taylor_order"] == 50
    local_tests = check_local(bank,source,lab)
    tables,direct = table_bank(bank,source)
    values,grid,focus = cells(tables,lab)
    steps,early = transitions(tables,values,lab)
    cluster = control(direct,lab)
    certs = interval_evidence(tables)
    assert (len(grid),len(direct),len(certs)) == (70,6,6)
    counts = dict(prefixS_sum_eq=len(bank), finiteF_closed_form=5*len(bank),
                  finiteF_quantitative_floor=5*len(bank), physical_lifts=len(direct),
                  strike_clock_lift=sum(len(g)*p//(p-2) for p,(g,_) in direct.items()),
                  beta_eff_three_zone_split=len(grid), OneStep=len(steps),
                  short_pair_laws=len(steps), cluster_controls=len(cluster),
                  rational_interval_polynomials=sum(len(x["bounds"]) for x in certs))
    result = dict(mission="P4-TP-INDUCTIVE-FQ",all_checks_ok=True,native_operator_receipts=counts,
                  inputs={p.name:digest(p) for p in (LAB,WAVES)},local=local_tests,
                  physical_histograms=list(direct),frozen_histograms_only=sorted(set(tables)-set(direct)),
                  tilts=list(map(text,TILTS)),grid=grid,at_37_13_20=focus,
                  witnesses=dict(gamma=1,u=1,v=1,a="1/8",b="1/5",beta=0),
                  post17=steps,pre17_p_q_theta_deltaBeta_deltaCov=early,
                  clustered_mod35_period210=cluster,geometric_intervals=certs)
    print(json.dumps(result,sort_keys=True,indent=2))


if __name__ == "__main__":
    main()
