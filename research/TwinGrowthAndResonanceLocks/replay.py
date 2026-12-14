"""Recompute the finite v3.44A experiment and test the separate rational Lean identities."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
from geometry import PIN, survey, observe, physical, recover, parse, pulse, heads
from moments import cell, joint


def dec_equal(text, rational):
    digits = len(text.split(".")[1])
    return Q(text)*10**digits == round(rational*10**digits)


def match(target, expected):
    for key,v in expected.items():
        assert target[key] == v if type(v) is bool else dec_equal(target[key],v), (key,target[key],v)


def check(c, v, spot):
    p = c["p_new"]
    e = v["exact"]
    D, R, cx = e["D"],e["zoneRPos"],e["C_X"]
    y, x = e["E_Y"],e["E_X"]
    bulk, res, one = e["bulk_term"],e["res_e_total"],e["oldCh1"]
    gam, cost, dc = v["gamma"], v["cost"],v["dc"]
    ks = ["ineq_1_sink","ineq_2_contract","ineq_3_growth","ineq_4_tail"]
    assert v["passes"] == [c[k]["pass"] for k in ks]
    assert all(v["passes"]) == c["all_four_pass"]
    core = {k:e[k] for k in ("E_X","C_X","C_Y","oldCh0","oldCh1","oldCh2","oldCh3",
                              "mshift_sq","zoneRPos","D")}
    core.update(Bulk=bulk,Res_e=res,signedRest=e["C_Y"]-R,p_Bulk=p*bulk,p2_Bulk=p*p*bulk,
                p_Res_e=p*res,p2_Res_e=p*p*res,p_oldCh1=p*one,p_D=p*D,p_zoneRPos=p*R)
    assert len(core) == len(c["core_normalized_over_EY"]) == 20
    match(c["core_normalized_over_EY"],{k+"_over_E_Y":z/y for k,z in core.items()})
    if spot:
        assert set(spot)-{"p_old","p_new","theta","step"} == set(e)
        assert all(Q(*spot[k]) == z for k,z in e.items())
    two = e["oldCh2"]+e["oldCh3"]
    match(c[ks[0]], dict(old23_over_E_Y=two/y,slack_over_E_Y=(e["mshift_sq"]-two)/y,
                         dilution_floor_beats_23=Q(4,(p-2)**2)*x >= two))
    a = c[ks[1]]
    triple = dict(cov_lag2_over_EX=v["lag"]/x,oldCh1_bulk_over_EY=v["ch1"]/y,
                  term_lag1_over_EY=v["term1"]/y,term_lag2_over_EY=v["term2"]/y,
                  term_kappa3_and_grid_over_EY=(v["kappa"]+v["corr"])/y,
                  minus_res_ch1_over_EY=(one-v["ch1"])/y,p_oldCh1_over_EY=p*one/y,
                  p_oldCh1_bulk_over_EY=p*v["ch1"]/y,p_minus_res_ch1_over_EY=p*(one-v["ch1"])/y)
    match(a["ch1_triple_anatomy"],triple)
    if cost is not None:
        w = a["witness"]
        assert dec_equal(w["F_p_r"]["dec"],v["F"])
        assert dec_equal(w["t_rescale"]["dec"],D/(1+cost))
        assert w["fixed_1_8_1_5_stronger_pass"] == (D>=cost)
    rise = c[ks[2]]
    match(rise,dict(E_X_over_gam_E_Y=x/(gam*y),delta_sup_over_gbarX=e["delta_sup"]/v["mx"],
                    slack_over_E_Y=gam-x/y))
    match(rise["merge1d"],dict(delta_sup_over_delta_mean=e["delta_sup"]/v["shift"],
                               delta_sup_over_gbarY=e["delta_sup"]/v["my"]))
    tail = c[ks[3]]["upper_bounds"]
    for tag,key in (("T0","t0"),("T1_bp","t1"),("T1_ap","ta")):
        match(tail,{tag+"_over_EY":v[key]/y,tag+"_clears_2_13":v[key] <= v["cushion"]})
    assert ("exp_markov" in tail) == (p>=19)
    if p>=19:
        exp = tail["exp_markov"]
        assert Q(*exp["M_exp_over_EY"]["rat"]) == v["enclosure"]/y
        assert exp["M_exp_clears_2_13"] == (v["enclosure"] <= v["cushion"])
    off = c["ablations_cell"]
    d0 = D+one
    match(off,dict(eft_off_1_drop_ch1_D_over_EY=d0/y,eft_off_1_drop_ch1_pass=d0>0,
                   eft_off_1b_pure_ch0_D_over_EY=(d0-R)/y,eft_off_1b_pure_ch0_pass=d0>R,
                   eft_off_1c_demoted_contracts_gamCX=dc<gam*cx,eft_off_1c_demoted_reverses_CX=dc>cx,
                   eft_off_1c_demoted_cov_over_Edem=dc/(v["dm"]**2),
                   eft_off_1d_flat_ch0_no_ch1_D_over_EY=(R-bulk)/y,
                   eft_off_1d_flat_ch0_no_ch1_pass=R>bulk,
                   eft_off_1e_drop_ch1_clears_fixed_1_8_1_5=cost is not None and d0>=cost,
                   eft_off_3_distortion_over_D_pct=100*res/D,
                   eft_off_3_flat_ch0_D_over_EY=(D+res)/y,eft_off_3_flat_ch0_pass=D+res>0))
    if D>0 and d0>0:
        assert dec_equal(off["eft_off_1_margin_collapse_factor"],D/d0)


def controls(ref, rows):
    post = [(c,v) for c,v in rows if c["p_new"]>=19]
    assert len(post)==70
    ctrl = ref["eft_off_1_drop_ch1"]
    off1 = dict(direct=sum(v["exact"]["D"]+v["exact"]["oldCh1"]>0 for _,v in post),
                fixed=sum(v["exact"]["D"]+v["exact"]["oldCh1"]>=v["cost"] for _,v in post),
                flat=sum(v["exact"]["zoneRPos"]>v["exact"]["bulk_term"] for _,v in post),
                demoted_reverses=sum(v["dc"]>v["exact"]["C_X"] for _,v in post))
    assert off1 == dict(direct=70,fixed=0,flat=14,demoted_reverses=69)
    assert [ctrl["extended_70_pass_"+k] for k in ("direct_contract","fixed_1_8_1_5",
            "flat_ch0_no_ch1")] == [off1["direct"],off1["fixed"],off1["flat"]]
    off2 = [[c["step"],c["theta"]] for c,v in post if v["exact"]["D"]<v["cost"]]
    fixed = ref["eft_off_2_fixed_1_8_1_5_no_rescale"]
    assert off2 == fixed["extended_70_fails"] and len(off2)==6
    grid = {"1/100","1/10","1/4","2/5","1/2","3/5","13/20"}
    assert [row for row in off2 if row[1] in grid] == fixed["v337A_35_fails"]
    off3 = max(abs(100*v["exact"]["res_e_total"]/v["exact"]["D"]) for _,v in post)
    assert dec_equal(ref["eft_off_3_flat_ch0_ignore_res_e"]["extended_70_max_distortion_over_D_pct"],off3)
    off4 = {c["step"]:sum(z["p_new"]==c["p_new"] and u["passes"][1] for z,u in rows)
            for c,v in rows if c["p_new"]<=17}
    assert [off4[b["step"]] for b in ref["eft_off_4_pre17_anchor_controls"]] == [0,0,0,14]
    assert all(v["exact"]["oldCh1"] < 0 and v["exact"]["res_e_total"] < 0 for _,v in post)
    assert all(v["exact"]["zoneRPos"] <= v["exact"]["bulk_term"] for c,v in post if c["p_new"]>=23)
    early_negative = [[c["step"],c["theta"]] for c,v in rows
                      if c["p_new"]<=17 and v["exact"]["oldCh1"]<0]
    assert early_negative == [["13->17","1/100"]]
    passed = sum(all(v["passes"]) for _,v in post)
    assert passed == ref["eft_on_weight_free"]["extended_70_pass"] == 70
    return dict(EFT_ON_pass_post=passed,EFT_OFF_1_remove_Ch1=off1,
                EFT_OFF_2_fixed_failures=off2,EFT_OFF_3_flat_peak_distortion_percent=str(off3),
                EFT_OFF_4_early_contract_pass_per_14=off4,early_negative_Ch1=early_negative)


def replay(raw):
    s,w = survey()
    assert __debug__ and (s["taylor_order"],s["exp_scale_digits"]) == (50,40)
    parsed = parse(raw)
    direct = physical()
    bank = heads()
    assert list(parsed) == bank[1:]
    slots = {(row["p_new"], Q(row["theta"])):row for row in s["full_census_126_cells"]}
    exact = {(z["p_new"],Q(z["theta"])):z for z in s["exact_rational_spot_checks"]}
    assert len(slots)==126 and len(exact)==11 and exact.keys() <= slots.keys()
    stages,rows,cells = [],[],[]
    for u,p,meta in zip(bank,bank[1:],s["lift_parity_and_provenance"]):
        assert (u,p) == (meta["p_old"],meta["p_new"])
        H = recover(w[u],w[p],parsed[p],meta,direct)
        mu = Q(w[p]["period"],w[p]["count"])
        table = joint(H[1])
        stages.append(dict(lift=[u,p],width=w[p]["period"],centers=w[p]["count"],
                           channels=[sum(col.values()) for col in H[2]],arcs=H[-2:],
                           Ch2_inner_min=min(parsed[p][1],default=None),
                           Ch3_merged_min=parsed[p][-1] or None))
        for theta in [Q(1,100)]+[Q(i,20) for i in range(1,14)]:
            c = slots.pop((p,theta))
            assert c["p_old"] == u
            v = cell(p,H,table,mu,theta)
            check(c,v,exact.pop((p,theta),None))
            rows.append((c,v))
            e = v["exact"]
            y = e["E_Y"]
            cells.append(dict(lift=[u,p],theta=str(theta),passes=v["passes"],
                exact={k:str(a) for k,a in e.items()},
                ch1_bulk=str(v["ch1"]), scaled_kappa3=str(v["kappa"]),
                scaled_grid_correction=str(v["corr"]),lag2=str(v["lag"]),
                delta_share=str(e["delta_sup"]/v["shift"]),T0=str(v["t0"]),T1=str(v["t1"]),
                r_eta=str(v["ratio"]),power_over_EY=str(v["power"]/y),
                outward_upper_over_EY=str(v["enclosure"]/y),
                power_clears=v["power"]<=v["cushion"]))
    assert not slots and not exact and len(stages)==len(parsed)==9
    totals = dict(cells=len(rows),spot_rows=11,fields_per_spot=len(rows[0][1]["exact"]),
                  all_four=sum(all(v["passes"]) for c,v in rows),
                  nonzero_grid_corrections=sum(v["corr"]!=0 for c,v in rows),
                  geometric_exact=len(rows),corrected_exact=len(rows),tail_chain=len(rows),
                  moment_clears=sum(c["power_clears"] for c in cells),
                  Ch2=sum(z["channels"][2] for z in stages),Ch3=sum(z["channels"][3] for z in stages))
    for i,key in enumerate(("sink","contract","growth","tail")):
        totals[key] = sum(v["passes"][i] for _,v in rows)
    paired = controls(s["paired_ablations_eft_on_vs_off"],rows)
    assert [pulse(7,x) for x in (41,43,131,133)] == [0,0,0,1]
    return dict(mission="P4-TP-V344B-GROWTH-AND-RESONANCE-LOCKS", all_checks_ok=True,
                native_operator_receipts=dict(wave_lifts=len(stages),direct_lifts=len(direct),
                    bilateral_events=totals["Ch2"],one_side_multi_events=totals["Ch3"],
                    old_mean_cells=totals["cells"],bank_promotions=len(bank)-1),
                native_operator_paths={
                    "lift":"#010/#163 LiftGrid.row + geometry.physical, one-based slot k=2 on W=5",
                    "pulses":"#016 at wave j=1, center 7 has 41,43. At j=4, center 22 has 131,133=7*19.",
                    "channels":"Ch0/1 from placed pulse stencils, Ch2/3 from actual skipped neighbors",
                    "index":"#171 stage order 5 through 37. Finite rail survival alone cannot certify twins."},
                survey_sha256=PIN,geometry_sha256=sha256(raw).hexdigest(),totals=totals,stages=stages,
                paired_ablations=paired,pass_order=["sink","contract","growth","tail"],cells=cells)


if __name__ == "__main__":
    assert __debug__
    print(json.dumps(replay(observe()),indent=2,sort_keys=True))
