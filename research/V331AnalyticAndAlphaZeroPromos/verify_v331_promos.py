"""Exact discrete replays of V331. Numerical input and theorem boundaries are explicit."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from math import isqrt
from pathlib import Path
import json
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LAB = HERE.parent / "v3_30_FiveTrack_DualNQD_SelectedWave_Lab"
sys.path.insert(0, str(HERE.parent / "GoldbachPronicPairBudget"))
from verify_pronic_pair_budget import bank_to, cube_floor, fixed, indexed, pulse
from weil_grid import Grid, H, ldlt, project, lean_data, panel, KINDS

CHECKS = Counter()


def read(path):
    return json.loads((LAB / path).read_text(), parse_float=F)


def qstr(x):
    return f"{x.numerator}/{x.denominator}"


def digest(x):
    return sha256(json.dumps(x, separators=(",", ":"), sort_keys=True).encode()).hexdigest()


def extremis(e, bank):
    c = cube_floor(e)
    head = tuple(p for p in bank if p <= c)
    p0 = next(p for p in bank if p > c)
    top = p0*p0
    assert c*c*c <= e < (c+1)*(c+1)*(c+1) <= p0*top
    active = [p for p in bank if c < p and p*p <= e]
    candidates = fixed(c, top, head)
    # Bridge 2 includes the early prime-self slots on its widened left carrier.
    left = tuple(p for p in head if p >= 7) + candidates
    widened = {x for x in left if all(not pulse(p,e-top,top-x) for p in head)}
    lean = {x for x in widened if x >= p0}
    return c,p0,active,lean,widened


def arm_read(e, p0, active, carrier, native):
    s = len(carrier)
    assert s and 2*p0*p0 < e
    wall = p0*p0
    seen, shield, addresses = set(), set(), defaultdict(list)
    qrows = {}
    for q in active:
        # Lift E-x from the fixed right-arm base, retaining both quotients.
        hits = []
        base = e-wall
        for x in range(e % q, wall, q):
            if x not in carrier:
                continue
            quotient = base//q + (base % q + wall-x)//q
            assert quotient*q == e-x and pulse(q,base,wall-x)
            addresses[x].append(q)
            hits.append(x)
        if pulse(q,0,e):
            shield.update(hits)
            continue
        qrows[q] = len(hits)
        for a,b in combinations(hits,2):
            assert (a,b) not in seen and (b-a)//q*q == b-a < wall
            assert e % 3 == 0 or (b-a)//q % 6 == 0
            seen.add((a,b))
    # A second evaluation uses the square horizon on each right-arm address.
    for x in carrier:
        y = e-x
        q = next((r for r in active if r*r <= y and pulse(r,0,y)),None)
        if q is None:
            assert x not in addresses
            factors = {y:1}
        else:
            b = y//q
            assert b >= q >= p0 and b*q == y
            assert set(addresses[x]) == ({q,b} if b*b <= e else {q})
            factors = Counter([q,b])
        idx = indexed(factors)
        assert (idx == [1,0,0,0,0]) == (x not in addresses)
        if native:
            CHECKS["indexed_RSC5_upper_arms"] += 1
    d, t = len(shield), len(addresses)
    h = sum(F(1,q) for q in qrows)
    lin = sum(q*n for q,n in qrows.items())
    pair = sum(q*n*(n-1) for q,n in qrows.items())
    total = sum(q*n*n for q,n in qrows.items())
    repeated = sum(n*(n-1)//2 for n in qrows.values()) - len(seen)
    assert total == lin + pair and repeated == 0
    diag = (lin-2*sum(qrows.values())+s*h)/(s*s)
    off = (pair-2*(s-1)*sum(qrows.values())+s*(s-1)*h)/(s*s)
    gram = F(0)
    for q,n in qrows.items():
        lower = int(q in carrier)
        gram00 = s-q*(n+lower)
        gram += F((gram00 + q*lower)*(gram00 + q*lower), q*s*s)
    assert diag + off == gram and s*s*gram == total-2*s*sum(qrows.values())+s*s*h
    prod0 = h*total/(s*s)
    prod1 = F(len(qrows)*sum(n*n for n in qrows.values()),s*s)
    rhs = F((s-d)*(s-d),s*s)
    assert s > d and prod0 < rhs
    assert t <= d+sum(qrows.values()) < s
    assert sum(qrows.values())*sum(qrows.values()) <= h*total
    if native:
        CHECKS["weightedGramEnergyRat_q"] += len(qrows)
        CHECKS["upper_arm_shared_pairs"] += len(seen)
    return {"S":s, "U_div":d, "W":s-t, "H0":qstr(h), "D_lin":qstr(F(lin,s*s)),
            "T_pair":qstr(F(pair,s*s)), "Diag":qstr(diag), "OffDiag":qstr(off),
            "two_owners":sum(len(v)==2 for v in addresses.values()),
            "single_E_LS":qstr(F(wall+e,s)), "alpha0":qstr(prod0), "alpha1":qstr(prod1),
            "rhs":qstr(rhs), "alpha1_pass":prod1<rhs, "alpha0_pass":prod0<rhs,
            "double_shared_pairs":repeated, "traces":digest(sorted(qrows.items()))}


def goldbach(bank):
    ref = read("bridges/receipt_bridge_2_goldbach_dual_xy_gram.json")["point_targets"]
    rows = []
    for old in ref:
        e = old["E"]
        c, p0, active, lean, wide = extremis(e,bank)
        assert (c,p0)==(old["C_3"],old["p0"])
        a = arm_read(e,p0,active,lean,True)
        b = arm_read(e,p0,active,wide,False)
        r = old["lean_extremisCarrierV"]
        assert [a["S"],a["W"],a["two_owners"]] == [r["S_c_lean"],r["W_lean"],r["gpf_dbl_lean"]]
        assert [b["S"],b["W"],b["U_div"],b["two_owners"]] == [
            old["S_c_ext"],old["W_ext"],old["U_div_E"],old["gpf_dbl_ext"]]
        assert abs(F(b["alpha0"])-old["by_alpha"]["0"]["uncentered_CS_prod"]) <= F(1,1000000)
        assert F(a["single_E_LS"]) > 1 and F(b["single_E_LS"]) > 1
        if e == 9740646:
            assert 6247 in lean and e-6247 == 3119*3121
            assert 6909 < F(b["single_E_LS"]) < 6910
            assert all(p in active and not pulse(p,0,e) for p in (3119,3121))
            witness = {"x":6247,"E":e,"p0":p0,"C3":c,"upper":e-6247,"arms":[3119,3121],
                       "arm_grid":[[q,(e-p0*p0)//q,(e-p0*p0)%q,p0*p0-6247,(e-6247)//q,0]
                                   for q in (3119,3121)],"W30_wave_slot":list(divmod(6247,30)),
                       "lower_index":indexed({6247:1}),"upper_index":indexed({3119:1,3121:1})}
        rows.append({"E":e,"native":a,"bridge2":b})
    assert len(rows)==25
    # J1 fixed addresses, allowing the head and late bank to change.
    times = {}
    for j in range(36):
        e = 999996 + 12*j
        c,p0,active,lean,_ = extremis(e,bank)
        assert 35 <= c
        for q in active:
            if pulse(q,0,e):
                continue
            for pair in combinations(sorted(x for x in lean if pulse(q,0,e-x)),2):
                assert pair not in times
                times[pair] = (j,q)
    CHECKS["J1_unique_pairs"]=len(times)
    # The lab's proposed growth factor E^(alpha/6)/ln(E)^2 on E = 2^(6*b*m)
    # with alpha = 1/b. Use ln 2 < 1 for a rational lower comparison.
    scales = {str(b):[qstr(F(1<<m,36*b*b*m*m)) for m in (8,16,32,64)] for b in (1,2,4)}
    for b,values in scales.items():
        assert all(F(x)<F(y) for x,y in zip(values,values[1:]))
    return {"controls":rows,"witness":witness,"J1_steps":36,"J1_pairs":len(times),
            "EFT-ON_alpha0_pass":sum(r["native"]["alpha0_pass"] for r in rows),
            "native_OffDiag_nonpositive":sum(F(r["native"]["OffDiag"])<=0 for r in rows),
            "bridge2_alpha0_pass":sum(r["bridge2"]["alpha0_pass"] for r in rows),
            "EFT-OFF_single_E_LS_pass":sum(F(r["native"]["single_E_LS"])<1 for r in rows),
            "EFT-OFF_alpha1_finite_pass":sum(r["native"]["alpha1_pass"] for r in rows),
            "alpha_positive_model_lower_comparison_only":scales}


def hermite_sign(d, x, scale):
    a, b = 1,x
    sq = scale*scale
    for j in range(1,d):
        a,b = b, x*b-j*sq*a
    return (b>0)-(b<0)


def lag_sign(d, n, x):
    # Q_j(t) = j! L_j^(n-1/2)(a-t), with t on an exact rational bracket.
    p,s = x.numerator,x.denominator
    a,b = 1,2*p
    for j in range(1,d):
        a,b = b, (2*p+4*j*s)*b - 2*j*(2*n+2*j-1)*s*s*a
    return (b>0)-(b<0)


def sqrt_bracket(x):
    z = 1 << 44
    r = isqrt(int(x*z*z))
    lo,hi = F(r,z), F(r+1,z)
    assert lo*lo <= x < hi*hi
    return lo,hi


def rolle():
    # Interlace at degree d-1 roots. Opposite signs give d disjoint brackets.
    scale = 1 << 16
    prev = [(0,0)]
    rows = []
    for d in range(2,101):
        cut = [(-21*scale,)*2,*prev,(21*scale,)*2]
        roots = []
        for (_,a),(b,_) in zip(cut, cut[1:]):
            sa = hermite_sign(d,a,scale)
            assert sa and hermite_sign(d,b,scale) == -sa
            while b-a > 1:
                t = (a+b)//2
                st = hermite_sign(d,t,scale)
                if not st:
                    a = b = t
                elif st == sa:
                    a = t
                else:
                    b = t
            roots.append((a,b))
        gap = min(min(x-roots[i][1], roots[i+1][0]-y) for i,(x,y) in enumerate(prev))
        assert gap > 0 and d*gap*gap > scale*scale
        assert max(abs(k) for row in prev for k in row)*max(abs(k) for row in prev for k in row) < (4*d-2)*scale*scale
        ceilings = []
        for centered,n in ((False,4*d*d*d),(True,d*d*d)):
            a = n+F(1,2)
            l,u = sqrt_bracket(a)
            t,T = sqrt_bracket(a+1)
            v,V = sqrt_bracket(a+d-1)
            z = sqrt_bracket(F(d-1))[1]
            if centered:
                ub = (2*(d-1)+2*z*(V-l))/(v+l)
                bounds = ((l+v)/2,(u+V)/2)
                offset = d-1
            else:
                ub = (2*(d-1)*T+2*z*(T*V-a))/a
                bounds = (a/T,a/t)
                offset = 0
            assert 0 < ub and ub*ub*(d+F(1,2)) < 1
            for i,(x,y) in enumerate(prev):
                sign = hermite_sign(d,x,scale)
                assert sign == (1 if (d-i)%2 else -1)
                # Alternation at consecutive endpoints accounts for all d roots.
                ends = [F(k,scale)*b-offset for b in bounds for k in (x,y)]
                for pt in min(ends),max(ends):
                    assert lag_sign(d,n,pt)==sign
                    CHECKS["laguerre_critical_endpoint"] += 1
            ceilings.append([n,qstr(ub)])
        CHECKS["hermite_isolated_roots"] += d
        rows.append({"d":d,"min_gap_lower":qstr(F(gap,scale)), "thresholds_and_radii":ceilings,
                     "brackets_hash":digest(roots)})
        prev = roots
    return rows


def d5_box(t4,b4):
    data = t4["track2_grh19b"]["pure_Q_d5_box_ivt"]["d5_prefix_box_cover_0_to_300"]["rows"]
    assert len(data) == 3
    cells = []
    for row in data:
        box, = row["tschirnhaus_0_to_300_boxes"]
        assert [box["n_lo"],box["n_hi"],row["Q_ivt"],int(row["S_scale"])] == [0,300,1000000,1000000000000]
        assert row["lean_95box_tail_n0Tight"] <= box["n_hi"]
        cells.append(box["coeff_boxes_S1e12"])
    hull = [[min(a for a,b in j), max(b for a,b in j)] for j in zip(*cells)]
    assert len(hull)==6
    src = (HERE/"GRH19bTschirnhausD5ZeroGap.lean").read_text()
    assert all(f"({a},{b})" in src for a,b in hull)
    nodes = [-4856970,-2334414,-741964,741964,2334414,4856970]
    assert str(nodes).replace(" ","") in src
    def signs(cell):
        margins = []
        for j,node in enumerate(nodes):
            x, p = F(node,1000000), F(1)
            sign = 1 if j%2 else -1
            worst = F(0)
            for a,b in cell:
                worst += min(sign*p*a,sign*p*b)
                p *= x
            assert worst>0
            margins.append(qstr(worst/1000000000000))
            CHECKS["checkPolyBoxIVT_nodes"] += 1
        return margins
    for cell in cells:
        signs(cell)
    raw = b4["probe_4bi_grh19b_closed_all_d_and_d5_boxes"]["summary"]["d5_xi_n300_unshifted_c2_vs_hermiteBallEps"]["abs_c2_at_n300"]
    assert raw >= F(45595,10000) > F(1,5)
    return {"abc": [r["kernel"] for r in data], "nodes_Q1e6":nodes,"hull_S1e12":hull,
            "EFT-ON_lower_sign_margins":signs(hull),"EFT-OFF_reported_raw_c2":qstr(raw),
            "tail_starts":[r["lean_95box_tail_n0Tight"] for r in data],
            "scope":"Input box containment is numerical. IVT signs, joins and transfers are exact."}


def matrices(bank,b4):
    grid, fine = Grid(88),Grid(116)
    src = (HERE/"DirectRHVPole30030AndWeilFactor.lean").read_text()
    assert all(row in src for row in lean_data(bank))
    records = []
    for size,s,t in [(10,1000000000,10000000),(8,100000000,100000000)]:
        tables = list(grid.make(bank,size,s,t))
        assert tables == list(fine.make(bank,size,s,t)) and tuple(row[0] for row in tables)==KINDS
        for name,raw,pole in tables:
            a = project(raw,pole)
            if pole:
                back = [[v+F(2*s*pole[i]*pole[j],t*t) for j,v in enumerate(row)] for i,row in enumerate(raw)]
                assert project(back,pole)==a
                assert raw[0][0] < 0
            _,un = ldlt(raw)
            l,d = ldlt(a)
            den = s*t*t if pole else s
            assert len(d)==size-int(bool(pole)) and all(p > 0 for p in d)
            assert sum(p<0 for p in un)==int(bool(pole))
            CHECKS["LDLT_positive_pivots"] += len(d)
            records.append({"dim":size,"conductor":name,"project":bool(pole),
                "unprojected_first":qstr(un[0]/s),"negative_pivots":sum(p<0 for p in un),
                "pivots":[qstr(p/den) for p in d],"matrix_sha256":digest([raw,pole,a,panel(a)])})
    op = fine.dipole(bank)
    assert op == grid.dipole(bank)
    ref = b4["probe_4bii_weil_h30030_ldlt_and_multiconductor_dipole"]["summary"]["headline_H30030_full_operator_dipole"]
    dipoles = []
    for key,(pole,arch,prime_h,q70,q75) in zip(("zeta","Dirichlet_chi_neg4","Dirichlet_chi_pos12"),op):
        for literal in (pole,arch,prime_h,q70):
            assert f"nanoRead {literal}" in src or f"nanoRead ({literal})" in src or literal == 0
        online = pole+arch-prime_h
        assert online > 0 and online+q75 < online+q70 < 0
        for field,val in zip(("Pole","W_arch","P_H","W_full_beta070","W_full_beta075"),
                             (pole,arch,prime_h,online+q70,online+q75)):
            assert abs(ref[key][field]*1000000000-val) <= 501
        dipoles.append([key,pole,arch,prime_h,q70,q75,online+q70,online+q75])
        CHECKS["full_dipole_negatives"] += 2
    for beta in (F(51,100),F(3,5),F(7,10),F(3,4)):
        v = 2*beta-1
        six = 4*v*v
        lower = six/262144
        assert six/lower == 262144 and six > lower > 0
    return {"H":H,"heights":[0,20],"LDLT":records,"dipoles_nano":dipoles,
            "factor_six_over_guaranteed_lower":"262144/1",
            "scope":"Fixed rational data after 24-node quadrature and rounding at two grid precisions."}


def main():
    assert __debug__
    bank = bank_to(H)
    assert len(bank)==3248
    t4 = read("multibias_shards/receipt_t4_rh_grh19b_verify.json")
    b4 = read("bridges/receipt_bridge_4_direct_rh_douter_grh19b_all_d.json")
    r = {"mission":"P1-V331-PROMO","goldbach":goldbach(bank),"rolle":rolle(),
         "d5":d5_box(t4,b4),"weil":matrices(bank,b4),
         "native_operator_receipts":dict(CHECKS),"all_checks_ok":True}
    print(json.dumps(r,indent=2,sort_keys=True,allow_nan=False))


if __name__ == "__main__":
    main()
