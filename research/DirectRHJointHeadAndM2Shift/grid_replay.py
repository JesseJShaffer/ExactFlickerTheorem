"""Read-only v3.32 producer replay plus a local independent telescoped-head readout."""
from collections import Counter
from decimal import Decimal as D
from hashlib import sha256
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
LAB = HERE.parent / "v3_32_DirectRH_JointAbelSaddle_Lab"
sys.dont_write_bytecode = True
sys.path.insert(0, str(LAB))
EXPECTED = {
    "probe_rh_joint_abel_saddle.py": "b336ed682147e05e5b840eeede625096e0a785a5a5af19b29486b16e241b4241",
    "check_rh_joint_abel_saddle.py": "2baadc06353482483d625460835b4603a139ef12cc7a4c403743bd9e6dcc83f4",
    "receipt_rh_joint_abel_saddle.json": "be90d2c20b0553dac49a3cbb99975c41865c01dc806567db43fd45d70cbae113",
    "receipt_rh_joint_abel_saddle_checker.json": "a31430880d36714f86217259f17f5b41ea24d82718111a0d56d5f259e0fe40ce",
}
for filename, digest in EXPECTED.items():
    assert sha256((LAB / filename).read_bytes()).hexdigest() == digest

import probe_rh_joint_abel_saddle as lab

# Keep both the original backward sum and the production cut builder intact.
# Additionally read the head from D, the literal prefix, and the single endpoint.
M2 = r"""
  cpx shifted(0.0L);
  for (uint32_t m=1; m*m<=Q_max; ++m) {
    cpx fm = pref_q[m]-pref_q[m-1];
    shifted += (long double)mu[m]*fm*fm*pref_q[Q_max/(m*m)];
  }
  std::fprintf(extra, "M %s %s %.8Le\n", h_label.c_str(), SIG_NAMES[si],
      std::abs(shifted-H_Q_148));
"""
READ = r"""
  {
    cpx direct = target * RAIL[1] - (HQ-Hv[q0_eff-1])*RAIL[q0_eff];
    for (uint32_t j=1; j<q0_eff; ++j)
      direct -= (Hv[j]-Hv[j-1])*RAIL[j];
    direct = NORMALIZE;
    std::fprintf(extra, "MODE %s %s %s %s %s %u %u %.18Lf %.18Lf %.18Lf %.8Le\n",
      h_label.c_str(),SIG_NAMES[si],W_NAMES[wi],rname,SCHEME_NAMES[sc],Q0_LIST[qi],q0_eff,
      std::abs(direct),tL1,1.0L+direct.real(),std::abs(direct-jh));
  }
"""


ALIGNED = r"""
  if (sc == 0 && is148 && wi == 0 && qi == 0) {
    cpx head = jh;
    long double tail = tL1;
    for (int bi=0; bi<M; ++bi) {
      cpx ps(0.0L);
      for (uint32_t q=tcuts[bi]; q<tcuts[bi+1]; ++q) ps += aq[q];
      head += ps;
      tail -= std::abs(ps);
      std::fprintf(extra,"K %s %s %u %.18Lf %.18Lf\n",h_label.c_str(),SIG_NAMES[si],
        tcuts[bi+1],std::abs(head)+tail,1.0L+head.real()-tail);
    }
  }
"""


def extend(src, out):
    def insert(src, key, more):
        assert src.count(key) == 1
        return src.replace(key, key + "\n" + more)
    src = insert(src, "if (argc < 3) return 2;", 'auto extra = std::fopen(' +
                 json.dumps(str(out)) + ', "w"); if (!extra) return 8;')
    src = insert(src, "long double arg_z2s = std::arg(z2s);", M2)
    src = insert(src, "long double bound_j = std::abs(jh) + tL1;",
                 READ.replace("RAIL", "Dt").replace("NORMALIZE", "direct + low_lean").replace("MODE", "A") + ALIGNED)
    return insert(src, "jh_bounds[qi] = std::abs(jh) + tL1;",
                  READ.replace("RAIL", "Df").replace("NORMALIZE", "direct * inv_cf").replace("MODE", "F"))


def fresh_grid():
    base = HERE / ".work/.lake"
    base.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=base) as tmp:
        out = Path(tmp) / "reassociated.txt"
        source, scratch, temp = lab.CPP_KERNEL_SOURCE, lab.SCRATCH_DIR, os.getenv("TMPDIR")
        try:
            lab.CPP_KERNEL_SOURCE = extend(source, out)
            lab.SCRATCH_DIR = Path(tmp)
            os.environ["TMPDIR"] = tmp
            ops = lab.OpCounter()
            grid = lab.compile_and_run_cpp_probe(lab.NativeTiltedMellinZeta(ops), ops)
            assert grid["all_identities_ok"]
            return grid, out.read_text().splitlines()
        finally:
            lab.SCRATCH_DIR, lab.CPP_KERNEL_SOURCE = scratch, source
            if temp is None:
                os.environ.pop("TMPDIR", None)
            else:
                os.environ["TMPDIR"] = temp


def references():
    def reject(x):
        raise ValueError(x)
    src, chk = [json.loads((LAB / name).read_bytes(), parse_float=reject, parse_constant=reject)
                for name in EXPECTED if name.endswith(".json")]
    assert src["all_checks_ok"] and chk["all_checks_ok"]
    assert chk["probe_receipt_sha256"] == EXPECTED["receipt_rh_joint_abel_saddle.json"]
    return src


def parse_extra(lines):
    residual, obs, shift, knots = [], {}, {}, {}
    for line in lines:
        tag, height, sig, *fields = line.split()
        cell = height + "__sig_" + sig
        if tag == "K":
            knots.setdefault(cell, []).append((int(fields[0]),D(fields[1]),D(fields[2])))
            continue
        if tag == "M":
            shift[cell] = D(fields[0])
            continue
        w, ring, scheme, req, eff, a, b, c, err = fields
        key = (cell, w+"__"+ring, scheme, tag, int(req))
        assert key not in obs and tag in ("A", "F")
        obs[key] = int(eff), D(a), D(b), D(c)
        residual.append(D(err))
    assert len(obs) == 5120 and len(shift) == 32
    assert max(residual) < D("1e-10") and max(shift.values()) < D("1e-10")
    return obs, knots, {"max_shift_difference": str(max(shift.values())),
                 "max_head_difference": str(max(residual)), "shift_cells": len(shift),
                 "head_rows": len(obs)}


def compare_grid(ref, grid, lines):
    """Use the fresh unrounded telescope readouts for both sufficient tests."""
    assert grid == ref["grid_32_cells"]
    obs, knots, extra = parse_extra(lines)
    cells = grid["cells"]
    assert len(cells) == 32
    stats, positivity, norm60, selected = {}, {}, {}, {}
    gaps, tests = [], []
    for name, cell in sorted(cells.items()):
        for key, core in cell["autopsy"].items():
            full = cell["mechanism_b_norm_full"][key]
            re = D(core["Re_Z_target"])
            positivity.setdefault(key, []).append(re)
            for sc, row in cell["mechanism_a"][key]["schemes"].items():
                nf = full["schemes"][sc]
                packet = D(row["OFF2_packet_ball"])
                split = D(row["OFF2_capstone_split"])
                ctrl = D(nf["OFF2_capstone_split_norm_full"])
                grouped = D(nf["OFF2_norm_full"])
                assert abs(D(row["groupedNorm"]) + D(core["abs_totalSaddle"]) - packet) <= D("1e-6")
                assert abs(D(nf["groupedNorm_norm_full"]) + D(full["abs_saddleTerm_norm"]) - grouped) <= D("1e-6")
                assert split >= packet and ctrl >= grouped and D(full["abs_C_full"]) > 0
                counts = stats.setdefault(key+"/"+sc, Counter())
                counts["packet_ball"] += int(packet < 1)
                counts["split"] += int(split < 1)
                for mode, direct in [("A", re), ("F", D(full["Re_Z_norm_target"]))]:
                    for q in lab.Q0_GRID:
                        eff, a, tail, rh = obs[name, key, sc, mode, q]
                        assert eff == min(q, cell["q_max"])
                        bound = a + tail
                        ball, hp = bound < 1, rh > tail
                        tests += [abs(bound - 1), abs(rh - tail)]
                        assert not ball or hp
                        assert rh - tail <= direct + D("1e-6")
                        if hp:
                            assert direct > 0
                        if eff == cell["q_max"]:
                            assert tail == 0 and hp == (direct > 0)
                        label = mode + str(q)
                        counts[label+"_ball"] += int(ball)
                        counts[label+"_half"] += int(hp)
                        counts[label+"_terminal"] += int(eff == cell["q_max"])
                        if mode == "A":
                            comp = row["jointHead_by_q0"]["q0_"+str(q)]
                            expect = comp["bound_jointHead"]
                            assert ball == comp["lt_1"] and eff == comp["q0_eff"]
                            if q == 2:
                                gaps.append(packet - bound)
                                assert D(core["cos_headP_G2_vs_totalSaddle"]) < 1
                                assert abs(D(core["abs_headP_G2_plus_totalSaddle"]) - a) < D("1e-6")
                                assert abs(D(row["groupedNorm"]) - D(core["abs_headP_G2"]) - tail) < D("1.1e-6")
                        else:
                            expect = nf["ON_q0_"+str(q)]
                            if q == 2 and sc == "wave_W900" and cell["sigma_label"] == "0.60":
                                level = norm60.setdefault(key, Counter())
                                level["split"] += int(ctrl < 1)
                                level["grouped"] += int(grouped < 1)
                                level["joint"] += int(ball)
                        assert abs(bound - D(expect)) < D("0.000000501")
                        if key == "w5__ring_148" and sc == "wave_W900" and mode == "A" and q in (2, 900):
                            report = selected.setdefault(name, dict(Q=cell["q_max"], Re_Z_target=str(re),
                                split=str(split), packet_ball=str(packet), R_ball=core["R_ball"]))
                            report[label] = dict(cut=eff, ball=str(bound), half_slack=str(rh-tail),
                                                 head_re_plus_one=str(rh), tail=str(tail))
    assert len(gaps) == 512 and min(gaps) > D("1e-6")
    assert min(tests) > D("1e-6")
    key = "w5__ring_148"
    anchor = stats[key+"/wave_W900"]
    assert [anchor[z] for z in ("packet_ball","A2_ball","A900_ball")] == [10,15,22]
    assert len(norm60) == 4 and all(v["joint"] == 8 for v in norm60.values())
    assert len(positivity[key]) == 32 and min(positivity[key]) > 0
    for name, row in selected.items():
        Q = row["Q"]
        arc = knots[name]
        assert [k for k, _, _ in arc] == list(range(900, Q, 900)) + [Q]
        assert abs(arc[0][2] - D(row["A900"]["half_slack"])) < D("1e-10")
        assert abs(arc[-1][2] - D(row["Re_Z_target"])) < D("1e-6")
        path = [(2, D(row["A2"]["ball"]), D(row["A2"]["half_slack"]))] + arc
        for (_, b0, s0), (_, b1, s1) in zip(path, path[1:]):
            assert b1 <= b0 + D("1e-10") and s1 + D("1e-10") >= s0
        k, b, slack = next(triple for triple in path if triple[2] > 0)
        row["first_aligned_half"] = k
        row["first_aligned_ball_bound"] = str(b)
        row["first_aligned_half_slack"] = str(slack)
        row["half_before_terminal"] = row["first_aligned_half"] < Q
        row["last_nonterminal_slack"] = str(path[-2][2])
    first = Counter(str(r["first_aligned_half"]) for r in selected.values())
    assert all(r["half_before_terminal"] for r in selected.values())
    return dict(first_nonterminal_half_w5_148=first, precision="v3.32 native numeric producer, separate from Decimal60",
        cell_count=len(cells), all_grid_fields_reproduced=True, signed_telescope=extra,
        metadata=grid["meta"], scores=stats, strict_q0_two_wins=sum(g > 0 for g in gaps),
        min_strict_gap_vs_rounded_packet=str(min(gaps)), min_test_distance=str(min(tests)),
        norm_full_sigma060_wave900=norm60, w5_148_wave900=selected,
        direct_Re={k:dict(positive=sum(x > 0 for x in v), minimum=str(min(v)))
                   for k,v in positivity.items()}, reference_hashes=EXPECTED)

