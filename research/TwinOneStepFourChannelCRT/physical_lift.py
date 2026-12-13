"""Independent #010/#163 address replay and histogram tests. All centers are one-based."""
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
from subprocess import run, check_output
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SURVEY = HERE.parent / "v3_37A_TwinPrimes_OneStep_Survey1_Lab"
PIN = "99f7f311da901b107ea5309a8eea4241fdaab9a5d2a4dda3ad42eb05fa70ffa9"


def fail(tok):
    raise ValueError(tok)


def read(path, pin):
    raw = Path(path).read_bytes()
    assert sha256(raw).hexdigest() == pin
    return json.loads(raw, parse_float=fail, parse_constant=fail)


def inputs():
    report = read(SURVEY / "receipt_tp_onestep_survey1.json", PIN)
    r = report["inputs"]
    wake = read(r["wake_bitmap_receipt"], r["wake_bitmap_sha256"])
    inductive = read(r["inductive_fq_receipt"], r["inductive_fq_sha256"])
    stages = {s["p"]: s for s in wake["cyclic_stages"]}
    for s in stages.values():
        s["hist"] = Counter({(x, y): n for x, y, n in s["joint_gap_counts"]})
        assert s["count"] == sum(s["hist"].values())
        assert s["period"] == sum(x*n for (x, _), n in s["hist"].items())
    return report, stages, inductive


def columns(survey):
    """Consume raw integer observations, with no survey evaluation code or precomputed relabeling."""
    r = survey["inputs"]
    src = Path(r["cpp_engine_source"])
    assert sha256(src.read_bytes()).hexdigest() == r["cpp_engine_sha256"]
    work = HERE / ".work"
    work.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=work) as tmp:
        env = dict(os.environ, TMPDIR=tmp)
        exe = Path(tmp) / "lifts"
        run(["g++", "-O3", "-std=c++20", "-fopenmp", src, "-o", exe], cwd=tmp, env=env, check=True)
        data = check_output([exe, "batch", "0"], text=True, cwd=tmp, env=env)
    bank = {}
    for line in data.splitlines():
        fields = line.split()
        if not fields:
            continue
        if fields[0] == "SECTION":
            stage = int(fields[1].split("->")[1])
            totals = list(map(int, fields[4:]))
            bank[stage] = [Counter() for _ in range(4)]
        elif fields[0] == "ENDSECTION":
            assert [sum(c.values()) for c in bank[stage]] == totals
        else:
            x, y, *counts = map(int, fields)
            assert len(counts) == 4
            for c, n in zip(bank[stage], counts):
                if n:
                    c[x, y] += n
    assert len(bank) == 9
    return bank


def pulse(p, x):
    return x//p - (x-1)//p


def hit(p, k):
    return pulse(p, 6*k-1) + pulse(p, 6*k+1)


def arcs(p):
    m, m2 = [k for k in range(1, p+1) if hit(p, k)]
    assert m + m2 == p and 2*m < p-2*m
    return 2*m, p-2*m


def gap(slots, W, i):
    i %= len(slots)
    return slots[i+1]-slots[i] if i+1 < len(slots) else W+slots[0]-slots[i]


def physical(stages):
    # Indexed slots stay attached to their old cyclic indices, even at either seam.
    W, old, observed = 1, [1], {}
    for p in stages:
        if p > 19:
            break
        n = len(old)
        loc, live = [], []
        for j in range(p):
            for i, k in enumerate(old):
                addr = W*j+k
                if hit(p, addr):
                    continue
                assert divmod(addr-1, W) == (j, k-1)
                assert divmod(addr-1, W*p) == ((addr-1)//W//p, k-1 + W*(j%p))
                loc.append(j*n+i)
                live.append(addr)
        assert len(live) == (p-2)*n == stages[p]["count"]
        out = [Counter() for _ in range(4)]
        unchanged = Counter()
        for i, pos in enumerate(loc):
            L = gap(loc, n*p, i-1)-1
            R = gap(loc, n*p, i)-1
            c = 0 if L+R == 0 else 1 if L+R == 1 else 2 if L*R else 3
            out[c][gap(live, W*p, i-1), gap(live, W*p, i)] += 1
            if not c:
                unchanged[(pos-1)%n] += 1
        assert sum(out, Counter()) == stages[p]["hist"]
        if p >= 7:
            for i, k in enumerate(old):
                x = gap(old, W, i)
                y = gap(old, W, (i+1)%n)
                hits = [{j for j in range(p) if hit(p, a+W*j)} for a in (k, k+x, k+x+y)]
                assert all(len(h) == 2 for h in hits)
                assert unchanged[i] == p - len(set.union(*hits))
            observed[p] = out
        W, old = W*p, live
    return observed


def predicted_ch0(hist, p):
    """Run the lift on distinct parent gap pairs, without materializing p copies per address."""
    a, b = arcs(p)
    rails = {i for i in range(p) if hit(p, i)}
    assert len(rails) == 2
    out, dist = Counter(), Counter()
    for (x, y), n in hist.items():
        erased = {(r-d)%p for r in rails for d in (0, x, x+y)}
        excess = 6-len(erased)
        assert 0 <= excess <= 4
        assert bool(excess) == any(d%p in (0, a, b) for d in (x, y, x+y))
        out[x, y] = n*(p-6+excess)
        dist[excess] += n
    return out, [dist[i] for i in range(5)]


def lift_checks(report, stages, bank):
    direct = physical(stages)
    assert set(direct) == {7, 11, 13, 17, 19}
    rows = []
    section = report["probe_1_onestep_and_3channel_anatomy"]
    for item in section["part_1b_exact_3channel_full_period"]:
        p = item["p_new"]
        src, dst = stages[item["p_old"]], stages[p]
        assert dst["period"] == src["period"]*p
        assert dst["count"] == (p-2)*src["count"]
        assert sum(bank[p], Counter()) == dst["hist"]
        if p in direct:
            assert direct[p] == bank[p]
        predicted, spectrum = predicted_ch0(src["hist"], p)
        assert predicted == bank[p][0] and sum(spectrum) == src["count"]
        c = item["channel_counts"]
        observed = [sum(column.values()) for column in bank[p]]
        assert observed == [c[key] for key in ("ch0_unchanged", "ch1_single_merge",
                                               "ch2a_bilateral_resonant", "ch2b_onesided_multi")]
        rows.append(dict(p=p, W=src["period"], parent=src["count"], lifted=dst["count"],
                         actual_by_channel=observed, parent_excess_0_to_4=spectrum,
                         direct_enumeration=p in direct))
    assert [col[40,48] for col in bank[37]] == [0, 0, 9, 0]
    return rows
