"""Rebuild every parent triple. No survey code, generated tables or prime oracle."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import subprocess

HERE = Path(__file__).resolve().parent
SURVEY = HERE.parent / "v3_44A_TwinPrimes_OneStepCRT_Survey2_Lab"
PIN = "902538debbf6e3f362849e38a0746e1baa94362e83eee41e6e60ce7dae7241eb"


def reject(tok):
    raise ValueError(tok)


def read(path, pin):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == pin
    return json.loads(raw, parse_float=reject, parse_constant=reject)


def survey():
    data = read(SURVEY / "receipt_v3_44A.json", PIN)
    assert data["all_checks_ok"]
    target = data["inputs"]
    wake = read(HERE.parent / "TwinWakeAndBitmapRuns/receipt_twin_wake_bitmap.json",
                target["wake_bitmap_sha256"])
    return data, {row["p"]: row for row in wake["cyclic_stages"]}


def pulse(p, n):
    return n // p - (n - 1) // p


def strike(p, k):
    return pulse(p, 6*k-1) or pulse(p, 6*k+1)


def observe():
    work = HERE / ".work"
    work.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=work) as folder:
        env = dict(os.environ, TMPDIR=folder, OMP_NUM_THREADS="5")
        exe = Path(folder) / "positions"
        subprocess.run(["g++", "-O3", "-std=c++20", "-fopenmp", "-Wall", "-Werror",
                        HERE / "centers.cpp", "-o", exe], env=env, cwd=folder, check=True)
        return subprocess.check_output([exe], cwd=folder, env=env)


def parse(raw):
    data = {}
    for line in raw.decode("ascii").splitlines():
        tag, *args = line.split()
        key, count, *rest = map(int, args)
        if tag == "S":
            assert key not in data
            tri, inner, both, multi = (Counter() for _ in range(4))
            data[key] = tri, inner, both, multi, count, rest[0]
        elif tag == "T":
            c, n = rest
            tri[key, count, c] += n
        elif tag == "I":
            inner[key] += count
        else:
            assert tag == "M"
            if rest[0]:
                both[key, count] += rest[0]
            if rest[1]:
                multi[key, count] += rest[1]
    return data


def heads():
    """#171 least candidate outside all previously generated source pulses."""
    bank = [2]
    anchor = 2
    while bank[-1] < 37:
        c = 2
        while any(pulse(p,c) for p in bank):
            c += 1
        assert c <= anchor+1
        bank.append(c)
        anchor *= c
    return bank[2:]


def physical():
    """Second method. Expand one-based physical slots through 19, including the seam."""
    old, W, stages = [1], 1, {}
    for p in heads()[:6]:
        n = len(old)
        live, idx = [], []
        for j in range(p):
            for i, k in enumerate(old):
                t = W*j+k
                if strike(p, t):
                    continue
                u, rem = divmod(t-1, W)
                assert (u,rem) == (j,k-1)
                assert divmod(t-1,p*W) == (u//p, rem+W*(u%p))
                live.append(t)
                idx.append(j*n+i)
        assert len(live) == n*(p-2) and live[-1] == p*W
        if p > 5:
            gaps = [v-u for u,v in zip([0]+old,old)]
            tri = Counter(zip(gaps,gaps[1:]+gaps[:1],gaps[2:]+gaps[:2]))
            columns = [Counter() for _ in range(4)]
            loc = idx+[idx[0]+p*n]
            slots = live+[live[0]+p*W]
            for i,c in enumerate(live):
                left = loc[i]-(loc[i-1] if i else -1)-1
                right = loc[i+1]-loc[i]-1
                kind = (0 if left+right == 0 else 1 if left+right == 1
                        else 2 if left and right else 3)
                columns[kind][c-(live[i-1] if i else 0), slots[i+1]-c] += 1
            stages[p] = (tri,columns)
        old, W = live, p*W
    return stages


def histogram(stage):
    return Counter({(x,y): n for x,y,n in stage["joint_gap_counts"]})


def recover(old, new, obs, meta, direct):
    """Assign Ch0 and Ch1 from #163 strikes on triples and quadruples of sites."""
    tri, inner, both, multi, h11, ch3_min = obs
    W, p = old["period"], new["p"]
    X = Counter()
    assert new["period"] == p*W and new["count"] == (p-2)*old["count"]
    # Recenter on W*p. Changing the parent center permutes all p wave indices.
    assert len({(W*j)%p for j in range(p)}) == p
    cache = {}

    def strikes(d):
        if d not in cache:
            cache[d] = {j for j in range(p) if strike(p, p*W+W*j+d)}
            assert len(cache[d]) == 2
        return cache[d]

    C0, C1, excess, hist_e = (Counter() for _ in range(4))
    merged, lag2 = Counter(), Counter()
    for (a,b,c), n in tri.items():
        X[a,b] += n
        merged[a+b,c] += n
        lag2[a,c] += n
        l, m, r, s = (strikes(k) for k in (0,a,a+b,a+b+c))
        # Only the middle-left or only the middle-right site disappears.
        C1[a+b,c] += n*len(m-l-r-s)
        C1[a,b+c] += n*len(r-l-m-s)
    assert X == histogram(old) and tri == Counter({(c,b,a):n for (a,b,c),n in tri.items()})
    for (a,b), n in X.items():
        e = 6-len(strikes(0) | strikes(a) | strikes(a+b))
        assert 0 <= e <= 4
        hist_e[e] += n
        excess[a,b] = n*e
        C0[a,b] = (p-6+e)*n
    columns = [C0,C1,both,multi]
    Y = sum(columns,Counter())
    assert Y == histogram(new) and sum(Y.values()) == new['count']
    assert sum(n*a for (a,b),n in Y.items()) == p*W
    assert sum(n*b for (a,b),n in Y.items()) == p*W
    assert [hist_e[i] for i in range(5)] == meta["ch0_parent_excess_0_to_4"]
    assert [sum(col.values()) for col in columns] == meta["channel_counts"]
    if p in direct:
        assert direct[p] == (tri,columns)
    lo, hi = [k for k in range(1,p+1) if strike(p,k)]
    A, B = sorted((hi-lo,p-(hi-lo)))
    assert (A,B) == (meta["twinArcA"],meta["twinArcB"])
    assert all(t >= A and t%p in (0,A,B) for t in inner)
    assert sum(inner.values()) == sum(both.values())
    # In Ch3 the opposite, unmerged side may be longer. The C++ walker
    # independently checks the actual merged side at the point of the strike.
    assert all(max(x,y) >= A+2 for x,y in multi)
    prov = meta["ch2_provenance"]
    assert ch3_min == prov["ch3_min_merged_gap"]
    assert ch3_min >= A+2 if multi else ch3_min == 0
    assert min(inner,default=0) == prov["ch2_min_inner_sum"]
    assert h11 == prov["ch2_h11"] and sum(inner.values())-h11 == prov["ch2_higher"]
    for t,key in ((0,"0"),(A,"a"),(B,"b")):
        assert sum(n for h,n in inner.items() if h%p == t) == prov["ch2_res_"+key]
    assert prov["ch2_res_other"] == 0
    return X,Y,columns,excess,tri,merged,lag2,A,B
