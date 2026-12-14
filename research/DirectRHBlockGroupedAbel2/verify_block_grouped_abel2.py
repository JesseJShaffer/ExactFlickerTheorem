"""Exact grid replay, followed by a separately evaluated Stage 10 numerical check."""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import ceil, isqrt, pi
import cmath
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
EFT = HERE.parents[1]
REF = HERE.parent / "v3_31_DirectRH_Abel2_Sawtooth_Lab" / "receipt_rh_abel2_sawtooth.json"
sys.dont_write_bytecode = True
sys.path.insert(0, str(EFT / "Python"))
from eft_kernel_lib.ref.space_access import EFTSpace
from eft_kernel_lib.engines.v328_receiver_primitives import x_strict_horizon, quintic_outward_w5_rat

OPS = Counter()
TILES = ((36, (4, 9), F(2, 3), F(4, 3)), (900, (4, 9, 25), F(16, 25), F(57, 25)))
HEIGHTS = ("100", "1000", "7500.520759", "15000", "25000")


def pulse(q, x):
    """#016 bPulse q 0 x for x positive."""
    assert q > 0 and x > 0
    return x // q - (x-1) // q


def physical_mask(x, bank):
    if x == 0:
        return 0  # all nonempty square banks strike the zero slot
    return int(not any(pulse(d, x) for d in bank))


def exact_wave(space):
    for q in range(1, 101):
        hits = 0
        for x in range(1, 301):
            hits += pulse(q, x)
            assert pulse(q, x) == F(1, q) + F((x-1) % q - x % q, q)
            assert hits == F(x, q) - F(x % q, q)
            OPS["bPulse_sawtooth_and_telescope"] += 1
    tiles = {}
    for W, bank, dc, H in TILES:
        zero = [0]
        pos = [0]
        for j in range(W):
            zero.append(zero[-1] + physical_mask(j, bank) - dc)
            pos.append(pos[-1] + physical_mask(j+1, bank) - dc)
            for t in (0, 1, 7, 127):
                x = t*W+j
                assert physical_mask(x, bank) == physical_mask(j, bank)
                if x:
                    rec = space.cardinal(x)
                    sf = int(rec.abs_T == 1)
                    # Strip the local primes. The complementary square bank stays live.
                    rest = x
                    for d in bank:
                        p = isqrt(d)
                        while pulse(p, rest):
                            rest //= p
                    residual = int(space.cardinal(rest).abs_T == 1)
                    assert sf == dc*residual + (physical_mask(j, bank)-dc)*residual
                    assert sf == int(rec.small_omega == rec.big_omega)
                    OPS["static_bitmap_and_covariance"] += 1
        assert zero[-1] == pos[-1] == 0
        assert max(map(abs, zero)) == H == max(map(abs, pos))
        count = sum(physical_mask(j, bank) for j in range(W))
        assert count == W*dc
        tiles[str(W)] = dict(bank=bank, eligible=count, density=str(dc), closure="0",
                             absolute_peak=str(H), zero_based_negative_at=zero.index(-H),
                             one_based_positive_at=pos.index(H))
    return tiles


def marks(space):
    factorial, primorial = [1, 1], [1]
    for i in range(1, 11):
        factorial.append(factorial[-1]*(i+1))
        primorial.append(primorial[-1]*space.prime_at(i-1))
    return factorial, primorial


def curve(m, x):
    k = bisect_right(m, x)-1
    s, w, v = x-m[k], m[k+1]-m[k], m[k+2]-m[k+1]
    a, b = F(2, 2*w-1)-F(1, w), F(1, w)-F(2, 2*v-1)
    chord = k+F(s, w)
    val = chord + a*b*s*(w-s)/(a*s+b*(w-s))
    assert 0 <= val-chord <= F(1, w) < F(2, x)
    assert k <= val < k+1
    return val


def exact_curves(rulers):
    result = {}
    for name, m in zip(("fLogQ", "pLogQ"), rulers):
        ys = [curve(m, n) for n in range(1, 5043)]
        raw = [bisect_right(m, n)-1 for n in range(1, 5043)]
        second = lambda y: [a-2*b+c for a,b,c in zip(y, y[1:], y[2:])]
        assert max(second(ys)) < 0 < max(second(raw))
        OPS[name+"_pincer"] += len(ys)
        OPS[name+"_strict_sign"] += len(ys)-2
        nodes = [x for x in m if 2 <= x <= 5042]
        for l, r, s in zip(nodes, nodes[1:], nodes[2:]):
            a, b, c = [ys[j-1] for j in (l, r, s)]
            assert c-2*b+a == 0 and (c-b)/(s-r) < (b-a)/(r-l)
            OPS["unequal_width_knot_sign"] += 1
        result[name] = dict(knots=nodes, raw_positive=sum(y>0 for y in second(raw)),
                            smooth_negative=len(ys)-2, unscaled_at_knots="0")
    return result


def charges(p, G, cuts, zero):
    """Prefix before l, inclusive head through Q. Return unnormalized complex or rational packets."""
    Q = len(p)-1
    assert cuts[0] == 2 and cuts[-1] == Q and all(l<r for l,r in zip(cuts,cuts[1:]))
    pref = [zero, zero]
    for q in range(2, Q+1):
        pref.append(pref[-1]+p[q])
    T = pref[-1]
    head = T*G[2]
    backward = [zero, zero] + [(pref[q]-T)*(G[q]-G[q+1]) for q in range(2,Q)]
    direct = sum((p[q]*G[q] for q in range(2, Q+1)), zero)
    outer, inner, packets = [], [], []
    for l, r in zip(cuts,cuts[1:]):
        a = (pref[l-1]-T)*(G[l]-G[r])
        b = sum((p[q]*(G[q]-G[r]) for q in range(l,r)), zero)
        block = sum(backward[l:r], zero)
        if isinstance(zero, F):
            assert a+b == block
            OPS["exact_packet_backward"] += 1
        else:
            assert abs(a+b-block) < 1e-10
            OPS["analytic_packet_backward"] += 1
        outer.append(a)
        inner.append(b)
        packets.append(block)
    error = abs(head + sum(packets, zero) - direct)
    assert error == 0 if isinstance(zero, F) else error < 1e-10
    grouped = abs(head)+sum(map(abs, packets))
    ungrouped = abs(head)+sum(map(abs, backward))
    split = abs(head)+sum(map(abs, outer))+sum(map(abs, inner))
    eps = 0 if isinstance(zero, F) else 1e-10
    assert abs(direct) <= grouped+eps and grouped <= min(ungrouped, split)+eps
    return direct, head, grouped, ungrouped, split


def exact_blocks(space, rulers):
    f, p = rulers
    controls = []
    for Q in (2, 3, 4, 5, 6, 7, 9, 12, 36, 177, 900, 901, 1811):
        w = [F(0)] + [F(pulse(4, j)-pulse(9, j)) for j in range(1, Q+1)]
        G = [F(0)] + [curve(f, j)-curve(p, j) for j in range(1, Q+1)]
        for seq in (range(2,Q+1), f, p, range(36,Q,36), range(900,Q,900)):
            cuts = sorted({2,Q} | {j for j in seq if 2<j<Q})
            direct, head, *_ = charges(w, G, cuts, F(0))
        if Q <= 12:
            pref = sum((physical_mask(j, TILES[1][1])-F(16,25) for j in range(Q)), F(0))
            row = [curve(f,Q), curve(p,Q), pref, direct-head, head]
            controls.append([Q] + [v for x in row for v in (x.numerator, x.denominator)])
    # A second independent check uses the #148 tail and a rational q-phase.
    for k in (4, 7, 11, 18):
        x0 = x_strict_horizon(k)
        edge = x0+x0//2
        S = isqrt(edge)
        Q = edge//(S+1)
        phase = [F(0)] + [F(int(space.cardinal(q).abs_T == 1),q) for q in range(1,Q+1)]
        D = [F(0)]
        for q in range(1,Q+1):
            D.append(sum((F(1-2*(space.cardinal(d).big_omega%2),d) *
                          quintic_outward_w5_rat(F(q*d-x0, edge-x0))
                          for d in range(S+1, edge)), F(0)))
        for m in rulers:
            charges(phase,[D[1]-d for d in D],sorted({2,Q} | {i for i in m if 2<i<Q}),F(0))
            OPS["rational_148_ring_packets"] += 1
    return controls

# Analytic bridge. Only this section uses complex phases and rounding.
def horizon(t):
    k = ceil(float(t)/(2*pi))
    x0 = x_strict_horizon(k)
    edge = x0+x0//2
    return x0, edge, isqrt(edge), edge//(isqrt(edge)+1)


def emit_tails(space, jobs):
    base = HERE/".work"/".lake"
    base.mkdir(exist_ok=True, parents=True)
    top = max(horizon(t)[1] for t, _ in jobs)
    with TemporaryDirectory(dir=base) as tmp:
        exe = Path(tmp)/"phase"
        env = dict(os.environ, TMPDIR=tmp)
        subprocess.run(["g++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror",
                        HERE/"replay_phase.cpp", "-o", exe], env=env, check=True)
        args = "".join(" ".join(map(str, (t, sig, *horizon(t))))+"\n" for t,sig in jobs)
        base_n = min(space.limit_N, top)
        rows = subprocess.check_output([exe, space.s1_dir, str(base_n), str(top)],
                                       input=args, text=True, env=env)
    OPS["Space1_full_RSC_and_DT2"] = base_n
    OPS["wave_bank_171_promotion"] = top-base_n
    return iter(rows.splitlines())


def fmt(x):
    return format(x, ".6f")


def one_sample(space, rulers, t, sig, lines):
    x0, edge, S, Q = horizon(t)
    s = complex(float(sig), float(t))
    D, weights, dc, centered = [0j], [0j], [0j], [0j]
    count, pedestal, teeth = 0, F(0), F(0)
    active = 0
    W, bank, density, _ = TILES[1]
    for q in range(1,Q+1):
        idx, re_part, im_part = next(lines).split()
        assert int(idx) == q
        D.append(complex(float(re_part), float(im_part)))
        rec = space.cardinal(q)
        sf = int(rec.abs_T==1)
        assert rec.abs_D*rec.abs_T*rec.abs_T == q and sf == int(rec.big_omega==rec.small_omega)
        # Source q has its own ruler address, independent of the d cofactor of q*d.
        tile, slot = divmod(q,W)
        eligible = physical_mask(slot,bank)
        assert physical_mask(q,bank) == eligible and q == W*tile+slot
        rest = q
        for d in bank:
            p = isqrt(d)
            while pulse(p, rest):
                rest //= p
        other = int(space.cardinal(rest).abs_T == 1)
        assert eligible*other == sf
        active += int(q>=2 and sf)
        base = cmath.exp(-s*cmath.log(q))
        weights.append(sf*base)
        dc.append(float(density*other)*base)
        centered.append(float((eligible-density)*other)*base)
        assert abs(dc[-1]+centered[-1]-weights[-1]) < 1e-14
        if sf:
            count += x0//q
            pedestal += F(x0,q)
            teeth += F(x0 % q,q)
        OPS["squarefree_phase_reads"] += 1
    assert pedestal-teeth == count
    G = [D[1]-d for d in D]
    row = dict(X0=x0, edge=edge, S=S, Q=Q, active=active, gem04_count=count,
               pedestal=fmt(float(pedestal)), teeth=fmt(float(teeth)))
    for name, nodes in (("wave_W36", range(36,Q,36)), ("wave_W900", range(900,Q,900)),
                        ("fLogQ_rung",rulers[0]), ("pLogQ_rung",rulers[1])):
        cuts = sorted({2,Q} | {j for j in nodes if 2<j<Q})
        direct, head, grouped, raw, split = charges(weights,G,cuts,0j)
        row[name] = dict(tiles=len(cuts)-1, grouped=fmt(grouped), macro_plus_inner=fmt(split),
                         within=fmt((grouped-abs(head))/(raw-abs(head))))
    # The OFF experiment takes separate norms of the DC and covariance backward terms.
    off_dc = charges(dc,G,[2,Q],0j)
    off_cov = charges(centered,G,[2,Q],0j)
    assert abs(off_cov[0]+off_dc[0]-direct) < 1e-10
    row.update(ungrouped=fmt(raw), abs_head=fmt(abs(head)), abs_Abel=fmt(abs(direct)),
               DC_triangle=fmt(off_dc[3]+off_cov[3]))
    return row


def compare_reference(grid):
    """Check label-for-label only after every newly evaluated cell is fixed."""
    ref = json.loads(REF.read_text())["part2_and_3_grid"]["cells"]
    for key, row in grid.items():
        old = ref[key]
        assert (row["Q"],row["edge"],row["active"]) == (old["q_max"],old["X_end"],old["q_sqfree_active"])
        assert row["gem04_count"] == old["gem04_sawtooth"]["N_sf_exact"]
        base = old["weights"]["w5__ring_148"]
        comparisons = [(row["ungrouped"],base["L1_abel2_bwd"]), (row["abs_Abel"],base["abs_T_Abel"]),
                       (row["DC_triangle"],old["gem07b_waveshear"]["W900_4_9_25"]["L1_DC_plus_cov"])]
        for band in ("wave_W36","wave_W900","fLogQ_rung","pLogQ_rung"):
            target = old["bands"]["w5__"+band]
            assert row[band]["tiles"] == target["n_bands"]
            comparisons.extend([(row[band]["grouped"],target["L1_grouped"]),
                                (row[band]["within"],target["rho_within_band"])])
        for a,b in comparisons:
            assert abs(F(a)-F(b)) <= F(1,1000000), (key, a, b)
            OPS["reference_decimal_comparisons"] += 1
        if key.endswith("0.60"):
            assert F(row["ungrouped"])>1
            assert max(F(row[b]["grouped"]) for b in ("wave_W900","fLogQ_rung"))<1
    wall = grid["t_25000__sig_0.52"]
    assert F(wall["wave_W900"]["grouped"])>1


def reject_float(value):
    raise AssertionError(value)


def main():
    assert __debug__
    space = EFTSpace()
    try:
        rulers = marks(space)
        tiles = exact_wave(space)
        curves = exact_curves(rulers)
        controls = exact_blocks(space,rulers)
        jobs = [(t,sig) for t in HEIGHTS for sig in ("0.52","0.60")]
        lines = emit_tails(space,jobs)
        grid = {"t_"+t.replace(".", "p")+"__sig_"+sig: one_sample(space,rulers,t,sig,lines)
                for t,sig in jobs}
        assert next(lines,None) is None
    finally:
        space.close()
    compare_reference(grid)
    out = dict(all_checks_ok=True, native_operator_receipts=dict(OPS), tiles=tiles, rulers=curves,
               control_order="j, fLogQ, pLogQ, centered prefix 900, packet, head (num/den pairs)",
               controls=controls, analytic_samples=grid,
               precision="Exact rational discrete checks. Stage 10 decimal strings, no interval bounds.",
               sources={p.name:sha256(p.read_bytes()).hexdigest() for p in (REF,HERE/"replay_phase.cpp")})
    data = json.dumps(out, indent=2, sort_keys=True, allow_nan=False)+"\n"
    json.loads(data, parse_float=reject_float, parse_constant=reject_float)
    dest = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else HERE/"receipt_block_grouped_abel2.json"
    assert dest.is_relative_to(HERE)
    dest.write_text(data)


if __name__ == "__main__":
    main()
