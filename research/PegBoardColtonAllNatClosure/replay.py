"""Exact paired replay. The kernel proof consumes no Python results at runtime."""
from bisect import bisect_right
from collections import Counter
from hashlib import sha256
from math import prod, isqrt
import json
import re
from make_prefix import HERE, SRC, R, square_bank, pulse, flicker, bank
from make_cover import intervals
from schedule import cores, run, scales, M

W = 2310
TOP = 1053070


def clock(sources):
    k = j = ell = shared = amp = 0
    for _, v in sources:
        cb = min(v % 2, v//2)
        sq = v//2-cb
        k += v%2-cb
        j += int(sq>0)
        ell += cb
        shared += int(sq>0)*cb
        amp += sq
    assert k+j+ell-shared == len(sources)
    assert k+2*amp+3*ell == sum(v for _,v in sources)
    return [k,j,ell,shared,amp]


def wheel():
    data = R["wheels"][-1]
    up, down = data["A"], data["B"]
    assert up == [1,6,14,15,21] and down == [2,3,5,7,11,30,42,42,231]
    assert all(pulse(d,W) for d in up+down)
    assert sum(W//d for d in up) == sum(W//d for d in down)
    lo, hi = data["lower_jumps"], data["upper_jumps"]
    assert (len(lo),len(hi)) == (33,45)
    src = (HERE/"Wheel2310Cuts.lean").read_text()
    for jumps,label in ((lo,"hi"),(hi,"lo")):
        for sign,name in ((1,"Up"),(-1,"Dn")):
            nums = json.loads(re.search(r"def "+label+name+r" : List ℕ := (\[.*\])",src)[1])
            assert nums == [d for d,j in jumps if j==sign]
    cnt = Counter()
    x = 0
    for t in range(1,W+1):
        x += sum(pulse(d,t) for d in up)-sum(pulse(d,t) for d in down)
        assert x == sum(t//d for d in up)-sum(t//d for d in down)
        assert 1+sum(s for d,s in hi if d<=t) <= x <= 1+sum(s for d,s in lo if d<=t)
        cnt[x] += 1
    assert x == min(cnt) == 0 and max(cnt)==4
    return {"period":W, "crest_histogram":dict(sorted(cnt.items())),
            "lower_psi_jumps":len(lo), "upper_psi_jumps":len(hi),
            "psi_slope_lower":[957,1000],"psi_slope_upper":[2087,2000],
            "lcm_anchor_blocks":sum((HERE/f).read_text().count("def chip")
                                  for f in ("WheelInitialCases.lean","WheelBaseCases.lean"))}


def prefix_check(ps, hits, rows):
    # Independent divisor-incidence count at every integer. No prime API.
    inc = [0]*(TOP+1)
    for d in range(1,TOP+1):
        for a in range(d,TOP+1,d):
            inc[a] += 1
    gp = []
    ok = []
    margin = TOP
    for x in range(1,TOP+1):
        if inc[x] == 2:
            gp.append(x)
        if inc[x]*(x//inc[x]) == x:
            ok.append(x)
            assert inc[x] == rows[x][0]
        gap = 2*len(ok)-len(gp)
        assert gap >= 0
        if x > 500:
            margin = min(margin,gap)
    assert gp == ps and ok == hits
    chain = R["monotone_step_certificate"]["chain"][:74]
    assert (chain[0]["a"],chain[-1]["a"]) == (500,TOP)
    for row in chain:
        assert row["pi"] == bisect_right(ps,row["a"])
        assert row["T"] == bisect_right(hits,row["a"])
    assert all(y["pi"]<=2*x["T"] for x,y in zip(chain,chain[1:]))
    # Decode every physical witness in the Lean file, including its factor word.
    source = (HERE/"ColtonFinitePrefix.lean").read_text()
    blocks = re.findall(r"prefix_advance \w+ (\d+) (\d+) (\d+) (0x[0-9a-f]+)",source)
    a = i = k = 0
    for b,dp,dt,hexcode in blocks:
        b,dp,dt = int(b),int(dp),int(dt)
        assert a < b and i+dp <= 2*k and i+dp == bisect_right(ps,b)
        word = int(hexcode,16)
        assert k+dt == bisect_right(hits,b)
        for x in hits[k:k+dt]:
            assert word % (1<<128) == x+(rows[x][2]<<21)
            word >>= 128
        assert not word
        a,i,k = b,i+dp,k+dt
    assert (a,i,k) == (TOP,82340,46914)
    return {"first":0,"last":TOP,"prime_count":i,"witnesses":k,
            "coarse_links_from_500":len(chain)-1,"kernel_links_from_zero":len(blocks),
            "direct_addresses_including_zero":TOP+1,"least_2T_minus_pi_above_500":margin}


def channel_check(ps, hits, rows):
    src = (HERE/"CoreTableValues.lean").read_text()
    leaves = [tuple(map(int,u.split(','))) for u in re.findall(r"\.leaf ⟨([0-9,]+)⟩",src)]
    expected = R["reference_core_table"]
    sizes = [len(c) for c in cores]
    assert sizes == [expected[k] for k in ("num_ch1_cores","num_ch2_sq_cores","num_ch3_bases")]
    assert Counter(leaves) == Counter(sum(cores,[]))
    for power,group in zip((2,3,4),cores):
        assert [e[0] for e in group] == [d for d in hits
            if d <= (50000 if power==2 else 20000) and d % (power*rows[d][0]) == 0]
    bank0 = square_bank(1600)
    assert bank0 == ps[:bisect_right(ps,1600)]
    source = {}
    for d in range(1,50001):
        t,r = divmod(d,W)
        cell = flicker(W,t,r,bank0)
        clock(cell)
        assert prod(p for p,e in cell for _ in range(e)) == d
        tau = prod(v+1 for _,v in cell)
        if d in rows:
            assert (tau,cell[-1][0] if cell else 1) == rows[d][:2]
            source[d] = cell
    seen = set()
    tally = []
    for rank,group in enumerate(cores[:2],1):
        count = 0
        for row in group:
            d,g = row[:2]
            last = TOP//d if rank==1 else isqrt(TOP//d)
            for p in ps[bisect_right(ps,g):bisect_right(ps,last)]:
                x = d*p if rank==1 else d*p*p
                assert x not in seen and x in rows and rows[x][1] == p
                assert rows[x][0] == (rank+1)*rows[d][0]
                seen.add(x)
                count += 1
        tally.append(count)
    # A paid two-prime example outside the finite prefix. The inner D*p is
    # strictly beyond the first channel, and the last source occurs once.
    d = 36
    assert d in {e[0] for e in cores[2]}
    p,q = bank0[bisect_right(bank0,50000//d):][:2]
    x = d*p*q
    t,r = divmod(x,W)
    cell = flicker(W,t,r,bank0)
    assert cell == source[d]+[(p,1),(q,1)] and d*p>50000
    tau = prod(e+1 for _,e in cell)
    assert pulse(tau,x) and tau == 4*rows[d][0]
    assert sum(2 for i in range(1,isqrt(x)+1) if i*(x//i)==x) == tau
    return {"core_counts":sizes,"direct_and_square_disjoint_counts_at_top":tally,
            "source_clock_addresses":50000,
            "address":{"W":W,"t":t,"r":r,"x":x,"base":d,"penultimate":p,
                       "terminal":q,"cofactor":x//q,"remainder":x-q*(x//q),
                       "tau":tau,"indexed_rsc":clock(cell),"sources":cell}}


def cover_check():
    # Remove only the two-prime contribution. Thresholds and all intervals stay fixed.
    src = (HERE/"ColtonIntervalCover.lean").read_text()
    bands = [tuple(map(int,row.split(','))) for row in re.findall(r": Band := ⟨([0-9,]+)⟩",src)]
    route = list(intervals())
    assert route[0][0] == TOP and route[-1][1] == 0
    assert all(b==c and b>a for (a,b),(c,_) in zip(route,route[1:]))
    assert len(route)==len(bands)
    profile = []
    for band,(a,b) in zip(bands,route):
        assert band == (a,b,*scales(a),*(scales(b) if b else (0,0,0)))
        gap,direct,paired = run(a,b)
        cap = 1043500*1000000 + 1340000*M//scales(a)[1]+1
        assert gap == 2*(direct+paired)-cap and gap>=0
        profile.append(dict(left=a,right=b or None,direct=direct,pairs=paired,
                            pi_budget=cap,on_gap=gap,off_gap=2*direct-cap))
    off = sum(r["off_gap"]>=0 for r in profile)
    assert off<len(route) and profile[-1]["off_gap"]<0
    return {"units_per_one":M,"fixed_bands":len(route),"EFT-ON":len(route),
            "EFT-OFF":off,"first_off_failure":next(r["left"] for r in profile if r["off_gap"]<0),
            "minimum_on_gap":min(r["on_gap"] for r in profile),"bands":profile}


def main():
    assert __debug__
    w = wheel()
    ps, hits, rows = bank(TOP)
    prefix = prefix_check(ps,hits,rows)
    ch = channel_check(ps,hits,rows)
    cover = cover_check()
    data = {"mission":"P6-PEGBOARD-V342-COLTON-ALL-NAT-CLOSURE","all_checks_ok":True,
            "source_sha256":sha256(SRC.read_bytes()).hexdigest(),
            "native_operator_receipts":{"extendBankLead":len(square_bank(isqrt(TOP))),
                "flicker_addresses":TOP,"indexedRSC5Of":ch["source_clock_addresses"],
                "owner_cores":sum(ch["core_counts"]),"anchor_intervals":w["lcm_anchor_blocks"]},
            "prefix":prefix,"channels":ch,"cover":cover,"wheel":w}
    print(json.dumps(data,indent=2,sort_keys=True))


if __name__=="__main__":
    main()
