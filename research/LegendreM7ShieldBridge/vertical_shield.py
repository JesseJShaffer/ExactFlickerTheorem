"""Vertical level audit and all-start finite JhSq witnesses."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from subprocess import run
import sys

LAB = Path(__file__).resolve().parent.parent / "Jh_FirstWaveObstruction"
sys.path.insert(0, str(LAB))
from m6_controls import clock_bank, vertical
from wide_clocks import root3


def prefix_certificate(binary, record):
    """Two traversals, first by wave, then by square shell. A single start cannot prove JhSq."""
    N, W, H, T = (record[k] for k in ("N", "W", "markHeight", "markStart"))
    z = root3((T + H) * W - 1)
    args = [binary, str(W), str(H), str(T), str(z)]
    forward = run(args + ["0"], capture_output=True, check=True)
    reverse = run(args + ["1"], input=forward.stdout, capture_output=True, check=True)
    assert forward.stderr == reverse.stderr
    count, found, x = map(int, forward.stderr.split())
    assert count >= found == len(forward.stdout.splitlines()) > 0
    assert N*N < T*W <= x < (T+H)*W <= (N+1)*(N+1)
    # Independent closed integer bounds on t in each permissible shell.
    assert count == sum(max(0, min(T, (s+1)*(s+1)//W-H) - s*s//W)
                        for s in range((H*W-1)//2, N+1))
    record.update(eligible_prefix_starts=count, witness_count=found,
                  witness_sha256=sha256(forward.stdout).hexdigest(),
                  shell_prime=x, t_wave=x//W, r_slot=x-W*(x//W),
                  JhSq_lower=T+1)
    return record


def lost_cases(rows):
    """Count once per (shell, height) across every head, with one full-height proof per N."""
    failures = []
    edges = 0
    for v in rows:
        N = v["N"]
        widths = [a["W"] for a in v["heights"][0]["levels"]]
        assert widths[-1] <= N and v["sqPlog"] == len(widths)+1
        grid = []
        for W in widths:
            t = N*N//W + 1
            H = (N+1)*(N+1)//W - t
            assert H >= 1
            if grid:
                w, s, k = grid[-1]
                p = W//w
                left, right = t*p-s, s+k-(t+H)*p
                assert W == p*w and 0 <= left < p and 0 <= right < p
                assert k == H*p+left+right
                edges += 1
            grid.append((W,t,H))
        lost = set()
        for profile in v["heights"]:
            h = profile["h"]
            for row, (w, t, k) in zip(profile["levels"], grid, strict=True):
                assert (w,t,k,max(0,k-h+1)) == (row["W"],row["t"],row["waves"],row["blocks"])
            top = profile["levels"][-1]
            assert top["lost_fit"] == (h > grid[-1][2])
            if top["lost_fit"]:
                assert profile["levels"][-2]["positive"] and top["lower_only_certificate"]
                lost.add(h)
        if lost:
            w, t, k = grid[-2]
            assert k >= max(lost)
            failures.append(dict(N=N, W=w, markStart=t, markHeight=k, top_W=grid[-1][0],
                                 top_height=grid[-1][2], lost_heights=sorted(lost)))
    return failures, edges


def verify_vertical(rows, binary):
    failures, edges = lost_cases(rows)
    counts = Counter()
    with ThreadPoolExecutor(max_workers=4) as pool:
        futures = [pool.submit(prefix_certificate, binary, rec) for rec in failures]
        bank = clock_bank(max(v["N"] for v in rows))
        for v in rows:
            assert v == vertical(v["N"], bank, counts)
        proofs = [future.result() for future in futures]
    def recovered(h, limit):
        targets = [p for p in proofs if p["N"] <= limit and h in p["lost_heights"]]
        assert all(p["markHeight"] >= h > p["top_height"] and
                   p["markStart"] < p["JhSq_lower"] for p in targets)
        return len(targets)
    assert len(rows) == 30 and len(proofs) == 19
    assert (recovered(2,510510),recovered(3,510510)) == (9,17)
    assert (recovered(2,1021015),recovered(3,1021015)) == (9,19)
    profiles = []
    for limit in (510510,1021015):
        size = sum(v["N"] <= limit for v in rows)
        for h in (2,3):
            k = recovered(h,limit)
            profiles.append(dict(through=limit, shells=size, h=h,
                                 EFT_OFF_largest_fit=size-k, EFT_OFF_missed=k,
                                 EFT_ON_predecessor_prefix_pass=k, EFT_ON_any_fit=size))
    return dict(profiles=profiles, equal_cut_overhang_checks=edges,
                six_waves=counts["disjoint_vertical_six_waves"],
                prefix_certificates=proofs,
                eligible_prefix_starts=sum(r["eligible_prefix_starts"] for r in proofs),
                addressed_primes=sum(r["witness_count"] for r in proofs))
