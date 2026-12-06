"""Audit triangular first positives by scanning every endpoint, without pruning."""
from math import comb
from pathlib import Path
import numpy as np


def audit(folder: Path, census: str, cross: dict) -> int:
    hist = {}
    for text in census.splitlines():
        k, *args = text.split()
        if k == "X":
            x = int(args[0])
        elif k == "H":
            hist[x, int(args[0])] = list(map(int, args[1:]))
    observed = {(r["d"], r["degree"]): r for r in cross["rows"]}
    checks = 0
    for gap in (12, 30, 42, 60, 90, 210):
        events = np.memmap(folder / f"{gap}.bin", dtype="<u8", mode="r")
        head, final = hist[10**6, gap], hist[10**9, gap]
        assert len(events) == sum(final) - sum(head)
        scores = []
        for degree in (3, 5, 7):
            prices = [degree*(degree+1)//2] + [
                -comb(r-1, degree-2)*(r-degree)*(r-degree-1)//2
                for r in range(1, len(final))]
            assert all(v <= 0 for v in prices[1:])
            assert sum(abs(a)*n for a, n in zip(prices, final)) < 2**63
            start_score = sum(a*n for a, n in zip(prices, head))
            scores.append((np.asarray(prices, dtype=np.int64), start_score,
                           10**6 if start_score > 0 else None))
        previous_x = 10**6
        for start in range(0, len(events), 500000):
            packet = events[start:start+500000]
            ends = packet >> 8
            assert previous_x < int(ends[0]) and np.all(ends[1:] > ends[:-1])
            previous_x = int(ends[-1])
            rank = (packet & 255).astype(np.intp)
            for i, (prices, score, first) in enumerate(scores):
                seq = np.cumsum(prices[rank], dtype=np.int64) + score
                if first is None:
                    positive = np.flatnonzero(seq > 0)
                    if positive.size:
                        first = int(ends[positive[0]])
                scores[i] = prices, int(seq[-1]), first
                checks += len(packet)
        assert previous_x <= 10**9
        for degree, (prices, score, first) in zip((3, 5, 7), scores):
            assert score == sum(int(a)*n for a, n in zip(prices, final))
            assert first == observed[gap, degree]["first_positive_X"]
    assert checks == 159901386
    return checks
