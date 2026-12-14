"""Exact integer witness replay for the square-aligned factorial dead collar.

This checks constructive composite divisors and physical wave coordinates.
It is a regression check of a universal Lean theorem, not a prime search.
"""

import json
from math import factorial


def check(anchor, phase, scale):
    assert 1 <= anchor and 0 <= phase < anchor and 1 <= scale
    M = factorial(3 * anchor)
    Q = M * M + 1
    N = M * (1 + scale * Q)
    R = 1 + 2 * M * M * scale + M * M * scale * scale * Q
    assert N * N + 1 == Q * R and 1 < Q < N * N + 1 and 1 < R
    square = N * N
    first_wave = square // anchor + (1 if phase == 0 else 0)
    start = first_wave * anchor + phase
    end = (first_wave + 2) * anchor + phase
    assert square < start <= square + anchor
    assert end <= (N + 1) * (N + 1)
    assert end - start == 2 * anchor
    offset_bounds = (start - square, end - square - 1)
    assert 1 <= offset_bounds[0] <= offset_bounds[1] < 3 * anchor
    for x in range(start, end):
        k = x - square
        divisor = Q if k == 1 else k
        assert 1 < divisor < x and x % divisor == 0
        assert divisor == Q or (M % divisor == 0 and N % divisor == 0)
    return {"anchor": anchor, "phase": phase, "scale": scale,
            "factorial_argument": 3 * anchor, "square_root_digits": len(str(N)),
            "first_wave_index": str(first_wave),
            "offset_first": offset_bounds[0], "offset_last": offset_bounds[1],
            "composite_witnesses": 2 * anchor,
            "offset_one_witness_digits": len(str(Q)) if offset_bounds[0] == 1 else None}


def check_portfolio(max_anchor, scale):
    """One square defeats every first pair in the whole bounded portfolio."""
    assert 1 <= max_anchor and 1 <= scale
    M = factorial(3 * max_anchor)
    Q = M * M + 1
    N = M * (1 + scale * Q)
    square = N * N
    phase_choices = composite_witnesses = 0
    for anchor in range(1, max_anchor + 1):
        assert N % anchor == 0
        for phase in range(anchor):
            phase_choices += 1
            first_wave = square // anchor + (1 if phase == 0 else 0)
            start = first_wave * anchor + phase
            end = (first_wave + 2) * anchor + phase
            assert square < start <= square + anchor
            assert end <= (N + 1) * (N + 1)
            for x in range(start, end):
                k = x - square
                assert 1 <= k < 3 * anchor <= 3 * max_anchor
                divisor = Q if k == 1 else k
                assert 1 < divisor < x and x % divisor == 0
                composite_witnesses += 1
    return {"max_anchor": max_anchor, "scale": scale,
            "shell_index_digits": len(str(N)), "anchor_choices": max_anchor,
            "phase_choices": phase_choices,
            "composite_witnesses": composite_witnesses}


if __name__ == "__main__":
    rows = [check(a, d, s) for a in (2, 3, 6, 30)
            for d in sorted(set((0, 1, a - 1))) for s in (1, 2)]
    portfolios = [check_portfolio(k, s) for k in (2, 3, 6, 30) for s in (1, 2)]
    print(json.dumps({"construction": "M=(3A)!, Q=M^2+1, N=M(1+tQ)",
                      "checks": len(rows), "rows": rows,
                      "portfolio_checks": portfolios}, indent=2, sort_keys=True))
