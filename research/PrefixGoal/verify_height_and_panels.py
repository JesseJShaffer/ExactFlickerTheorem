"""Replay the integer sector degrees and the stored scalar Simpson sums for χ(+12)."""
import re
import sys
from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]/"Python"/"grh_stage10_research"))
from emit_grh16_chi12_prefix_bands import P36, compute_chi12_band


def main():
    if not __debug__:
        raise RuntimeError("Run without -O for the upstream fixed-point checks")
    for q, expected in [(4, 625000000000000), (12, 69444444444444)]:
        height = max(Fraction(10**8, q), Fraction(75_000_000, q)+200)
        degree = height**2
        assert degree.numerator//degree.denominator == expected
        assert expected <= (height+1/(4*height))**2
        print(f"q={q} height={height} degree={expected}")
    # The upstream emitter prints cubic shift ranges even when asked for a single moment.
    with redirect_stdout(StringIO()):
        band = compute_chi12_band("chi12", 13, 13, 1, 1, 0, 270, 900, 11, 4)
    text = (HERE/"Chi12Moment13Panels.lean").read_text()
    pattern = r"panel_L(\d+) : simpRangeVecSum 900 chi12Samples13 (\d+) (\d+) (\d+) = \[(\d+), (\d+)\]"
    actual = [tuple(map(int, row)) for row in re.findall(pattern, text)]
    expected = [(r["leaf_idx"], r["fuel"], r["start"], r["len"], *r["val"]) for r in band["leaves"]]
    assert actual == expected and sum(row[3] for row in actual) == 1801
    assert str(band["sumVec"]) in text
    ok, low, high = band["moms"][0]
    assert ok and Fraction(14132622778660, 10**10) <= Fraction(low, P36)
    assert Fraction(high, P36) <= Fraction(14132634706724, 10**10)
    print(f"128 leaves, 1801 positions, raw moment in [{low}/{P36}, {high}/{P36}]")


if __name__ == "__main__":
    main()
