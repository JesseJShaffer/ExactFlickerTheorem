"""Rational part of the four-face block transfer, using the published v3 norm input."""
from fractions import Fraction as F
import json


def certify():
    c = F(10019, 10000)
    norm_upper = F(501626770109, 500000000000000)
    threshold = F(7, 10)
    lower = c*c-1 - (c*c+1)*norm_upper
    fraction = ((lower - threshold*(c*c-1)/2)
                / ((8-threshold)*c*(c-1)))
    # First four Taylor terms of exp(7/10) already exceed two.
    assert 1 + threshold + threshold**2 / 2 + threshold**3 / 6 > 2
    assert fraction > F(33, 1000)
    return dict(block_ratio=str(c), norm_upper=str(norm_upper),
                shell_theta_threshold=str(threshold), lower_mass=str(lower),
                liminf_fraction_lower=str(fraction),
                conservative_fraction="33/1000")


if __name__ == '__main__':
    print(json.dumps(certify(), indent=2))
