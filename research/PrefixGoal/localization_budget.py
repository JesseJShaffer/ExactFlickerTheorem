"""Exact parameters for locating Jensen zeros of reflected arithmetic packets on expanding disks."""
import json
from fractions import Fraction as F
from math import ceil, factorial, isqrt
from pathlib import Path


def ceil_sqrt(n):
    return isqrt(n - 1) + 1


def log2_upper(value):
    """Smallest nonnegative integer h such that value <= 2**h."""
    if value <= 1:
        return 0
    h = value.numerator.bit_length() - value.denominator.bit_length()
    return h if value <= 2**h else h + 1


def parameters(q, radius, base_lower):
    # On the positive axis theta moments are positive. Evaluate the completed
    # Dirichlet series majorant at the next point with integral Gamma argument.
    s = max(6, ceil_sqrt(8 * radius) + 1)
    parity = int(q == 4)
    s += (s + parity) % 2
    assert F((2*s - 1)**2, 4) >= 8*radius
    power = (s + parity)//2
    majorant = F(q, 3)**power * factorial(power-1) * (1 + F(1, 2**s)*(1+F(2,s-1)))
    if q == 1:
        majorant *= F(s*(s-1),2)
    T = log2_upper(majorant / base_lower)
    assert T >= 1 and 2*T < radius**2
    bound = T * (4 + log2_upper(F(4*radius**2)))

    L = (ceil_sqrt(2*radius) + 3)//2 + 1
    c0 = F(3, 2*q)
    tail_constant = 160/c0 * (F(factorial(L-1), 2)*(2/c0)**L + 2**L)
    needed = log2_upper(tail_constant/base_lower) + bound + 3
    N = max(3, ceil_sqrt(-(-(4*q*needed)//3)))
    assert 3*N*N >= 4*q*needed
    first_prime = {1:2, 4:3, 12:5}[q]
    depth = 1
    while first_prime**depth - 1 < N:
        depth += 1
    result = dict(R=radius, count_upper_4R=T, exclusion_cost_bits=bound,
                  log2_sufficient_degree=T+bound+3, last_required_source=N, power_free_depth=depth)
    if q != 1:
        p = {12:1, 4:3}[q]
        constant = 4*max(F(1),F(p,2))*(factorial(L-1)*F(16,p)**L
                + F(factorial(L),6)*F(16,p)**(L+1))
        cost = log2_upper(constant/base_lower) + bound + 3
        # pi>3 and e>2 suffice. The stronger compact bounds live in eta_join_recovery.py.
        K = max(0, -(-(6*cost*cost)//(9*p)) - 1)
        assert 9*p*(K+1) >= 6*cost*cost
        result["sufficient_eta_join_K"] = K
    return result


def large_circle_return():
    from eta_join_recovery import cutoff, geom_error

    root = Path(__file__).parent
    signed = json.loads((root / "signed_lobe_margins.json").read_bytes())
    zeros = json.loads((root / "eta_geometric_zeros.json").read_bytes())
    result = {}
    for family, q in (("xi", 1), ("chi4", 4), ("chi12", 12)):
        chosen = max((circle for circle in signed["rows"][family]["circles"] if "count" in circle),
                     key=lambda circle: circle["radius"])
        radius = chosen["radius"]
        margin = min([F(chosen["boundary_lower_units_2m100"], 2**100)] +
                     [F(height, 2**90) for _, _, height in chosen["negative_nodes_over_512"]])
        spare = margin - F(chosen["total_error_upper_units_2m100"], 2**100)
        assert spare > 0
        L = (ceil_sqrt(radius) + 3)//2 + 1
        c0 = F(3, 2*q)
        constant = 160/c0 * (F(factorial(L-1), 2)*(2/c0)**L + 2**L)
        N = max(3, ceil_sqrt(ceil(F(4*q,3)*(1 + log2_upper(constant/spare)))))
        assert F(3*N*N,4*q) > log2_upper(constant/spare)
        row = dict(radius=radius, simple_negative=chosen["count"], starting_degree=chosen["starting_degree"],
                   spare=str(spare), sufficient_smooth_source=N)
        if q != 1:
            p = {4:3, 12:1}[q]
            k = cutoff(p, radius, spare)
            assert geom_error(p, radius, k) < spare
            # All the low-K frequency disks map inside the larger z-circle, away from the real line.
            for early in (w for w in zeros["rows"] if w["p"] == p):
                re, im = (F(v, zeros["root_centers_decimal_scale"]) for v in early["frequency_center_scaled"])
                r = F(1, early["radius_den"])
                assert min(re, im) > r and (re+r)**2+(im+r)**2 < radius
            row["sufficient_eta_join_K"] = k
        result[family] = row
    return result


def main():
    data = json.loads(Path(__file__).with_name("signed_lobe_packet.json").read_bytes())
    result = {}
    for family, q in (("xi",1), ("chi4",4), ("chi12",12)):
        lo, _, missing = data["moments"][family][0]
        assert F(lo-missing,data["scale"]) > F(1,4)
        result[family] = [parameters(q,R,F(1,4)) for R in (16,256,1024,4096)]
    print(json.dumps(dict(growing_disks=result, large_circle_recovery=large_circle_return()), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
