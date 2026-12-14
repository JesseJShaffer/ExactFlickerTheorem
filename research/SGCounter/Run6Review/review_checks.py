"""Independent Stage 6 review. Emit a deterministic JSON receipt to stdout."""

from collections import Counter
import json
import math
from pathlib import Path
import sys

import sympy as sp

research = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(research / "C4_Gamorial_LowFreq_v4"))
sys.path.insert(0, str(research / "Run6_RMT_SquierBurau_KatzSarnak_Probes"))
from r6_a_squier_psi1_complex_burau import _burau_gen, _cayley_s_t
from v4_common import rational_primes_and_factorizations


def moving_seed_and_local_factor():
    a, b = [_cayley_s_t(*uv)[1] for uv in ((4, 1), (5, 2))]
    # Both factors preserve their respective positive forms. The product has
    # one unchanged eigenvalue 1 and a quadratic quotient on its other roots.
    word = _burau_gen(3, 1, a) * _burau_gen(3, 2, b)
    x = sp.Symbol("x")
    q = sp.Poly(sp.cancel(word.charpoly(x).as_expr() / (x - 1)), x)
    trace, det = (-q.nth(1), q.nth(0))
    defect = sp.simplify(trace - det * sp.conjugate(trace))
    assert sp.simplify(trace + b) == sp.simplify(det - a*b) == 0
    assert defect == sp.simplify(a - b) and defect != 0
    burau_trace = sp.simplify(_burau_gen(3, 2, a).trace())
    split_trace = sp.simplify(a + sp.conjugate(a))
    assert burau_trace != split_trace
    return dict(seeds=[[4, 1], [5, 2]], quadratic_self_inversive_defect=str(defect),
                single_generator_trace_at_17=str(burau_trace), split_hecke_trace_at_17=str(split_trace))


def normalized_local_factor():
    """Check scalar Euler factors before specialization in the formal variables."""
    x, t = sp.symbols("x t", nonzero=True)
    tested = 0
    for d in (2, 3, 4):
        for j in range(1, d+1):
            m = _burau_gen(d, j, t)
            assert sp.factor((sp.eye(d) + x*m).det()) == sp.factor((1+x)**(d-1)*(1-x*t))
            for h in range(1, 7):
                assert sp.expand((-1)**h*((m**h).trace()-(d-1))-t**h) == 0
            tested += 1
    euler_split = (1-x*t)*(1-x/t)
    coeffs = sp.series(-x*sp.diff(euler_split, x)/euler_split, x, 0, 7).removeO().expand()
    assert all(sp.simplify(coeffs.coeff(x, h) - (t**h + t**(-h))) == 0 for h in range(1, 7))
    return dict(symbolic_generator_cases=tested, dimensions=[2, 3, 4],
                trace_and_split_log_derivative_depths=list(range(1, 7)))


def word_check(data):
    primes = data["primes"][1:]
    assert primes[0] == 3
    gaps = [(b-a)//2 for a, b in zip(primes, primes[1:])]
    nwords = (len(gaps)-2)//20
    counts = Counter()
    reduced_lengths = []
    for w in range(nwords):
        stack = []
        for j in range(20*w, 20*(w+1)):
            g = gaps[j]
            label = 1 if g == 1 else min(p for p, _ in data["factors_map"][primes[j]+2])
            counts["changed_u2_letters_with_all_owners_replaced_by_one"] += (label+g)%2 != (1+g)%2
            counts["changed_u3_letters_with_all_owners_replaced_by_one"] += (label+g)%3 != (1+g)%3
            letter = (1 + (label + g)%3) * (1 if gaps[j+1] >= g else -1)
            if stack and stack[-1] == -letter:
                stack.pop()
            else:
                stack.append(letter)
        reduced_lengths.append(len(stack))
    assert counts["changed_u2_letters_with_all_owners_replaced_by_one"] == 0
    return dict(counts, words=nwords, steps=20*nwords,
                words_with_adjacent_cancellations=sum(n < 20 for n in reduced_lengths),
                fully_reduced_length_histogram=dict(sorted(Counter(reduced_lengths).items())))


def fourth_moments(data):
    # The subset of primes with p^2 <= shell_hi is a complete source list.
    upper = 2501**2
    heads = [p for p in data["primes"] if p <= 2501]
    odd_powers = {}
    for p in heads:
        n = p**3
        while n < upper:
            odd_powers[n] = p
            n *= p*p
    moments = {}
    for s in range(250, 2501):
        start, stop = s*s + 1, (s+1)**2
        unstruck = bytearray([1]) * (stop-start)
        for p in heads:
            if p*p >= stop:
                break
            first = max(p*p, -(-start//p)*p)
            unstruck[first-start::p] = bytes(len(range(first, stop, p)))
        half = s + 0.5
        cutoff = (stop-1).bit_length()-1
        cap = math.fsum(2/e for e in range(3, cutoff+1, 2)) * math.log(s+1)
        threshold = half-cap
        assert threshold > 0
        fej, hann = [], []
        for i, bit in enumerate(unstruck):
            n = start+i
            source = n if bit else odd_powers.get(n)
            if source is None:
                continue
            dist = min(n-s*s, stop-n)
            lp = math.log(source)
            fej.append(lp * (dist/half))
            hann.append(lp * math.sin(math.pi*dist/(2*half))**2)
        moments[s] = (threshold, math.fsum(fej)-half, math.fsum(hann)-half)
    output = []
    for s0 in (250, 500, 1000, 1250):
        row = {"S":s0, "inclusive_last_shell":2*s0}
        for i, weight in ((1, "fejer"), (2, "hann")):
            block = [moments[s] for s in range(s0, 2*s0+1)]
            common = min(v[0] for v in block)
            row[weight] = dict(
                uniform_minimum_margin=common,
                raw_half_open_ratio=math.fsum((v[i]/(s0+0.5))**4 for v in block[:-1]),
                inclusive_uniform_margin_ratio=math.fsum((v[i]/common)**4 for v in block),
                normalized_one_sided_ratio=math.fsum((max(0, -v[i])/v[0])**4 for v in block))
            assert row[weight]["inclusive_uniform_margin_ratio"] < 1
        output.append(row)
    return output


if __name__ == "__main__":
    source = rational_primes_and_factorizations(20000)
    print(json.dumps(dict(algebra=moving_seed_and_local_factor(), local_factor=normalized_local_factor(),
                          pven=word_check(source),
                          legendre=fourth_moments(source)), indent=2))
