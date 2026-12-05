"""Reproduce exact period-six GAP-L1 face certificates with Python 3.

Run: python gap_faces.py > gap_faces.json
The strict cutoff is q**8 > N**9.  Integer products decide the certificate.
Displayed logarithms only summarize the exact calculations.
"""

from hashlib import sha256
import json
from math import gcd, isqrt, log, prod


def primes_up_to(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            start = p * p
            flags[start::p] = bytes((limit - start) // p + 1)
    return (p for p in range(2, limit + 1) if flags[p])


def shell_records(n):
    """Remainder after stripping primes through the actual square horizon.

    Every positive integer in the shell is < (n+1)**2, so at most one
    prime factor > n can remain, and its multiplicity is one.
    """
    lower = n * n
    upper = lower + 2 * n
    first = lower + 1
    rest = list(range(first, upper + 1))
    for prime in primes_up_to(isqrt(upper)):
        offset = (-first) % prime
        for i in range(offset, len(rest), prime):
            while rest[i] % prime == 0:
                rest[i] //= prime
    threshold = n**9
    for i, q in enumerate(rest):
        if q > n and q**8 > threshold:
            yield (first + i) // q, q


def quotient_first_pairs(n):
    """Small-horizon independent witness: enumerate j, then its prime window."""
    lower, upper = n*n, n*n + 2*n
    threshold = n**9
    out = set()
    for j in range(1, upper // (n+1) + 1):
        for q in range(max(n+1, lower//j + 1), upper//j + 1):
            if q**8 > threshold and not any(q % s == 0 for s in range(2, isqrt(q) + 1)):
                out.add((j, q))
    return out


def product(values):
    """Multiply in a tree to keep the largest certificates inexpensive."""
    layer = [prod(values[i : i + 64]) for i in range(0, len(values), 64)]
    while len(layer) > 1:
        layer = [prod(layer[i : i + 2]) for i in range(0, len(layer), 2)]
    return layer[0] if layer else 1


def weighted_product(terms):
    numerators = []
    denominators = []
    for coefficient, q in terms:
        if coefficient > 0:
            numerators.append(q**coefficient)
        if coefficient < 0:
            denominators.append(q ** (-coefficient))
    return product(numerators), product(denominators)


def product_summary(value):
    data = value.to_bytes((value.bit_length() + 7) // 8, "big")
    return {"bits": value.bit_length(), "sha256_unsigned_big_endian": sha256(data).hexdigest()}


def dyadic_exponent(numerator, denominator):
    """Exact e with 2**e <= numerator/denominator < 2**(e+1)."""
    e = numerator.bit_length() - denominator.bit_length()
    if e >= 0:
        at_least = numerator >= denominator << e
    else:
        at_least = numerator << (-e) >= denominator
    return e if at_least else e - 1


def physical_phase(q):
    residue = q % 144
    if residue in (1, 17, 127, 143):
        return "continuing"
    if residue in (73, 89, 55, 71):
        return "terminating"
    return "remaining"


def audit(n):
    faces = {1: [], 2: [], 3: [], 6: []}
    phases = {name: [] for name in ("continuing", "terminating", "remaining")}
    shell_primes = []
    u_terms, double_v_terms, canonical_terms, canonical_joint = [], [], [], []
    cofactor_marks = []
    shell = list(shell_records(n))
    if n <= 256:
        assert set(shell) == quotient_first_pairs(n)
    for j, q in shell:
        if j == 1:
            shell_primes.append(q)
            continue
        cofactor_marks.append(j * q)
        g = gcd(j, 6)
        faces[g].append(q)
        even, three, five = j % 2 == 0, j % 3 == 0, j % 5 == 0
        u = 1 - 2 * even
        double_v = 2 - 4 * even - 3 * three + 6 * (j % 6 == 0)
        c6 = (1 - 2 * even) * (1 - 3 * three)
        assert double_v - u == c6 == {1: 1, 2: -1, 3: -2, 6: 2}[g]
        phases[physical_phase(q)].append((-c6, q))
        u_terms.append((u, q))
        double_v_terms.append((double_v, q))
        canonical_terms.append((1 - even - three - five + (j % 30 == 0), q))
        canonical_joint.append((1 - (g % 2 == 0) - (g % 3 == 0) - five * (g != 6), q))
    assert len(cofactor_marks) == len(set(cofactor_marks))
    if n**9 >= (2*n)**8:
        # When the cutoff is at least the shell width, the physical GPF
        # itself also occurs only once in the entire shell.
        assert len({q for qs in faces.values() for q in qs}) == len(cofactor_marks)
    p = {g: product(qs) for g, qs in faces.items()}
    margin_num, margin_den = p[2] * p[3]**2, p[1] * p[6]**2
    by_phase = {name: weighted_product(terms) for name, terms in phases.items()}
    assert prod(v[0] for v in by_phase.values()) == margin_num
    assert prod(v[1] for v in by_phase.values()) == margin_den
    u_num, u_den = weighted_product(u_terms)
    v2_num, v2_den = weighted_product(double_v_terms)
    assert v2_num * u_den * margin_num == v2_den * u_num * margin_den
    canon_num, canon_den = weighted_product(canonical_terms)
    assert (canon_num, canon_den) == weighted_product(canonical_joint)
    margin = (log(margin_num) - log(margin_den)) / n
    theta = log(product(shell_primes)) / n
    return {
        "N": n,
        "face_marks": {g: len(qs) for g, qs in faces.items()},
        "late_product_addresses": len(cofactor_marks),
        "prime_shell_count": len(shell_primes),
        "margin_meets_N_log_2": margin_num >= (margin_den << n),
        "margin_per_N_approx": round(margin, 9),
        "margin_log2_ratio_floor": dyadic_exponent(margin_num, margin_den),
        "margin_by_physical_q_mod_144": {
            name: {"marks": len(phases[name]),
                   "margin_per_N_approx": round((log(a) - log(b)) / n, 9),
                   "margin_log2_ratio_floor": dyadic_exponent(a, b)}
            for name, (a, b) in by_phase.items()
        },
        "shell_theta_per_N_approx": round(theta, 9),
        "margin_minus_theta_per_N_approx": round(margin - theta, 9),
        "canonical_period30_S_per_N_approx": round((log(canon_num) - log(canon_den)) / n, 9),
        "face_product_receipts": {g: product_summary(v) for g, v in p.items()},
    }


if __name__ == "__main__":
    anchors = [26, 64, 394, 1000, 1026, 4000, 14400, 48925]
    scan = [audit(n) for n in range(2, 257)]
    print(json.dumps({
        "beta": "9/8",
        "threshold": "P2*P3^2 >= 2^N*P1*P6^2",
        "comparison": "exact integer products with each eligible physical address counted once",
        "checks": ["2 S_v - S_u = M_6 as an integer product ratio",
                   "canonical period-30 jump recovered from (gcd(j,6), 5 divides j)",
                   "shell index j=1 separated from the late composite faces",
                   "independent quotient-first prime-window sets agree on all N from 2 through 256"],
        "phase_partition": {
            "continuing": [1, 17, 127, 143],
            "terminating": [55, 71, 73, 89],
            "remaining": "all other q residues mod 144",
            "quantity": "natural-log margin of the group / the original N",
            "exact_certificate": "e = margin_log2_ratio_floor means e <= margin/log(2) < e+1",
        },
        "small_consecutive_scan": {
            "range_inclusive": [2, 256],
            "failed_threshold_N": [r["N"] for r in scan if not r["margin_meets_N_log_2"]],
            "min_approx": min((r["margin_per_N_approx"], r["N"]) for r in scan),
            "max_approx": max((r["margin_per_N_approx"], r["N"]) for r in scan),
        },
        "rows": [audit(n) for n in anchors],
    }, indent=2) + "\n", end="")
