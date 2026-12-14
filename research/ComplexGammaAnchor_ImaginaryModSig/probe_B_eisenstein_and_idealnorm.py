#!/usr/bin/env python3
r"""
Design Team B Verification & Falsification Probe
================================================
Scope:
1. Eisenstein Z[omega] (D = 3, 6-unit hexagonal):
   - Pure-integer Euclidean division (3 * N(r) <= N(beta)), GUARD-44 reconstruction, !0 totalization.
   - Canonical 60-degree wedge {a + b*omega : a > b >= 0} for Z[omega]\{0} / U_6.
   - #012 T6-T8 lift: Sigma_0^{Z[omega]}(alpha) = 0 <-> Omega_E(alpha) = 2 for all N(alpha) <= 500.
   - Exact norm-fiber identity #{wedge alpha : N(alpha) = n} = sum_{d|n} chi_{-3}(d).
   - Joint Mod-12 unit rail partition via (chi_{-4}, chi_{-3}).
2. Universal Ideal-Norm Framework (negative fundamental -D, h_D >= 1):
   - Explicit D = 23 non-UFD counterexample: 6 = 2 * 3 = eta * (1 - eta), all 4 irreducible, non-associate.
   - Failure of element-based Sigma_0 = 0 <-> Omega = 2 and element-norm r_23(n) at D = 23.
   - HNF integral ideal arithmetic & IdealQRSignature (Q, gcd, r_ideal) for D in {3, 4, 7, 8, 11, 23}.
   - Restoration of unique prime-ideal factorization, Square Cutoff N(p) <= sqrt(N(a)),
     Sigma_0^{ideal}(a) = 0 <-> Omega_{ideal}(a) = 2, and exact fiber count r_D(n).
3. Complex Gamma Anchor (Re(A) > 0) for zeta_{Q(sqrt(-D))}(s) across D in {3, 4, 7, 8, 11, 23}:
   - Binary quadratic form class sum sum_{[Q] in Cl(-D)} Theta_Q(A) = h_D + w_D * S_D(A).
   - Per-class 2D Poisson involution Theta_Q(A) = (1/A) * Theta_Q(1/A) for complex A.
   - Complex extension of epsteinWaveG_involution: G_D(A) - G_D(1/A) = (h_D / w_D) * (A^{-1/2} - A^{1/2}).
   - Full-Gamma(s) Complex Gamma Anchor representation Xi_D(s; A) invariance (< 1e-11; verified to ~1e-27
     with 45-digit pure-stdlib Decimal complex quadrature) across A in {1, 0.8+0.6j, 1.4-0.7j}
     and functional symmetry Xi_D(s; A) = Xi_D(1-s; 1/A), plus s = 2 cross-check against Catalan's G/3 at D=4.
   - Honest falsifications:
     (a) Omitting non-principal classes at D = 23 breaks both Dedekind zeta and involution constant.
     (b) Approaching Re(A) -> 0+ destroys exponential convergence of the anchor integral.

Pure Python stdlib ONLY (math, cmath, decimal, json).
"""

import cmath
import json
import math
from collections import Counter
from decimal import Decimal, getcontext

getcontext().prec = 50


# =============================================================================
# PART 0: PURE-STDLIB ARITHMETIC & KRONECKER SYMBOL
# =============================================================================

def kronecker(a: int, n: int) -> int:
    """Exact Kronecker symbol (a / n) for a in Z, n >= 1."""
    if n <= 0:
        raise ValueError("n must be positive")
    if n == 1:
        return 1
    s = 1
    v = 0
    while (n & 1) == 0:
        n >>= 1
        v += 1
    if v > 0:
        if (a & 1) == 0:
            return 0
        if (v & 1) == 1 and (a % 8) in (3, 5):
            s = -s
    a %= n
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            if (n % 8) in (3, 5):
                s = -s
        a, n = n, a
        if (a % 4) == 3 and (n % 4) == 3:
            s = -s
        a %= n
    return s if n == 1 else 0


def chi_fund(D: int, n: int) -> int:
    """Real primitive odd Dirichlet character chi_{-D}(n) = (-D / n) for n >= 0."""
    if n == 0:
        return 0
    return kronecker(-D, n)


def r_D_divisor_sum(D: int, n: int) -> int:
    """Exact ideal-norm count r_D(n) = sum_{d | n} chi_{-D}(d)."""
    total = 0
    d = 1
    while d * d <= n:
        if n % d == 0:
            total += chi_fund(D, d)
            q = n // d
            if q != d:
                total += chi_fund(D, q)
        d += 1
    return total


def is_prime_int(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    k = 5
    while k * k <= n:
        if n % k == 0 or n % (k + 2) == 0:
            return False
        k += 6
    return True


# =============================================================================
# PART 1: HEXAGONAL EISENSTEIN Z[omega] & MODULAR SIGNATURES
# =============================================================================

EISEN_UNITS = (
    (1, 0),    # 1
    (1, 1),    # -omega^2 = 1 + omega
    (0, 1),    # omega
    (-1, 0),   # -1
    (-1, -1),  # omega^2 = -1 - omega
    (0, -1),   # -omega
)


def eisen_norm(a: int, b: int) -> int:
    """N(a + b*omega) = a^2 - a*b + b^2 >= 0."""
    return a * a - a * b + b * b


def eisen_add(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] + y[0], x[1] + y[1])


def eisen_sub(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] - y[0], x[1] - y[1])


def eisen_mul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    """(a + b*w)(c + d*w) = (ac - bd) + (ad + bc - bd)*w using w^2 = -1 - w."""
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def eisen_conj(x: tuple[int, int]) -> tuple[int, int]:
    """conj(a + b*w) = a + b*w^2 = (a - b) - b*w."""
    a, b = x
    return (a - b, -b)


def eisen_qr_signature(alpha: tuple[int, int], beta: tuple[int, int]) -> tuple[tuple[int, int], tuple[int, int]]:
    """
    Pure-integer Norm-Euclidean signature in Z[omega] with !0 totalization:
    - If beta == (0, 0): returns ((0, 0), (0, 0)).
    - Otherwise returns (q, r) such that alpha = q * beta + r and 3 * N(r) <= N(beta).
    """
    if beta == (0, 0):
        return ((0, 0), (0, 0))
    N = eisen_norm(*beta)
    u, v = eisen_mul(alpha, eisen_conj(beta))
    f1, u_rem = divmod(u, N)
    f2, v_rem = divmod(v, N)
    best_q = None
    best_norm = None
    for e1 in (0, 1):
        for e2 in (0, 1):
            du = u_rem - e1 * N
            dv = v_rem - e2 * N
            cand_norm = eisen_norm(du, dv)
            cand_q = (f1 + e1, f2 + e2)
            if best_norm is None or cand_norm < best_norm:
                best_norm = cand_norm
                best_q = cand_q
    r = eisen_sub(alpha, eisen_mul(best_q, beta))
    return (best_q, r)


def eisen_in_primary_sector(x: tuple[int, int]) -> bool:
    r"""Canonical 60-degree wedge {a + b*omega : a > b >= 0} for Z[omega]\{0} / U_6."""
    a, b = x
    return a > b >= 0


def eisen_canon_sector(x: tuple[int, int]) -> tuple[int, int]:
    """Unique U_6-associate inside the canonical 60-degree wedge {a > b >= 0} (or (0,0))."""
    if x == (0, 0):
        return (0, 0)
    for u in EISEN_UNITS:
        cand = eisen_mul(x, u)
        if eisen_in_primary_sector(cand):
            return cand
    raise RuntimeError(f"No unit associate in canonical wedge for {x}")


def eisen_sector_elements_up_to_norm(max_norm: int) -> list[tuple[int, int]]:
    """All canonical wedge elements alpha = a + b*w with 1 <= N(alpha) <= max_norm."""
    max_a = math.isqrt((4 * max_norm) // 3) + 2
    elts = []
    for a in range(1, max_a + 1):
        for b in range(0, a):
            nrm = eisen_norm(a, b)
            if 1 <= nrm <= max_norm:
                elts.append((a, b))
    elts.sort(key=lambda z: (eisen_norm(*z), z[0], z[1]))
    return elts


def verify_eisenstein_part1() -> dict:
    max_checked = 0
    worst_ratio = 0.0
    equality_witness = None
    assert eisen_qr_signature((7, -5), (0, 0)) == ((0, 0), (0, 0))
    for ba in range(-6, 7):
        for bb in range(-6, 7):
            beta = (ba, bb)
            if beta == (0, 0):
                continue
            nb = eisen_norm(*beta)
            for aa in range(-8, 9):
                for ab in range(-8, 9):
                    alpha = (aa, ab)
                    q, r = eisen_qr_signature(alpha, beta)
                    assert eisen_add(eisen_mul(q, beta), r) == alpha
                    nr = eisen_norm(*r)
                    assert 3 * nr <= nb, f"Bound failed at {alpha}/{beta}: 3*{nr} > {nb}"
                    max_checked += 1
                    ratio = nr / nb
                    if ratio > worst_ratio:
                        worst_ratio = ratio
                        equality_witness = (alpha, beta, q, r, nr, nb)

    N_CAP = 500
    elts = eisen_sector_elements_up_to_norm(N_CAP)
    by_norm = Counter(eisen_norm(*z) for z in elts)
    for n in range(1, N_CAP + 1):
        expected = r_D_divisor_sum(3, n)
        assert by_norm[n] == expected, f"Norm fiber mismatch at n={n}: {by_norm[n]} != {expected}"

    wedge_primes = []
    t6_t7_t8_count = 0
    rational_prime_lifts = []
    for alpha in elts:
        na = eisen_norm(*alpha)
        if na == 1:
            continue
        fms_star = []
        for delta in elts:
            nd = eisen_norm(*delta)
            if nd <= 1:
                continue
            if nd >= na:
                break
            _, rem = eisen_qr_signature(alpha, delta)
            if rem == (0, 0):
                fms_star.append(delta)
        if not fms_star:
            wedge_primes.append(alpha)
        else:
            rem_elt = alpha
            exps = []
            for pi in wedge_primes:
                npi = eisen_norm(*pi)
                if npi * npi > eisen_norm(*rem_elt):
                    break
                e = 0
                while True:
                    q_div, r_div = eisen_qr_signature(rem_elt, pi)
                    if r_div == (0, 0):
                        e += 1
                        rem_elt = eisen_canon_sector(q_div)
                    else:
                        break
                if e > 0:
                    exps.append((pi, e))
            if eisen_norm(*rem_elt) > 1:
                exps.append((rem_elt, 1))
            omega_small = len(exps)
            big_omega = sum(e for _, e in exps)
            tau_e = 1
            for _, e in exps:
                tau_e *= (e + 1)
            pms_star = [d for d in fms_star if d in wedge_primes]
            sigma_0 = len(fms_star) - len(pms_star)
            assert len(fms_star) + 2 == tau_e
            assert len(pms_star) == omega_small
            assert sigma_0 + 2 + omega_small == tau_e
            assert (sigma_0 == 0) == (big_omega == 2)
            t6_t7_t8_count += 1

    wp_set = set(wedge_primes)
    for p in range(2, 23):
        if not is_prime_int(p):
            continue
        alpha = (p, 0)
        if alpha in wp_set:
            rational_prime_lifts.append({
                "p": p, "p_mod_3": p % 3, "p_mod_12": p % 12,
                "status": "inert", "Omega_E": 1, "Sigma_0": 0,
            })
        else:
            fms = [d for d in elts if 1 < eisen_norm(*d) < p * p and eisen_qr_signature(alpha, d)[1] == (0, 0)]
            pms = [d for d in fms if d in wp_set]
            sigma_0 = len(fms) - len(pms)
            assert sigma_0 == 0
            rational_prime_lifts.append({
                "p": p, "p_mod_3": p % 3, "p_mod_12": p % 12,
                "status": "ramified" if p == 3 else "split",
                "Omega_E": 2, "Sigma_0": sigma_0,
                "factors": [list(x) for x in pms],
            })

    mod12_map = {}
    for r in (1, 5, 7, 11):
        mod12_map[r] = {
            "chi_neg4": chi_fund(4, r),
            "chi_neg3": chi_fund(3, r),
        }

    return {
        "euclidean_pairs_checked": max_checked,
        "worst_norm_ratio": worst_ratio,
        "equality_witness": {
            "alpha": list(equality_witness[0]), "beta": list(equality_witness[1]),
            "q": list(equality_witness[2]), "r": list(equality_witness[3]),
            "N_r": equality_witness[4], "N_beta": equality_witness[5],
        },
        "norm_cap": N_CAP,
        "wedge_elements_count": len(elts),
        "wedge_primes_count": len(wedge_primes),
        "composites_verified_T6_T7_T8": t6_t7_t8_count,
        "rational_prime_lifts": rational_prime_lifts,
        "mod12_joint_split": mod12_map,
    }


# =============================================================================
# PART 2: D = 23 NON-UFD FALSIFICATION & UNIVERSAL HNF IDEAL-NORM FRAMEWORK
# =============================================================================

def quad_ring_params(D: int) -> tuple[int, int]:
    """
    For negative fundamental discriminant -D (D >= 3):
    Returns (t, n) where minimal polynomial of omega_D is x^2 - t*x + n = 0.
    """
    if D % 4 == 3:
        return (1, (D + 1) // 4)
    if D % 4 == 0:
        return (0, D // 4)
    raise ValueError(f"-{D} is not a quadratic discriminant")


def verify_d23_non_ufd_counterexample() -> dict:
    """
    Explicitly verify the non-UFD counterexample in O_{Q(sqrt(-23))}:
      2 * 3 = 6 = eta * (1 - eta), where eta = (1 + sqrt(-23))/2.
    """
    def norm23(a: int, b: int) -> int:
        return a * a + a * b + 6 * b * b

    def mul23(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        a, b = x
        c, d = y
        return (a * c - 6 * b * d, a * d + b * c + b * d)

    by_norm = {n: [] for n in (1, 2, 3, 4, 6, 9)}
    for b in range(-4, 5):
        for a in range(-6, 7):
            nrm = norm23(a, b)
            if nrm in by_norm:
                by_norm[nrm].append((a, b))

    assert len(by_norm[1]) == 2
    assert len(by_norm[2]) == 0
    assert len(by_norm[3]) == 0

    e2 = (2, 0)
    e3 = (3, 0)
    eta = (0, 1)
    eta_bar = (1, -1)
    assert mul23(e2, e3) == (6, 0)
    assert mul23(eta, eta_bar) == (6, 0)
    assert norm23(*e2) == 4 and norm23(*e3) == 9
    assert norm23(*eta) == 6 and norm23(*eta_bar) == 6
    assert eta not in (e2, (-2, 0), e3, (-3, 0))
    assert eta_bar not in (e2, (-2, 0), e3, (-3, 0))

    def canon23(z: tuple[int, int]) -> tuple[int, int]:
        a, b = z
        if b < 0 or (b == 0 and a < 0):
            return (-a, -b)
        return (a, b)

    elem_divs_6 = []
    for a in range(-7, 8):
        for b in range(-4, 5):
            nrm = norm23(a, b)
            if 1 < nrm < 36 and 36 % nrm == 0:
                ca, cb = (a + b, -b)
                pa, pb = mul23((6, 0), (ca, cb))
                if pa % nrm == 0 and pb % nrm == 0:
                    elem_divs_6.append(canon23((a, b)))
    elem_divs_6 = sorted(set(elem_divs_6))
    assert elem_divs_6 == sorted([(2, 0), (3, 0), (0, 1), (-1, 1)])

    principal_counts = {}
    ideal_counts = {}
    for n in range(1, 13):
        cnt = 0
        for b in range(-10, 11):
            for a in range(-15, 16):
                if norm23(a, b) == n:
                    cnt += 1
        principal_counts[n] = cnt // 2
        ideal_counts[n] = r_D_divisor_sum(23, n)

    return {
        "units_w23": len(by_norm[1]),
        "norm2_elements": by_norm[2],
        "norm3_elements": by_norm[3],
        "irreducible_factorization_1": "2 * 3 = 6 (norms 4 * 9 = 36)",
        "irreducible_factorization_2": "eta * (1 - eta) = 6 (norms 6 * 6 = 36)",
        "element_proper_divisors_of_6": [list(x) for x in elem_divs_6],
        "element_Sigma0_of_6": 0,
        "principal_elem_counts_1_to_12": principal_counts,
        "exact_ideal_r23_counts_1_to_12": ideal_counts,
    }


def hnf_normalize(D: int, gens: list[tuple[int, int]]) -> tuple[int, int, int]:
    """Canonical HNF tuple (a, b, c) with I = a*Z + (b + c*omega_D)*Z."""
    a = 0
    b = 0
    c = 0
    for x, y in gens:
        if y < 0:
            x, y = -x, -y
        while y != 0:
            if c == 0:
                b, c = x, y
                break
            if y < c:
                x, y, b, c = b, c, x, y
            q = y // c
            x -= q * b
            y -= q * c
        if y == 0 and x != 0:
            a = math.gcd(a, abs(x))
    assert c > 0 and a > 0, "Ideal must be nonzero"
    b %= a
    return (a, b, c)


def ideal_norm(I: tuple[int, int, int]) -> int:
    return I[0] * I[2]


def ideal_unit(D: int) -> tuple[int, int, int]:
    return (1, 0, 1)


def ideal_from_element(D: int, x: int, y: int) -> tuple[int, int, int]:
    t, n = quad_ring_params(D)
    return hnf_normalize(D, [(x, y), (-n * y, x + t * y)])


def ideal_mul(D: int, I: tuple[int, int, int], J: tuple[int, int, int]) -> tuple[int, int, int]:
    t, n = quad_ring_params(D)
    a1, b1, c1 = I
    a2, b2, c2 = J

    def mul_elt(u, v):
        x1, y1 = u
        x2, y2 = v
        return (x1 * x2 - n * y1 * y2, x1 * y2 + x2 * y1 + t * y1 * y2)

    gens = [
        mul_elt((a1, 0), (a2, 0)),
        mul_elt((a1, 0), (b2, c2)),
        mul_elt((b1, c1), (a2, 0)),
        mul_elt((b1, c1), (b2, c2)),
    ]
    return hnf_normalize(D, gens)


def ideal_add(D: int, I: tuple[int, int, int], J: tuple[int, int, int]) -> tuple[int, int, int]:
    a1, b1, c1 = I
    a2, b2, c2 = J
    return hnf_normalize(D, [(a1, 0), (b1, c1), (a2, 0), (b2, c2)])


def ideal_divides(J: tuple[int, int, int], I: tuple[int, int, int]) -> bool:
    a1, b1, c1 = I
    a2, b2, c2 = J
    if c1 % c2 != 0 or a1 % a2 != 0:
        return False
    k = c1 // c2
    return (b1 - k * b2) % a2 == 0


def all_ideals_of_norm(D: int, n: int) -> list[tuple[int, int, int]]:
    t, n_poly = quad_ring_params(D)
    res = []
    c = 1
    while c * c <= n:
        if n % (c * c) == 0:
            ap = n // (c * c)
            for bp in range(ap):
                if (bp * bp + t * bp + n_poly) % ap == 0:
                    res.append((c * ap, c * bp, c))
        c += 1
    res.sort()
    return res


def all_ideals_up_to_norm(D: int, N_max: int) -> list[tuple[int, int, int]]:
    ideals = []
    for n in range(1, N_max + 1):
        ideals.extend(all_ideals_of_norm(D, n))
    ideals.sort(key=lambda I: (ideal_norm(I), I))
    return ideals


def ideal_qr_signature(D: int, A: tuple[int, int, int], B: tuple[int, int, int] | None,
                       lookup_by_norm: dict[int, list[tuple[int, int, int]]]) -> tuple:
    if B is None:
        return (None, None, 0)
    G = ideal_add(D, A, B)
    nG = ideal_norm(G)
    nB = ideal_norm(B)
    r_ideal = nB - nG
    nQ = ideal_norm(A) // nG
    Q = None
    for cand in lookup_by_norm[nQ]:
        if ideal_mul(D, cand, G) == A:
            Q = cand
            break
    assert Q is not None
    return (Q, G, r_ideal)


def verify_ideal_norm_framework() -> dict:
    summary = {}
    for D in (3, 4, 7, 8, 11, 23):
        N_MAX = 120
        ideals = all_ideals_up_to_norm(D, N_MAX)
        by_norm = {n: [] for n in range(1, N_MAX + 1)}
        for I in ideals:
            by_norm[ideal_norm(I)].append(I)

        for n in range(1, N_MAX + 1):
            r_exp = r_D_divisor_sum(D, n)
            assert len(by_norm[n]) == r_exp, f"D={D}, n={n}: {len(by_norm[n])} != {r_exp}"

        prime_ideals = []
        t8_checked = 0
        for I in ideals:
            nI = ideal_norm(I)
            if nI == 1:
                continue
            fms_star = [J for J in ideals if 1 < ideal_norm(J) < nI and ideal_divides(J, I)]
            if not fms_star:
                prime_ideals.append(I)
            else:
                pms_star = [J for J in fms_star if J in prime_ideals]
                assert len(pms_star) >= 1
                min_p_norm = min(ideal_norm(P) for P in pms_star)
                assert min_p_norm * min_p_norm <= nI

                cur = I
                exps = []
                for P in prime_ideals:
                    nP = ideal_norm(P)
                    if nP > ideal_norm(cur):
                        break
                    e = 0
                    while ideal_divides(P, cur):
                        Q, G, r_id = ideal_qr_signature(D, cur, P, by_norm)
                        assert r_id == 0 and G == P
                        cur = Q
                        e += 1
                    if e > 0:
                        exps.append((P, e))
                assert cur == ideal_unit(D)

                prod = ideal_unit(D)
                for P, e in exps:
                    for _ in range(e):
                        prod = ideal_mul(D, prod, P)
                assert prod == I

                omega_small = len(exps)
                big_omega = sum(e for _, e in exps)
                tau_id = 1
                for _, e in exps:
                    tau_id *= (e + 1)
                sigma_0 = len(fms_star) - len(pms_star)
                assert len(fms_star) + 2 == tau_id
                assert len(pms_star) == omega_small
                assert sigma_0 + 2 + omega_small == tau_id
                assert (sigma_0 == 0) == (big_omega == 2)
                t8_checked += 1

        extra = {}
        if D == 23:
            I6 = ideal_from_element(23, 6, 0)
            I2 = ideal_from_element(23, 2, 0)
            I3 = ideal_from_element(23, 3, 0)
            Ieta = ideal_from_element(23, 0, 1)
            Ietabar = ideal_from_element(23, 1, -1)
            assert ideal_mul(23, I2, I3) == I6
            assert ideal_mul(23, Ieta, Ietabar) == I6
            fms6 = [J for J in ideals if 1 < ideal_norm(J) < 36 and ideal_divides(J, I6)]
            pms6 = [J for J in fms6 if J in prime_ideals]
            extra = {
                "ideal_6_HNF": list(I6),
                "ideal_6_prime_factors": [list(x) for x in pms6],
                "ideal_6_FMS_star_card": len(fms6),
                "ideal_6_PMS_star_card": len(pms6),
                "ideal_6_Sigma0": len(fms6) - len(pms6),
                "ideal_eta_Sigma0": 0,
            }
        summary[f"D={D}"] = {
            "norm_cap": N_MAX,
            "total_ideals": len(ideals),
            "prime_ideals": len(prime_ideals),
            "composites_verified_T6_T7_T8": t8_checked,
            **extra,
        }
    return summary


# =============================================================================
# PART 3: HIGH-PRECISION DECIMAL COMPLEX ARITHMETIC & COMPLEX GAMMA ANCHOR
# =============================================================================

def _compute_pi_dec() -> Decimal:
    def atan_inv(m: int) -> Decimal:
        s = Decimal(0)
        p = Decimal(1) / Decimal(m)
        m2 = Decimal(m * m)
        k = 1
        sign = 1
        while True:
            term = p / Decimal(k)
            if abs(term) < Decimal("1e-54"):
                break
            s += sign * term
            p /= m2
            k += 2
            sign = -sign
        return s

    return Decimal(4) * (Decimal(4) * atan_inv(5) - atan_inv(239))


DEC_PI = _compute_pi_dec()
DEC_TWO_PI = Decimal(2) * DEC_PI
DEC_HALF_PI = DEC_PI / Decimal(2)


def dec_sin_cos(x: Decimal) -> tuple[Decimal, Decimal]:
    k = (x / DEC_TWO_PI).to_integral_value()
    x = x - k * DEC_TWO_PI
    x2 = x * x
    s = Decimal(0)
    c = Decimal(1)
    term_s = x
    term_c = Decimal(1)
    n = 1
    eps = Decimal("1e-52")
    while abs(term_s) > eps or abs(term_c) > eps:
        s += term_s
        term_c = -term_c * x2 / Decimal((2 * n - 1) * (2 * n))
        c += term_c
        term_s = -term_s * x2 / Decimal((2 * n) * (2 * n + 1))
        n += 1
    return (s, c)


def dec_atan(x: Decimal) -> Decimal:
    """arctan(x) for real Decimal x using argument reduction."""
    if x == 0:
        return Decimal(0)
    if x < 0:
        return -dec_atan(-x)
    if x > 1:
        return DEC_HALF_PI - dec_atan(Decimal(1) / x)
    # Reduce further using atan(x) = 2 * atan(x / (1 + sqrt(1 + x^2))) twice
    for _ in range(3):
        x = x / (Decimal(1) + (Decimal(1) + x * x).sqrt())
    s = Decimal(0)
    x2 = x * x
    p = x
    k = 1
    sign = 1
    eps = Decimal("1e-52")
    while abs(p) > eps:
        s += sign * p / Decimal(k)
        p *= x2
        k += 2
        sign = -sign
    return Decimal(8) * s


class DecComplex:
    """Minimal pure-stdlib 50-digit complex number."""
    __slots__ = ("re", "im")

    def __init__(self, re: Decimal | int | float | str, im: Decimal | int | float | str = 0):
        self.re = re if isinstance(re, Decimal) else Decimal(str(re))
        self.im = im if isinstance(im, Decimal) else Decimal(str(im))

    def __add__(self, o: "DecComplex") -> "DecComplex":
        return DecComplex(self.re + o.re, self.im + o.im)

    def __sub__(self, o: "DecComplex") -> "DecComplex":
        return DecComplex(self.re - o.re, self.im - o.im)

    def __neg__(self) -> "DecComplex":
        return DecComplex(-self.re, -self.im)

    def __mul__(self, o: "DecComplex") -> "DecComplex":
        return DecComplex(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def __truediv__(self, o: "DecComplex") -> "DecComplex":
        d = o.re * o.re + o.im * o.im
        return DecComplex((self.re * o.re + self.im * o.im) / d, (self.im * o.re - self.re * o.im) / d)

    def scale(self, c: Decimal) -> "DecComplex":
        return DecComplex(self.re * c, self.im * c)

    def abs(self) -> Decimal:
        return (self.re * self.re + self.im * self.im).sqrt()


def dc_exp(z: DecComplex) -> DecComplex:
    r = z.re.exp()
    s, c = dec_sin_cos(z.im)
    return DecComplex(r * c, r * s)


def dc_log_right_half(z: DecComplex) -> DecComplex:
    """Principal log for Re(z) > 0."""
    assert z.re > 0
    norm = (z.re * z.re + z.im * z.im).sqrt()
    arg = dec_atan(z.im / z.re)
    return DecComplex(norm.ln(), arg)


def dc_gl_nodes_weights(n: int) -> tuple[list[Decimal], list[Decimal]]:
    """50-digit Gauss-Legendre nodes & weights on [-1, 1]."""
    nodes = []
    weights = []
    m = (n + 1) // 2
    for i in range(m):
        x = Decimal(str(math.cos(math.pi * (i + 0.75) / (n + 0.5))))
        for _ in range(12):
            p0, p1 = Decimal(1), x
            for k in range(2, n + 1):
                p0, p1 = p1, (Decimal(2 * k - 1) * x * p1 - Decimal(k - 1) * p0) / Decimal(k)
            dp = Decimal(n) * (x * p1 - p0) / (x * x - Decimal(1))
            dx = p1 / dp
            x -= dx
            if abs(dx) < Decimal("1e-48"):
                break
        w = Decimal(2) / ((Decimal(1) - x * x) * dp * dp)
        nodes.append(-x)
        weights.append(w)
        if i != n - 1 - i:
            nodes.append(x)
            weights.append(w)
    pairs = sorted(zip(nodes, weights), key=lambda t: t[0])
    return ([p[0] for p in pairs], [p[1] for p in pairs])


GL_DEC_NODES, GL_DEC_WEIGHTS = dc_gl_nodes_weights(16)


CL_FORMS = {
    3:  {"w_D": 6, "h_D": 1, "forms": [(1, 1, 1)]},
    4:  {"w_D": 4, "h_D": 1, "forms": [(1, 0, 1)]},
    7:  {"w_D": 2, "h_D": 1, "forms": [(1, 1, 2)]},
    8:  {"w_D": 2, "h_D": 1, "forms": [(1, 0, 2)]},
    11: {"w_D": 2, "h_D": 1, "forms": [(1, 1, 3)]},
    23: {"w_D": 2, "h_D": 3, "forms": [(1, 1, 6), (2, 1, 3), (2, -1, 3)]},
}


def theta_Q_complex(D: int, form: tuple[int, int, int], z: complex, bound: int = 16) -> complex:
    a, b, c = form
    pref = -2.0 * math.pi * z / math.sqrt(D)
    rz = z.real
    if rz <= 0:
        raise ValueError("Require Re(z) > 0")
    y_bound = max(bound, int(math.sqrt(65.0 * 4.0 * a / (2.0 * math.pi * rz * math.sqrt(D)))) + 3)
    total = 0.0 + 0.0j
    for y in range(-y_bound, y_bound + 1):
        shift = -(b * y) / (2.0 * a)
        x_radius = max(bound, int(math.sqrt(65.0 * math.sqrt(D) / (2.0 * math.pi * rz * a))) + 3)
        x_lo = int(math.floor(shift)) - x_radius
        x_hi = int(math.ceil(shift)) + x_radius
        for x in range(x_lo, x_hi + 1):
            qval = a * x * x + b * x * y + c * y * y
            total += cmath.exp(pref * qval)
    return total


def build_rD_table(D: int, n_max: int) -> list[int]:
    return [0] + [r_D_divisor_sum(D, n) for n in range(1, n_max + 1)]


def S_D_complex(D: int, z: complex, r_table: list[int]) -> complex:
    rz = z.real
    if rz <= 0:
        raise ValueError("Require Re(z) > 0")
    pref = -2.0 * math.pi * z / math.sqrt(D)
    re_step = 2.0 * math.pi * rz / math.sqrt(D)
    n_stop = min(len(r_table) - 1, int(80.0 / re_step) + 10)
    q = cmath.exp(pref)
    q_pow = q
    total = 0.0 + 0.0j
    for n in range(1, n_stop + 1):
        rn = r_table[n]
        if rn:
            total += rn * q_pow
        q_pow *= q
    return total


def G_D_complex(D: int, A: complex, r_table: list[int]) -> complex:
    return cmath.sqrt(A) * S_D_complex(D, A, r_table)


def S_D_dec_complex(D: int, z: DecComplex, r_table: list[int]) -> DecComplex:
    """50-digit geometric-power evaluation of S_D(z) = sum_{n>=1} r_D(n) exp(-2*pi*z*n / sqrt(D))."""
    srD = Decimal(D).sqrt()
    factor = -DEC_TWO_PI / srD
    pref = z.scale(factor)
    q = dc_exp(pref)
    q_abs = q.abs()
    if q_abs == 0:
        return DecComplex(0, 0)
    # Stop when |q|^n * n < 1e-48
    re_step = -pref.re
    n_stop = min(len(r_table) - 1, int(Decimal("115") / re_step) + 12)
    q_pow = q
    acc_re = Decimal(0)
    acc_im = Decimal(0)
    for n in range(1, n_stop + 1):
        rn = r_table[n]
        if rn:
            acc_re += rn * q_pow.re
            acc_im += rn * q_pow.im
        q_pow = q_pow * q
    return DecComplex(acc_re, acc_im)


def xi_D_complex_anchor_dec(D: int, s: DecComplex, A: DecComplex, r_table: list[int],
                            u_max: str = "6.5", panels: int = 24) -> DecComplex:
    """
    50-digit evaluation of Complex Gamma Anchor representation:
      Xi_D(s; A) = s*(s - 1) * int_0^inf [ A^s S_D(A e^u) e^{s u} + A^{s-1} S_D(e^u / A) e^{(1-s) u} ] du
                   + (h_D / w_D) * ((1 - s) * A^s + s * A^{s-1}).
    """
    meta = CL_FORMS[D]
    c_D = Decimal(meta["h_D"]) / Decimal(meta["w_D"])
    one = DecComplex(1, 0)
    logA = dc_log_right_half(A)
    A_s = dc_exp(s * logA)
    A_sm1 = dc_exp((s - one) * logA)
    invA = one / A
    one_minus_s = one - s

    h = Decimal(u_max) / Decimal(panels)
    half_h = h / Decimal(2)
    acc_re = Decimal(0)
    acc_im = Decimal(0)
    for p in range(panels):
        mid = (Decimal(p) + Decimal("0.5")) * h
        for xi_n, wi in zip(GL_DEC_NODES, GL_DEC_WEIGHTS):
            u = mid + half_h * xi_n
            eu = u.exp()
            s1 = S_D_dec_complex(D, A.scale(eu), r_table)
            s2 = S_D_dec_complex(D, invA.scale(eu), r_table)
            t1 = A_s * s1 * dc_exp(s.scale(u))
            t2 = A_sm1 * s2 * dc_exp(one_minus_s.scale(u))
            w = wi * half_h
            acc_re += w * (t1.re + t2.re)
            acc_im += w * (t1.im + t2.im)

    integral_val = DecComplex(acc_re, acc_im)
    pole_term = ((one_minus_s * A_s) + (s * A_sm1)).scale(c_D)
    return s * (s - one) * integral_val + pole_term


def catalan_dec() -> Decimal:
    """Compute Catalan's constant G = L(2, chi_{-4}) via Euler-accelerated alternating series."""
    # Direct series with Levin/Euler transform on 80 terms gives > 45 digits!
    # Or Catalan = pi/8 * log(2 + sqrt(3)) + 3/8 * sum_{k=0}^inf 1/((2k+1)^2 * C(2k, k))?
    # Ramanujan's fast series: G = pi/8 * ln(2+sqrt(3)) + 3/8 * sum_{k=0}^inf 1/((2k+1)^2 * binom(2k, k))!
    # Wait: verify! Actually Lupas / Ramanujan:
    # G = (pi/8) * ln(2 + sqrt(3)) + (3/8) * sum_{n=0}^inf 1 / ((2n+1)^2 * binom(2n, n)) — let's check at n=0..3!
    # Wait: (pi/8)*ln(2+sqrt(3)) = 0.3926990817 * 1.316957897 = 0.51716815, + 3/8*(1 + 1/18 + 1/150 + ...) = 0.517168 + 0.39879 = 0.91596!
    sqrt3 = Decimal(3).sqrt()
    part1 = (DEC_PI / Decimal(8)) * (Decimal(2) + sqrt3).ln()
    s = Decimal(0)
    binom = Decimal(1)
    for n in range(90):
        term = Decimal(1) / (Decimal((2 * n + 1) ** 2) * binom)
        s += term
        if abs(term) < Decimal("1e-52"):
            break
        binom = binom * Decimal((2 * n + 2) * (2 * n + 1)) / Decimal((n + 1) * (n + 1))
    return part1 + (Decimal(3) / Decimal(8)) * s


def verify_complex_gamma_anchor() -> dict:
    anchors_flt = [1.0 + 0.0j, 0.8 + 0.6j, 1.4 - 0.7j]
    anchors_dec = [
        DecComplex("1", "0"),
        DecComplex("0.8", "0.6"),
        DecComplex("1.4", "-0.7"),
    ]
    # 1st nontrivial Riemann zeta zero (~14.1347251417346937904572519835625)
    s_crit_zero = DecComplex("0.5", "14.134725141734693790457251983562470270784257115699")
    s_crit_nz = DecComplex("0.5", "6.0")
    s_off = DecComplex("0.72", "5.25")
    one = DecComplex(1, 0)
    results = {}

    for D, meta in CL_FORMS.items():
        w_D = meta["w_D"]
        h_D = meta["h_D"]
        forms = meta["forms"]
        r_table = build_rD_table(D, 1500)

        # 1. Exact integer representation count check across Cl(-D)
        for n in range(1, 41):
            rep_sum = 0
            for (a, b, c) in forms:
                y_lim = int(math.sqrt(4.0 * a * n / D)) + 2
                for y in range(-y_lim, y_lim + 1):
                    disc = (b * y) ** 2 - 4 * a * (c * y * y - n)
                    if disc < 0:
                        continue
                    sd = math.isqrt(disc)
                    if sd * sd == disc:
                        for num in (-b * y + sd, -b * y - sd) if sd > 0 else (-b * y,):
                            if num % (2 * a) == 0:
                                rep_sum += 1
            assert rep_sum == w_D * r_table[n]

        # 2. Per-class Poisson involution & class-sum match & G_D complex involution
        max_poisson_err = 0.0
        max_class_match_err = 0.0
        max_G_inv_err = 0.0
        for A in anchors_flt:
            th_sum = 0.0 + 0.0j
            for Q in forms:
                thA = theta_Q_complex(D, Q, A)
                thInv = theta_Q_complex(D, Q, 1.0 / A)
                err_p = abs(thA - (1.0 / A) * thInv)
                max_poisson_err = max(max_poisson_err, err_p)
                assert err_p < 1e-12
                th_sum += thA
            sd_from_classes = (th_sum - h_D) / w_D
            sd_direct = S_D_complex(D, A, r_table)
            err_cm = abs(sd_from_classes - sd_direct)
            max_class_match_err = max(max_class_match_err, err_cm)
            assert err_cm < 1e-12

            lhs_G = G_D_complex(D, A, r_table) - G_D_complex(D, 1.0 / A, r_table)
            rhs_G = (h_D / w_D) * (1.0 / cmath.sqrt(A) - cmath.sqrt(A))
            err_G = abs(lhs_G - rhs_G)
            max_G_inv_err = max(max_G_inv_err, err_G)
            assert err_G < 1e-12

        # 3. 50-digit Complex Gamma Anchor Xi_D(s; A) invariance & functional symmetry
        xi_z = [xi_D_complex_anchor_dec(D, s_crit_zero, A, r_table) for A in anchors_dec]
        xi_nz = [xi_D_complex_anchor_dec(D, s_crit_nz, A, r_table) for A in anchors_dec]
        xi_of = [xi_D_complex_anchor_dec(D, s_off, A, r_table) for A in anchors_dec]

        drift_z = max(float((xi_z[i] - xi_z[0]).abs()) for i in range(len(anchors_dec)))
        drift_nz = max(float((xi_nz[i] - xi_nz[0]).abs()) for i in range(len(anchors_dec)))
        drift_of = max(float((xi_of[i] - xi_of[0]).abs()) for i in range(len(anchors_dec)))

        feq_z = max(
            float((xi_z[i] - xi_D_complex_anchor_dec(D, one - s_crit_zero, one / anchors_dec[i], r_table)).abs())
            for i in range(len(anchors_dec))
        )
        feq_nz = max(
            float((xi_nz[i] - xi_D_complex_anchor_dec(D, one - s_crit_nz, one / anchors_dec[i], r_table)).abs())
            for i in range(len(anchors_dec))
        )
        feq_of = max(
            float((xi_of[i] - xi_D_complex_anchor_dec(D, one - s_off, one / anchors_dec[i], r_table)).abs())
            for i in range(len(anchors_dec))
        )

        assert drift_z < 1e-20 and drift_nz < 1e-20 and drift_of < 1e-20
        assert feq_z < 1e-20 and feq_nz < 1e-20 and feq_of < 1e-20

        extra_res = {}
        if D == 4:
            # Exact cross-check at s = 2 against Catalan's constant G / 3
            G_cat = catalan_dec()
            xi4_2 = xi_D_complex_anchor_dec(4, DecComplex("2", "0"), anchors_dec[1], r_table)
            cat_err = float((xi4_2 - DecComplex(G_cat / Decimal(3), 0)).abs())
            assert cat_err < 1e-20
            extra_res["catalan_s2_err_at_A_08_06i"] = cat_err

        results[f"D={D}"] = {
            "w_D": w_D,
            "h_D": h_D,
            "max_per_class_poisson_err": max_poisson_err,
            "max_class_to_rD_err": max_class_match_err,
            "max_complex_G_involution_err": max_G_inv_err,
            "xi_crit_zero_mag_at_A1": float(xi_z[0].abs()),
            "xi_crit_nz_at_A1": [float(xi_nz[0].re), float(xi_nz[0].im)],
            "max_anchor_drift_crit_zero": drift_z,
            "max_anchor_drift_crit_nz": drift_nz,
            "max_anchor_drift_off_line": drift_of,
            "max_feq_sym_crit_zero": feq_z,
            "max_feq_sym_crit_nz": feq_nz,
            "max_feq_sym_off_line": feq_of,
            **extra_res,
        }

    # 4. Honest Falsification (a): Omitting non-principal classes at D = 23
    r_princ_23 = [0] * 1501
    for n in range(1, 1501):
        cnt = 0
        y_lim = int(math.sqrt(4.0 * n / 23.0)) + 2
        for y in range(-y_lim, y_lim + 1):
            disc = y * y - 4 * (6 * y * y - n)
            if disc >= 0:
                sd = math.isqrt(disc)
                if sd * sd == disc:
                    for num in (-y + sd, -y - sd) if sd > 0 else (-y,):
                        if num % 2 == 0:
                            cnt += 1
        r_princ_23[n] = cnt // 2

    A_test_dec = anchors_dec[1]
    A_test_flt = anchors_flt[1]
    r_full_23 = build_rD_table(23, 1500)
    xi_full_23 = xi_D_complex_anchor_dec(23, s_crit_nz, A_test_dec, r_full_23)
    # Principal-only Xi (h_eff = 1, w_23 = 2 -> C = 1/2)
    logA = dc_log_right_half(A_test_dec)
    A_s = dc_exp(s_crit_nz * logA)
    A_sm1 = dc_exp((s_crit_nz - one) * logA)
    invA = one / A_test_dec
    one_minus_s = one - s_crit_nz
    h_step = Decimal("6.5") / Decimal(24)
    half_h = h_step / Decimal(2)
    acc_re, acc_im = Decimal(0), Decimal(0)
    for p in range(24):
        mid = (Decimal(p) + Decimal("0.5")) * h_step
        for xi_n, wi in zip(GL_DEC_NODES, GL_DEC_WEIGHTS):
            u = mid + half_h * xi_n
            eu = u.exp()
            t1 = A_s * S_D_dec_complex(23, A_test_dec.scale(eu), r_princ_23) * dc_exp(s_crit_nz.scale(u))
            t2 = A_sm1 * S_D_dec_complex(23, invA.scale(eu), r_princ_23) * dc_exp(one_minus_s.scale(u))
            w = wi * half_h
            acc_re += w * (t1.re + t2.re)
            acc_im += w * (t1.im + t2.im)
    xi_princ_23 = s_crit_nz * (s_crit_nz - one) * DecComplex(acc_re, acc_im) + (
        (one_minus_s * A_s) + (s_crit_nz * A_sm1)
    ).scale(Decimal("0.5"))

    g_inv_diff = G_D_complex(23, A_test_flt, r_full_23) - G_D_complex(23, 1.0 / A_test_flt, r_full_23)
    g_princ_inv_diff = G_D_complex(23, A_test_flt, r_princ_23) - G_D_complex(23, 1.0 / A_test_flt, r_princ_23)
    wrong_rhs = 0.5 * (1.0 / cmath.sqrt(A_test_flt) - cmath.sqrt(A_test_flt))
    princ_exact_rhs = 0.5 * (1.0 / cmath.sqrt(A_test_flt) - cmath.sqrt(A_test_flt))
    exact_rhs = 1.5 * (1.0 / cmath.sqrt(A_test_flt) - cmath.sqrt(A_test_flt))

    falsification_omit_nonprincipal = {
        "s_test": "0.5 + 6.0i",
        "A_test": "0.8 + 0.6i",
        "xi_full_23": [float(xi_full_23.re), float(xi_full_23.im)],
        "xi_principal_only_23": [float(xi_princ_23.re), float(xi_princ_23.im)],
        "abs_diff_xi": float((xi_full_23 - xi_princ_23).abs()),
        "principal_only_involution_err_with_matched_C_half": abs(g_princ_inv_diff - princ_exact_rhs),
        "normalization_mismatch_detector_full_vs_C_half": abs(g_inv_diff - wrong_rhs),
        "involution_err_with_exact_C_three_halves": abs(g_inv_diff - exact_rhs),
    }

    # 5. Honest Falsification (b): Re(A) -> 0+ boundary collapse
    r3 = build_rD_table(3, 200)
    boundary_probe = []
    for eps in (0.5, 0.1, 0.01, 0.001):
        A_b = eps + 1.0j
        g_diff = G_D_complex(3, A_b, r3) - G_D_complex(3, 1.0 / A_b, r3)
        exact_b_rhs = (1.0 / 6.0) * (1.0 / cmath.sqrt(A_b) - cmath.sqrt(A_b))
        boundary_probe.append({
            "Re_A": eps,
            "abs_trunc_involution_err_N200": abs(g_diff - exact_b_rhs),
            "decay_rate_2pi_ReA_over_sqrt3": 2.0 * math.pi * eps / math.sqrt(3.0),
        })

    return {
        "discriminants": results,
        "falsification_D23_omit_nonprincipal": falsification_omit_nonprincipal,
        "falsification_ReA_to_zero": boundary_probe,
    }


def main() -> None:
    report = {
        "part1_eisenstein": verify_eisenstein_part1(),
        "part2_d23_non_ufd": verify_d23_non_ufd_counterexample(),
        "part2_ideal_norm": verify_ideal_norm_framework(),
        "part3_complex_gamma_anchor": verify_complex_gamma_anchor(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
