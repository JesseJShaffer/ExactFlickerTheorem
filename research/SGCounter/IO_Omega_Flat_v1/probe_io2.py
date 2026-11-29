"""Prime-ideal Euler prefixes, norm coefficients, and a direct Gaussian odd-channel gate."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from mpmath import mp
from io_common import audit_norm_counts, chi4, gauss_norm, rational_primes_up_to


def prefix_bias(norms, z2):
    """Floating global offset and exact rational verification of every local peel."""
    inv = 1 / z2
    initial = previous = z2 - inv
    cumulative = mp.mpf(1)
    for n in norms:
        keep = Fraction((n*n-1)**2, n**4)
        assert 0 < keep < 1 and 1-keep == Fraction(2*n*n-1, n**4)
        factor = mp.mpf(keep.numerator) / keep.denominator
        cumulative *= factor
        current = z2*cumulative-inv
        assert 0 < current < previous
        assert abs((previous-current)-(previous+inv)*(1-factor)) < mp.mpf("1e-42")
        previous = current
    return {"primes": len(norms), "initial": mp.nstr(initial, 18), "last": mp.nstr(previous, 18),
            "sign_flips": 0}


def gamorial(g, counts):
    sources = g["primes"][:4]
    signs = {v: Counter() for v in (-1, 0, 1)}
    odd = Counter()
    for a, fac in g["factors_map"].items():
        n = gauss_norm(a)
        depths = dict(fac)
        e = [depths.get(p, 0) for p in sources]
        if max(e) <= 1:
            odd[n] += sum(e) % 2
            for v, row in signs.items():
                row[n] += v ** sum(e)
    # Independent W² divisor weights, aggregated only after listing source powers.
    U = g["u_bound"]
    local_states = list(product(range(3), repeat=len(sources)))
    for v, row in signs.items():
        via_divisors = Counter()
        for powers in local_states:
            scale = prod(gauss_norm(p)**k for p, k in zip(sources, powers))
            mass = prod((1, v-1, -v)[k] for k in powers)
            if mass and scale <= U:
                for m in range(1, U//scale+1):
                    via_divisors[m*scale] += mass*counts[m]
        assert all(via_divisors[m] == row[m] for m in range(1, U+1))
    for m in range(1, U+1):
        assert 2*odd[m] == signs[1][m]-signs[-1][m]
    # Continue the norm tail with three even moments. The odd channel obtains
    # its Euler factor from explicit odd subsets of the four distinct sources.
    channels = {"plus": signs[1], "minus": signs[-1], "odd": odd}
    tails = {key: [] for key in channels}
    for j in range(1, 4):
        s = 2*j
        x = [mp.mpf(gauss_norm(p))**(-s) for p in sources]
        clear = mp.fprod(1-value for value in x)
        zeta = mp.zeta(s)*mp.dirichlet(s,[0,1,0,-1])
        odd_poly = mp.fsum(mp.fprod(x[i] for i in range(len(x)) if mask & (1 << i))
                           for mask in range(1 << len(x)) if mask.bit_count() % 2)
        moments = {"plus": zeta*clear*mp.fprod(1+v for v in x),
                   "minus": zeta*clear*mp.fprod(1-v for v in x),
                   "odd": zeta*clear*odd_poly}
        for key, row in channels.items():
            tails[key].append(moments[key] - mp.fsum(mp.mpf(w)/m**s for m,w in row.items() if w))
    traces = {}
    for r in (2, 4):
        def trace(row):
            return mp.fsum(mp.mpf(w)*r*r/(m*m+r*r) for m, w in row.items() if w)
        o, plus, minus = trace(odd), trace(signs[1]), trace(signs[-1])
        assert abs(2*o-(plus-minus)) < mp.mpf("1e-43")
        traces[str(r)] = {"O_clipped": mp.nstr(o, 18), "S_plus_clipped": mp.nstr(plus, 18),
                          "S_minus_clipped": mp.nstr(minus, 18)}
        full = {}
        for key, value in (("odd",o), ("plus",plus), ("minus",minus)):
            full[key] = value + sum((-1)**k*r**(2*k+2)*t for k,t in enumerate(tails[key]))
        # |weight| <= 1, A(x) <= 2x, geometric remainder <= (r/m)^8.
        error_bound = mp.mpf(16)*r**8/(7*U**7)
        assert abs(2*full["odd"] - full["plus"] + full["minus"]) < mp.mpf("1e-42")
        traces[str(r)].update(continued={key: mp.nstr(v, 26) for key,v in full.items()},
                              analytic_tail_error_per_channel=mp.nstr(error_bound, 8))
    return {"sources": sources, "divisor_profiles": len(local_states), "norm_coefficients_per_channel": U,
            "sum_odd_rows": sum(odd.values()), "physical_trace": traces}


def run(g):
    prime_norms = [gauss_norm(p) for p in g["primes"]]
    scans = [n for n in prime_norms if n <= 2000]
    assert len(scans) == 302
    factors = g["factors_map"]
    counts = Counter(map(gauss_norm, factors))
    norm_audit = audit_norm_counts(counts, 10000, chi4)
    # Coefficients of both Dirichlet series from physical addresses.
    by_norm = {}
    for a in g["primaries"]:
        n = gauss_norm(a)
        row = by_norm.setdefault(n, [0, 0, 0, 0, 0])
        row[g["big_omega_map"][a] % 4] += 1
        row[4] += g["mobius_map"][a]
    totals = [0]*5
    partial = {}
    for n in range(1, 10001):
        if n in by_norm:
            totals = [a+b for a, b in zip(totals, by_norm[n])]
        if n in (100, 500, 1000, 2500, 5000, 10000):
            a,b,c,d,mu = totals
            partial[n] = {"quadrants": totals[:4], "rotor": [a-c, b-d],
                          "liouville": a+c-b-d, "mobius": mu,
                          "real_quadrants": {"rotor": [a-c,0], "liouville": a+c},
                          "imag_quadrants": {"rotor": [0,b-d], "liouville": -b-d}}
            sub_mu = [0,0]
            for z, m in g["mobius_map"].items():
                if gauss_norm(z) <= n:
                    sub_mu[g["big_omega_map"][z] % 2] += m
            for key, total in zip(("real_quadrants", "imag_quadrants"), sub_mu):
                partial[n][key]["mobius"] = total
    with mp.workdps(50):
        bias = prefix_bias(scans, mp.zeta(2)*mp.catalan)
        previous_sign = mp.sign(mp.catalan - 1/mp.catalan)  # Ramified p=2 leaves the starting prefix unchanged.
        flips = 0
        twisted_prod = mp.mpf(1)
        for p in rational_primes_up_to(199):
            if p == 2:
                continue
            x = Fraction(1, p*p)
            if p % 4 == 3:
                assert (1-x)**2*(1+x)**2 == (1-x*x)**2 < 1
            twisted_prod *= (1 - mp.mpf(chi4(p))/p**2)**2
            sign = mp.sign(mp.catalan*twisted_prod - 1/mp.catalan)
            flips += int(previous_sign is not None and previous_sign != sign)
            previous_sign = sign
        assert flips == 20
        def zeta_k(s):
            return mp.zeta(s)*mp.dirichlet(s, [0,1,0,-1])
        euler = []
        for s in (2, 2.5, 2+3j, 2+6.02095j):
            # Complex arithmetic here samples the finite factors; analytic references use 50 digits.
            x = {n: n**(-s) for n in by_norm}
            gp = prod(1/(1-1j*x[n]) for n in prime_norms)
            gm = prod(1/(1+1j*x[n]) for n in prime_norms)
            lp = prod(1/(1+x[n]) for n in prime_norms)
            d_rot = sum(complex(a-c,b-d)*x[n] for n,(a,b,c,d,_) in by_norm.items())
            d_liou = sum((a-b+c-d)*x[n] for n,(a,b,c,d,_) in by_norm.items())
            finite_pair_ratio = prod(1/(1+x[n]**2) for n in prime_norms)
            finite_liou_ratio = prod((1-x[n])/(1-x[n]**2) for n in prime_norms)
            pair_error = float(abs(gp*gm-zeta_k(4*s)/zeta_k(2*s)))
            liou_error = float(abs(lp-zeta_k(2*s)/zeta_k(s)))
            # A(x) <= 2x for nonzero Q1 representatives. Euler and full/partial sums
            # differ only on a subset of the omitted terms in the region Re(s)>1.
            sigma = s.real
            tail = 2*sigma*10000**(1-sigma)/(sigma-1)
            assert abs(gp-d_rot) <= tail and abs(lp-d_liou) <= tail and liou_error <= tail
            assert max(abs(gp*gm-finite_pair_ratio), abs(lp-finite_liou_ratio)) < 1e-12
            assert pair_error < 1e-10
            euler.append({"s": str(s), "quarter_dirichlet_prefix_difference": abs(gp-d_rot),
                          "liouville_prefix_full_difference": liou_error, "abs_tail_bound": tail,
                          "paired_full_difference": pair_error})
        gam = gamorial(g, counts)
    return {"ok": True, "norm_counts": norm_audit, "dedekind_prefix": bias,
            "twisted_chi4_prefix_sign_flips_through_199": flips, "euler": euler,
            "gamorial": gam, "partial_sums": partial}
