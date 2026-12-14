"""Negative controls for the carry, prime decoder, ideal register, mutation, and zeta ratio."""
from collections import Counter
from mpmath import mp
from io_common import (EISEN_UNITS, GAUSS_UNITS, b_pulse_gauss, chi4, classify_exact_species_14,
                       eisen_mul, gauss_flat, gauss_mul, gauss_norm, gauss_primary_decompose,
                       gauss_qr, gauss_quadrant, ideal_mul_hnf)


def run(g):
    sizes = g["big_omega_map"]
    small = [a for a in sizes if gauss_norm(a) <= 1000]
    # With both factors in Q1 the product crosses at most one positive quadrant.
    # Equality of the real part to zero belongs to the next sector (positive imaginary axis).
    lost = 0
    small_flat = {a: gauss_flat(a,sizes[a]) for a in small}
    for a in small:
        for b in small:
            raw_phase = gauss_quadrant(gauss_mul(small_flat[a],small_flat[b]))
            wrong = raw_phase != (sizes[a]+sizes[b]) % 4
            assert wrong == (a[0]*b[0] <= a[1]*b[1])
            lost += wrong
    assert 0 < lost < len(small)**2
    p,q = (2,1),(1,2)
    product = gauss_mul(p,q)
    naive = gauss_mul(gauss_flat(p,1),gauss_flat(q,1))
    primary = gauss_primary_decompose(product)[1]
    correct = gauss_flat(primary,sizes[primary])
    assert (naive, correct) == ((0,-5),(-5,0))
    leaks, quadrants = [], [Counter() for _ in range(4)]
    for z, om in sizes.items():
        sqfree = bool(g["mobius_map"][z])
        qrow = quadrants[om%4]
        qrow.update(total=1, square_bearing=int(not sqfree), PA=int(om == 1))
        if sqfree and om % 4 == 1 and om > 1:
            leaks.append((gauss_norm(z), z, om))
    assert [(n,z) for n,z,_ in leaks] == [
        (5850,(15,75)), (5850,(75,15)), (7650,(45,75)), (7650,(75,45)), (8450,(65,65))]
    assert all(om == 5 for _,_,om in leaks)
    def species(z):
        return classify_exact_species_14([e for _,e in g["factors_map"][z]])
    assert gauss_norm((5,0)) == gauss_norm((3,4)) == 25
    assert species((5,0)) == "P_B" and species((3,4)) == "SQ_A"
    assert sizes[(5,0)] == sizes[(3,4)] == 2
    assert species((4,4)) == "SQ_A_C_A" and sizes[(4,4)] == 5
    assert all(gauss_norm(src) != 32 for src in g["primes"])
    assert gauss_quadrant(gauss_flat((4,4),5)) == gauss_quadrant(gauss_flat((1,1),1))
    assert all(eisen_mul(u,u) != (-1,0) for u in EISEN_UNITS)
    assert all(gauss_mul(u,u) != (u[0]-1,u[1]) for u in GAUSS_UNITS)  # z^2-z+1=0
    # Both +/-1 act on the same integral ideal as the identity.
    I = (2,0,1)
    assert ideal_mul_hnf(23,I,(1,0,1)) == I
    assert (I,1) != (I,3)
    addr = (3,4)
    pulses = [[b_pulse_gauss(src,addr), b_pulse_gauss(gauss_mul(src,src),addr)] for src in (p,q)]
    assert pulses == [[1,1],[0,0]]
    orig = [r for r in g["primes"] if gauss_norm(r) <= 2000]
    mutant = [q if r == p else r for r in orig]
    assert list(map(gauss_norm, orig)) == list(map(gauss_norm, mutant))
    def screened(word, a):
        return any(b_pulse_gauss(src,a) for src in word if gauss_norm(src)**2 <= gauss_norm(a))
    assert screened(orig,addr) and not screened(mutant,addr)
    assert gauss_flat(addr,1) != gauss_flat(addr,sizes[addr])  # erroneous prime output of mutant
    inert_deleted = [r for r in orig if not (r[1] == 0 and r[0] % 4 == 3)]
    assert screened(orig,(9,0)) and not screened(inert_deleted,(9,0))
    visible_at_3 = sum(b_pulse_gauss(r,(3,0)) for r in inert_deleted)
    assert visible_at_3 == 0 and (-1)**visible_at_3 != chi4(3) == (-1)**sizes[(3,0)]
    assert gauss_qr((9,0),(3,0)) == ((3,0),(0,0))
    # Losing the inert source breaks catalog reconstruction. QR arithmetic still holds.
    with mp.workdps(50):
        def theta(z):
            return mp.jtheta(1,mp.pi*z,mp.exp(-mp.pi))
        def trace(z, prefix):
            value = mp.mpf(1)
            for src in prefix:
                value *= theta(z)/theta(z/mp.mpc(*src))
            return value
        z = mp.mpc("1.3","0.7")
        theta_difference = abs(trace(z,[p,q])-trace(z,[q,q]))
        theta_baseline = abs(theta(mp.mpc(2,1)))
        assert theta_baseline < mp.mpf("1e-44") and theta_difference > mp.mpf("0.1")
        def K(s):
            return mp.zeta(s)*mp.dirichlet(s,[0,1,0,-1])
        h = mp.mpf("1e-10")
        half = mp.mpf("0.5")
        residue = mp.pi/(8*K(half))
        pole_checks = []
        for delta in (-h,h):
            zeta_res = delta*K(1+delta)
            ratio_res = delta*K(1+2*delta)/K(half+delta)
            assert abs(zeta_res-mp.pi/4) < 2*h and abs(ratio_res-residue) < 2*h
            pole_checks.append([mp.nstr(zeta_res,18),mp.nstr(ratio_res,18)])
        removable = {}
        for m in (1,2,3,4):
            assert abs(K(-m)) < mp.mpf("1e-40") and abs(K(-2*m)) < mp.mpf("1e-40")
            lim = 2*mp.diff(K,-2*m)/mp.diff(K,-m)
            assert abs(lim) > mp.mpf("0.1")
            for delta in (-h,h):
                side = K(-2*m+2*delta)/K(-m+delta)
                assert abs(side/lim-1) < 2e-8
            removable[-m] = mp.nstr(lim,23)
    return {"ok": True, "uncarried": {"ordered_factor_pairs": len(small)**2,
            "wrong_quadrant_pairs": lost, "naive": naive, "correct": correct},
            "sector_counts": quadrants, "squarefree_phase_one_composites": leaks,
            "same_norm_25_species": [species((5,0)),species((3,4))],
            "norm_32_only_same_quadrant": species((4,4)), "internal_units": [4,6,2],
            "ideal_unit_action": "identity; quarter phase is an external register",
            "split_source_mutation": {"pure_norm_factors_identical": len(orig),
            "linear_and_square_pulses": pulses, "correct_flat": gauss_flat(addr,sizes[addr]),
            "mutant_flat": gauss_flat(addr,1), "theta_address": ["1.3","0.7"],
            "off_lattice_prefix_difference": mp.nstr(theta_difference,18),
            "missing_inert_norm_81_owner": [3,0], "inert_deleted_visible_depth_at_3": visible_at_3},
            "zeta_ratio": {"two_sided_scaled_poles": pole_checks,
            "residue_at_half": mp.nstr(residue,23), "negative_integer_limits": removable}}
