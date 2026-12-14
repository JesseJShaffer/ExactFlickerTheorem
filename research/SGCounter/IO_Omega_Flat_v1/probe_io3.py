"""Gaussian flattening, factor-depth gates and transport on both physical grids."""
from collections import Counter
from pathlib import Path
from runpy import run_path
from io_common import (GAUSS_UNITS, b_pulse_gauss, classify_coarse_9, classify_exact_species_14,
                       gauss_add, gauss_dehydrate_rsc, gauss_flat, gauss_mul, gauss_norm,
                       gauss_pow, gauss_primary_decompose, gauss_qr, gauss_quadrant,
                       indexed_rsc_counts)


def run(g):
    wave = (-5, 5)
    one = (1, 0)
    sizes = g["big_omega_map"]
    primaries = g["primaries"]
    flat = {a: gauss_flat(a, sizes[a]) for a in primaries}
    assert len(set(flat.values())) == len(primaries)
    exact, pseudo = [Counter() for _ in range(4)], [Counter() for _ in range(4)]
    placed = Counter()
    norms = {a: gauss_norm(a) for a in primaries}
    grid_checks = 0
    high_source_rows = 0
    for a, z in flat.items():
        factors = g["factors_map"][a]
        exps = [e for _, e in factors]
        phase = sizes[a] % 4
        unit, recovered = gauss_primary_decompose(z)
        assert recovered == a and unit == GAUSS_UNITS[phase] and gauss_quadrant(z) == phase
        k, _, ell, _, B, _ = indexed_rsc_counts(exps)
        u, r, s, c = gauss_dehydrate_rsc(a, factors)
        tr, ts, tc = gauss_flat(r, k), gauss_flat(s, B), gauss_flat(c, ell)
        assert gauss_mul(u, gauss_mul(tr, gauss_mul(gauss_pow(ts, 2), gauss_pow(tc, 3)))) == z
        fine = classify_exact_species_14(exps)
        exact[phase][fine] += 1
        placed[norms[a], fine, phase] += 1
        pseudo[phase][classify_coarse_9(exps)] += 1
        for p, e in factors:
            if gauss_norm(p)**2 > g["u_bound"]:
                assert e == 1 and not b_pulse_gauss(gauss_pow(p, 2), a)
                assert not b_pulse_gauss(gauss_pow(p, 3), a)
                high_source_rows += 1
        for delta in ((1, 1), (1, 2), (2, 1), (3, 0)):
            for address in (a, z):
                t, slot = gauss_qr(address, wave)
                cof, rem = gauss_qr(address, delta)
                assert gauss_add(gauss_mul(wave, t), slot) == address == gauss_add(gauss_mul(delta, cof), rem)
                assert 2*gauss_norm(slot) <= gauss_norm(wave) and 2*gauss_norm(rem) <= gauss_norm(delta)
                assert (rem == (0, 0)) == bool(b_pulse_gauss(delta, address))
                grid_checks += 1
            t, slot = gauss_qr(a, wave)
            ct, rs = gauss_qr(gauss_mul(unit, slot), wave)
            assert gauss_qr(z, wave) == (gauss_add(gauss_mul(unit, t), ct), rs)
    assert gauss_qr((5, 0), wave) == ((0, 0), (5, 0))
    assert gauss_qr((0, 5), wave) == ((1, 0), (5, 0))
    carries = Counter()
    for a in primaries:
        for b in primaries:
            if norms[a]*norms[b] > g["u_bound"]:
                break
            u, c = gauss_primary_decompose(gauss_mul(a, b))
            assert u in (one, (0, 1)) and gauss_mul(u, flat[c]) == gauss_mul(flat[a], flat[b])
            assert sizes[c] == sizes[a] + sizes[b]
            carries["i" if u == (0, 1) else "1"] += 1
    assert sum(carries.values()) > 20000
    classes14 = set().union(*exact)
    classes9 = set().union(*pseudo)
    assert len(classes14) == 14 and classes9 == {
        "PS_UNIT","PS_PA","PS_PB","PS_SQ","PS_C","PS_P_SQ","PS_P_C","PS_SQ_C","PS_P_SQ_C"}
    assert classify_coarse_9([3]) == classify_coarse_9([3,3]) == "PS_C"
    # Independent SGCounter norm splitting, without reading Gaussian source labels.
    ref = run_path(str(Path(__file__).resolve().parents[1] / "check_gaussian_species.py"))
    independent = Counter()
    for m in range(1, g["u_bound"]+1):
        for exps in ref["norm_profiles"](ref["rational_factors"](m)):
            independent[m,ref["classify"](exps),sum(exps)%4] += 1
    assert placed == independent
    def census(rows, labels):
        return {f"Q{idx+1}": {key: row[key] for key in sorted(labels)} for idx, row in enumerate(rows)}
    return {"ok": True, "injective_addresses": len(flat), "ordered_in_disk_pairs": sum(carries.values()),
            "unit_carries": carries, "high_norm_singleton_exposures": high_source_rows,
            "grid_checks": grid_checks, "half_open_tie": [gauss_qr((5, 0), wave), gauss_qr((0, 5), wave)],
            "independent_norm_species_phase_cells": len(placed),
            "exact_species": census(exact, classes14), "pseudo_species": census(pseudo, classes9)}
