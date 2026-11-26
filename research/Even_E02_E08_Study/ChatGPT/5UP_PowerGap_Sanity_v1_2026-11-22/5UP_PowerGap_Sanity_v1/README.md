# 5UP — Pure-Power Gap Sanity Check v1

**Research checkpoint:** 2026-11-22. **Status:** finite exact calculation + diagnostic comparison; no universal Goldbach bound or Lean theorem asserted. **Input:** actual prime-pair P-A/P-A comparator, not Chen-2, semi-prime, or coprime-chord counts.

## Interpretation and domain

The user asked about "prime gaps around pure powers of 2, 3, and 6" in the context of a Goldbach PA-PA radius survey. This analysis keeps two distinct measurements:

1. **Goldbach-radius gaps:** take midpoint `M=b^k`, even target `E=2M`, enumerate **all** prime pairs `p <= E-p`, `p>=3`, and compute consecutive radius differences from the high-prime subset `p>=7`. This puts all three bases on the same even-target footing; in particular `3^k` is odd and must not be treated as an even target itself.
2. **Ordinary prime gaps around the number `b^k`:** the distance between consecutive primes bracketing `b^k`, and the mean consecutive-prime gap in a local neighborhood of that number. This is a different gap statistic.

The finite anchor populations are `2^10..2^21` (12 midpoints), `3^7..3^13` (7), and `6^4..6^8` (5), with `1024 <= M <= 2,100,000` and both PA arms sieved to at least `2*max(M)`. The comparison uses **40 deterministic controls per anchor** within `±max(180, 8% M)` matched by **the exact `M mod 6` residue** (hence the same even mod-12 family). Controls equal to any tested power were excluded. In total, 24 power midpoints and 960 same-family control observations were surveyed. Prime flags are exact within the finite sieve domain.

## Exact modular fact

For `p=M-r`, `q=M+r`, both prime and greater than 3, the admissible radii obey:

| Power midpoint | E mod12 | High-prime radius mod6 | Density among integer radii |
|---|---|---|---|
| `M=2^k`, k>=2 | E04 or E08 | `r=3 mod 6` | one class of six |
| `M=3^k`, k>=2 | E06 | `r=2 or 4 mod 6` | two classes of six |
| `M=6^k`, k>=2 | E12/E00 | `r=1 or 5 mod 6` | two classes of six |

This is an exact modular **candidate** law, not a guarantee that any candidate contains two primes. The `p=3` and `p=5` boundary pairs are retained separately in full PA counts and earliest radius; they are excluded only from *high-prime consecutive gap* statistics to preserve the lattice definition.

## Main observations

| Power | Anchors | Median mean PA-radius gap / (log E)^2 | Median raw gap ratio to matched controls | Median gap ratio after odd factor adjustment |
|---|---:|---:|---:|---:|
| `2^k` | 12 | 0.640 | 1.060 | 1.003 |
| `3^k` | 7 | 0.316 | 1.066 | 1.002 |
| `6^k` | 5 | 0.311 | 1.037 | 0.999 |

The ratio 2-vs-3/6 is **consistent with doubled admissible modular capacity** from the divisibility of `E` by 3, not demonstrated as a universal measured inequality for all exponents. Powers of 3 and powers of 6 have very similar normalized PA-PA radius gaps.

**Control-family effect:** All 12 `2^k`, all 7 `3^k`, and all 5 `6^k` test anchors had mean PA-radius gaps greater than the median of their same-`M mod6` scale-matched controls. This is an apparent *extra gap at pure powers*, but the ordinary controls often have additional odd prime factors beyond those in the pure power, and therefore extra modularly resonant admissible channels.

To diagnose this, define the (finite exact arithmetic) odd-support multiplier

`S(M) = product_{odd primes p dividing M} (p-1)/(p-2)`.

This is the odd-prime factor in the standard Hardy–Littlewood Goldbach singular-series **heuristic**. It equals 1 on `2^k`, 2 on `3^k` and 2 on `6^k`. Multiplying an observed mean gap by `S(M)` is a *diagnostic normalization*, not a proof that a Goldbach density formula holds. After this correction, the median ratios to matched controls become approximately **1.003, 1.002 and 0.999**. A second comparison using controls matching the divisibility signature for odd primes `5,7,11,13,17,19` gives median gap ratios **1.014, 1.008, 1.009** (16–26 matched controls for each anchor). These observations do not support a strong additional power-specific effect beyond prime-support structure.

**Near-center/near-Extremis:** First 20 successive high-prime radius gaps and final 20 gaps were separately compared with controls. Median ratios for center-side windows: 1.086, 0.977, 1.060 by bases 2/3/6; for Extremis-side windows: 1.183, 1.172, 1.173. They are variable with small anchor populations and are not stable inequalities. The median *first* midpoint radius ratios are especially noisy: 1.306, 1.730, 0.362, based on only 12/7/5 anchors. No family-level unconditional `r_min` conclusion is justified.

**Ordinary consecutive-prime gaps near `b^k`:** The median ratio of the local mean prime gap in `±max(300,0.02M)` to same-mod6 controls is **1.009, 0.997, 0.996** for powers 2/3/6. There is **no consistent trend in local ordinary prime-gap means** in this range. Individual bracketing gaps show substantial scatter, e.g. the pair of neighboring primes around `3^12=531441` differs by 74, but that does not imply a uniformly larger prime gap around powers of three. Midpoint parity matters for exact bracketing minima: an odd composite cannot sit at the midpoint of a twin-prime pair.

## Reproducibility and checks

- `5UP_PowerGap_Sanity_v1.py` builds an exact independent prime sieve, all P-A/P-A radii and high-prime consecutive gap metrics, 40 scale+mod6-matched controls per anchor, and local ordinary prime-gap measures.
- `anchors_comparison.csv`: 24 anchors, complete primary measurements and control benchmarks.
- `matched_controls.csv`: 960 control records, their full metrics and anchor membership.
- `controls_factor_adjusted.csv`: exact odd-prime factor adjustment and small-factor-matched controls.
- `local_midpoint_extremis_gap_comparison.csv`: first 20 / last 20 and quarter-window comparisons.
- `power_family_summary.csv` and `manifest.json`: aggregations and method.
- `refine.py`, `local_zones.py` reproduce the secondary comparisons.
- Cross-check: 18 power-target P-A first radii and both first witness prime-source ranks within the earlier `[96,1,000,000]` survey match all 18 previous records, zero mismatches.

**Research verdict:** *Powers of two* have wider **Goldbach PA-PA radius** gaps chiefly because their even-target mod-12 geometry has only one admissible high-prime radius residue instead of two. *Powers of three and six* share the critical odd prime factor 3 and look near-equivalent after size normalization. Comparing like-for-like even families and adjusting for additional odd prime divisors removes most of the observed special-power deviations. **Ordinary consecutive-prime gaps near the powers do not show the same stable pattern.**
