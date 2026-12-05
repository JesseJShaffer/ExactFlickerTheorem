# Run 34 and 34.5. Reproduction manifest

Compact-support Weil positivity on the #085 disk. This Tier (C) research directory contains the producer, its signed spectral receipt and the findings. The paper identities for Lean promotion, finite computations and open analytic conditions are labeled in the findings.

## Integrity

| File | Bytes | SHA-256 |
|---|---:|---|
| probe_r34_smooth_inverse_flicker_weil_positivity.py | 192963 | 95a732c4ef98f25d405a742ded0c8e243af83833832e12212631d581e854de6f |
| findings_r34_smooth_inverse_flicker_weil_positivity.md | 49688 | 391c0c13df5c7c76f0d8665630cbb1bdf79b6ff12cd0152e36aca21e2c42e3cc |
| receipt_r34_smooth_inverse_flicker_weil_positivity.json | 2288374 | fe5b9e6efd50766286ecb565d2e00b772be82ddd37e8f9c7296bf13f3bfa9be1 |
| MANIFEST_R34.md | 3568 | 5de3194091acc3a82c602c13f505088a215b4d1f0ac667a280a31116acc2df6d |

The first three rows hash the complete files. The manifest row hashes its complete text with only its own 64 digest characters replaced by zeros. The verifier also prints the ordinary SHA-256 of all four final byte streams. The raw manifest digest can be checked against the detached value in the completion message.

## Replay

From this directory run the producer twice in fresh interpreters.

```sh
env OPENBLAS_NUM_THREADS=1 /home/nothideokuze/VirtualFiles/venv/bin/python3 -B probe_r34_smooth_inverse_flicker_weil_positivity.py
env OPENBLAS_NUM_THREADS=1 /home/nothideokuze/VirtualFiles/venv/bin/python3 -B probe_r34_smooth_inverse_flicker_weil_positivity.py
/home/nothideokuze/VirtualFiles/venv/bin/python3 -B probe_r34_smooth_inverse_flicker_weil_positivity.py --verify-manifest
/home/nothideokuze/VirtualFiles/venv/bin/python3 -B ../../Tracking/Build_Audits/audit_nff_research_lab.py . --mode eft --json
```

The two sealed runs used 18.44 s and 19.05 s. Wall time is excluded from the numeric receipt and findings. Both files matched byte-for-byte. The directory EFT audit passed with zero violations.

Prospective SHA-256 `6c221e607ce5ca1f7c7b0815cec541c89fc7cd0c94c203a5a5bb27ef3b32241d`. Canonical results SHA-256 `730b546584cc0d079216fbb4b8bf85e4752836a9be2d64ea7a3e98abb4ed6211`.

## Input and formula audit

The producer checks exactly seven Lean source pins. It seals the physical-address numerator arrays, native amplitude selections, source/cofactor census, knot charts, clipped tiles and producer identity before any target Gram evaluation or archived receipt read. It then checks the nine archived receipt hashes from Run 16B and Runs 25–32, and independently sums the sealed arithmetic. No earlier numerical operator is imported.

The receipt includes full square and cubic placements, exact rational knot transforms, dyadic shift enclosures, integer spectral certificates, both DC splits, every requested dimension, signed square-dilation replay, weighted Abel recompositions and the map of the equatorial Rayleigh forms. Every X has the four comparison anchors and its own growing lcm anchor.

For a separate physical horizon use the stdout-only option `--check-width X` with OPENBLAS_NUM_THREADS=1. For an exact first-owner count and binomial moments on a large clip, use `--owner-set A B W d primes degree [exact_depth]`. Supply the distinct prime factors of W as a comma-separated list, or a dash for W=1. Both options leave the sealed artifacts in place.

Rebuilding this manifest using the published timings is deterministic.

```sh
/home/nothideokuze/VirtualFiles/venv/bin/python3 -B probe_r34_smooth_inverse_flicker_weil_positivity.py --write-manifest 18.44 19.05
```
