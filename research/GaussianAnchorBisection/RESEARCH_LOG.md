# Gaussian anchor bisection, 2026-11-29

The test uses the centered quotient and remainder and the divisibility pulse from Update #07. The finite lattice checks use integer arithmetic. The separate analytic control uses the project's rational-source signed Gamma product at prefix 6 and mpmath 1.3.0 at 65 decimal digits.

## Folding a period

Take a nonzero Gaussian integer W and use V = (1+i)W as the period. Reduction from the V-tile to the W-tile has two lifts per residue, represented by x and x+W. Each reduction retains its quotient to recover the physical address. The shift W has order two modulo V, so every additive character has multiplier +1 or −1 under the shift. Only the latter modes cancel within each pair. Equal-phase modes may still cancel between pairs. If a clip breaks a pair, the remaining single address still contributes.

Tested periods of norm 50, 100, and 450. Every pair matched its exact phase prediction for every character. In the norm-50 tile, the checkerboard character summed to zero on the entire tile and to +5 on the 13 slots of norm at most 4.

## Reflecting the arms

For lattice center A, both A−r and A+r can be struck by d precisely at residues r congruent to A modulo d when d divides 2A. When d does not divide 2A the two strike classes are disjoint. This statement applies to prime powers as well as primes. A clipped carrier still needs to contain a representative of the requested class. At A = 1+2i the complete norm-50 tile gave 10 bilateral strikes for 1+2i and zero for 2+i. Zero and prime self-hits use the physical divisibility convention.

## Gamma control

At vertical offsets ±3i/4, the two evaluations of the signed prefix product at real center Gamma(4) were conjugates. At center Gamma(1+i), the absolute difference between the lower value and the conjugate of the upper value was about 0.312049275063. Reflecting both the center and the offset restored conjugacy to within 1e−55. This control evaluates the one-dimensional meromorphic product on complex arguments. A Gaussian-lattice analytic product would require its own divisor and symmetry laws.

## Reproduction

Run the following from the ExactFlickerTheorem directory. A successful comparison exits with status zero.

```bash
set -o pipefail
~/VirtualFiles/venv/bin/python3 -B research/GaussianAnchorBisection/check_bisection.py | cmp - research/GaussianAnchorBisection/bisection_receipt.json
```
