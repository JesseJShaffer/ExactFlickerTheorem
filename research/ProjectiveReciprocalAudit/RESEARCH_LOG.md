# Projective reciprocal and pole tests, November 29, 2026

## Circle

The kernel's `ProjRat` stores integer representatives. Its `Equiv` predicate compares two projective points by cross multiplication. For example, `[2:0]` and `[1:0]` represent the same infinity. Reciprocal swaps the coordinates, so zero and infinity exchange and two reciprocals restore the original representative. The Cayley map sends zero, infinity, +1, and −1 to +1, −1, +i, and −i, respectively.

The local real coordinate near infinity is t = q/p. In this chart the map is

\[
C(t)=\left(\frac{t^2-1}{1+t^2},\frac{2t}{1+t^2}\right).
\]

The Lean checks cover agreement with the finite chart on the overlap, smoothness at every finite differentiability order, and the value (−1,0) at t = 0. The rational kernel supplies rational points on the circle. Real projective coordinates supply the full real circle. In Lean's ordinary complex field, division by zero has its totalized value zero, and the separate `bangZeroCircleSwitch` also sends zero to zero.

## Sphere and Möbius maps

For homogeneous complex coordinates [p:q], the audit uses D = |q|² + |p|² and sphere coordinates

\[
(X,Y,Z)=\frac{1}{D}\left(|q|^2-|p|^2,\;2\Re(p\bar q),\;2\Im(p\bar q)\right).
\]

This orientation restricts to the kernel's circle on real inputs. Zero maps to (1,0,0) and infinity to (−1,0,0). The inverse chart away from infinity is [Y+iZ:1+X]. The Lean checks include the sphere equation, the inverse-chart polynomial identities for arbitrary real sphere coordinates, and the exceptional point. Gaussian integer representatives give the points over the Gaussian rationals. All complex representatives give the Riemann sphere.

For a matrix with rows (a,b) and (c,d), the action computes [ap+bq:cp+dq]. The Lean check proves that nonzero determinant preserves pair validity over any integral domain. In particular, the finite pole of (z+i)/(z−i) at z = i maps to [2i:0], and infinity maps to [1:1]. The singular matrix with both rows (1,1) sends [−1:1] to [0:0]. The Python test classifies the pole before evaluating an affine quotient.

## Runs

| Check | Result |
|---|---:|
| Integer representatives with both entries in [−32,32], excluding [0:0] | 4,224 |
| Representatives with finite affine coordinate / representatives of infinity | 4,160 / 64 |
| Gaussian representatives with all four integer components in [−2,2], excluding [0:0] | 624 |
| Distinct sphere images / scaling checks | 102 / 1,872 |
| Matrices with entries in {0,1,−1,i,−i} | 625 |
| Nonsingular matrices passing the pole test / singular matrices with explicit kernel witness | 480 / 145 |
| Point–matrix round trips over five maps / finite-pole hits among those trials | 3,120 / 72 |

Python used integers and exact rational arithmetic. Two fresh processes emitted identical receipts. The four imported project modules listed below were separately replayed with `leanchecker -v`. The project pin is Lean 4.36.0 and the installed project artifacts identify Lean 4.36.0-rc1. The Lean checks used the compiler matching those artifacts.

## Reproduce

Run from the ExactFlickerTheorem directory.

```bash
set -o pipefail
python3 -B research/ProjectiveReciprocalAudit/check_projective.py | cmp - research/ProjectiveReciprocalAudit/receipt.json
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0-rc1
lake env lean -DwarningAsError=true --stdin < research/ProjectiveReciprocalAudit/checks.lean.in
for module in Goldbach.Research.PairedContinuation.ProjRatCayleyEscapeBridge RiemannHypothesis.Research.ProjRatHemisphereBridge RiemannHypothesis.Research.ProjectiveCircleLemniscateAndCatalanBridge Operations.ReciprocityRules.ComplexReciprocalRules
do
  lake env leanchecker -v "$module" || exit 1
done
```
