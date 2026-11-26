# Exact Cayley chord energy and physical-bank refinement

## What has been proved

`MURClosure.CayleyChordEnergy` imports the verified `CayleyPhasePosition` module and narrow Mathlib Euclidean-space and finite-set sorting dependencies. It independently proves the chord and insertion identities. It does not import the unreplayed current Ptolemy/dual-decoder module chains.

For the original natural midpoint `M > 0`, the module puts the two coordinates of `nativeCayleyPosition M r` into `EuclideanSpace ℝ (Fin 2)`. This explicit Euclidean representation matters: the default norm on the ordinary product `ℝ × ℝ` is not the Euclidean norm. The theorem `nativeCayleyEuclideanPoint_dist_sq` identifies the squared Euclidean distance with the sum of squared coordinate differences, then `nativeCayleyChordSq_eq` proves

\[
\operatorname{dist}(Z_M(s),Z_M(r))^2
 = C_M(r,s)
 =\frac{4M^2(s-r)^2}{(M^2+r^2)(M^2+s^2)}.
\]

`nativeCayleyChordSq_eq_rat` identifies the real geometric value with the cast of `cayleyChordEnergyQ`, so the energy is also an exact rational calculation on the original integer addresses.

The independently proved rational insertion identity is

\[
C_M(x,z)-C_M(x,y)-C_M(y,z)
 =\frac{8M^2(y-x)(z-y)(M^2+xz)}
 {(M^2+x^2)(M^2+y^2)(M^2+z^2)}.
\]

This equality requires `M > 0` and permits arbitrary rational `x,y,z`. The rational nonnegativity theorem keeps the full source guard `−M ≤ x ≤ y ≤ z ≤ M`. For natural radii the cross factor `M²+xz` is strictly positive, so ordered insertion has nonnegative drop whenever `x≤y≤z`, and strictly positive drop whenever `x<y<z`; no extra upper bound is needed for those algebraic natural-radius statements. The physical-bank receiver separately retains `hi≤M`.

## Ordered refinement, with sentinels outside the count

`nativeCayleyPathEnergy M lo hi rs` sums squared chord energies along the list of radii, starting at the boundary sentinel `lo` and ending at `hi`. The empty interior list has the single boundary chord. `nativeCayleyBankEnergy M lo hi T` applies that definition to the sorted finite set `T`. Repeated list entries have zero intervening chord, while a finite set already has no duplicate entries.

`nativeCayleyPathEnergy_antitone_sublist` proves that an ordered fine list has energy no greater than an ordered sublist with the same boundaries. Its assumptions are explicit: the coarse list is a sublist of the fine list, the fine list is pairwise nondecreasing, and its radii lie between `lo` and `hi`. The proof removes one inserted point at a time using the verified insertion inequality.

`nativeCayleyBankEnergy_antitone` transports this result to finite-set inclusion. Writing `E(T)` for the sorted-bank energy with fixed midpoint and sentinels,

\[
A\subseteq B\subseteq[lo,hi]
\quad\Longrightarrow\quad E(B)\le E(A).
\]

The orientation is essential: adding ordered points refines a chord into smaller squared chords and decreases or preserves this energy.

## The exact conditional physical-carrier receiver

The module proves `nativeCayleyBankEnergy_deficit_witness` under all of the following assumptions:

- `0 < M` and `hi ≤ M`;
- `A` and `C` are specified finite sets of original natural radii;
- every member of `A` is strictly interior: `lo < r < hi`;
- every member of `C` lies in the same closed interval: `lo ≤ r ≤ hi`;
- the supplied energy comparison is `E(A) < E(C)`.

The conclusion is an actual radius `r ∈ A \ C`, still strictly between the sentinels, with `r≤M`, whose Euclidean circle point is outside the image of `C`. The proof uses energy antitonicity to rule out `A⊆C`, then uses the fixed-midpoint chart's injectivity to prevent a different catalog radius from producing the same point.

`nativeCayleyBankEnergy_deficit_card` concludes

\[
1\le |A\setminus C|,
\qquad |Z_M(A\setminus C)|=|A\setminus C|.
\]

The sentinels are not inserted into `A` or counted as surviving addresses. The receiver does not assert a positive energy comparison. It also does not label an arbitrary uncatalogued radius prime: a later application must identify `A` with its actual admissible native bank and `C` with the relevant obstruction catalog, then supply the independently established catalog/ownership and strict-comparison facts. No Goldbach or universal MUR closure theorem is asserted here.

## Relationship to current source evidence

The exact rational formula and signed-semicircle insertion identity match the inspected current source `PtolemyPythagorasEnergyPincerAndMomentFloor.lean`, particularly `cmPtolemyGapEnergy` and `cm_ptolemy_insertion_drop_eq_and_nonneg`. That current full module remains source-only in this workspace. The narrow identity, nonnegativity, Euclidean interpretation, and ordered finite-bank refinement are now locally verified by this new module.

The wider current source's cardinality witness still assumes its quantitative drop bound; the current dual-decoder survival gate still assumes the relevant strict inequality. Neither wider status is upgraded by this local proof. Higher harmonic powers, stationary-action dynamics, cross-frame scale recovery without retaining `M`, modular denominator inversions, and an all-target positive deficit are outside this module's claims.

## Verification evidence

The complete public-declaration inventory, source hash, strict compilation result, axiom sets, and independent replay result are in `Verification/CayleyChordEnergyVerification.json`. The runner is `CayleyChordEnergyVerify.py`; the audit source and compile/axiom/kernel logs share the `CayleyChordEnergy` prefix. `CayleyChordEnergySources.json` records the unchanged prior module, the current source-only provenance, and the exact dependency hashes.

All prior proof files and native/source snapshots remain unchanged. This work adds the new module and its dedicated verification/evidence files only.
