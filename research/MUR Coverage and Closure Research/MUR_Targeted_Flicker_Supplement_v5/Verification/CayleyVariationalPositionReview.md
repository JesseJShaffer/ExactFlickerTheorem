# Cayley position, phase integrals, and the remaining counting bridge

## Result and verification status

The integral suggestion has a direct implementation on the existing arithmetic address. For a fixed natural midpoint `M > 0` and the original natural radius `r`, the new `MURClosure.CayleyPhasePosition` module proves that integrating the exact angular derivative reconstructs the rational Cayley point. It also proves that the encoding is injective and preserves the cardinality of every finite radius bank. No new addresses, primality hypotheses, or survival assertions are introduced.

There are **11 public theorems** in the new module. Compilation with `warningAsError=true`, the complete public-declaration axiom audit, and independent `leanchecker` replay all finished with exit code zero. The only axioms reported are `propext`, `Classical.choice`, and `Quot.sound`. The source hash and full declaration inventory are in `CayleyPhasePositionVerification.json`; the source hash is `19807da0fc3f4f91bdc08124ed4ca9f043ab2e54baddcacf6f6af9c7a04dae3d`. Native sources were unchanged.

The current Drive snapshots of `DualCayleyEndpointDecoder.lean` and `PtolemyPythagorasEnergyPincerAndMomentFloor.lean` were inspected but were **not locally compiled or replayed**. Their theorem statements are useful source evidence, with that qualification. The newly retrieved `CayleyPeanoPromotion.lean` is byte-identical to the previously compiled native baseline. `REPORT_Ptolemy_Harmonic_Shadow_v2.md` is a research report, explicitly reporting no Lean build; its finite experimental claims were not rerun in this task. Exact source URLs, hashes, and statuses are recorded in `CayleyPhasePositionSources.json` and `native_reference/cayley_update/source_manifest.json`.

## 1. The exact position theorem

The native definition `murRadiusTanPhiQ M r` is the rational number `r/M`. The new phase uses that definition directly, then casts it into the real numbers:

\[
\theta_M(r)=2\arctan(r/M),\qquad
Z_M(r)=\left(\frac{M^2-r^2}{M^2+r^2},\frac{2Mr}{M^2+r^2}\right).
\]

The new proofs establish

\[
\|Z_M(r)\|^2=1,
\quad (\cos\theta_M(r),\sin\theta_M(r))=Z_M(r),
\quad M\frac{Z_M(r)_2}{1+Z_M(r)_1}=r.
\]

The last identity is an address-recovery theorem. It explains both why the chart is injective at fixed positive `M` and why the midpoint must remain part of the representation: `(M,r)=(3,1)` and `(6,2)` have the same normalized slope and unit-circle point. The chart alone does not recover scale across different frames.

For natural endpoints `r,s`, the compiled oriented integral theorem is

\[
\int_r^s\frac{2M}{M^2+x^2}\,dx
 =\theta_M(s)-\theta_M(r).
\]

The zero-radius boundary fixes the phase constant. Thus, if

\[
\Theta=\int_0^r\frac{2M}{M^2+x^2}\,dx,
\]

then `(cos Θ, sin Θ) = Z_M(r)`. This is `nativeCayleyPosition_of_phase_integral`, a position claim with an explicit initial boundary. The integral identity itself also covers Lean's `M=0` division conventions; all geometric unit-circle, recovery, and injectivity statements require `0 < M`.

For `r ≤ M`, the module proves `0 ≤ θ_M(r) ≤ π/2`, and the phase is strictly increasing in `r` at fixed positive `M`. Therefore the physical nonnegative radial interval has a specified quarter-arc lift. Radius zero is a coordinate boundary; using it to integrate does not add it to a strict upper-prime bank. Likewise `r=M` is a geometric endpoint whose reflected lower endpoint is zero, not an admitted Goldbach donor. The actual upper-bank interval must still be respected: a prime `g ∈ [M+1,2M−3]` has `r=g−M ∈ [1,M−3]` when that interval is nonempty.

The integral proof uses Mathlib's `integral_div_sq_add_sq` and interval-integral scalar multiplication. These are actual pinned-library dependencies, rather than an approximate numerical integration. [Mathlib integral documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Integrals/Basic.html) and [arctangent derivative documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Trigonometric/ArctanDeriv.html) describe the relevant primary library facts. Reproduction uses the local pinned Mathlib commit recorded in the source ledger.

## 2. What a Lagrangian integral could additionally mean

The phrase does not select a unique mathematical construction. The phase primitive above is the interpretation implemented here because it already locates the native arithmetic address without requiring a dynamical model.

A stationary-action formulation is a different, possible extension. For example, one could specify

\[
\mathcal S[x,y,\lambda]
 =\int_{t_0}^{t_1}\left(\tfrac12(\dot x^2+\dot y^2)
 +\tfrac12\lambda(x^2+y^2-1)\right)dt.
\]

Variation in the multiplier supplies the circle constraint. The remaining Euler–Lagrange equations require the action, admissible paths, and boundary or initial data to be specified. In angular coordinates the free kinetic Lagrangian is `θ̇²/2`; its stationary motions have constant angular velocity. This does not supply the native integer stepping law. With a fixed midpoint and a varying radius coordinate, the induced kinetic term would be `2M² ṙ²/(M²+r²)²`, a derived continuous-coordinate model that has not been added as a claim about prime placement.

The distinction follows the standard action and constrained-variation setup in [David Tong's Cambridge classical dynamics notes, section 2](https://www.damtp.cam.ac.uk/user/tong/dynamics/dynhtml/S2.html). No stationary-action theorem was introduced into the Lean package. A constraint saying a point lies on a circle does not determine its angle; an action value without suitable data does not select an arithmetic address.

For arbitrary circle paths, the angle is periodic and a continuous lift needs an initial value and winding information. Mathlib's [CircleMap documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Complex/CircleMap.html) provides the primary definitions and periodicity facts. The new module avoids that ambiguity by explicitly choosing `2*arctan(r/M)` and proving the relevant quarter-arc bound.

## 3. What the actual native sources already provide

| Source and declaration | Actual content and guards | Local status |
|---|---|---|
| `MURWaveSymmetricSumRules.murRadiusTanPhiQ` | Exact rational `r/M`, reused directly in the new phase definition. | Previously compiled native dependency; new adapter replayed. |
| `CayleyTrianglesPyelotomy.cayley_retained_source_tangent_and_mod12_radius_classes` | For `M>0`, `r≤M`, and the stated odd/mod-3 endpoint guards, proves retained-source determinant and rational tangent displacement, together with four mod-12 family routing rules. | Previously compiled baseline, inspected unchanged. |
| `MURWaveSymmetricSumRules.source_retained_wave_transport_and_upper_qr_carry` | Retained-donor transport `(M,r) ↦ (M+k,r+k)`, unchanged lower endpoint, upper increment `2k`, and exact quotient/remainder carry. | Previously compiled baseline, inspected unchanged. |
| `PeanoOffset.cayley_peano_translation` | Composition of integer reflections produces exact translation. | Previously compiled baseline. |
| `CayleyPeanoPromotion.final_copy_of_occupancy` | Requires a physical clipped bank, both earlier-owner clear predicates, next-square endpoint cap, and more occupied phases than the one or two obstruction bins; concludes a native frame winner. | Previously compiled baseline; fresh source byte-identical. |
| `DualCayleyEndpointDecoder.cayley_circle_constant_power` | Exact integer points on a circle centered at `(M,M)` of radius squared `M²+r²`, with two interior points having signed power `−M²`. This varying circle is distinct from the normalized fixed unit-circle chart. | Current source only. |
| `DualCayleyEndpointDecoder.cayley_rational_slope_and_sector_lock` | For `0<r<M`, exact relations among `r/M`, `r/(M+r)`, and `r/(M−r)` and a quotient-indexed sector interval. | Current source only. |
| `DualCayleyEndpointDecoder.cayley_reduced_denominators_recover_endpoints` | For `r<M`, reduced denominators recover `(M±r)/gcd(M,r)`; full endpoints follow under coprimality. | Current source only. |
| `PtolemyPythagorasEnergyPincerAndMomentFloor.cm_ptolemy_insertion_drop_eq_and_nonneg` | Exact rational insertion-energy drop, nonnegative for `M>0` and `−M≤x≤y≤z≤M`. | Current source only. |
| `PtolemyPythagorasEnergyPincerAndMomentFloor.diminishing_capacity_cardinality_witness` | From nonnegative bounded energies and a supplied drop inequality, a strictly positive deficit forces at least one counted insertion and gives a quantitative cardinality bound. | Current source only; no unconditional deficit producer in this declaration. |

The actual retained-source tangent shift is

\[
\frac{r+k}{M+k}-\frac rM
 =\frac{k(M-r)}{M(M+k)}.
\]

It preserves the lower physical endpoint `M−r` while changing both the midpoint and upper endpoint. It is not a constant angular rotation. A useful further phase-transport lemma would integrate

\[
\frac d{dt}\left[2\arctan\frac{r+t}{M+t}\right]
 =\frac{2(M-r)}{(M+t)^2+(r+t)^2},
\]

under positive-denominator and endpoint conditions. This displayed derivative is an explicit next proof proposal; it is not among the 11 new theorems.

## 4. The concrete energy-to-cardinality bridge

The current Ptolemy source defines

\[
C_M(r,s)=\frac{4M^2(s-r)^2}{(M^2+r^2)(M^2+s^2)}.
\]

This is the algebraic expression for the squared chord between the new chart's points. A narrow next adapter can prove that identification from `nativeCayleyPosition`, allowing the current rational energy identity to be used on exactly the same addresses. Its source-level insertion identity is

\[
C_M(x,z)-C_M(x,y)-C_M(y,z)
 =\frac{8M^2(y-x)(z-y)(M^2+xz)}
 {(M^2+x^2)(M^2+y^2)(M^2+z^2)}\ge0
\]

on the guarded signed semicircle. The associated cardinality declaration assumes

\[
0\le e_j\le e_{\max},\qquad
\delta\le\sum_j e_j\frac{k_j}{k_j+1},\qquad k_j\in\mathbb N.
\]

It then yields `δ>0 → Σ k_j ≥1` and, when `e_max≥0`, `δ≤e_max Σ k_j`. The necessary next link is to define these gaps, their sentinels, and the counts `k_j` on the actual clipped native bank, and prove the required positive deficit there. The theorem does not itself generate that deficit for every target.

The current dual-decoder closure interface is similarly explicit. Its bilateral radius ledger proves

\[
|G|+|H_{up}|+|H_{lo}|=|S|+|H_{up}\cap H_{lo}|,
\]

and derives a witness if the loss sum is strictly smaller than the right-hand side. Its `BilateralRadiusMaskSurvivalGate` universally quantifies precisely such a strict inequality above the factorial-square anchor. The circle-coordinate theorems do not discharge that quantified premise.

## 5. Conditions that must survive the connection

The new identity `card_image_nativeCayleyPosition` means that a finite physical bank has exactly as many encoded points as original radii. This is the appropriate count transport. Arc length, continuum coverage, or stationary action is not a replacement for that finite cardinality.

The next construction should retain the original midpoint, integer radius, endpoint interval, parity/mod-12 and RSC/FTDM routing, source identity, proper-square onset, prime-self exception, and least-prime-factor ownership. Modular use also needs a separate denominator check: `M²+r²>0` over the reals does not imply it is invertible modulo every source prime. The current source's `ptolemy_modular_gaussian_poles_and_inert_denom` proves the relevant denominator is nonzero at guarded endpoint strikes for odd prime `q` with `q∤M`, and everywhere in `r` for `q≡3 mod4`; those source-level guards must be kept.

Higher harmonic powers require an additional validated lift/arc-span guard. The retrieved report gives the exact obstruction: on `[0,M]`, the fourth power of the chart maps both endpoints to `1`, so an unguarded injectivity or refinement assertion fails. The new module proves injectivity only for the base chart at fixed positive midpoint. It does not promote that property to arbitrary harmonic powers.

A useful next sequence is therefore: prove squared-chord identification; replay or narrowly port the current rational insertion identity; construct an ordered gap ledger for the actual physical bank with shared sentinels; prove a quantitative deficit or insertion-count bound on that ledger; and feed the resulting integer bound into the already verified owner/last-source margin receiver. The integral now supplies a verified position and order coordinate for this sequence. The uniform physical-bank inequality remains a separate obligation, with no assertion here that it has been proved.

## Reproducibility and source receipts

The new proof source is `MURClosure/CayleyPhasePosition.lean`. The narrow runner is `Verification/CayleyPhasePositionVerify.py`; its receipt, audit source, and compile/axiom/kernel logs share the `CayleyPhasePosition` prefix. `CayleyPhasePositionSources.json` records native, current-source-only, and primary external references separately.

The current-source snapshot directory contains only inspected source copies plus a manifest. The readable-text report was saved with a trailing newline, so its local serialized size is one byte larger than the provider's metadata size; its saved-content hash is recorded without claiming raw-byte identity. The three downloaded Lean files match their provider-reported byte sizes. No source snapshot's status is promoted to kernel verification merely because a related earlier module compiled.
