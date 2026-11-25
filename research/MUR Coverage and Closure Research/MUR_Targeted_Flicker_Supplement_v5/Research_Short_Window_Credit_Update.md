## 23 Short window credit and the remaining overlap loss

The incorporated-source and short-window constructions now have **28 new checked public theorems**, and the circle-position continuation in section 24 adds another **11**. The targeted supplement therefore contains **316 checked public theorems in 22 audited modules**. The new credit bounds retain full least-prime ownership, arbitrary cofactor rank, the original reciprocal clips, prime-self exceptions, and the earlier caps. They improve all four numerical comparison points, but their strict supply margins remain negative.

The new diagnostic isolates a concrete loss: one physical owner row has 3,096 proper credits from the selected sources, while the present conservative estimate gives zero because the same excluded cofactor is charged for several earlier prime divisors. The next count refinement should address that overlap directly.

### Incorporated sources keep the existing joint period

For an outer prime owner p, let D be the least common multiple of its prior primorial and 12. A reflected prime source ℓ with 5≤ℓ<p already divides that prior primorial. [IncorporatedCreditClock.lean](MURClosure/IncorporatedCreditClock.lean) proves that its actual proper credit is a residue window on **D itself**, with the exact reflected phase and proper square onset retained. There is no extra factor ℓ in the period.

Write Rℓ for the existing joint pattern filtered by the reflected source phase, a for the original lower cofactor, and n for the clipped length. The theorem gives the exact full-period and tail decomposition:

```math
|C_{p,\ell}|=\left\lfloor\frac nD\right\rfloor |R_\ell|
 + \operatorname{tail}(D,R_\ell,a,n\bmod D),
\qquad
0\le\operatorname{tail}\le |R_\ell|.
```

The coefficient is the cardinality of the actual filtered pattern. The tempting replacement |Rℓ|=|R|/(ℓ−1) is neither assumed nor proved here. For these incorporated sources, ℓ∣E forces the actual proper-credit row to be empty: ownership excludes ℓ from the cofactor, while p and ℓ are distinct primes. This source-specific conclusion does not justify discarding every target-dividing source in other regimes.

### Exact short windows without waiting for a primorial period

[ShortWindowCredit.lean](MURClosure/ShortWindowCredit.lean) begins with the actual cofactor collision carrier. For a source ℓ, define its raw proper-strike row and each ownership veto by

```math
R_{p,\ell}
=\{k\in\operatorname{collisionSlots}_{E,L,U,p}:
 \ell^2\le E-pk,\ \ell\mid E-pk\},
\qquad
V_{p,\ell,t}=\{k\in R_{p,\ell}:t\mid k\}.
```

Let T be the earlier prime generators t<p, omitting the self-veto t=ℓ exactly when ℓ∤E. For p≥5 and ℓ>0, the new set identity is

```math
C_{p,\ell}=R_{p,\ell}\setminus\bigcup_{t\in T}V_{p,\ell,t}.
```

The lower bound follows with natural subtraction, so negative differences are truncated at zero:

```math
L_{p,\ell}
=\left[|R_{p,\ell}|-\sum_{t\in T}|V_{p,\ell,t}|\right]_+
\le |C_{p,\ell}|.
```

For distinct prime p and ℓ and an active square clip, the raw row has period lcm(12,ℓ); a positive veto source t adds only the modulus needed for lcm(12,ℓ,t). The Lean equalities preserve the original start, the reciprocal upper limit, the square cutoff, and the exact partial-period count. They apply on either side of p, including incorporated ℓ<p. The diagonal and inactive square cases remain separate.

This addresses the previous zero-period obstruction: a short physical interval can have a nonzero exact raw count even when it contains no full prior-primorial period. The remaining subtraction can still be weak because individual veto sets overlap.

### Adding sources without double credit

[ShortCreditUnion.lean](MURClosure/ShortCreditUnion.lean) assigns each credited address to its **least selected** source. This means least in the chosen finite bank Q; it need not be the reflected endpoint's global least prime factor if that factor is absent from Q.

```math
F_\ell=C_{p,\ell}\setminus
 \bigcup_{\substack{t\in Q\\t<\ell}}C_{p,t},
\qquad
\left|\bigcup_{\ell\in Q}C_{p,\ell}\right|
 =\sum_{\ell\in Q}|F_\ell|.
```

The new proofs establish the disjoint partition and a conservative additive floor:

```math
U_p(Q)=
 \sum_{\ell\in Q}
 \left[
 L_{p,\ell}-
 \sum_{\substack{t\in Q\\t<\ell}}
 |R_{p,\ell}\cap R_{p,t}|
 \right]_+
\le
\left|\bigcup_{\ell\in Q}C_{p,\ell}\right|.
```

Each subtraction is truncated separately before summing. Actual credit intersections lie inside the raw intersections, making the latter valid ceilings on removed overlaps. This is why adding the lower estimates is sound despite multiple strikes.

The combined floor takes the maximum of four estimates on the same actual union: the previous later-source whole-period maximum, the incorporated-source whole-period maximum, the best individual short-source floor, and Uₚ(Q). The resulting row cap takes the minimum with the previous valid row cap. Thus the prior whole-period cap is preserved for the same Q. The exact-union cap from the preceding work can remain stronger.

The p<5 branch keeps the prior exact aligned-row treatment. The complete sum retains every nonresonant owner through the square cutoff and all cofactor ranks. Prime certification of Q is required when translating proper credit into reflected-composite rejections.

No monotonicity of this approximate floor under arbitrary enlargement of Q is asserted. Adding an earlier source can increase overlap deductions from later rows. The actual credit union is monotone, but that fact alone does not make this particular conservative formula monotone.

### The same selected stage and strict target receiver

The existing P(n+1) machinery selects the last source q at the square horizon H=M−1, with next prime r satisfying q²≤H<r². Let Bshort be the new cap on all earlier nonresonant owner losses. The retained final-source capacity is

```math
K_M=
\begin{cases}
0,&q\mid 2M,\\
\pi(\lfloor(M-1)/q\rfloor)-\pi(q-1),&q\nmid2M.
\end{cases}
```

The theorem `square_horizon_shortCredit_budget_winner` proves, for A>0, M≥26 and a prime-certified Q,

```math
B_{\mathrm{short}}+K_M
 <\pi(2M-3)-\pi(M)
\quad\Longrightarrow\quad
\exists a<M,\ a\in\operatorname{frameWinners}(A,2M).
```

This is an actual prescribed-target receiver with the physical address retained. The displayed strict inequality remains its quantitative hypothesis.

### Four finite comparisons

The diagnostic fixes Q={5,7,11,13,17,19,23,29,31} and reuses the preceding frozen owner ledger. Every cap in this table includes the guarded final-source capacity, equal to one at these points. Supply means π(2M−3)−π(M).

| M | Supply | Both whole-period caps | Combined short-window cap | Supply minus short cap |
|---:|---:|---:|---:|---:|
| 2,097,153 | 140,336 | 471,629 | 361,502 | −221,166 |
| 2,097,154 | 140,336 | 300,674 | 246,508 | −106,172 |
| 111,546,646 | 5,896,966 | 16,489,320 | 13,648,203 | −7,751,237 |
| 111,546,648 | 5,896,965 | 27,029,297 | 21,352,765 | −15,455,800 |

These are **finite arithmetic evaluations**, not Lean certificates for a new prefix or a uniform tail. All new caps bound the saved actual losses and preserve the previous caps. The earlier exact-union diagnostic used larger source banks and retains its positive margins; the present small-bank, cheaper estimates do not supersede that stronger evidence.

At M=2,097,153, the newly retained credits for p=17,19,101,1009 are respectively 9,512; 7,409; 323; and 4. The previous later-source whole-period maximum was zero in each row. Direct cofactor progression enumeration gives corresponding actual Q-union credits of 13,317; 11,330; 1,452; and 84. The difference measures conservatism of the new estimate.

At M=111,546,646 and p=1009, the full row has 5,160 joint-owned cofactors and 4,466 actual reflected rejections. The selected Q-union accounts for 3,096 proper credits, but all nine single-source floors vanish. For ℓ=5 alone:

| Quantity | Count |
|---|---:|
| Raw proper-strike cofactors | 3,651 |
| Sum of individual ownership veto counts | 4,243 |
| Exact owned proper credit | 1,298 |
| Present lower bound | 0 |

The summed vetoes exceed the raw set because the same cofactor can have several earlier prime divisors. A sharper upper bound on their union can recover this measured loss. Raw pair intersections also overestimate some overlaps between owned credit rows.

The diagnostic evaluates raw, veto and pair counts by CRT interval arithmetic and independently checks selected rows by direct progression enumeration, without a reflected-primality query. It preserves the earlier actual aligned counts as frozen inputs. The formal additive theorem already uses the correct physical raw intersections; the dedicated Lean equality turning two differently square-clipped raw rows into the diagnostic's single lcm CRT window is still a computation-interface obligation.

The executable, complete owner results, validation records and mathematical review are included in the [proof supplement](https://chatgpt.com/library?file_id=libfile_3c26f6b8bd048191bb2debeab2d3e7fb&account_id=personal), under `Verification/ShortWindowCreditDiagnostic` and `Verification/ShortCreditUnionReview.md`.

## 24 Integral position on the Cayley circle and closure dependencies

The integral idea now has a checked implementation on the project's native arithmetic radius. For fixed positive midpoint M and original natural radius ρ, [CayleyPhasePosition.lean](MURClosure/CayleyPhasePosition.lean) reuses `murRadiusTanPhiQ M ρ=ρ/M` and defines

```math
Z_M(\rho)=
\left(
 \frac{M^2-\rho^2}{M^2+\rho^2},
 \frac{2M\rho}{M^2+\rho^2}
\right),
\qquad
\theta_M(\rho)=2\arctan(\rho/M).
```

Here ρ denotes the circle radius coordinate, to keep it distinct from the next prime r in the promotion stage.

### The proved integral locates the exact arithmetic address

The new module proves that Z lies on the unit circle, that its sine and cosine agree with the lifted angle, and that the original radius is recovered exactly when M is retained:

```math
X^2+Y^2=1,\qquad
(\cos\theta_M(\rho),\sin\theta_M(\rho))=Z_M(\rho),
\qquad
M\,\frac{Y}{1+X}=\rho.
```

It also proves the oriented phase integral for the original natural endpoints ρ and σ:

```math
\int_\rho^\sigma\frac{2M}{M^2+x^2}\,dx
=\theta_M(\sigma)-\theta_M(\rho).
```

The zero-radius boundary fixes the integration constant. Consequently,

```math
\Theta_M(\rho)=\int_0^\rho\frac{2M}{M^2+x^2}\,dx
\quad\Longrightarrow\quad
(\cos\Theta_M(\rho),\sin\Theta_M(\rho))=Z_M(\rho).
```

This is the exact position theorem `nativeCayleyPosition_of_phase_integral`. Its proof uses the pinned Mathlib integral theorem, with no numerical integration. The [primary Mathlib documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Integrals/Basic.html) describes the corresponding arctangent integral; the saved receipt records the actual compiled dependency.

For 0≤ρ≤M, the angle lies in [0,π/2], and it is strictly increasing with ρ at fixed M. The chart is injective, giving the finite cardinal conservation theorem

```math
|Z_M(T)|=|T|
```

for every finite physical radius bank T. This is the precise way circle position can transport a coverage count. It does not establish that the surviving bank is nonempty.

The midpoint remains part of the address: Z₃(1)=Z₆(2), so normalization alone loses cross-frame scale. The upper prime rail uses g=M+ρ with 1≤ρ≤M−3; its lower reflection is M−ρ. The geometric boundary ρ=0 fixes the integral but is not thereby inserted into that strict rail. The endpoint ρ=M similarly remains outside the admissible Goldbach bank.

### How the Lagrangian suggestion fits

A phase primitive directly supplies the needed position and ordered angle. A stationary-action interpretation would additionally require a specified Lagrangian, admissible paths, and initial or boundary data. A circle constraint by itself leaves the angle unspecified. These are the distinctions in the standard [Lagrangian action formulation](https://www.damtp.cam.ac.uk/user/tong/dynamics/dynhtml/S2.html); the user's phrase is not treated as selecting one unique action.

For example, a free kinetic action with a multiplier can enforce X²+Y²=1. Its angular equations concern continuous motion and do not automatically supply the project's integer stepping law. No stationary-action theorem about prime placement has been introduced. The verified implementation is the exact phase integral above.

Native retained-donor transport changes both M and ρ to M+k and ρ+k. It preserves the lower endpoint M−ρ and advances the upper endpoint by 2k. The existing tangent-shift identity is

```math
\frac{\rho+k}{M+k}-\frac{\rho}{M}
=\frac{k(M-\rho)}{M(M+k)}.
```

It therefore needs its own moving-midpoint phase-transport theorem; the fixed-M integral does not make that transport a constant rotation. The source review records the candidate derivative and its guards as a proposed next lemma.

### Retrieved geometry that could produce a cardinal bound

The current [DualCayleyEndpointDecoder](https://drive.google.com/file/d/17wXxgR0XdVRhTz5oxm6drm05bo65mO32/view?usp=drivesdk) and [PtolemyPythagorasEnergyPincerAndMomentFloor](https://drive.google.com/file/d/1ZfBMELbut2t1hczfb-ecXi9sZUvaEl5O/view?usp=drivesdk) sources were retrieved and inspected. Their current dependency chains were not locally replayed. Their statements therefore retain **source-inspected** status; the new position module has its own independent compiled proof.

The Ptolemy source supplies the rational gap-energy expression

```math
C_M(x,z)=
\frac{4M^2(z-x)^2}{(M^2+x^2)(M^2+z^2)}
```

and the guarded insertion-drop identity

```math
C_M(x,z)-C_M(x,y)-C_M(y,z)
=
\frac{8M^2(y-x)(z-y)(M^2+xz)}
 {(M^2+x^2)(M^2+y^2)(M^2+z^2)}
\ge0
```

for M>0 and −M≤x≤y≤z≤M. A narrow adapter can identify C with the squared chord between the newly proved circle points. That adapter is still proposed.

Its `diminishing_capacity_cardinality_witness` assumes nonnegative bounded energies eⱼ, natural counts kⱼ and a supplied deficit inequality

```math
\delta\le\sum_j e_j\frac{k_j}{k_j+1},
\qquad 0\le e_j\le e_{\max}.
```

It concludes δ>0⇒Σkⱼ≥1 and, when emax≥0, δ≤emaxΣkⱼ. This provides a useful source-level energy-to-cardinality receiver. To apply it here, the gaps, sentinels, energies and counts must be defined on the actual clipped donor bank, and the positive deficit must be proved there.

The dual-decoder source likewise contains an exact bilateral loss ledger and a universal survival gate requiring a strict loss-versus-bank inequality. Those declarations do not make circle coordinates alone a producer of that inequality.

The freshly retrieved `CayleyPeanoPromotion.lean` is byte-identical to the compiled native baseline. Its occupancy receiver still requires the physical clipped bank, earlier-owner clearance at both endpoints, the next-square bound, and more occupied phases than the one or two obstruction bins. The exact integer reflection and Peano translation identities remain available.

The [Ptolemy harmonic report](https://docs.google.com/document/d/1GwXSpGBWfcpDwkH9XPrw7LtQpeQObi5U/edit) is research-source evidence. Its harmonic branch warning matters: on [0,M], taking the fourth power of the base circle point identifies the two endpoints. Base-chart injectivity must therefore not be promoted to unrestricted higher-harmonic injectivity. Modular use separately requires nonzero denominators; real positivity of M²+ρ² does not imply invertibility modulo every source prime.

### Next Lean lemmas toward the remaining closure

The following sequence targets the measured obstruction while retaining the geometric route as a possible quantitative producer. Names in this list are proposals, not existing checked declarations.

1. **`shortCreditRaw_inter_eq_residueWindow`.** Identify the physical raw pair intersection with its exact lcm(12,ℓ,t) window. Retain the maximum of the two square onsets, the original start and end, incompatible-phase emptiness, and the diagonal cases. This closes the diagnostic's specific pair-count interface gap.

2. **`shortVetoUnion_eq_firstVetoRows` and `card_shortVetoUnion_eq_sum`.** Assign each excluded cofactor to its least selected earlier veto source. Prove disjointness and exact conservation, then bound those disjoint rows or count a fixed small-wheel block exactly before bounding its remainder. This directly addresses the repeated charges visible at p=1009. An unqualified second-order inclusion–exclusion expression would give the wrong direction for an upper union bound; any truncated correction needs its proper one-sided proof.

3. **`shortCredit_refinedVeto_floor` and `ownedCredit_overlap_ceiling`.** Use the improved veto-union ceiling to raise the individual credit floors, and tighten overlap ceilings on owned credits when the raw intersections discard too much. Feed both into the already checked first-source union theorem. Keep the current valid floor as a fallback for each fixed bank.

4. **`nativeCayley_chord_sq` and an actual-bank gap ledger.** Prove the squared-chord formula on the same physical addresses. Replay or narrowly port the guarded insertion-energy identity, define ordered gaps with consistent sentinels, and prove a positive deficit or quantitative insertion count on the clipped MUR bank. A moving-midpoint phase integral can support retained-donor transport with its scale and quotient/remainder carry intact.

5. **A strict margin through bisection and promotion.** Establish the sign beyond the retained anchor, including owner activation, square onsets, primorial promotion, frame seams and partial waves. Retain the stronger exact-union construction when a cheaper approximation loses too much. Neither the four finite comparisons nor an existential sibling on another target supplies this uniform prescribed-target inequality.

6. **The final Peano and FTDM map and capstone audit.** Carry the resulting native winner through the exact raster/RSC coordinate map, retaining M, ρ, endpoint bounds, ownership, proper-source guards, quotient/remainder, and the !0 anchor. Then audit the recovered final declaration. A count-preserving circle encoding is one component of this dependency chain; it does not itself prove FTDM demodulator success.

### Verification ledger and preserved obligations

| New module | Checked public theorems | Scope |
|---|---:|---|
| [IncorporatedCreditClock.lean](MURClosure/IncorporatedCreditClock.lean) | 7 | Same-period incorporated credits, reflected phase, exact tail and resonance emptiness |
| [ShortWindowCredit.lean](MURClosure/ShortWindowCredit.lean) | 9 | Exact raw-minus-veto identity and small-period individual counts |
| [ShortCreditUnion.lean](MURClosure/ShortCreditUnion.lean) | 12 | Disjoint first-source partition, conservative additive floor, preserved caps and selected-stage receiver |
| [CayleyPhasePosition.lean](MURClosure/CayleyPhasePosition.lean) | 11 | Unit-circle position, radius recovery, injectivity, finite cardinal conservation, angle branch and exact integral |
| This continuation | 39 | Added to the preserved 277 checked public theorems |

All 39 new public theorems passed warnings-as-errors compilation, complete public axiom audits and independent `leanchecker` replay. The reported foundations are only `propext`, `Classical.choice` and `Quot.sound`. The new sources contain no proof placeholders, added axioms or resource overrides; the native baseline was preserved.

The compiled prefix remains E≤4,194,304. The newer E≤223,093,290 claim remains source-inspected, because its full current dependency frontier has not been replayed locally. The historical `full_MUR_success` body remains unavailable, and its previously reported `sorryAx` dependency has not been independently cleared. Clean new adapter proofs do not change that historical audit status.

The [updated supplement](https://chatgpt.com/library?file_id=libfile_3c26f6b8bd048191bb2debeab2d3e7fb&account_id=personal) includes the complete proof sources, the new diagnostic and reviews, the source-only geometry snapshots, and all earlier evidence. The [verification receipt](https://chatgpt.com/library?file_id=libfile_2eb293a1c4ac8191848c551867f354d0&account_id=personal) separates checked lemmas, conditional receivers, finite calculations and unreplayed source claims. The remaining mathematical frontier is a uniform positive margin on the actual physical bank.

