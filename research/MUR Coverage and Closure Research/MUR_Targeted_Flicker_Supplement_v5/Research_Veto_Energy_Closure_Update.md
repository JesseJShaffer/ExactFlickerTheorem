## 25 Disjoint veto ownership and grouped credit

This continuation adds **58 checked public theorems**, bringing the targeted supplement to **374 across 28 audited modules**. The disjoint veto ledger, exact pair and grouped clocks, improved promotion budget, Cayley chord energy and native energy-to-winner connection are now proved. The grouped estimate recovers previously discarded credit and improves all four finite comparisons. Its remaining negative margins require a stronger quantitative producer.

### Each excluded cofactor has one veto owner

For an outer owner p≥5 and positive reflected source ℓ, write R for the original raw proper-strike row and T for its actual earlier-veto source set. For t∈T, let Vt={k∈R:t∣k}. The new first-veto row is

```math
F_t=V_t\setminus\bigcup_{\substack{u\in T\\u<t}}V_u.
```

[VetoOwnerLedger.lean](MURClosure/VetoOwnerLedger.lean) proves that the rows are disjoint, their union is exactly the physical veto union, and

```math
|C_{p,\ell}|+\sum_{t\in T}|F_t|=|R|.
```

Every excluded address is charged once even when its cofactor has several earlier prime divisors. This is least-selected-veto ownership, not a replacement for the project's Exact Species classification.

### Jointly clearing a block strengthens the previous floor

Choose a finite block B. The construction automatically uses T∩B, so an irrelevant or nonprime member of B cannot introduce a spurious exclusion. Define

```math
G_{p,\ell,B}=R\setminus\bigcup_{t\in T\cap B}V_t,
\qquad
H_t=\{k\in G_{p,\ell,B}:t\mid k\}.
```

The exact owned-credit identity becomes

```math
C_{p,\ell}
=
G_{p,\ell,B}\setminus\bigcup_{t\in T\setminus B}H_t.
```

The new conservative floor is therefore

```math
L_{p,\ell,B}
=
\left[
|G_{p,\ell,B}|-\sum_{t\in T\setminus B}|H_t|
\right]_+.
```

The Lean proof establishes both directions needed for a useful refinement:

```math
L_{p,\ell}\le L_{p,\ell,B}\le |C_{p,\ell}|.
```

The first inequality proves that grouping cannot weaken the preceding one-veto-at-a-time estimate. It uses the exact cardinality removed by the block, plus the fact that each remaining veto is now restricted to surviving positions. Natural subtraction is handled as truncated subtraction throughout.

The endpoint cases are exact: an empty B gives the old floor, while B=T gives the actual single-source owned-credit count. Full-block exactness applies to that individual row; the subsequent sum over reflected sources can still lose credit through conservative higher-overlap deductions.

### The clock identities now cover every count in the grouped formula

[ShortCreditPairClock.lean](MURClosure/ShortCreditPairClock.lean) closes the preceding raw-pair interface obligation. The intersection of two raw source rows is one exact residue window, with period

```math
D=\operatorname{lcm}(\operatorname{lcm}(12,\ell),t)
```

and physical length

```math
n=
\min\!\left(
\lfloor U/p\rfloor,
\lfloor(E-\ell^2)/p\rfloor,
\lfloor(E-t^2)/p\rfloor
\right)+1-\operatorname{lowerCofactor}(L,p).
```

The length uses natural truncation. Both proper square onsets and the original start remain intact. For t≤ℓ, the larger source's square supplies the common clip. The pair-window identity requires prime p, ℓ and t, with p distinct from both reflected sources and both square onsets active; ℓ and t may coincide. The module also proves inactive-square emptiness, the nonresonant outer-diagonal empty case, and the product period 12ℓt for distinct reflected primes at least five.

[GroupedVetoClock.lean](MURClosure/GroupedVetoClock.lean) proves that jointly avoiding the selected veto primes is equivalent to coprimality with

```math
W_B=\prod_{u\in T\cap B}u.
```

The grouped raw period is lcm(lcm(12,ℓ),WB); a remaining veto adds its zero-residue modulus through another lcm. The exact count retains the whole-period term and original-phase tail:

```math
|\operatorname{window}(D,P,a,n)|
=
\lfloor n/D\rfloor\,|P|
+
|\operatorname{window}(D,P,a,n\bmod D)|.
```

Grouped pair rows may use different effective blocks. Their shared wheel uses the union of the two actual source sets, so repeated primes appear once. The grouped pair identity preserves both square clips. These formal equalities identify the mathematical carriers; the diagnostic's executed integer arithmetic remains separately checked finite evidence.

### Stronger individual floors and tighter pair ceilings

Each actual owned credit lies in its grouped raw row. Thus

```math
|C_{p,\ell}\cap C_{p,t}|
\le |G_{p,\ell,B}\cap G_{p,t,B}|
\le |R_{p,\ell}\cap R_{p,t}|.
```

[VetoCreditBudget.lean](MURClosure/VetoCreditBudget.lean) inserts the larger individual floors and smaller pair ceilings into the existing disjoint first-selected-source partition. It proves the new additive union floor is at least the previous additive floor for the same Q. The combined estimate retains all earlier components by a maximum, and each new row cap retains the old cap by a minimum.

The low p=3 branch still uses the inherited exact aligned-row treatment. Every nonresonant owner through the full square cutoff remains present, with arbitrary cofactor rank. Prime-self guards, reciprocal clipping and the native final-source capacity are unchanged.

The selected-stage receiver now accepts the grouped cap and concludes an actual native winner below M from

```math
B_{\mathrm{earlier,grouped}}+
K_{\mathrm{final}}
<
\pi(2M-3)-\pi(M).
```

The strict comparison remains explicit. Its all-target sign is not inferred from the validity of the cap.

### The measured recovery

The finite pilot at M=111,546,646, p=1009 compared three modest blocks. The reflected source bank remained Q={5,7,11,13,17,19,23,29,31}.

| Block contains primes through | Grouped raw count for ℓ=5 | Remaining veto sum | ℓ=5 floor | Retained Q-union floor |
|---:|---:|---:|---:|---:|
| 7 | 3,130 | 3,187 | 0 | 85 |
| 11 | 2,845 | 2,639 | 206 | 206 |
| 13 | 2,628 | 2,247 | 381 | 381 |

The exact owned count for ℓ=5 is 1,298, and the exact Q-union contains 3,096 credits. With the block through 13, the remaining veto union has 1,330 positions. Its summed charges are 2,247, leaving 917 repeated charges and therefore a lower floor of 381. This is a measured reduction of the earlier overlap loss.

The full comparison uses the block through 13, with grouped pair ceilings. Every cap includes the guarded final-source capacity, equal to one at these points.

| Even target E | Supply | Previous short cap | Grouped cap | Supply minus grouped cap |
|---:|---:|---:|---:|---:|
| 4,194,306 | 140,336 | 361,502 | 314,279 | −173,943 |
| 4,194,308 | 140,336 | 246,508 | 224,613 | −84,277 |
| 223,093,292 | 5,896,966 | 13,648,203 | 12,379,745 | −6,482,779 |
| 223,093,296 | 5,896,965 | 21,352,765 | 18,826,920 | −12,929,955 |

At the first target, the p=17 credit floor improves from 9,512 to 12,506 against an exact Q-union of 13,317. For p=19 it improves from 7,409 to 10,362 against 11,330. These are improvements within the same fixed-bank construction, although the global sufficient margins remain negative.

The exact CRT and small-block inclusion–exclusion computation took about 18 seconds including compilation and selected independent checks, on one CPU. It reused the frozen supplies and actual owner counts. It did not build a large prime sieve or query reflected-address primality. Numerical results and the full per-owner records are in `Verification/VetoRefinementDiagnostic` in the [supplement](https://chatgpt.com/library?file_id=libfile_3c26f6b8bd048191bb2debeab2d3e7fb&account_id=personal).

### What exact accounting of this fixed bank can and cannot supply

The frozen earlier qCut31 computation already supplies the exact union for this same credit bank. The new crosswalk reconciles the physical carrier, all owner rows, the p=3 branch, empty sources 2 and 3, diagonal and target-dividing cases, and proper square onsets. At every target, the final-owner row has one carrier element, one exact credit and zero residual cap. Replacing that row with the guarded final capacity therefore adds one to the saved exact full cap.

| Even target E | Supply | Ideal fixed-Q promotion cap | Supply minus ideal cap | Current grouped cap above ideal |
|---:|---:|---:|---:|---:|
| 4,194,306 | 140,336 | 254,395 | −114,059 | 59,884 |
| 4,194,308 | 140,336 | 196,735 | −56,399 | 27,878 |
| 223,093,292 | 5,896,966 | 10,172,582 | −4,275,616 | 2,207,163 |
| 223,093,296 | 5,896,965 | 14,426,205 | −8,529,240 | 4,400,715 |

The last column measures the remaining counting overestimate in the grouped construction. Even recovering that entire amount leaves the negative margin in the preceding column. Consequently, enlarging only the veto block B while retaining Q≤31, the current joint carrier and the inherited row-cap minimum cannot make this particular sufficient receiver strict at these targets.

This finding identifies a limitation of the chosen capacity estimate. It does not assert that a target lacks a prime pair, or that another bound on the same physical bank must fail. A larger reflected-source bank or an independently stronger row bound remains available.

The stronger prior exact-union evidence is preserved. Its first strict source cutoffs and guarded promotion margins are:

| Even target E | Saved first strict source cutoff | Saved guarded promotion margin |
|---:|---:|---:|
| 4,194,306 | 661 | +66 |
| 4,194,308 | 643 | +127 |
| 223,093,292 | 5,477 | +38 |
| 223,093,296 | 5,443 | +874 |

These are four finite observations. They do not yet prescribe a source-bank growth rule or establish a symbolic tail margin.

The crosswalk reuses the frozen exact aggregate caps and selected exact rows. The complete historical per-owner qCut31 credit table was not retained, so the aggregate is not independently reconstructed here. The source/algebra reconciliation and all eleven recorded checks pass; no new full enumeration, prime sieve, reflected-primality query or cofactor scan was performed. Neither the crosswalk nor the numerical diagnostic certifies the executed counts inside Lean. Exact inputs, source anchors, hashes and this limitation are recorded in `Verification/FixedBankCeilingDiagnostic.{py,json,md}` in the [supplement](https://chatgpt.com/library?file_id=libfile_3c26f6b8bd048191bb2debeab2d3e7fb&account_id=personal).

## 26 Exact chord energy and a native winner receiver

[CayleyChordEnergy.lean](MURClosure/CayleyChordEnergy.lean) now proves the selected chord and insertion identities directly on the verified position map. The proof uses EuclideanSpace for the two coordinates, and establishes the actual squared Euclidean distance:

```math
\operatorname{dist}(Z_M(x),Z_M(z))^2
=
c_M(x,z)
=
\frac{4M^2(z-x)^2}{(M^2+x^2)(M^2+z^2)}.
```

The real value is also proved equal to the cast of its exact rational expression. This completes the previously proposed chord adapter without importing the unreplayed current Ptolemy dependency chain.

### Ordered insertion has an exact energy cost

For M>0, the independently proved rational identity is

```math
c_M(x,z)-c_M(x,y)-c_M(y,z)
=
\frac{8M^2(y-x)(z-y)(M^2+xz)}
 {(M^2+x^2)(M^2+y^2)(M^2+z^2)}.
```

On the signed rational semicircle −M≤x≤y≤z≤M, the drop is nonnegative. For natural radii, x≤y≤z gives nonnegativity, and x<y<z gives a strictly positive drop.

The finite-bank energy sums squared chords between consecutive sorted radii, including two shared boundary sentinels. The sentinels are not added to the counted bank. The new refinement theorem is

```math
A\subseteq B\subseteq[lo,hi]
\quad\Longrightarrow\quad
\mathcal E_{M,lo,hi}(B)\le\mathcal E_{M,lo,hi}(A).
```

This uses actual inclusion and ordered positions. A comparison of cardinalities alone does not supply its premise.

For specified banks A and C in the same frame, with A strictly interior and hi≤M, the proved conditional receiver gives

```math
\mathcal E(A)<\mathcal E(C)
\quad\Longrightarrow\quad
A\setminus C\ne\varnothing,
\qquad
|Z_M(A\setminus C)|=|A\setminus C|.
```

It supplies an original integer radius outside the catalog, with the boundary and scale retained. The strict energy comparison is still required.

### The generic energy bank is now connected to the actual upper prime rail

[NativeCayleyEscape.lean](MURClosure/NativeCayleyEscape.lean) removes the previously outstanding carrier-identification step. Define the radius bank from the existing native raster:

```math
R_M=
\{g-M:g\in\operatorname{murUpperPrimeBank}(A,M)\}.
```

The module proves

```math
\rho\in R_M
\iff
0<\rho\le M-3\ \land\ \operatorname{Prime}(M+\rho),
\qquad
|R_M|=\pi(2M-3)-\pi(M).
```

Its obstruction catalog is the complete reflected-nonprime filter on that bank:

```math
C_M=\{\rho\in R_M:\neg\operatorname{Prime}(M-\rho)\}.
```

For positive native frame parameter A, escaping this catalog is proved equivalent to the native winner condition at the original lower endpoint:

```math
\rho\in R_M\setminus C_M
\iff
0<\rho\le M-3
\ \land\
M-\rho\in\operatorname{frameWinners}(A,2M).
```

For M≥6, the shared sentinels 0 and M−2 lie strictly outside the counted radius interval. The final theorem `nativeCayley_energy_deficit_winner` concludes

```math
\mathcal E_{M,0,M-2}(R_M)
<
\mathcal E_{M,0,M-2}(C_M)
\quad\Longrightarrow\quad
\exists a<M,\ a\in\operatorname{frameWinners}(A,2M).
```

The detailed preceding theorem retains ρ and proves that both M+ρ and M−ρ are prime. No unspecified bank-identification premise remains in this adapter.

The obstruction catalog is defined by actual reflected nonprimality. The new module does not provide an independent sourcewise energy bound on that catalog, nor prove the displayed comparison uniformly. Those are the quantitative obligations needed to use this geometric route for full closure.

### Two precise remaining quantitative routes

The construction now has two checked receivers on physical native data.

| Route | Proved connection | Quantitative step still required |
|---|---|---|
| Owner and credit counts | Grouped credit produces valid earlier-loss caps; native P(n+1) stage selection and final capacity turn a strict supply margin into a winner | Establish a sufficient prescribed-target margin with source banks and overlap control strong enough beyond the anchor |
| Cayley gap energy | Exact position, Euclidean chord law, ordered-bank energy refinement and actual raster/catalog identification turn a strict energy deficit into a winner | Bound the complete obstruction catalog's energy from the physical source/gap ledger and prove strict separation from the candidate bank |

These are sufficient conditions with their remaining premises visible. Neither receiver assumes that an arbitrary circle overlap, continuous arc length, or an existential witness on a neighboring target supplies the necessary prescribed-target inequality.

The next count lemmas should express the first-veto and first-credit rows through native source promotion, retaining the original quotient/remainder, phase, square onset and clipped tail. The larger source-bank constructions already present in the retained exact-union evidence remain available. A source-bank cutoff policy and its renewal through P(n+1) promotion must be proved; an unverified uniform-density replacement would discard the placement information this construction preserves.

For the geometry route, the next producer should use the exact raster and ordered gaps of R_M and C_M, with common sentinels, to bound their energy difference. The retained-donor step changes both M and ρ, so cross-frame transport still needs its own moving-midpoint law and exact carry information.

Bisection retains the certified prefix and the native easy branches; the symbolic tail must cover the remaining required residual cases. The generic receiver domains do not require replacing those reductions with a stronger unproved all-midpoint inequality.

### Verification and evidence status

| New module | Checked public theorems | Contribution |
|---|---:|---|
| [VetoOwnerLedger.lean](MURClosure/VetoOwnerLedger.lean) | 11 | Disjoint veto ownership, grouped exact identity and proved improvement over the previous floor |
| [VetoCreditBudget.lean](MURClosure/VetoCreditBudget.lean) | 7 | Tighter pair ceilings, preserved full owner caps and selected-stage winner receiver |
| [ShortCreditPairClock.lean](MURClosure/ShortCreditPairClock.lean) | 9 | Exact two-source clip, phase, period and tail |
| [GroupedVetoClock.lean](MURClosure/GroupedVetoClock.lean) | 10 | Exact grouped raw, remaining-veto and grouped-pair windows |
| [CayleyChordEnergy.lean](MURClosure/CayleyChordEnergy.lean) | 15 | Euclidean chord identity, insertion law, ordered-bank energy and finite escape |
| [NativeCayleyEscape.lean](MURClosure/NativeCayleyEscape.lean) | 6 | Actual raster radius bank, complete catalog and direct energy-to-native-winner connection |
| This continuation | 58 | Added to the preserved 316 checked public theorems |

All 58 new public theorems passed warnings-as-errors compilation, complete public axiom audits and independent `leanchecker` replay. Only `propext`, `Classical.choice` and `Quot.sound` appear in their audited foundations. New proof sources contain no prohibited placeholders, added axioms or resource overrides. Prior proof modules and the 141-module native baseline remain unchanged.

The selected chord and insertion identities are now independently verified in the new module. This does not change the source-only status of every declaration in the wider current Ptolemy and dual-decoder files.

The compiled prefix remains E≤4,194,304; the newer E≤223,093,290 claim remains source-inspected. The historical `full_MUR_success` body remains unavailable and its reported `sorryAx` dependency has not been independently cleared. No new finite comparison is promoted to a universal proof.

The [updated supplement](https://chatgpt.com/library?file_id=libfile_3c26f6b8bd048191bb2debeab2d3e7fb&account_id=personal) contains the finished sources, all new audits and reviews, numerical evidence and the preserved earlier construction. The [verification receipt](https://chatgpt.com/library?file_id=libfile_2eb293a1c4ac8191848c551867f354d0&account_id=personal) records the distinct formal, conditional, finite-computational and source-inspected evidence levels.
