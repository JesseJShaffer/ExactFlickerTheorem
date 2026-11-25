## 18 Full Pven coverage, native FTDM rasters and the combined six-family cap

**Continuation result · 25 November 2026.** Six new modules contain 100 public theorems. Each module compiled with warnings treated as errors, every public theorem received an axiom audit, and all six modules passed independent kernel replay. The full arbitrary-rank Pven loss ledger is now connected to native FTDM prime rasters, including the strict upper MUR bank. A six-family collision cap is connected to that exact ledger. The finite efficacy diagnostic also identifies where this particular cap ceases to certify a positive margin. This updates the integration status in sections 13 and 16; it does not establish unconditional Goldbach or repair the historical `full_MUR_success` declaration.

[Complete updated Lean supplement](https://chatgpt.com/library?file_id=libfile_3c26f6b8bd048191bb2debeab2d3e7fb&account_id=personal) · [Verification receipt](https://chatgpt.com/library?file_id=libfile_2eb293a1c4ac8191848c551867f354d0&account_id=personal).

### The existing raster supports the requested segment

The native `buildFTDMLocalWindowSet` already constructs a physical interval and its exact prime set. The new `nativeRasterPrimeBank_eq_primes` and `card_nativeRasterPrimeBank` connect that native object to the ordinary interval count. For any lower endpoint lo at least two, including an empty interval:

```math
D_A[\mathrm{lo},\mathrm{hi}]
=\{g\in[\mathrm{lo},\mathrm{hi}]:g\text{ is prime}\},
\qquad
|D_A[\mathrm{lo},\mathrm{hi}]|
=\pi(\mathrm{hi})-\pi(\mathrm{lo}-1).
```

Here and below a count difference is natural-number subtraction when the interval is empty. `nativeRasterPrimeBank_square_segment` specializes this to the inclusive segment from N to N², for N at least two. `nativeRasterPrimeBank_pairedRead` proves that the paired Goldbach read retains both full native samples, at the original address and its reflected address, under the physical endpoint guard. Thus the interval restriction uses the existing FTDM data model; it does not replace quotient, source, depth or RSC information with a residue label.

The compiled native sources used here are [FTDMPulseLocalSet](https://drive.google.com/file/d/1OIpKn53dMVkLTCqVM7YVDuhRo9SrDmVb/view), [PrimeLike_Raster](https://drive.google.com/file/d/1Y9VeLQB2Na7bzuXAQFSlUxFuwebnotO0/view), and [FlickerFTDMTransmission](https://drive.google.com/file/d/11MzlRExf1IYsVR0wfAuaTMtulbw-MhIy/view). The verified result is the interval and physical-read interface. No new assertion that every N-to-N² segment has a required prime surplus is made.

### Exact upper-bank identity with the smaller owner horizon

Set E=2M and take M at least three. The upper raster bank and strict native winner set are:

```math
C(M)=\{g\text{ prime}:M<g\le2M-3\},
\qquad
W_{<}(M)=\{a\in\operatorname{frameWinners}(A,2M):a<M\}.
```

Every reflected endpoint lies in [3,M−1]. The complete possible owner set is therefore bounded by the square root of M−1. Define its nonresonant part and the two cofactor sets:

```math
P_M=\{p\text{ prime}:p^2\le M-1,\ p\nmid2M\},
```

```math
O_p(M)=\{k\ge p:3\le pk\le M-1,\ \operatorname{LPF}(pk)=p\},
\qquad
K_p(M)=\{k\in O_p(M):2M-pk\in C(M)\}.
```

The theorem `murUpperPrimeBank_fullPven_balance`, for a positive native FTDM scale A, proves:

```math
\boxed{
|W_{<}(M)|+\sum_{p\in P_M}|K_p(M)|
=\pi(2M-3)-\pi(M).
}
```

This is full coverage by actual physical LPF owners. The cofactor k may be prime, a prime power, or a product of any number of primes. Squares are retained when they lie in the interval. No cubic restriction or uncounted higher-rank remainder appears. The prime head of a Pven is kept separate by k at least p and the composite condition. All squarefree and powered composite species are included as physical members; this does not claim a newly proved table of every exact/pseudo-species subtotal.

`upperRaster_owner_seed_absent` proves that every possible LPF owner lies below the upper prime bank. Consequently a source dividing E has no loss row: if it divided both E and a reflected composite, it would divide the prime donor, forcing that donor to equal the source, which is outside the bank. Source two disappears by this proved rule. The calculation does not halve an already odd carrier again. These bridges reuse the native [Pven ownership partition](https://drive.google.com/file/d/1It_fZNS_JZAD2cZxGZlHhW1KkYQfdKBj/view).

The strict winner condition is deliberate. A possible M+M prime pair lies outside this selected bank. `murUpperPrimeBank_frameWinners_eq_strict` proves the exact filter, and the generic upper-raster theorem retains the reflected-bank membership condition for other intervals. The lower-prime raster has its own compiled full-cofactor balance in `FullPvenLedger`.

### Reciprocal windows now cover full owned cofactors

For a general product window [L,U] and positive prime source p, the physical reciprocal interval is:

```math
\ell_p=\max\!\left(p,\left\lceil\frac Lp\right\rceil\right),
\qquad h_p=\left\lfloor\frac Up\right\rfloor.
```

`NativePvenCofactor` proves a bijection between native owned composites in [L,U] and cofactors in this interval satisfying the native lower-source exclusion gate. Its prime-cofactor slice is exactly the earlier semiprime catalog. The full set permits arbitrary cofactor rank.

It also proves an exact decomposition of each ambient owned row into actual prime-donor-aligned losses and nonaligned products. `sum_ownedPvenCofactors_eq_aligned_add_excess` sums this identity over any finite prime-owner set. Thus an off-donor placement is a defined physical credit with a disjoint owner, not an assumed proportional discount. Combined arithmetically with the upper-bank identity, this gives the exact balance of winner count plus ambient owned count against donor supply plus nonalignment credit. A useful lower bound on that credit remains a quantitative obligation.

### Targeted generalized equations for the six even families

For a prime owner p at least five and high prime donors at least seven, ownership proves that the actual cofactor is coprime to six. Define the admissible cofactor rails using the existing native unit rails:

```math
\mathcal U=\{1,5,7,11\},
\qquad
R(E,p)=\{r\in\mathcal U:\exists s\in\mathcal U,
\ s+pr\equiv E\pmod{12}\}.
```

`card_cofactorCollisionResidues_nativeFamily` connects the result to the native six-even-family classifier. For E at least six:

| Native even family | Admissible cofactor rail count for p coprime to 6 |
|---|---:|
| E_R0 | 4 |
| E_R2 | 2 |
| E_R4 | 2 |
| E_R6 | 4 |
| E_R8 | 2 |
| E_R10 | 2 |

The identities count admissible residue classes. The actual clipped slot count uses their phases and both endpoints. With J equal to max(0,h_p+1−ℓ_p), the proved native clock formula is:

```math
T(E,L,U,p)=
\sum_{r\in R(E,p)}
\left(
\left\lfloor\frac{\ell_p+J+11-r}{12}\right\rfloor
-\left\lfloor\frac{\ell_p+11-r}{12}\right\rfloor
\right).
```

This is equal to the cardinality of the retained slots and never exceeds the unrestricted reciprocal slot count. It does not assume that a short interval contains exactly a fixed fraction of each residue class. The full owned row satisfies the minimum of its exact ambient count and this collision clock; the analogous prime-cofactor theorem also preserves the previous prime-count cap. The p=3 row is kept separate because its cofactors need not be coprime to three.

### The combined bound and its conditional native receiver

For M at least six, all donors in C(M) are high primes. Define:

```math
b_p(M)=
\begin{cases}
|K_p(M)|,&p=3,\\
\min\bigl(|O_p(M)|,T(2M,3,M-1,p)\bigr),&p\ge5,
\end{cases}
\qquad
B(M)=\sum_{p\in P_M}b_p(M).
```

The surviving low prime owner can only be three. It occurs only when it belongs to P_M; no three-row is added when it divides the target. `UpperRasterCollision` proves the complete aligned loss sum is at most B, B is at most the pruned ambient owner sum, and that sum is at most the unpruned ambient sum. It then proves:

```math
\pi(2M-3)-\pi(M)-B(M)\le|W_{<}(M)|.
```

`murUpper_native_winner_of_collision_margin` extracts an actual native off-midpoint winner when B is strictly below the donor supply. The strict comparison is visibly a premise of that receiver. The p=3 contribution remains its exact aligned row count, so this cap is not an independent closed formula for all rows.

The separate `TargetedNativeBudget` module also retains previous native row caps through a minimum. For a target-dividing source in a general prime donor bank, its contribution is at most the indicator that the prime seed belongs to the bank. This preserves the entire donor bank without requiring every donor to be coprime to E. If the seed is absent, the row vanishes exactly.

### Efficacy diagnostic: a valid bound needs further placement information

The reproducible Python diagnostic checks M=6 through 2000 and twelve specified larger checkpoints. All 2,007 exact ledgers and 16,262 owner rows satisfied the tested identities and upper bounds. These are finite computations, not Lean proofs or a universal Goldbach verification.

| M | E | Upper prime supply | Actual owned losses | Strict winners | Combined cap B | Supply minus B |
|---:|---:|---:|---:|---:|---:|---:|
| 271 | 542 | 41 | 32 | 9 | 41 | 0 |
| 337 | 674 | 53 | 39 | 14 | 54 | −1 |
| 996 | 1992 | 133 | 74 | 59 | 166 | −33 |
| 1000 | 2000 | 134 | 97 | 37 | 133 | 1 |
| 1001 | 2002 | 135 | 91 | 44 | 117 | 18 |

M=271 is the first nonpositive cap margin in the tested consecutive range. M=337 is the first negative one. The witnesses remain present in both cases. At M=271 the unrestricted slot bound is 192, the owned ambient bound is 78, and the refined cap is 41, so the improvement is substantial but stops at the supply. Therefore a universal proof that this specific B is strictly below the supply is the wrong next target. The bound itself remains valid.

The diagnostic separates two sources of slack. First, a minimum of separate ownership and residue cardinalities can exceed the cardinality of their intersection. Second, even that joint intersection can contain placements whose reflected address is composite. At M=271, the separate-minimum cap is 41, the measured joint count is 40, and the actual loss is 32. For example, p=5 and k=5 survive ownership and the residue test, but their reflected address is 542−25=517=11×47, outside the prime donor bank. At M=996, the joint count still equals 166 against supply 133; the zero-mod-12 family admits all four unit rails. Ownership/residue intersection alone therefore does not resolve the remaining occupancy comparison. The script and JSON, including per-source examples, are preserved in the supplement.

### Revised proof sequence and evidence ledger

| Stage | Result or next lemma | Status |
|---|---|---|
| Physical carrier | Native raster on any guarded interval, full paired samples, upper/lower reflection | Compiled and kernel checked |
| Complete loss coverage | Unique LPF owner, full square cutoff, arbitrary cofactor rank, exact prime-bank balance | Compiled and kernel checked |
| Source pruning | Automatic upper-bank seed exclusion; general-bank seed indicator; preserve older caps by minima | Compiled and kernel checked |
| Six-family counts | Native family routing and exact clipped residue clocks on full owned rows | Compiled and kernel checked |
| Aggregate receiver | Complete loss cap, strict-winner lower bound, conditional native witness | Compiled and kernel checked |
| Joint placement | Count ownership, source exclusions and admissible phase jointly on the same FTDM cells | Next quantitative refinement; separate-minimum slack measured |
| Nonalignment credit | Bound placements whose reflected address is composite using full source/exponent and generalized multistrike data | Exact local credit identity proved; useful uniform lower bound open |
| Closure producer | Combine the sharper bound with retained native caps or a fully guarded Burau/MUR turnover certificate | Uniform strict producer open; current B is not universally sufficient |
| Historical capstone | Recover the actual full_MUR_success body, repair any hole and replay its complete dependencies | Historical sorryAx report unresolved; no repair claimed |

The new modules do not replace unit-circle inversion, waveform overlap or MUR stepping. They supply a complete common physical count to which those constructions must connect. A transport or exact waveform identity can preserve this count; establishing Peano escape still requires a strictly sufficient cardinal or turnover producer with all boundary and reset conditions proved.

| New module | Public theorems | Principal contribution |
|---|---:|---|
| TargetedNativeBudget | 24 | Full-square native cap pruning and seed-aware bounds |
| NativePvenCofactor | 16 | Full owned cofactor bijections and exact nonalignment credit |
| FullPvenLedger | 19 | Full LPF loss partition and arbitrary-interval native raster bridges |
| SixFamilyCollision | 23 | Native six-family admissibility and exact clipped collision clocks |
| UpperRasterMUR | 8 | Upper-to-lower reflection and exact strict C(M) balance |
| UpperRasterCollision | 10 | Complete aggregate cap and conditional native winner |
| Total this continuation | 100 | Added to the prior 28-theorem targeted supplement |

All 100 public theorem audits contain only `propext`, `Classical.choice` and `Quot.sound`. The six new sources have explicit `autoImplicit false`, no new custom axioms or placeholder proofs, and no forbidden proof-token or resource-override hits under the recorded scan. The imported native baseline is unchanged; no new claim of transitive source-style compliance is made. The package records exact source hashes, raw axiom logs, compile receipts, replay logs, a topological build order and the finite diagnostic. Broader current-kernel build claims and unavailable historical conversations retain their earlier verification labels.
