# Exact Species, Flicker counts and the remaining coverage theorem

V12 proves an exact count on the native physical support and gives two FTDM prime-source records when a strict numerical hypothesis holds. Its strongest new aggregate upper bound still takes the value of the shared cofactor prime-window ceiling in every one of the twelve reported sample rows. The remaining mathematical question is whether the joint phase and first-ownership constraints force a surviving prime pair at every residual midpoint.

## What Lean checked

| Production module | Lines | Theorems | Definitions | Result |
| --- | ---: | ---: | ---: | --- |
| `NativeSparseClockConjunction.lean` | 269 | 15 | 9 | Exact conjunction and exclusion of signed modular clocks at the physical start and original retained-mask period |
| `NativeSpeciesOwnerQuota.lean` | 467 | 33 | 12 | Both reciprocal LPF/GPF clips, a disjoint full-register partition, exact singleton branches and a row upper bound |
| `NativeSpeciesFlickerReceiver.lean` | 257 | 21 | 7 | Equality of native pulse mass with physical counts, reflected-LPF row gains and the conditional two-source FTDM receiver |

The original receipt records Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib at `8f0b06a5e55dda386538d4d631fca67d6a523055`. Each of the three modules passed compilation with warnings treated as errors, foundation queries and separate kernel checking against its imported environment. The combined import check passed. All 97 public declarations were queried. Their foundation dependencies are contained in `{propext, Classical.choice, Quot.sound}`. The three new production texts passed the prohibited-text and discrete-source scans. The literal whole-dependency rule remains unsatisfied because the inherited environment contains recorded occurrences. These are the archived results. [V12 verification receipt](https://chatgpt.com/library?file_id=libfile_dc7be77bdaac8191a900aad2bd0f2a71&account_id=personal)

## How the native arithmetic enters the count

Write the even target as E = 2M. On a prime upper row ℓ, an upper address is y = ℓk and its lower reflection is x = 2M − ℓk. The integer cofactor window has the following bounds.

```text
A = max(ℓ, ⌊M/ℓ⌋ + 1)
U = ⌊(2M − 3)/ℓ⌋,    A ≤ k ≤ U
```

These bounds give ℓ ≤ k, M < y ≤ 2M − 3, and 3 ≤ x < M. The initial window contains composite and prime cofactors. A composite k can give y a first owner below ℓ. On the selected prime-cofactor branch, k and ℓ are prime with ℓ ≤ k, so y has first owner ℓ, with a square at equality. The lower endpoint keeps arbitrary factor rank throughout. [Owner-quota source](https://chatgpt.com/library?file_id=libfile_1fa806c59cd08191bad9272d82922ead&account_id=personal)

For the seven-field native record z = indexedRSC5Of(x), V12 identifies h(z) = z.k + 2z.B + 3z.ell with Ω(x), the number of prime factors counted with multiplicity. If p = LPF(x) and g = GPF(x), it proves p^h(z) ≤ x ≤ g^h(z). The GPF inequality raises the exclusive lower limit on k. The LPF inequality lowers its inclusive upper limit. The construction retains the strongest applicable physical, species-birth and owner-specific clips, as well as the two native GPF caps.

The support requires 5 ≤ p < q for the selected earlier-owner band and h(z) ≥ 2. For M ≥ 26 and prime ℓ, `nativeSpeciesOwnerQuotaSupport_filter_prime` identifies its prime cofactors exactly with `concreteSelectedTailCofactors`. Every physical cofactor has a unique assignment to a cell with the following label.

```text
(LPF(x), GPF(x), RSC(x), RSC(ℓk))
```

The indexed records feed the native species classifier and retain the absorbed powers. V12 gives exact singleton ceilings in two branches. If p = g, then x = p^h(z). If h(z) = 2, then x = p g. Two distinct physical addresses can occupy a higher-rank cell. At M = 111,546,648 and ℓ = 10,589, both prime cofactors 11,909 and 17,599 have lower LPF 5, lower GPF 569 and the same two endpoint registers. The lower endpoints factor respectively as 5 × 73 × 467 × 569 and 5 × 37 × 349 × 569. Their physical cofactors distinguish them. [Detailed arithmetic and diagnostic](https://chatgpt.com/library?file_id=libfile_d85505b603a88191876d334abe3162a3&account_id=personal)

## Exact Flicker and the conditional FTDM interface

For a finite support T and an address map f with 2 ≤ f(t) ≤ H throughout T, `nativePhysicalPulseMass_eq_prime_card` gives the following equality.

```text
∑_{t ∈ T} tdmEndpointPulse(⌊√H⌋, f(t))
    = |{t ∈ T : f(t) is prime}|
```

The pulse applies the native generator and proper square-onset rule. On a selected row it samples the primality of the cofactor k. On the promotion donor set it samples the lower reflection 2M − g of each retained upper prime g. These are different address maps. [Pulse and receiver source](https://chatgpt.com/library?file_id=libfile_1b59df21777c8191a2bb7f40b9bf8e78&account_id=personal)

The sparse recurrence combines m ∣ (x + u) and n ∣ (x + v) exactly when gcd(m,n) ∣ (v − u). On a compatible branch it uses a merged offset at lcm(m,n). On every terminal branch the count uses the original mask period, initial phase and window length. `concrete_sparse_clock_row_gain_eq_lpf` identifies the result with the actual proper-credit addresses whose reflected LPF is r, under the native prime-owner and earlier-source hypotheses. This gives a proved finite evaluation rule. The optimized Python implementation would need a separate Lean refinement or checked certificates for its own outputs. [Sparse-clock source](https://chatgpt.com/library?file_id=libfile_94ad36b94a308191a0f5f6cf3656f4ea&account_id=personal)

Let q★ be the canonical square-horizon prime. For M ≥ 26, q★ ≤ u ≤ M and a grid anchor A₀ ≥ 1, `concrete_native_pulse_quota_ftdm_pair` assumes the exact joint obstruction quota is strictly less than `nativePromotionPulseSupply M q★`. It produces two physical `FTDMPrimeSource A₀` records with 3 ≤ a < M < g, a + g = 2M and a unit native pulse at both addresses. The supply equals the number of retained upper primes whose lower reflections are prime. Its positivity already implies such a pair exists. Deriving positivity independently is essential when this receiver is used in a closure argument. [Receiver declarations](https://chatgpt.com/library?file_id=libfile_1b59df21777c8191a2bb7f40b9bf8e78&account_id=personal)

## Numerical scope and unresolved occupancy

The archived Python run compared twelve rows at four midpoints. It examined 71,544 cofactor addresses, retained 19,643 support addresses across 19,641 row-local keys, and recorded 4,760 selected cofactors. The native square-onset pulse total agreed with the independent trial-primality count at 4,760. These numbers measure the selected obstruction construction. The separate pair count requires both physical endpoints to pass. [Diagnostic JSON](https://chatgpt.com/library?file_id=libfile_623756c0f6bc81919813ed61ba6f5a4e&account_id=personal)

At M = 2,097,153 and ℓ = 1451 the raw sum of cell interval ceilings is 66,343. The proved singleton branches lower it to 32,641. Since the shared cofactor interval contains only 189 primes, the final minimum is 189. The exact masked quota is 152. The difference of 37 measures unused precision in the obstruction bound. All twelve rows still use the shared-window ceiling. The physical cells are disjoint, but their bounding intervals overlap. A sharper estimate needs control of which cells can occur together.

At k = 1637, the lower reflection is 1,819,019 = 1291 × 1409. Its species birth retains the upper cofactor clip 1736, tighter than the LPF-square clip 1741. The GPF-square bound moves the lower clip from 1450 to 1522. The reduced interval (1522, 1736] still contains 1637. This removes 72 integers from the relaxation and preserves its valid selected member. [V12 numerical results and all twelve rows](https://chatgpt.com/library?file_id=libfile_d85505b603a88191876d334abe3162a3&account_id=personal)

## The strict coverage target and proof sequence

Define the full upper-prime rail C(M) as the primes g with M < g ≤ 2M − 3. Let Bₚ(M) consist of those g whose lower reflection is composite and lies in the composite Pven first-owned by p. Every reflection in this window is at least three, and every composite here has a unique LPF. Summing over all its possible first owners gives the arithmetic identity below.

```text
|C(M)| − ∑ₚ |Bₚ(M)|
    = |{g ∈ C(M) : 2M − g is prime}|
```

This formula concerns the full upper-prime rail. The V12 joint quota runs over selected upper-tail owner/cofactor rows at a policy cutoff. Passing between those objects requires physical set maps, exact overlap counts, and coverage of the other branches. A proof of ∑ₚ |Bₚ(M)| + 1 ≤ |C(M)| on every residual midpoint yields a witness directly.

| Order | Proposed Lean work | Acceptance condition |
| ---: | --- | --- |
| 1 | Integrate native Pven first owners with the V12 physical support | Separate the prime seed from the composite tail. Show an exhaustive, disjoint cover using actual lower and upper LPFs, with the two full endpoint registers recoverable. Account for the cutoff 5 ≤ p < q when connecting a selected row to the complete carrier. |
| 2 | `nativeFeasibleKeyCatalog_covers_support` | Construct a catalog from the allowed phase, physical window, native births, indexed exponent data, owner rails and shared-source constraints. Prove every actual key belongs to it. V12 currently defines keys as the image of factored support. |
| 3 | `nativeHigherRankCell_joint_occupancy_bound` | Derive a joint upper bound on occupied addresses using the same Flicker phases, proper square onsets, clips and first owners. Show explicitly what cross-cell restriction improves the sum of separate interval caps. |
| 4 | Strict non-saturation for the actual rail, or `nativeGrowingPolicy_strict_margin` for a specified construction | Establish the strict inequality from native arithmetic on every target in the residual domain. In the policy formulation, prove the bounds on loss and retained supply, or derive positivity from the exact recurrence. Supply a derivation starting from a rail defined before the reflected primality test. |
| 5 | `nativeAnchorCoset_surplus_promotion` | Give the anchor coverage, the quantified tail domain, and how each chosen native next-prime/coset step controls losses, simultaneous hits, births, exits and resets. Stepping alone gives no sign for the net change. |
| 6 | `nativePhysicalWinner_legacyDecoder_iff` and capstone discharge | Connect the surviving physical pair to full FTDM/RSC, OMC6 and the two chiral signs, then to the required Peano/legacy success statement. Re-audit the final historical declaration with its entire path to the producer. |

The names in this table are proposed targets. The finite prefix through E = 4,194,304 has the compiled evidence recorded in the project ledger. The larger claim through E = 223,093,290 has source-inspection status in that ledger. The previously reported `sorryAx` in `full_MUR_success` remains unresolved. The V12 receiver makes its strict hypothesis explicit and its foundation audit has the scope recorded above. [MUR Coverage and Formal Closure](https://chatgpt.com/space/page_649332aca0948191b2483cff50176296)
