# MUR V12 Native Species Quotas and Exact Flicker Counts

**26 November 2026 · Verified finite counts and conditional physical FTDM receivers**

V12 connects the actual ExactSpecies and full indexed RSC data to both LPF and GPF reciprocal bounds, then counts the resulting physical support with the native square-onset ExactFlicker pulse. It also proves a sparse signed-clock recurrence equal to the preceding exact grouped admission count. The new quota uses disjoint physical cells and exact singleton ceilings where the native arithmetic warrants them.

The three modules contain **69 public theorems and 28 definitions**. All 97 public declarations were checked for foundation dependencies; each module passed strict Lean 4.36.0 compilation and separate `leanchecker` replay. Their combined import also passed. **The uniform strict margin remains an open theorem.** Exact counting and the conditional FTDM receiver do not establish global Goldbach closure, Peano escape, or repair of the historical `full_MUR_success`.

The diagnostic gives a specific limit for the next step: **the present summed interval-and-singleton bound produces zero improvement over the shared prime-window ceiling in all twelve sampled rows.** Exact native pulse quotas are smaller, but a symbolic joint occupancy bound is still needed to capture that reduction without enumerating the factorization-defined support.

## 1. Deliverables and verification

| Module | Lines | Theorems | Definitions | Verified contribution |
| --- | ---: | ---: | ---: | --- |
| [NativeSparseClockConjunction.lean](Goldbach/Research/PairedContinuation/NativeSparseClockConjunction.lean) | 269 | 15 | 9 | Shared-modulus compatibility, exact clock merging and exclusion counting at the original phase period |
| [NativeSpeciesOwnerQuota.lean](Goldbach/Research/PairedContinuation/NativeSpeciesOwnerQuota.lean) | 467 | 33 | 12 | Full RSC height bounds, disjoint native owner/species cells, exact endpoint pruning and bounded row quotas |
| [NativeSpeciesFlickerReceiver.lean](Goldbach/Research/PairedContinuation/NativeSpeciesFlickerReceiver.lean) | 257 | 21 | 7 | Native pulse cardinalities, exact sparse physical admission, quota and donor adapters to the physical FTDM receiver |

[V12Verification.json](Verification/V12Verification.json) records the source hashes, strict commands, logs, public declaration inventory, foundation results, compiled-object hashes and import evidence. The compiler is Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`; the pinned Mathlib revision is `8f0b06a5e55dda386538d4d631fca67d6a523055`.

The new production sources contain none of the prohibited raw substrings, including comments. They have no continuous imports or real/complex carriers, use `set_option autoImplicit false`, and share namespace `ExactFlickerTheorem.Goldbach.Research.PairedContinuation`. Their foundation dependencies are contained in `{propext, Classical.choice, Quot.sound}`.

This is a verification of the new modules against the restored, hash-matched predecessor environment. The **literal ban across every inherited dependency remains unsatisfied**, as the inherited evidence records. Required foundation-query files contain the requested `#print axioms` commands and are identified separately. No blanket whole-tree textual-cleanliness claim is made. No predecessor proof was rebuilt or re-audited. The proof package contains no native-kernel duplicate, PDF archive or runtime; a separate compiler-object delta holds only the new modules' sidecars.

## 2. Full native RSC height with both owner bounds

For a physical lower endpoint `x`, retain the native indexed record

\[
z=(k,j,j_0,\ell,c_0,s,B),\qquad h(z)=k+2B+3\ell.
\]

`nativeRSCMass_eq_depth` proves that this expression is exactly the native total prime-exponent depth. In particular, absorbed square blocks contribute through `B`, cube contributions through `ell`, and the other registers remain present in the cell key. They are not replaced by a reduced species label or an assumed rank-two model.

For `x ≥ 2`, with its actual owners `p = LPF(x)` and `g = GPF(x)`, the native envelope gives

\[
p^{h(z)}\le x\le g^{h(z)}.
\]

`nativeRSCMass_ge_two_iff` also proves, on this domain, that `h(z) ≥ 2` is equivalent to lower compositeness. This permits an arithmetic support definition without a lower primality predicate. The support still uses actual factorization-derived native data; absence of a syntactic primality predicate is not an independent distribution theorem.

For an upper-owner row `ell` and cofactor `k`, write `x = 2M − ell*k`. The complete physical interval is

\[
A=\max\!\left(\ell,\left\lfloor M/\ell\right\rfloor+1\right),\qquad
U=\left\lfloor(2M-3)/\ell\right\rfloor,\qquad A\le k\le U.
\]

The actual GPF and full height strengthen the exclusive lower clip; the LPF and full height strengthen the inclusive upper clip:

\[
L_z=\max\!\left(A-1,
 \left\lfloor\frac{(2M-g^{h(z)}-1)_+}{\ell}\right\rfloor\right),
\]

\[
U_z=\min\!\left(U_{\mathrm{native\ owner/species}},
 \left\lfloor\frac{(2M-p^{h(z)})_+}{\ell}\right\rfloor\right).
\]

The existing upper clip includes the physical reciprocal endpoint and both earlier and actual-owner native species birth bounds. The support also retains both native GPF caps. Thus a stronger existing species bound is kept when it beats the power envelope. Natural subtraction is saturated at zero, exactly as in the Lean definitions.

Under `M ≥ 26` and prime upper owner `ell`, the central equality is

\[
\{k\in\operatorname{nativeSpeciesOwnerQuotaSupport}(M,q,\ell):k\text{ prime}\}
=\operatorname{concreteSelectedTailCofactors}(M,q,\ell).
\]

Every eligible selected candidate is preserved. Arbitrary lower factor rank remains permitted. The prime-cofactor restriction belongs to the existing square-horizon upper tail and is not imposed on the lower construction. These results are in [NativeSpeciesOwnerQuota.lean](Goldbach/Research/PairedContinuation/NativeSpeciesOwnerQuota.lean).

## 3. Disjoint cells and exact arithmetic pruning

Each integer in the support has one key:

\[
\bigl(\operatorname{LPF}(x),\operatorname{GPF}(x),
 \operatorname{RSC}(x),\operatorname{RSC}(\ell k)\bigr).
\]

The catalog is the image of the complete integer support, before prime-cofactor filtering. The cell union is exact and pairwise disjoint. Both seven-field endpoint records survive this partition; species are obtained from the native classifier, including its unit branch and 13 non-unit branches.

The module proves two exact endpoint identities within their stated branches:

| Native condition | Forced lower endpoint | Physical cell ceiling |
| --- | --- | --- |
| Actual LPF equals actual GPF | `x = p^h` | At most one integer cofactor |
| Full RSC height equals two | `x = p*g` | At most one integer cofactor |
| Other native heights and owner relations | Retain the full native cell | Use the clipped interval count |

The first branch includes arbitrary prime-power depth. The second is a derived special case; it does not truncate other ranks. Cells are also proved empty if `p^h > M−1` or their specified GPF exceeds the native species cap.

For a fixed key `z`, let

\[
c_z=\pi(U_z)-\pi(L_z).
\]

The native cell cap is `min(1,c_z)` in either exact singleton branch, and `c_z` otherwise. The row bound is

\[
Q_{\ell}\le
\min\!\left(\pi(U)-\pi(A-1),\ \sum_z\operatorname{CellCap}_z\right).
\]

The outer minimum applies the shared physical prime-window ceiling once. Disjoint physical cells do not make their relaxed intervals disjoint; the proof never assumes they do. Summing these row bounds over the actual upper-tail owners gives `nativeSpeciesOwnerJointBound`, and `nativeOwnerSpeciesBudget_le_jointBound` proves it bounds the existing joint obstruction budget.

## 4. Exact native pulses and sparse mixed clocks

For a finite physical support `C`, an address map `f`, and a horizon `H` satisfying `2 ≤ f(t) ≤ H` throughout `C`, define

\[
\mathcal P(C,f,H)=\sum_{t\in C}
 \operatorname{tdmEndpointPulse}(\lfloor\sqrt H\rfloor,f(t)).
\]

The pulse is the existing native product over derived generators, with each factor blocked only when the source divides the endpoint and its square onset has been reached. `nativePhysicalPulseMass_eq_prime_card` proves

\[
\mathcal P(C,f,H)=|\{t\in C:f(t)\text{ prime}\}|.
\]

Applied to the native support and every full-register cell, this gives the exact selected quota and its disjoint sum. Summing upper-owner rows proves that `nativeOwnerSpeciesBudget` is exactly `nativeSpeciesOwnerJointPulseQuota`. This is an exact counting identity using the supplied native pulse, with no density substitution.

The separate sparse clock module merges signed divisibility states. For positive moduli `m,n`, the conjunction `m | x+u` and `n | x+v` exists only if

\[
\gcd(m,n)\mid v-u.
\]

When compatible, a native Bezout coefficient constructs a single offset at modulus `lcm(m,n)` whose hit condition is exactly the conjunction. An incompatible state is empty. Coprimality is not assumed; shared moduli and prime-power moduli remain valid.

`nativeSparseClearMass` recursively subtracts the merged intersection branch from the surviving branch. Every terminal branch is counted by `nativePhaseClockMass` at the **original retained-mask period**. `nativeSparseClearMass_eq_count` proves the recurrence equals the actual clipped finite cardinality, and `nativeSparseGroupedMass_eq_nativeGroupedClockMass` proves equality with V11's first-hit count.

The receiver instantiates this with the native lower and reflected labels and their offsets zero and `−E`. It retains the actual start, remainder tails, reciprocal upper clip, full lower ownership and reflected square onset. For eligible prime owners `p ≥ 5`, `concrete_sparse_clock_row_gain_eq_lpf` equates the sparse gain with the complete physical reflected-LPF novelty. These results refine [NativeSparseClockConjunction.lean](Goldbach/Research/PairedContinuation/NativeSparseClockConjunction.lean) into the physical construction in [NativeSpeciesFlickerReceiver.lean](Goldbach/Research/PairedContinuation/NativeSpeciesFlickerReceiver.lean).

The recurrence removes enlarged prior-period enumeration from this formula. Its intersection tree can still grow substantially. The optimized Python implementation's memoization/coalescing and general runtime bounds are separate unproved refinements.

## 5. Conditional physical FTDM receiver

Let `q*` be the canonical square-horizon prime. The donor pulse quantity is exactly

\[
S_{\mathrm{pulse}}(M,q_*)=
\sum_{g\in\operatorname{concretePromotionDonors}(M,q_*)}
 \operatorname{tdmEndpointPulse}(\lfloor\sqrt{M-1}\rfloor,2M-g).
\]

It equals the number of retained upper primes whose lower reflections are prime. For a certified subset `D` of those retained donors, its pulse sum is at most this total.

For `M ≥ 26`, `q* ≤ u ≤ M`, and any grid anchor `A ≥ 1`, the final theorem accepts

\[
\operatorname{nativeSpeciesOwnerJointBound}(M,u)
<\mathcal P(D,g\mapsto2M-g,M-1).
\]

It then constructs two actual `FTDMPrimeSource A` records with physical coordinates, primes `a,g`, `a+g=2M`, `3≤a<M<g`, and both native endpoint pulses equal to one. An exact-quota version accepts `nativeSpeciesOwnerJointPulseQuota` instead of its upper bound.

**The strict inequality is a premise.** In particular, positive donor pulse supply already contains prime-pair existence information. The adapter does not prove an independent positive lower bound merely by rewriting success as a pulse sum. A symbolic supply bound and uniform strict surplus on the residual domain are still required; an all-midpoint demodulator nonvanishing theorem is not established here.

## 6. Bounded diagnostic

The accompanying [JSON](Diagnostics/native_species_owner_quota.json) and [reproducible script](Diagnostics/native_species_owner_quota.py) check three upper-owner rows at each of the four target midpoints. They implement all native classifier and species-bound branches, retain both full indexed records, and compare native square-onset pulse counts against an independent trial-primality predicate. These computations are finite diagnostic evidence, not Lean numeral certificates or a proved extraction of the Python program.

Across 71,544 physical cofactor addresses, the runs retain 19,643 support addresses in 19,641 distinct full-register keys. The exact selected total and the independent native pulse total both equal 4,760. Of those keys, 9,008 satisfy a proved singleton branch; two other cells have two members. Lower heights reach eight.

| Midpoint M | Upper owner | Exact selected quota and pulse | Optional row bound | Bound minus exact quota |
| ---: | ---: | ---: | ---: | ---: |
| 2,097,153 | 1,451 | 152 | 189 | 37 |
| 2,097,153 | 1,453 | 157 | 187 | 30 |
| 2,097,153 | 1,459 | 149 | 185 | 36 |
| 2,097,154 | 1,451 | 75 | 189 | 114 |
| 2,097,154 | 1,453 | 73 | 187 | 114 |
| 2,097,154 | 1,459 | 72 | 185 | 113 |
| 111,546,646 | 10,567 | 455 | 1,084 | 629 |
| 111,546,646 | 10,589 | 441 | 1,080 | 639 |
| 111,546,646 | 10,597 | 459 | 1,076 | 617 |
| 111,546,648 | 10,567 | 907 | 1,084 | 177 |
| 111,546,648 | 10,589 | 919 | 1,080 | 161 |
| 111,546,648 | 10,597 | 901 | 1,076 | 175 |

Every displayed optional row bound equals its shared physical prime-window count. For the first row, the sum of clipped cell intervals is 66,343; singleton ceilings reduce that sum to 32,641, still far above the common window's 189. The minimum therefore remains 189, while the exact masked pulse quota is 152. This is a failure of the present aggregate relaxation to capture the occupancy information, despite its sound local inequalities. No positive global surplus follows from these rows, and the slack column is an obstruction-bound gap, not a donor-surplus margin.

Counts of strict clip improvements in the JSON distinguish supported addresses from distinct keys. A smaller relaxed interval does not remove any valid member of the exact support.

### A concrete interaction of the native bounds

At `M=2,097,153`, `ell=1451`, and cofactor `k=1637`, the lower endpoint is

\[
x=4,194,306-1451\cdot1637=1,819,019=1291\cdot1409.
\]

Its native height is two. The actual-owner species birth is `1291*1297=1,674,427`, which gives the retained upper clip `1736`. The raw LPF-square envelope alone would give the weaker upper clip `1741`, so the construction keeps `1736`. The GPF-square envelope gives the new exclusive lower clip `1522`, strengthening the preceding `1450`:

\[
(1450,1736]\quad\longrightarrow\quad(1522,1736].
\]

This removes 72 integers from that key's relaxed interval, not 72 primes or 72 actual selected candidates. The height-two endpoint identity further gives the physical cell ceiling one. The valid cofactor `1637` remains included.

The sampled lower heights reach eight. Some higher-rank full-key cells have two members, so their observed behavior cannot justify an unrestricted singleton claim. The exact singleton theorem applies only to the two proved branches above.

One explicit multi-member cell occurs at `M=111,546,648`, `ell=10,589`. It has lower LPF 5, GPF 569, lower RSC `(4,0,0,0,0,0,0)` and upper RSC `(2,0,0,0,0,0,0)`. Both prime cofactors 11,909 and 17,599 occur, giving respective lower endpoints `96,988,895 = 5*73*467*569` and `36,737,485 = 5*37*349*569`. Both endpoints of both candidates classify as `P_B`. Thus a full-register cell is a partition class, not a unique physical address; the physical cofactor and FTDM coordinate must remain attached.

## 7. Reasoning ledger and next proof sequence

| Earlier obligation or possible shortcut | V12 result or correction |
| --- | --- |
| A sparse signed CRT conjunction needed a proof | General gcd-guarded merge and exact finite exclusion recurrence are proved |
| Complete grouped counts required enlarged prior periods | A proved recurrence now uses the original retained-mask period; a general efficiency bound remains open |
| Species refinement might repeat the same whole-window charge | Physical cells are disjoint; the row bound retains one shared-window ceiling |
| Lower rank might be silently reduced to two | All ranks remain in the support; only verified rank-two and pure-power branches receive singleton ceilings |
| A tighter interval might be mistaken for fewer actual survivors | It tightens a cell's relaxation; exact selected support is preserved |
| Local singleton ceilings might be assumed to improve the total row bound | All twelve tests still activate the shared-window ceiling; aggregate improvement is zero |
| A full RSC and owner key might be assumed to identify one address | Two actual higher-rank multi-member cells refute that shortcut; address data remain necessary |
| A pulse representation might be mistaken for a positive supply proof | Pulse/cardinality equality is proved; independent sufficient supply and uniform strict surplus remain open |
| New foundation results might be mistaken for historical capstone repair | They certify these modules only; the historical capstone and full integration remain separate obligations |

The next mathematical work is to control the **feasible higher-rank native key catalog** and its joint occupancy, then prove a sufficient donor supply bound from a specified native growing policy. A symbolic catalog can replace the factorization-derived image only after proving full coverage of actual keys. It must retain native first birth, both GPF/LPF envelopes, absorbed powers, both endpoint RSC records, shared sources and physical phase constraints.

| Proposed target | Required content |
| --- | --- |
| `nativeFeasibleKeyCatalog_covers_support` | A symbolic finite catalog covers every actual native key at the physical horizon |
| `nativeHigherRankCell_joint_occupancy_bound` | A sharper simultaneous bound for higher-rank cells, retaining exact phase and ownership |
| `nativeSparseProgram_refines_count` | A concrete optimized evaluator or checkable certificate refines the proved sparse recurrence |
| `nativeDonorSupply_ge_policy_bound` | An independently proved sufficient lower bound for actual retained prime-pair supply |
| `nativeGrowingPolicy_strict_margin` | A specified policy proves strict surplus on the residual domain |
| `nativeAnchorCoset_surplus_promotion` | Bisection and native consecutive-prime/coset promotion preserve that surplus |
| `nativePhysicalWinner_legacyDecoder_iff` | Complete physical, RSC, OMC6 and chiral decoder equivalence |

These names are proposed targets, not existing declarations. Fixed small reflected-bank diagnostics remain a closed lane. No cancellation of the two chiral signs, global energy shortcut, or replacement taxonomy is introduced. Full OMC6/chiral integration, the complete eight-invariant capstone, the earlier `full_MUR_success` dependency issue, and the literal inherited source-text contract retain their recorded proof obligations.

## 8. Reuse and source boundary

The prerequisite is the hash-pinned native kernel plus V6–V11 modules already used by this research sequence. The immediate predecessor package is [V11](https://chatgpt.com/library?file_id=libfile_75573eae8e2c8191b26f5c1cb92e159d&account_id=personal); its separate [compiler-object delta](https://chatgpt.com/library?file_id=libfile_c8e72d1c55888191b79c8831afb332f8&account_id=personal) is part of the restored cache chain. The new import-delta receipt verifies direct V11 and implicit `Init` boundary hashes and introduces no new upstream import family. It does not assert equality with an independently changing live Drive folder.

Compile the three new modules in the table's order with the recorded pinned toolchain, then run the individual foundation queries and checker commands in the receipts. The verification helpers support an explicit compatible runner/object root; the diagnostic accepts `--frozen-root` for the existing native and predecessor source layout. All shipped paths and source hashes are recorded in the package manifest.
