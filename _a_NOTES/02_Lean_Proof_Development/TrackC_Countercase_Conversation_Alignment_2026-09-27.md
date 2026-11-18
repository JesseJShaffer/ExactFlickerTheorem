# Track C countercase alignment — 2026-09-27


## Scope and source status


This alignment uses targeted retrievable context from the conversations **“ChatGPT questions,” “Prime ownership review,”** and **“Goldbach Set Definition,”** together with the local Track C Lean source and completed V2/V3 audit results. Targeted context is not a complete verbatim transcript of those three chats. The governing objective is to prove or refute binary Goldbach by an exact Lean countercase analysis. Finite audit identities remain separate from universal bounds. Google Drive is read-only in this workflow; changed deliverables have versioned names.


## Canonical Goldbach set and current kernel


For `E=2M`, `M≥3`, use the lower-half prime sources


```text
P_E = {p prime : 2≤p≤M}.
G_E = {p∈P_E : E−p is prime}.
A_q(E) = {p∈P_E : q is prime, q<E−p, q∣E−p}.
F_q(E) = {p∈P_E : lpf(E−p)=q}   (only when E−p is composite).
```


The strict `q<E−p` in `A_q(E)` prevents a prime endpoint from being counted as its own obstruction. Equivalently one may restrict obstruction primes to `q≤√(E−p)`; the live kernel tests the larger common cutoff `q≤√E`, which is still proper on the physical half-interval for `M≥3`. The countercase is


```text
G_E=∅  ⇔  P_E=⋃_q A_q(E)  ⇔  P_E=⊔_q F_q(E).
```


The disjoint union uses the *least* prime factor of the composite complement. If `M` is prime, its diagonal witness `E=M+M` already rules out the countercase. The core object is the paired complement `(E,p)`, not a property of E with the source forgotten.


| Conversation concept | Current Lean expression | Role |
| --- | --- | --- |
| `P_E` | `lowerPrimeCandidates M` | `Finset.Icc 2 M` filtered by `Nat.Prime`. |
| Reflected zero strike | `upperZeroFiber M q` | Sources with `p % q = (2*M) % q`. |
| Complete active sieve | `activePrimeDivisors M` | Prime stages `q≤Nat.sqrt (2*M)`. |
| `G_E` | `goldbachSet M` | Surviving prime pairs. |
| Base survivors `A` | `baseSafeSources M N` | Sources not struck by base primes `q≤N`. |
| Fresh losses `F` | `freshTailBlocked M N` | Base survivors struck by tail primes `q>N`. |
| Distinct tail strikes | `filteredTailT1 M N` | First incidence sum on `A`. |
| Pairwise distinct-prime overlap | `filteredTailT2 M N` | Second intersection sum on `A`. |


The full all-integer Unit Procession retains `U(x)=(x,lpf(x),x/lpf(x))`. The finite prime-source set above is the *projection used by this Goldbach kernel*; it does not redefine the underlying Unit coordinates or replace the all-integer construction. The square-root owner (a divisor chosen below `√x`) is another coordinate and must not be silently identified with `lpf(x)`.


## Ownership convention, including powers


The first obstruction `q=lpf(E−p)` owns a blocked prime source. A semiprime complement `E−p=q*r`, ordered `q≤r`, has a separate **largest-prime-factor stage** `r`. For `r=P_n`, the unrestricted GPF stage has exactly `n` semiprimes `r*p_1,…,r*p_n`, including `r²`. In the physical Goldbach window, only those with `p=E−qr` prime in `[2,M]` enter `F`; raw `n` cannot be substituted for a physical capacity count.


Exponent multiplicity does not create a second modular strike by the same prime. Under `E<(N+1)^3`, every base-safe composite complement in `F` is a semiprime, possibly `q²`. Its square has one distinct tail hit, while two distinct active factors can give the pairwise overlap. The completed V3 audit for `M=3..10000` (9,998 midpoints) reports zero owner mismatches and records every base-safe repeated-factor complement as a tail square. This is a check of the bookkeeping, not an infinite estimate.


## Compiled countercase boundary


The current Track C Lean module proves, for `3≤M` and `2*M<(N+1)^3`, the partition and overlap identities


```text
|A| = |goldbachSet M| + |F|,
|F| = T₁ − T₂.
```


The versioned `TrackC_ExactCapacityTarget_2026-09-26.lean` then proves:


```text
TrackC.StrictCapacityAt M N
  := filteredTailT1 M N < (baseSafeSources M N).card + filteredTailT2 M N


StrictCapacityAt M N  ↔  (goldbachSet M).Nonempty.


goldbachSet M=∅  ⇒  T₁ = |A| + T₂.
```


The last equation is the exact **countercase saturation** boundary. The converse from equality follows from the same partition and `T₁−T₂` identities. A contradiction requires an *independent* strict upper bound for tail owner cells in the physical prime-source window, or a `CapacityBounds` certificate (`lowerBase`, `upperFirst`, `lowerOverlap`) satisfying `upperFirst<lowerBase+lowerOverlap`. Reindexing the exact count by semiprime owners alone cannot produce that inequality.


## Next Lean bridge, before a bound


Formalize the following as an explicit filtered owner equivalence, using existing `baseSafeSources`, `freshTailBlocked`, and tail zero-fiber membership lemmas:


```text
p ∈ freshTailBlocked M N
  ↔ p∈baseSafeSources M N ∧
    ∃ unique ordered primes q,r,
      N<q≤r ∧ E−p=q*r.
```


The uniqueness refers to the ordered factor pair **given p**. Include `q=r`, the active inequality `q≤√E`, the source range `2≤p≤M`, and the physical product window `M≤q*r≤E−2`. Prove the converse with the base-safety filter rather than assuming an unrestricted stage product is a source. Then derive a finite cardinal reindex by GPF stage `r` while retaining LPF first-owner `q`. Record the diagonal and distinct-factor subfamilies separately; `T₂` corresponds only to `q<r≤√E`.


After this structural bridge, seek a *phase-sensitive local placement theorem*: bound the number of **prime** sources `E−qr` surviving the base sieve in the physical half-interval, and combine it with an independent lower bound for `|A|`. Any proposed bound must be stronger than a full-primorial average or the unrestricted `n` stage inventory. The tested interface is `TrackC.CapacityBounds`; a Lean proof of its strict field for each midpoint would refute the saturation equation.


## Twin square epochs stay a comparison


Twin candidates can be completely classified in each prime-square epoch by the primes active through its lower square threshold. That illustrates how the active mask changes, and why the next prime acts in the **following** epoch. It supplies no Goldbach source-prime placement estimate. The conversations use two epoch conventions, starting when the *upper* twin endpoint reaches `p_n²` or when the *lower* endpoint reaches `p_n²`; they differ by the boundary candidate with upper endpoint `p_n²`, which is already composite. Keep these set conventions explicit in any separate twin formalization. Track C remains the Goldbach countercase above.


## Working discipline from “ChatGPT questions”


Preserve the primary proof/refutation target across long threads; do not elevate finite no-mismatch runs into Lean theorems. Continue versioned, logged scripts for local execution. For Lean, check compiled theorem types and `#print axioms`; use no `sorry`, `admit`, project axioms, `native_decide`, or unbounded `decide`. The current owner equivalence and a uniform strict capacity estimate are future obligations, not established results.