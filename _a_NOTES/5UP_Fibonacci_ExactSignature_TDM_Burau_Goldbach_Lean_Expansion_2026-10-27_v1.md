# 5UP–MUR–Space — Fibonacci, Exact Signature, TDM/Burau and Goldbach: Mathematical Expansion and Lean Handoff

**Date:** 2026-10-27  
**Version:** v1.0  
**Project:** 5UP / MUR / 5iBER / Track A–BC–F  
**Kernel reference:** `FiberSpace-Oct26_ES-RH` (reviewed source snapshot)  
**Companion:** `5UP_Fibonacci_ExactSignature_TDM_Burau_Goldbach_Lean_Expansion_2026-10-27_v1.json`  
**Custody:** Additive analysis only; no alteration to kernel or historical Drive records.

## Executive finding

The current kernel already contains an exact-Gap/Fibonacci-themed bridge, exponent-5 D6 reset, quotient/remainder shear, generic LPF-first-owner decomposition, and Burau transport. The high-leverage expansion is a **typed, native arithmetic route from the *actual* Fibonacci term `F_n` through its prime-source exponents to physical mirrored Goldbach obstruction cells**. The existing `fib2Val6k_alt_history_iff` operates on a supplied valuation number; the new connector should justify that this number equals `v₂(F_(6k))` and preserve the full source map across TDM and Burau layers.

**Provenance status key:** **SOURCE** = explicitly present in referenced material or inspected Lean source; **DERIVED** = worked algebraic consequence; **BOUNDED** = separately checked finite arithmetic; **PROPOSED** = new theorem/interface; **ACCEPTANCE** = requires a target-kernel build and axiom audit. Mathematical exactness and Lean installation are recorded separately.

## 1. Three mathematical coordinates must remain distinct

1. **Fibonacci index** `n`: controls recurrence, source activation and valuation clocks. A source `p` appears in `F_n` according to divisibility of the index by its rank `z(p)`.
2. **Physical integer value** `F_n`: has its unique normalized LPF-ascending **Exact Signature** `Σ(F_n)=((p_1,e_1),...,(p_s,e_s))`, with GPF-descending the reverse; Global/Exact Species are projections of this same integer-level record.
3. **Procession gap / Wave coordinate:** `ExactGapSignature(F,O,I)` is the ordered open-interior differences of the **selected physical members**, with filter `F`, owner predicate `O`, interval `I`. Indices, Fibonacci values, and arbitrary integers are different possible sampling universes.

In particular, a Fibonacci index gap is not a prime gap, a gap in one source-selected species may contain members of other species, and alternate construction histories never create duplicate integer occurrences. [S1,S2]

## 2. Fibonacci recurrence, matrix transport and modular periodicity

For `n≥0`, `F_0=0`, `F_1=1`, `F_(n+2)=F_(n+1)+F_n`. Put

\[
H=\begin{pmatrix}1&1\\1&0\end{pmatrix},\qquad
H^n=\begin{pmatrix}F_{n+1}&F_n\\F_n&F_{n-1}\end{pmatrix}\quad(n\ge1).
\]

**Proof (DERIVED).** `H` is the one-step recurrence on `(F_(n+1),F_n)^T`. The displayed power formula follows by induction. Its determinant is `-1`, so modulo any `m≥2`, `H` is invertible. As the matrix group over the finite ring `Z/mZ` is finite, `H` has a positive finite order `π(m)`. Hence `H^π≡I (mod m)` and `F_(n+π)≡F_n (mod m)` for all `n≥0`. The minimal such `π(m)` is the Pisano period.

**Value/phase consequence.** For a prime power `p^e` we can compute the entire Fibonacci modular phase from `H^n mod p^e` (or native fast-doubling) without materializing the huge integer `F_n`. The sequence of `v_p(F_n)` is more refined than one fixed residue clock because higher depths require `p^e`.

The Fibonacci index order is not the physical integer order under an arbitrary `Exact Species` selection. Keep both coordinates in data and Lean types.

## 3. Prime-source activation: ranks of apparition and exact valuations

For each prime `p`, define the **rank of apparition**

\[
z(p)=\min\{a\ge1:p\mid F_a\}.
\]

The classical strong-divisibility property gives

\[
\boxed{p\mid F_n\iff z(p)\mid n},\qquad n\ge1.
\]

For odd primes `p≠5`, define `b_p=v_p(F_(z(p)))≥1`. The standard lifting law is

\[
\boxed{v_p(F_n)=\begin{cases}0,&z(p)\nmid n,\\b_p+v_p(n/z(p)),&z(p)\mid n.\end{cases}}
\]

`b_p` must be recorded; exceptional initial exponent depth is possible. [S1,S2]

**Explicit source laws** (all `n≥1`):

\[
\boxed{v_2(F_n)=\begin{cases}
0&n\equiv1,2,4,5\pmod6,\\
1&n\equiv3\pmod6,\\
3+v_2(n/6)&6\mid n;
\end{cases}}
\]

\[
\boxed{v_3(F_n)=\begin{cases}1+v_3(n),&4\mid n,\\0,&4\nmid n,\end{cases}\qquad
v_5(F_n)=v_5(n).}
\]

**Exact prime-power activation (DERIVED):** for odd `p≠5`, `e≥1`,

\[
\boxed{p^e\mid F_n\iff z(p)\mid n\ \text{and}\ v_p(n/z(p))\ge\max(0,e-b_p).}
\]

At `p=5`, `5^e | F_n` exactly when `5^e | n`. At `p=2` use the three-branch law above; on `n=6k`, exponent at least `e` iff `v₂(k)≥max(0,e-3)`, while outside `6|n` the exponent is at most 1.

### Small source activation table

| Prime `p` | `z(p)` | `b_p` | Selected index/depth implication |
|---:|---:|---:|---|
| 2 | 3 | separate | `2|F_n ⇔ 3|n`; `4|F_n ⇔ 6|n`; for `6k`, `v₂(F_(6k))=3+v₂(k)` |
| 3 | 4 | 1 | `3^e|F_n ⇔ 4·3^(e−1)|n` |
| 5 | 5 | special | `5^e|F_n ⇔ 5^e|n` |
| 7 | 8 | 1 | `7^e|F_n ⇔ 8·7^(e−1)|n` |

These are deterministic **index masks**. They do not by themselves label every other prime in `Σ(F_n)`; full Exact Species requires the normalized complete source map.

## 4. Native Exact Signature, local species and D6 reset

For `N>1`, unique factorization supplies

\[
N=\prod_{i=1}^s p_i^{e_i},\quad p_1<\cdots<p_s,\quad
\Sigma(N)=((p_1,e_1),\ldots,(p_s,e_s)).
\]

The GPF reading is the reversal of this ordered map; physical first-owner (LPF), combinatorial GPF shell and alternate-history multiplicity are **distinct bookkeeping coordinates**. The local canonical exponent grammar gives `e=1` a singleton `P-A`, `e=2` `SQ-A`, `e=3` `C-A`, `e=4` `SQ-B`, `e=5` `SQ-A/C-A`, and `e≥6` the applicable higher-depth SQ/C state. [S1,S2,S3]

Define the canonical square-block depth `b(e)` (named `expB` in the inspected Lean source):

\[
b(e)=\begin{cases}0,&e=0,1,3,\\ e/2,&e\ge2\text{ even},\\(e-3)/2,&e\ge5\text{ odd}.\end{cases}
\]

The D6 local alternate-history bit is activated iff `b(e)≥2`, or equivalently

\[
\boxed{e=4\ \text{or}\ e\ge6.}
\]

At source 2 and `n=6k`, substitute `e=3+v₂(k)`:

\[
\boxed{b(v₂(F_(6k)))\ge2\iff v₂(k)=1\ \text{or}\ v₂(k)\ge3.}
\]

This explicitly handles the **exponent-5 reset**: `v₂(k)=1⇒e=4` (alternate histories), `v₂(k)=2⇒e=5` (one local history), and `v₂(k)≥3⇒e≥6` (alternate histories). Histories are metadata, not multiplied population counts.

**Kernel trace (SOURCE):** `ContinuanceParabolaGapAndFibonacciBridge.lean` defines `fib2Val6k (v2k):=3+v2k` and proves `two_le_expB_iff`, `expB_four_five_six`, `fib2Val6k_alt_history_iff`. The theorem's argument is an arbitrary `v2k:ℕ`; an actual `Nat.fib` valuation theorem and adapter is the precise missing link. [S2,S3]

## 5. Infinite source-2 Fibonacci value and gap recurrence

Source-2 valuation **exactly** 3 occurs at

\[
n_j=6+12j,\quad a_j=F_{6+12j}\quad(j\ge0).
\]

The 12-step Fibonacci characteristic multiplier has trace `L_12=322` and determinant 1. Consequently [S1],

\[
\boxed{a_{j+2}=322a_{j+1}-a_j.}
\]

Define the open-interior value gap `G_j=a_(j+1)-a_j-1`; subtract the recurrence at consecutive `j` and then replace `a_(j+1)-a_j=G_j+1` to obtain

\[
\boxed{G_{j+2}=322G_{j+1}-G_j+320.}
\]

| Index | Value | `v₂` | Gap to next selected value |
|---:|---:|---:|---:|
| 6 | 8 | 3 | 2,575 |
| 18 | 2,584 | 3 | 829,455 |
| 30 | 832,040 | 3 | 267,082,255 |
| 42 | 267,914,296 | 3 | next by recurrence |

**Independent BOUNDED arithmetic:** `G_2=322·829455−2575+320=267082255`. This is an infinite recurrence for the **source-2 C-A Fibonacci subpopulation**, not an assertion that all integers in its enormous gaps are prime, or that the global species remains C-A.

A related **index** (not value) D6-selection pattern begins `12,36,48,60,84,96,108,...` with index steps `(24,12,12)` repeated and open-index gaps `(23,11,11)` repeated. Keep these separate in database fields. [S2]

## 6. Factorial / primorial wave placement

Choose `A=N!`, `W=N#`, `Γ=A/W`. Every nonnegative integer `x`, including `F_n`, has unique coordinates

\[
x=jA+u=jA+cW+a,\quad 0\le u<A,\ 0\le c<\Gamma,\ 0\le a<W.
\]

For two ordered values `x_i<x_(i+1)`, the exact open-interior gap is

\[
\boxed{G_i=(j_{i+1}-j_i)A+(u_{i+1}-u_i)-1}
\]

or, in the full wave/coset coordinates,

\[
\boxed{G_i=(j_{i+1}-j_i)\Gamma W+(c_{i+1}-c_i)W+(a_{i+1}-a_i)-1.}
\]

The differences in the parentheses are signed: Lean should perform the identity in `Int` before showing the Nat interior-gap equivalent. The existing kernel contains `wave_coordinate_gap_displacement`; the research example at `A=120`, `W=30` reproduces `F_6=8` as `(j,u)=(0,8)`, `F_18=2584` as `(21,64)`, and `F_30=832040` as `(6933,80)`. [S1,S2]

## 7. Goldbach mirrored phases from Fibonacci source index

For even `E=2M`, physical offset `r` and odd candidate endpoints `L=M-r`, `R=M+r`, impose `0≤r≤M−3`, parity making endpoints odd, and `L,R>1`. For any prime power `p^e`,

\[
p^e\mid(M+r)\iff r\equiv-M\pmod{p^e},\quad
p^e\mid(M-r)\iff r\equiv M\pmod{p^e}.
\]

The two **raw strike** classes are equal iff `p^e | 2M`; for **odd** `p`, this is equivalent to `p^e | M` (the `p=2` case is its own parity channel). With `M=F_n`, [DERIVED]

\[
\boxed{\text{odd }p^e\text{-channel locked for }2F_n
\iff v_p(F_n)\ge e.}
\]

Thus for odd `p≠5`, the rank/exponent criterion of §3 decides locking from the Fibonacci index alone. The complementary phases are otherwise two distinct residues. This is exactly what a TDM scheduler needs: the source activation clock fixes whether a channel emits one raw collision class or two.

### CRT paired Prefix capacity (DERIVED)

For a squarefree lower wheel `W` and new odd prime `q∤W`, fix a residue `a mod W` with both endpoints already safe for all primes dividing `W`. Its `q` lifts modulo `qW` encounter `q | L` in exactly one lift and `q | R` in exactly one lift. Therefore the number of lifts safe from raw `q` strikes is

\[
\boxed{q-1\text{ if }q\mid E;\qquad q-2\text{ if }q\nmid E.}
\]

For `M=F_n`, the condition `q|E` at odd `q` equals `z(q)|n`. At depth `q^e`, locking uses `v_q(F_n)≥e`; nested exact-depth layers use `D_(q,e)(x)-D_(q,e+1)(x)`.

**Prime-self correction:** `q|L` with `L=q` is a prime endpoint, not a composite obstruction. Handle these in the named prime-header/small-prime channel. Diagonal `r=0`, when `M` itself is an odd prime, also needs its explicitly chosen inclusive/strict treatment.

## 8. Worked Fibonacci midpoint `M=F_8=21`, `E=42`

The complete physical odd-endpoint radius list is `r=0,2,...,18` (10 candidates). Fibonacci activation gives `z(3)=4|8` (locked), `z(5)=5∤8` (split), `z(7)=8|8` (locked). For full raw residue cycles modulo `105`, allowed radius residues number

\[
(3-1)(5-2)(7-1)=36\quad\text{out of }105.
\]

The physical radius window is **not** one complete period; evaluate its 10 positions exactly. Raw both-safe radii: `2,8,10`, corresponding to pairs `(19,23)`, `(13,29)`, `(11,31)`. The extra prime-header pair `(5,37)` is at `r=16`. Therefore

\[
\boxed{42=5+37=11+31=13+29=19+23.}
\]

The raw CRT number 36 counts residue **classes**, not four actual witnesses in the truncated window. Unique LPF owner attribution and the prime-header correction connect raw hits to physical composite obstructions.

## 9. Fibonacci / TDM / Shear / Burau composition

**A. Fibonacci index clock.** `H^n mod p^e` gives `F_n mod p^e`, `z(p)` marks first zero, and valuation lifting separates exact depth. Use sparse modular powers and cached index cycles.

**B. TDM and Shear.** With residue basis `e_ρ`, `0≤ρ<m`, and Laurent bookkeeping variable `z`, define the weighted cyclic shift

\[
T_m(z)e_\rho=z^{\lfloor(\rho+1)/m\rfloor}e_{(\rho+1)\bmod m}.
\]

Then for forward steps `h≥0` and quotient exponent `Q`,

\[
\boxed{T_m(z)^h(z^Qe_\rho)=z^{Q+\lfloor(\rho+h)/m\rfloor}e_{(\rho+h)\bmod m};\quad T_m(z)^m=zI.}
\]

This is the arithmetic quotient/remainder Shear encoded as a sparse monomial operator. The installed Step36 source also supports signed shear and a local TDM-channel crossing theorem. Do not confuse prime exponent depth `e=v_p(x)`, quotient exponent `Q`, and operator power `h`. [S4,S8]

**C. Burau-labelled event geometry.** The existing numerical gap/braid state is useful for order, crossings and gap-energy transport. But the October 27 source audit shows that an unlabelled gap list cannot determine prime species: `(3,5,7,11)` (all prime) and `(91,93,95,99)` (composite configurations) have the same open-gap list `(1,1,3)`. Preserve per-event `(actual physical integer, Σ(integer), LPF, GPF, owner, exact exponent depths, wave/anchor)` and prove that a crossing permutes each whole labelled event. A physical wave advance changes the integer and therefore requires a *new* native signature certificate. [S3,S5]

The Fibonacci matrix `H` and the cyclic Shear operator `T_m(z)` are independent representations. Their interoperation is an arithmetic bridge (`F_n mod p^e` supplies TDM phase), not a theorem that `H` itself satisfies Burau braid relations.

## 10. Exact Species occupancy and the Goldbach survivor equation

Let `A_(E,W)` be the finite **both-endpoints Prefix-safe** physical offset set, and let `B_L,B_R⊆A_(E,W)` consist of offsets with a left/right tail composite respectively, using native LPF first-owner bookkeeping. Then the inspected Lean bridge contains the finite-set theorem [SOURCE]

\[
\boxed{|A_(E,W)\setminus(B_L\cup B_R)|=|A_(E,W)|-|B_L|-|B_R|+|B_L\cap B_R|.}
\]

To count **all** witnesses without duplication, split the *off-diagonal* (`r>0`) population into `W_safe_strict` (both Prefix-safe prime pairs) and `W_header_strict` (prime pairs outside the safe carrier because a prime endpoint is a wheel prime). Add the **separate diagonal** indicator `1_[M is prime]`. For `E≥6` and `M≥3`, the exact bookkeeping convention is `W_total(E)=W_safe_strict(E)+W_header_strict(E)+1_[M is prime]`. A differently defined inclusive Prefix-safe carrier must subtract its counted diagonal before making this sum. A set-theoretic identity produces exact bookkeeping; strict positivity requires an **additional proven occupancy/placement inequality or constructive witness**. The existing `master_parabola_pincer_continuance_certificate` is conditional on explicit capacity and pincer assumptions. [S2,S3]

For `M=F_n`, the Fibonacci phase laws can compute or constrain raw exclusion classes. We should test whether their source activations and higher-depth collision structure yield a verifiable class-level strict survivor margin. An argument for this Fibonacci-indexed target class would be a strong intermediate theorem; universal Goldbach then still needs coverage of all `M≥3` or a proved transfer theorem.

## 11. Zeckendorf bridge from Fibonacci indices to arbitrary midpoints

The classical **Zeckendorf decomposition** expresses any integer `M≥1` uniquely as a sum of nonconsecutive standard Fibonacci numbers with indices `≥2`, e.g., `42=F_9+F_6=34+8`. For any modulus `p^e`,

\[
\boxed{M\bmod p^e=\left(\sum_{i\in S}(F_i\bmod p^e)\right)\bmod p^e.}
\]

Hence every Goldbach midpoint can be represented using Fibonacci modular states. To preserve Exact Signatures, sum the residues with exact carries and **refactor/reclassify the resulting physical endpoints**; valuations of summands do **not** add under integer addition. This is a **representation theorem**, not a noncoverage theorem. A useful next hypothesis to test is whether Zeckendorf digit constraints provide a quantitative reflected-overlap bound stronger than ordinary CRT alone.

## 12. Kernel source crosswalk and precise implementation boundary

The following declarations were read directly from the accessible source text copied from Drive during this review (they were not freshly `lake build` compiled here):

| Current source / declaration | What it proves | Extension required |
|---|---|---|
| `ContinuanceParabolaGapAndFibonacciBridge`: `exactGapSignature_telescoping_span` | Gaps plus one telescope to span for strictly increasing lists | Bind selected physical species populations and union/interleaving |
| Same: `wave_coordinate_gap_displacement` | Exact signed wave/coset gap displacement | Connect actual Fibonacci wave coordinates and label transport |
| Same: `fib2Val6k_alt_history_iff` | D6 threshold for **input** exponent `3+v2k` | Prove `v2(F_(6k))=3+v2(k)` in the native Fibonacci/exponent API and instantiate |
| Same: `mirrored_goldbach_survivor_inclusion_exclusion` | Finite-set overlap conservation | Instantiate native physical owner/prime-header sets |
| Same: `master_parabola_pincer_continuance_certificate` | Goldbach witness from stated strict capacity/pincer assumptions | Produce hypotheses from Fibonacci/phase/owner geometry |
| `Step36`: `signedModularShear_compose`, `tdm_two_channel_inversion_induces_burau_crossing_and_energy_drop` | Exact signed QR and local crossing identities | Physical scheduled events with complete Exact Signature payload |
| `Step38`: `wave_segment_species_owner_partition`, `same_source_subscript_merge_and_canonical_rs2c3` | Generic owner generators and same-source exponent normalization | Map actual Fibonacci indices and endpoint integers into checked marks |
| `Step38`: `exactSignature_transport_owner` | Concrete `mod30` and LPF counterexamples / benchmarks | Replace numerical witness example with general fully labelled transport theorem |
| Burau group state in October 27 audit | Numerical gap/rank/span/energy identities | Native full species sources on every event |

**Proof policy.** Preserve existing source files as read-only; add new Lean modules and register only after successful preflight. Use native 5UP functions for prime support, PrimeEX exponent values, Omega and LPF/GPF owners. The inspected legacy sources contain some `omega` invocations; the new bridge should use native arithmetic lemmas rather than introducing further Mathlib `omega` dependencies. Keep `0` as additive zero and `1` as empty multiplicative signature; do not create false source labels for either.

## 13. Seven staged Lean work packages

| Stage | Proposed module | Main proof obligation | Gate |
|---|---|---|---|
| L1 | `FibonacciNativeIndexAndMatrixBridge.lean` | `Nat.fib` recurrence/matrix/period adapters | Native import, examples, axiom audit |
| L2 | `FibonacciNativePrimeEXValuations.lean` | *Actual* valuations for 2,3,5 and rank/lifting | Independent valuation audit; native exponent consistency |
| L3 | `FibonacciD6ExactSignatureNativeBridge.lean` | Actual valuation → `expB`/D6 → native source record | Exponent-5 regression; complete map and owner alignment |
| L4 | `FibonacciMirroredPrimePowerTDM.lean` | Locked/split `p^e` phases, exact-depth pulses, clipped slots | All-phase finite test vs brute force, header cases |
| L5 | `FibonacciLabelledBurauEventTransport.lean` | Correct event permutation, source+exponent labels, collision bookkeeping | Same-gap/different-species regression |
| L6 | `FibonacciGoldbachSurvivorCertificate.lean` | Exact Fibonacci-indexed physical carrier and potential strict noncoverage certificate | Explicit finite/conditional theorem hypothesis, no circular witness assumptions |
| L7 | `ZeckendorfArbitraryMidpointPhaseAdapter.lean` | Every midpoint represented in Fibonacci phase coordinates | Reconstruct all residues, no invalid valuation additivity |

Proposed Lean API shapes below are **pseudocode / theorem contracts**, not declarations claimed to compile:

```lean
-- Native adapter: integer n>0; p prime.
-- nativeExponentValue (Nat.fib n) p = proven Fibonacci valuation.
theorem fib_actual_two_exponent (k : Nat) (hk : 0 < k) :
  nativeExponentValue (Nat.fib (6*k)) 2 =
    3 + nativeExponentValue k 2 := by
  -- native arithmetic + verified Fibonacci valuation bridge
  ...

-- Use native classifications; never infer full species from one local source.
theorem fib_source2_D6_bit_iff (k : Nat) (hk : 0 < k) :
  2 ≤ expB (nativeExponentValue (Nat.fib (6*k)) 2) ↔
    (nativeExponentValue k 2 = 1 ∨ 3 ≤ nativeExponentValue k 2) := by
  ...

-- For odd p, exact p^e mirrored phase coincidence at M=Nat.fib n.
theorem fib_mirrored_lock_iff (n p e : Nat) (hn : 0 < n)
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (he : 0 < e) :
    ((Nat.fib n : Int) % (p^e : Int) = 0) ↔
      e ≤ nativeExponentValue (Nat.fib n) p := by
  ...
```

The names `nativeExponentValue` and `expB` above denote intended native API reconciliation points; actual namespace/type signatures must be checked before writing files. The last sketch is a **phase-lock criterion via divisibility**, and a later theorem will connect it to equality of the two modular residue classes. No placeholders are permitted in accepted final modules.

## 14. Independent audit and reproducibility

**Independent arithmetic tests for this handoff:** 500 indices × 3 explicit prime valuations; 180 indices × 10 selected odd primes with rank-based lifting; selected 12-step Fibonacci gap recurrences; `E=42` ten-radius direct prime audit and CRT safe/header split. These are script-level bounded regression checks, not Lean compilation receipts.

**Required host acceptance:** fixed kernel hash and expected imports; source unit tests; `lake build` of each stage and consumer; theorem signatures and printed axioms; no `sorry` / `admit` / new axioms; native function association; semiprime guards and diagonal/header cases; finite independent audit; memory ≤8 GiB; restartable logs/checksums; additive versioned LedgerLog handoff. Preserve the existing project-specific time contract when doing local tests.

## 15. Mathematical closure boundary and research decision

The strongest immediate new theorem is:

\[
\boxed{\text{actual }v_p(F_n)\ \Longrightarrow\ \text{exact indexed prime-power strike phases}\ \Longrightarrow\ \text{certified physical owner/species masks}.}
\]

After that, use the labelled TDM/Burau schedule to seek a **strict physical noncoverage bound** for `E=2F_n`, then investigate its transfer to general midpoints (including but not assuming any benefit from Zeckendorf coordinates). The exact inclusion–exclusion margin and the existing native Goldbach receiving theorem give a precise destination for this mathematical development. Establishing any new class-wide positivity bound requires an explicit proof and Lean acceptance, not just periodicity or the finite audits.

## 16. Sources and scope

- **[S1]** [Fibonacci Exact Species / index valuations / gap geometry (2026-10-24 v3)](https://drive.google.com/file/d/19FW4Tn52YvXIB7P2DsT3knL4mivwN2ma/view) (research_ledger).
- **[S2]** [Fibonacci ExactGap / PrefixWave / joint owner / Lean review (2026-10-24 v3)](https://drive.google.com/file/d/1Y2Pml6uY_HlAoTok4QvgueYgEb54aLkd/view) (audit).
- **[S3]** [2026-10-27 Burau and Exact Species kernel audit](https://drive.google.com/file/d/1F8GaZ4M8-ZONsWjxKCuv3GVoK-V00VGE/view) (source_audit).
- **[S4]** [Track A four principles: 420k / Prefix Flicker / Burau / TDM](https://drive.google.com/file/d/1nhT9CYnxcylKrqS17X6x_Tu-oNjAq0BL/view) (research_checkpoint).
- **[S5]** [Burau / four principles reconciliation (2026-10-27)](https://drive.google.com/file/d/1PUgWl8IBJdXQBFinfkwIvbqTqkO1N9pq/view) (reconciliation).
- **[S6]** [VMC Fibonacci Full-Prime independent results audit (2026-10-24)](https://drive.google.com/file/d/1M-Pjiz4Z0x-ad2a87HgbShwiweqzW7vH/view) (finite_audit).
- **[S7]** [2026-10-27 Track A secant / parabola / angular / OMC integration](https://drive.google.com/file/d/1x2EVC5_lIhk3KP7gjqpSXrpciwASRM-H/view) (source_register).
- **[S8]** [TDM / Burau-inspired Prefix-Wave-Shear / ExactSignature (2026-10-25)](https://drive.google.com/file/d/1G3BcRJ5fWi874X-4YOU1z5e4NYacto-_/view) (preceding_handoff).

**Local Lean excerpts inspected as text:** `ContinuanceParabolaGapAndFibonacciBridge.lean`, `Step36_SignedLaurentShearAndTDMChannelBraid_v1.lean`, `Step38_MasterWaveOwnerTelescopeAndSpeciesGenerator_v1.lean`. Source-existence and theorem-body observations are grounded in these files and S2/S3/S7, not a fresh host build. The mathematical Fibonacci recurrence and Zeckendorf source selection are standard independent results; the new glue statements are explicitly designated DERIVED or PROPOSED.
