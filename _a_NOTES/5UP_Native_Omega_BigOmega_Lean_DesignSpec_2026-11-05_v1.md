# 5UP Native `omega5UP` / `bigOmega5UP` — Lean 4 design specification

**Version:** 1.0 — November 5, 2026  
**Target:** ES_Zeros / FiberSpace source-preserving native API upgrade  
**State:** Implementation specification; proof statements and benchmarks are proposed acceptance targets, not newly compiled declarations.  
**Write policy:** Read-only assessment of the current kernels; modify existing owning modules only after approval.  
**Proof policy:** Mathlib + existing classical foundations; no `sorry`, `admit`, `decide`, `native_decide`, new axioms, or unchecked C-to-Lean trust coercion.

## 1. Executive design decision

Preserve the established public definitions **semantically**:

```lean
-- Existing native API (TrackF_ES12A_OwnerDepthCompatibility.lean):
def nativePrimeSupport (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter fun p => Nat.Prime p ∧ p ∣ n

def nativeExponentValue (n p : ℕ) : ℕ := padicValNat p n

def omega5UP (n : ℕ) : ℕ := (nativePrimeSupport n).card

def bigOmega5UP (n : ℕ) : ℕ :=
  ∑ p ∈ nativePrimeSupport n, nativeExponentValue n p
```

Thus `omega5UP(n) = ω(n)` is **distinct-prime support**, and `bigOmega5UP(n) = Ω(n)` is **factor multiplicity**. In the legacy convention both give zero for `n=0` or `n=1`; this policy must be handled explicitly because every positive modulus divides the integer zero. `0! = 1` lies on the separate unit row of the QR grid.

**Optimization:** compute a single certified prime-power ledger, then obtain both counts, exponent excess, square-shell ranks, LPF/GPF, and Exact Species metadata from the same ledger. Introduce optimized implementations under fresh names, prove observational equality to the existing API, and only then switch internal consumers. Maintain public theorem names and output contracts.

## 2. Exact mathematical contract

For `n ≥ 2`, its unique prime-power ledger is

\[
n=\prod_{i=1}^t p_i^{e_i},\qquad 2\le p_1<\cdots<p_t,\quad e_i\ge1,\quad p_i\text{ prime}.
\]

Define simultaneously

\[
\omega_5(n)=t,\qquad \Omega_5(n)=\sum_i e_i,\qquad
\operatorname{excess}_5(n)=\sum_i(e_i-1)=\Omega_5(n)-\omega_5(n).
\]

For `0` and `1`, return `(0,0,0)` by the legacy finite-support convention.

The associated *canonical* squarefree core and square shell are

\[
A(n)=\prod_i p_i^{e_i\bmod2},\qquad
B(n)=\prod_i p_i^{\lfloor e_i/2\rfloor},\qquad n=A(n)B(n)^2.
\]

For `n≥1`, `A(n)` is squarefree, `B(n)>0`, and this pair is unique. Record the two **separate** square-absorbed ranks:

\[
\rho_A(n)=\sum_i\left\lceil\frac{e_i}{2}\right\rceil,\qquad
\rho_B(n)=\omega_5(A(n))+\mathbf1_{B(n)>1}.
\]

The names `omega5UP`, `bigOmega5UP`, `squareAbsorbedRankA`, `squareAbsorbedRankB`, and the `PseudoPrimeA/B` predicates are deliberately distinct. The rank functions are derived species metadata, **not replacements for** the native `ω/Ω` semantics.

Additional exact contracts, with positive factors where required:

\[
\Omega_5(ab)=\Omega_5(a)+\Omega_5(b),\qquad
\omega_5(ab)=\omega_5(a)+\omega_5(b)-\omega_5(\gcd(a,b)).
\]

For a MUR pair `L=M-r`, `U=M+r` with `r≤M` and `L,U≥2`:

\[
\Omega_5(LU)=\Omega_5(L)+\Omega_5(U),\qquad
\omega_5(LU)=\omega_5(L)+\omega_5(U)-\omega_5(\gcd(L,U)).
\]

The first identity is the native Goldbach-product depth ledger. The second is its shared-prime-source correction.

## 3. Native Lean data model (signature sketch; implementation bodies follow the owning module)

Recommended namespace: `FiveUP.NativeOmega` for the new engine; retain imported `omega5UP` and `bigOmega5UP` at their existing locations.

```lean
/-- Prime-power atom with positive exponent. -/
structure OmegaPrimePower where
  p : Nat
  exponent : Nat
  hp : Nat.Prime p
  hexp : 0 < exponent

/-- Numeric output of one pass over a canonical prime-power ledger. -/
structure OmegaProfile where
  omega : Nat
  bigOmega : Nat
  exponentExcess : Nat
  modelARank : Nat
  modelBRank : Nat
  squarefreeCore : Nat
  squareShell : Nat
  lpf : Nat
  gpf : Nat

/-- Proposed executable entrypoints (declarations to implement). -/
-- omegaProfileFast   : Nat → OmegaProfile
-- omegaStatsFast     : Nat → Nat × Nat
-- omega5UPFast      : Nat → Nat
-- bigOmega5UPFast   : Nat → Nat
-- omegaProfileFromCertifiedLedger : ...
```

Internal ledger invariants: all base primes certified; exponents positive; no duplicate primes; increasing order if consumers rely on order; reconstructed product equals `n` for `n≥1`; `lpf`/`gpf` are the endpoints of the prime support for `n≥2`. For zero, use an explicit `Zero` tag rather than assigning a fictitious factorization. A separate unit tag handles one.

A proof-friendly alternative is a `Finset Nat` plus exponent map mirroring `Nat.factorization`; a computation-friendly representation is a sorted `Array (Nat × Nat)` with correctness witnesses at the boundary. The numerical kernel may return counters only when no downstream consumer needs the ledger.

## 4. Two execution modes, one certified result

### Mode S — Single integer or arbitrary-sized input

1. Handle `n<2` directly.
2. Set `residual=n` and empty counters/ledger.
3. Obtain `p = residual.minFac` using a certified Mathlib/native smallest-prime-factor path (or an abstract certified LPF provider).
4. Strip **all** factors of `p`, counting the exponent `e≥1` by quotient evolution. A QR zero is the branch test; retain one nonzero remainder only as a loop stop condition.
5. Append `(p,e)` once; increment `omega` by one, `bigOmega` by `e`, and excess by `e-1`.
6. Update the Model A, core/shell, LPF/GPF statistics using the *same* `e`.
7. Continue with the reduced residual, which strictly decreases until one.
8. Return a reconstructible certificate or verified profile.

Termination is by the strictly decreasing positive residual; the shrinking proof uses `p≥2`, `p∣residual`, and `residual/p<residual`. For a residual prime, `minFac=residual` and the final exponent is one. Cost is governed by the LPF provider, so no unconditional runtime improvement for hard semiprimes is asserted.

### Mode W — Many consecutive integers / MUR-HPC windows

Use a **segmented prime-factor sieve** with `O(window_size)` active arrays and prime generators through the integer square root of the window's upper endpoint:

- For each number in `[lo,hi]`, initialize `residual=n`, `omega=0`, `bigOmega=0` (special-case 0/1).
- For each certified sieve prime `p≤⌊√hi⌋`, visit physical multiples in the window; divide repeated `p` occurrences from the active residual, obtaining `e`. Update both counters and derived species fields exactly once per distinct `p`.
- After all small-prime passes, any `residual>1` is a remaining prime; append exponent one and update both counts.
- Return per-integer profiles, or MUR pairs of profiles from one shared window cache.

For `1≤lo≤hi`, the final-prime statement follows from the completed sqrt-horizon sieve and the invariant that every remaining composite has a prime divisor `≤√hi`. For bounded full prefixes, an SPF table gives a separate `O(1)` **per-integer table recurrence after preprocessing**:

\[
m=n/\operatorname{SPF}(n),\quad
\Omega(n)=\Omega(m)+1,\quad
\omega(n)=\omega(m)+\mathbf1_{\operatorname{SPF}(n)\nmid m}.
\]

The segmented option is preferred at large `hi` under the project's RAM/storage limits; a full SPF table across a billion numbers would consume gigabytes before other arrays. The output metadata keeps the exact first-owner and exponent information.

## 5. Geometry and absorber integration

**QR grid:** for `d>0`, `qrCell n d=(n/d,n%d)`; zero absorber `qrCell 0 d=(0,0)`; for `d≥2`, the unit row `qrCell 1 d=(0,1)`; proper strikes have `(Q,0)` with `Q≥2`.

**Square-root reciprocity:** for `d>0` and `d*d≤n`, writing `Q=n/d` yields `qrCell n Q=(d,n%d)`. At residual zero the reciprocal pair `(d,Q)` certifies a factor pair. A prime-square `p²` has the fixed point `(p,p,0)`. This theorem is a *certificate/coordinate-reuse layer*; discovering a new LPF remains the job of Mode S/W.

**Step 173 PrimeEX tower:** use `pexCubeTower n p` for `p=minFac n` to refine `v_p(n)=1`, `=2`, and `≥3` directly from its first three remainders. For larger exponents, continue the same quotient loop. The rail currently named `U_SquarefreeThreePlus` is an **LPF-exponent-one + composite-cofactor** rail. An actual globally squarefree classification requires all prime exponents to equal one (`B(n)=1`). Example: `75=3*5²` has LPF exponent one but global square-shell factor `B=5`.

**Squareorial/Cubeorial:** `gradedHorizon P S C=P*S²*C³` and Step 170 period locks provide exact reusable modular phase masks for the sieve. They are optional accelerators for obtaining zero hits and prime-power depth. Continue to verify all unmasked residual primes and reconstruct each emitted factor ledger.

**MUR reciprocal carry:** for `E=x+y`, `d>0`, write `E=d*QE+rE`, `x=d*Qx+rx`. Then

- if `rx≤rE`, `qrCell y d=(QE-Qx,rE-rx)`;
- if `rE<rx`, `qrCell y d=(QE-Qx-1,d+rE-rx)`.

Use the general rule to avoid independent division on the reflected endpoint. The specialized `rE=0` formula applies precisely to aligned target/modulus pairs. This is the bridge to the existing G4 carry benchmarking.

**OMC:** the unique first owner is `LPF(n)`, and the `omegaProfile` ledger contains one entry per owned prime rail and `e` corresponding occupied zero levels. An owner strike begins at the physical square stage `p²` in a first-owner sieve. Keep `proper divisor` events separate from `p=n` self-zero cells.

## 6. Existing source integration: patch in place

| Owning layer | Current interface | Proposed addition / reuse |
|---|---|---|
| FiberSpace `TrackF_ES12A_OwnerDepthCompatibility.lean` | `nativePrimeSupport`, `nativeExponentValue`, `omega5UP`, `bigOmega5UP` | Preserve exposed names and existing theorems; prove fast-result equivalence |
| Native API `MURHPCNativeAPIArithmetic.lean` | `nativeSpeciesStats`, `statsSpeciesOf_iff` | Fast shared-statistics backend and classification equivalence; keep existing JSON species contracts |
| `compute/FiveUP_SquareRootOMC_And_KernelWeld_v1.lean` | `qrCell`, square-root reciprocity, `SquareShellWitness`, absorbed ranks | Canonical shell/core construction and profile/QR certificates |
| `Step173_PrimeEXQuotientTowerExactSpeciesSquareCubeDecomposition_v1.lean` | `PEXCubeTower`, depth and pure square/cube iff | General exponent-level extraction and corrected naming/condition for LPF-single rail |
| `Step170_SquareorialSecondFibonacciGearSQAUniquenessAndPowerfulCoreReduction_v1.lean` | squareorial period / narrow SQA bound | Reuse phase locks, preserve exact narrow bound `b-a<2*q_min+1` |
| `compute/FiveUPComputeLibrary.lean` | computing consumers | Export upgraded functions and equivalence theorems via the existing import spine |
| Existing MURHPC owner/exponent modules | signed MUR and LPF owner ledgers | Shared paired profiles and product depth identities |

Keep the proof domain pure Lean. C/OpenMP acceleration can generate candidate ledgers; Lean validates each imported result's arithmetic and certificate fields before it is used in a theorem.

## 7. Required theorem and refinement gates

**A. Semantic equivalence.** For all natural `n`, including zero and one:

```lean
-- Intended statements, not yet supplied with proof bodies:
-- omega5UPFast_eq_native (n : Nat) : omega5UPFast n = omega5UP n
-- bigOmega5UPFast_eq_native (n : Nat) : bigOmega5UPFast n = bigOmega5UP n
-- omegaStatsFast_eq_nativeSpeciesStats (n : Nat) :
--   omegaStatsFast n = nativeSpeciesStats n
```

Use the already verified historical bridges `l2c_native_support_eq_primeFactors` and `l2c_bigOmega5UP_eq_cardFactors` for positive inputs, or prove a direct ledger-permutation equality. Maintain the established `bigOmega5UP = omega5UP + exponentExcess5UP` identity.

**B. Ledger soundness/completeness.** Every emitted `(p,e)` has prime `p`, `e>0`, and correct repeated-divisibility depth. Its product reconstructs the input, with no prime duplicated. Every prime divisor of `n` appears exactly once and with the exact exponent. The descending-quotient recursion terminates.

**C. Absorption correctness.** For every `n≥1`, `A*B²=n`, `Squarefree A`, uniqueness of `(A,B)`, `modelARank=∑ceil(e/2)`, `modelBRank=omega(A)+[B>1]`. Give Model A/B different theorem names; avoid using `PseudoPrime` tags as certificates of ordinary primality.

**D. MUR behavior.** On positive endpoints: `bigOmega(L*U)=bigOmega(L)+bigOmega(U)`; `omega(L*U)=omega(L)+omega(U)-omega(gcd L U)`. Prove reflected QR carries for all `E%d` and the specialized aligned version. Show equivalence to cached paired result fields.

**E. Species integration.** Preserve `statsSpeciesOf_iff`, the prior 9 species predicates, 36-cell dispatch, LPF/GPF ownership labels, the `R(S²)(C³)` decomposition, and indexed `P-k/SQ-j/C-l` extensions when consumers request them. A classification bearing the word *squarefree* must check all prime exponents.

**F. API/axiom gate.** Build both `FiberSpaceESRHLibrary` and `FiveUPComputeLibrary`, inspect `#print axioms` of key bridges, and run the project's bans on proof holes, added axioms, and unapproved decision shortcuts. Definitional rewrite from the slow scan to the optimized code is gated on all equivalences; wrapper functions may initially remain as compatibility adapters.

## 8. Exact acceptance fixtures

| n | Prime-power ledger | ω | Ω | excess | Model A rank | Model B rank | Core A | Shell B |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 0 | special zero | 0 | 0 | 0 | 0 | 0 | — | — |
| 1 | empty ledger | 0 | 0 | 0 | 0 | 0 | 1 | 1 |
| 2 | 2¹ | 1 | 1 | 0 | 1 | 1 | 2 | 1 |
| 4 | 2² | 1 | 2 | 1 | 1 | 1 | 1 | 2 |
| 8 | 2³ | 1 | 3 | 2 | 2 | 2 | 2 | 2 |
| 12 | 2²·3 | 2 | 3 | 1 | 2 | 2 | 3 | 2 |
| 16 | 2⁴ | 1 | 4 | 3 | 2 | 1 | 1 | 4 |
| 36 | 2²·3² | 2 | 4 | 2 | 2 | 1 | 1 | 6 |
| 72 | 2³·3² | 2 | 5 | 3 | 3 | 2 | 2 | 6 |
| 75 | 3·5² | 2 | 3 | 1 | 2 | 2 | 3 | 5 |
| 899 | 29·31 | 2 | 2 | 0 | 2 | 2 | 899 | 1 |

**Proof/test scope:** Exact arithmetic identities target all naturals with explicit boundary conditions. Regression: exhaustive reference-equivalence over `0..100,000`, square/cube/semiprime and mixed species, power shells, MUR mirrored windows, randomized cofactor tests, and explicit adversarial cases `75`, `0`, `1`, `26` (nonzero QR diagonal fixed point), `899`. A performance speedup is accepted only after identical results and measured resource limits.

**Historical performance comparator:** The 2026-10-09 native API proposal reported `M=65536`, `N=50`, 512-position windows and a late-window `source_window_summary` measurement of `5.705248 s`, against `source_window_count_cached` roughly `0.008–0.011 s`. Repeat using the same machine, seed, cache state, source/species semantics, and seven window starts `2,1026,4098,7682,16386,32770,61442`. Separately test single 64-bit semiprimes: the LPF backend determines factor-search complexity. Do not infer that faster coordinate reconstruction alone gives faster discovery of an unknown factor.

## 9. Implementation order and delivery criteria

1. **Ownership:** Introduce the certified `OmegaProfile` and full ledger invariants in the existing native Omega ownership module (or its directly owned source section).
2. **Correctness bridge:** Prove full-domain profile equality to `omega5UP`, `bigOmega5UP`, `exponentExcess5UP`, `nativeSpeciesStats`, and Mathlib's positive-input factorization model.
3. **Fast single input:** Implement and prove the decreasing-residual LPF extractor; expose new fast names and preserve old entrypoints.
4. **Square-shell metadata:** Canonicalize `SquareShellWitness`, derive Model A/B ranks, and weld to Step 173 PrimeEX depth (with the single-LPF rail accurately classified).
5. **Window compute:** Add the segmented owner/exponent engine using the existing Compute and MURHPC channels; validate every emitted profile and mirrored QR carry.
6. **Consumers:** Redirect source-window species consumers only after their old statistics and labels match exactly. Preserve conditional proof assumptions in Steps 165–173; retain strict closure hypotheses.
7. **Acceptance:** Two library builds, axiom inspection, exhaustive/regression fixtures, metric receipts, and a source-hash manifest. No Drive source is modified by this design document.

## 10. Primary materials consulted

- `5UP_Native_API_v0_4_4_ZeroFiber_Omega_Engineering_2026-10-09.md` — existing definitions, slowdown diagnostics, compatibility contracts.
- `5UP_N01_V69_Native_Omega_Certificate_Foundations_Proof_Review_2026-10-15.md` — positive-input Mathlib bridges and multiplicativity; `v67OmegaWeight` on MUR products.
- `5UP_Composite_Shell_Omega_GPF_Wave_Transfer_Checkpoint_2026-10-04.md` — MUR parabola product / Omega stratification.
- November 5 `ES_Zeros_Nov5_Step160_173_Complete_Bundle.tar.gz` — native Step 170 and Step 173 source.
- Existing `compute/FiveUP_SquareRootOMC_And_KernelWeld_v1.lean` — QR grid, absorbers, Model A/B, squareorial phase and native welds.
- November 5 compute audit and MURHPC v15 benchmark — residue-general G4 carry guard and measured compute behavior.
