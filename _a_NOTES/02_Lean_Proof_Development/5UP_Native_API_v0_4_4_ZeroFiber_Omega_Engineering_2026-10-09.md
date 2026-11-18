# 5UP Native API — v0.4.4 Zero-Fiber Omega Engineering Proposal

**Date:** 2026-10-09  
**Accepted reference:** `murhpc_native_api` v0.4.3 Fix 2; 31 operations, 1,576 live checks, 22 axiom reports.  
**Status:** **PROPOSED, NOT BUILT OR ACCEPTED.** The attached implementation plan is not a replacement for Lean host compilation and proof audits.

## 1. Why this proposal is necessary

Host benchmarks for `M=65536`, `N=50`, 512-position windows showed that `source_window_count_cached` generally took about 0.008–0.011 seconds, whereas `source_window_summary` spent 0.022–5.705 seconds after the v0.4.3 stats cache. At the late window starting at 61,442, species computation is still over 600 times the cached source count. The next performance gate should isolate prime-support construction and exponent-depth extraction; optimizing the source sieve or porting it to GPU is premature.

## 2. Definitions in accepted Lean code

In `TrackF_ES12A_OwnerDepthCompatibility.lean`:

```lean
def nativePrimeSupport (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter fun p => Nat.Prime p ∧ p ∣ n

def nativeExponentValue (n p : ℕ) : ℕ :=
  padicValNat p n

def omega5UP (n : ℕ) : ℕ :=
  (nativePrimeSupport n).card

def bigOmega5UP (n : ℕ) : ℕ :=
  Finset.sum (nativePrimeSupport n) (fun p => nativeExponentValue n p)
```

It also has the formally proved identity

```lean
theorem bigOmega5UP_eq_omega5UP_add_exponentExcess5UP (n : ℕ) :
  bigOmega5UP n = omega5UP n + exponentExcess5UP n
```

In v0.4.3's native API, the helper is:

```lean
def nativeSpeciesStats (n : Nat) : Nat × Nat :=
  let ps := nativePrimeSupport n
  (ps.card, ps.sum (fun p => nativeExponentValue n p))
```

This shares the support across all species but still constructs `(Finset.Icc 2 n).filter` and tests divisibility/primality for every potential base in the interval. That is a likely remaining scaling bottleneck.

## 3. Exact zero-fiber incidence

For `n ≥ 2`, **restrict bases to primes** and define a boolean incidence:

\[ Z(n,p,e)=1 \quad\Longleftrightarrow\quad p\text{ is prime},\ e\ge1,\ n\bmod p^e=0. \]

Then

\[ \omega(n)=\sum_{p\ \mathrm{prime}} Z(n,p,1), \qquad
\Omega(n)=\sum_{p\ \mathrm{prime}}\sum_{e\ge1} Z(n,p,e). \]

And

\[ \mathrm{excess}(n)=\Omega(n)-\omega(n)=\sum_{p\ \mathrm{prime}}\sum_{e\ge2} Z(n,p,e). \]

The bounds are finite: for `n ≥ 2`, only `p ≤ n` and `p^e ≤ n` can contribute. The existing `ExponentFiber.lean` and `UnitModularExponentFiber.lean` define `exponentStack`, `exponentLayer` and nesting (`exponentStack_downward` / `exponentLayer_succ_subset`). Those definitions allow composite *bases* too; **restricting to prime bases is mandatory** for the number-theoretic `ω` and `Ω` counts.

**No full residual storage is required:** only zero/nonzero divisibility tests, quotient evolution and counters. `ω` is the number of nonempty *prime* stacks; `Ω` is the total number of occupied cells. `ω` cannot be inferred from the scalar `Ω` alone. Example: `8=2³` and `30=2·3·5` both have `Ω=3`, but distinct `ω=1` and `ω=3`.

For `n=72=2³·3²` the two prime stacks have lengths 3 and 2; hence `(ω,Ω)=(2,5)` and excess 3.

## 4. Recommended computable algorithm

Use **one descending-quotient extraction pass** per integer, not a full `[2,n]` support scan:

1. For `n < 2` emit `(ω,Ω)=(0,0)` (matching the current finite-support conventions; `n=0` must *not* be sent through unrestricted zero-divisibility counting).
2. Set `cofactor := n`, `ω := 0`, `Ω := 0`.
3. Obtain the next **certified prime divisor** `p` of the current cofactor from the installed native/mathlib factor extraction or the existing 5iBER prime-signature primitives. Do not enumerate all residues or infer a prime from a heuristic.
4. Repeat while `cofactor % p = 0`: divide `cofactor` by `p` and increment `Ω`. Increment `ω` once at the first successful zero on that prime rail. No nonzero remainder beyond the stop flag needs to be stored.
5. Continue with the reduced cofactor. After the loop, a remaining factor >1 is itself prime **only if established by the chosen certified extraction routine**; count it once in both counters.
6. Emit `(ω,Ω)` and classify via the already accepted `statsSpeciesOf` cases. Do not change the nine species predicates or public JSON fields.

This is an *algorithm specification*, not tested Lean source. If a mathlib `Nat.primeFactorsList` / `Nat.factorization` primitive is used as the implementation, its exact correctness theorem must be bridged to `nativePrimeSupport` and `nativeExponentValue`. If a modular zero-fiber enumerator is used, it must be a computable finite prime-indexed projection rather than the noncomputable `Finset` objects from earlier proof modules.

## 5. Required proof and acceptance gates

**Required Lean equivalence, all naturals including 0 and 1:**

```lean
-- Statement only; proof and executable implementation still required.
theorem zeroFiberStats_eq_nativeSpeciesStats (n : Nat) :
  zeroFiberStats n = nativeSpeciesStats n
```

Corollary under existing `statsSpeciesOf_iff`:

```lean
-- Statement only.
theorem zeroFiberSpecies_iff (n : Nat) (tag : NamedArithmeticSpecies) :
  statsSpeciesOf n (zeroFiberStats n).1 (zeroFiberStats n).2 tag ↔
    NamedSpeciesOf n tag
```

**Tests:** compare every current summary count against the accepted v0.4.3 reference over old-domain targets; explicitly test `n=0,1,2`, primes, squares, cubes, powers of 2, repeated and squarefree semiprimes, squarelike triples, mixed larger composites, and cases where the cofactor becomes prime. Ensure 31 existing endpoints, JSON contracts, no new axioms/sorry/native_decide/Python arithmetic fallback, 6 CPUs, 12-GB RSS, 4-hour session. Benchmark separated windows at `M=65536,N=50,span=512` with starts `2,1026,4098,7682,16386,32770,61442` and compare late-window reference **5.705248 seconds**, not the older v0.4.2 reference 61.655304 seconds.

## 6. Relationship to Shear/Wave and the RX 470

Zero-fiber species acceleration is **downstream of the source predicate**. The paired Shear/Wave identity can still reuse modular phases for `p` and `2M-p` and may help build source masks, but cached source counting is already extremely fast at the measured scales. Avoid coupling Shear/Wave/GPU modifications to the first zero-fiber species release. A future optional RustiCL GPU stage can compute zero-hit masks, but exact Lean CPU counting, species semantics and final validation must remain authoritative.

## 7. Version boundary

Current accepted API is **v0.4.3 Fix 2**. No build artifact, executable Lean implementation, v0.4.4 installer or acceptance receipt is produced by this design note. A future v0.4.4 should be shipped as an additive, integrity-checked release only after the proof and host regression gate succeed.

## Referenced project sources

- `TrackF_ES12A_OwnerDepthCompatibility.lean`: `nativePrimeSupport`, `nativeExponentValue`, `omega5UP`, `bigOmega5UP`, `exponentExcess5UP`, and the exact excess theorem.
- `ExponentFiber.lean`: `exponentStack`, `exponentLayer`, prime-power divisibility and nesting (general-base version).
- `UnitModularExponentFiber.lean`: alternate bounded exponent incidence and level laws.
- Native API v0.4.3 Fix 2 `MURHPCNativeAPIArithmetic.lean`: current `nativeSpeciesStats` and `statsSpeciesOf_iff`.
- Host v0.4.3 `species-v043-profile.json`: seven-window performance observations.
