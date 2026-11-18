# 5UP / MUR / 5iBER — Proposal: Prime-Free Construction of the Unit Procession

**Ledger date:** 2026-09-22  
**Status:** PROPOSED / EXACT_FORMALIZABLE equivalence targets; no compilation or Anti-Shield bound claimed  
**Project:** 5UP-MUR-Space / 5UP-Mod-Space  
**Companion idea:** `5UP_V4_Unit_Procession_PrimeFree_Construction_Idea_2026-09-22.json`  
**Decision proposed:** Change the *constructor* of the Unit Procession to the V4 all-integer first-zero/first-owner process; keep the canonical XYZ coordinates and mathematical meaning unchanged. Do not replace existing kernel definitions until compatibility theorems are proved and compiled.

## 1. Motivation and source alignment

The foundational question is whether selecting a least prime factor to build the Unit Procession unnecessarily presupposes the prime set that 5UP is trying to derive. The existing `build_5up_space.py` produces `Y_LPF` using a prime sieve, whereas its square-procession constructor already visits **all integer divisors** in increasing order and records the last valid divisor at or below `isqrt(N)`. This is an implementation distinction, not a contradiction in the existing mathematical definitions.

The attached **Step 1 V4** makes the all-integer first-owner procession central: each integer receives its unique least dividing integer stage; composite stages have empty owner layers, and the nonempty stage labels yield the prime generators. V4 retains factorial magnitude, factoradic, divisor pillar, and exponent fibers as separately typed coordinates. Its proposed integration preserves `primeGenerators`, `crtOrbitPeriod`, MUR/OMC and FiberSpace downstream.

**Source trail:**
- `5UP_Factorial_FirstOwner_Step1_V4_2026-09-22.md` and `.json` — uploaded by the user; Drive copies in LedgerLog/2026-09-22.
- `5UP_Factorial_Coordinate_Step1_V3_2026-09-22.md` — magnitude/divisor/factoradic distinctions.
- `5UP_Factorial_Anchor_Step1_Definition_Audit_2026-09-22.md` — freeze of signature semantics and kernel compatibility.
- Existing `build_5up_space.py` corpus constructor — Unit: `lpf(N)`; Squares: `max{d:d|N and d<=isqrt(N)}`.

## 2. Preserve the original processions

For each integer `N >= 2`, the current coordinate meanings are:

| Procession | X | Y | Z |
| --- | --- | --- | --- |
| Unit | `N` | `lpf(N)` | `N / lpf(N)` |
| Inverse | `N` | `N / lpf(N)` | `lpf(N)` |
| Squares | `N` | `max{d : d|N, 1<=d<=isqrt(N)}` | `N / Y_Square(N)` |

For a prime `N`, define `lpf(N)=N`; hence the Unit point is `(N,N,1)`, the Inverse point is `(N,1,N)`, and the square-procession point is `(N,1,N)`.

**Do not** redefine Unit `Y` as the factorial magnitude index, factoradic digit, largest square-root divisor, or arbitrary divisor. The new construction must be *extensionally equal* to the original Unit and Squares functions.

## 3. Common all-integer modular zero support

Retain V4's primitive quotient/residual coordinate

`C(N,d)=(N // d, N % d)`, for `d >= 1`.

Define the finite detection domain and zero support for `N >= 2`:

\[
D_N=\{d\in\mathbb N:2\le d\le\lfloor\sqrt N\rfloor\},\qquad
Z_N=\{d\in D_N:N\bmod d=0\}.
\]

This construction does not request an existing prime list. Equivalently, `d in Z_N` iff `C(N,d)` has zero residual in the detection domain. It may be evaluated incrementally from ordinary modular coordinates; materializing the full modular signature out to `N` is **not** required for the detector.

### 3.1 V4 Unit / first-owner projection

\[
Y_{\rm unit}^{\rm V4}(N)=
\begin{cases}
N,& Z_N=\varnothing,\\
\min Z_N,& Z_N\ne\varnothing,
\end{cases}
\qquad
Z_{\rm unit}^{\rm V4}(N)=N/Y_{\rm unit}^{\rm V4}(N).
\]

When `Z_N` is empty, `N` is prime: if it were composite, it would have a divisor between `2` and `isqrt(N)`. When nonempty, `min Z_N` is prime: any smaller nontrivial divisor of that minimum would also divide `N`, contradicting minimality. Thus:

\[
\boxed{Y_{\rm unit}^{\rm V4}(N)=\operatorname{lpf}(N)}.
\]

### 3.2 V4 Squares / last-zero projection

\[
Y_{\square}^{\rm V4}(N)=
\begin{cases}
1,& Z_N=\varnothing,\\
\max Z_N,& Z_N\ne\varnothing,
\end{cases}
\qquad
Z_{\square}^{\rm V4}(N)=N/Y_{\square}^{\rm V4}(N).
\]

This is exactly the existing Procession of Squares: select the closest lower factor to the square root, **not** the next prime factor. `Y_Square <= Z_Square`; perfect-square detection is the separate equivalence

\[
\boxed{Y_{\square}=Z_{\square}\iff \operatorname{isqrt}(N)^2=N}.
\]

### 3.3 Example

For `N=72`, `isqrt(72)=8` and `Z_72={2,3,4,6,8}`. The first zero gives `Y_Unit=2`, `Z_Unit=36`; the last gives `Y_Square=8`, `Z_Square=9`. Neither construction requires an input prime set. For `N=49`, `Z_49={7}` and the square coordinates are `(49,7,7)`. For prime `N=97`, `Z_97=empty` and the Unit coordinates are `(97,97,1)`.

## 4. Link to all-integer first-owner layers

Define owner layers over `U_B={2,...,B}` for **all potential stage indices** `2<=d<=B`:

\[
E_d(B)=\{m\in U_B:d\mid m\ \land\ \forall j\,(2\le j<d\Rightarrow j\nmid m)\}.
\]

The extraction algorithm need only **execute** stages through `isqrt(B)` to detect all composite `m<=B`; the wider domain for the layer predicate allows the exact theorem `E_d(B) nonempty iff d is prime`, for `2<=d<=B`. This distinguishes the definition's range from the algorithm's cutoff.

For a composite `N`, the unique owner stage in the detection prefix equals `min Z_N`, hence the Unit Y-coordinate. Prime `N` survives the detection prefix and takes `Y=N` by the established Unit convention. Unique horizontal ownership may be paired with V4's exponent fibers without changing it.

## 5. Factorial structures are optional derived relations, not prerequisites

Keep these separate:

1. **Magnitude bracket:** `k! <= N < (k+1)!`; strict brackets and endpoints handled explicitly. It locates `N` for two-sided forward/reverse coset work.
2. **Factorial divisor pillar:** largest `j` with `j! | N`, and multiplier `M_F=N/j!`; not the magnitude pillar.
3. **Factoradic address:** additive factorial-wave decomposition and modular addition transport.
4. **Vertical exponent fiber:** powers dividing `N` or the stripped multiplier, retaining multiplicity after first ownership.

When a factorial anchor actually resets modulus `d`, it can transport the corresponding modular coordinate exactly. A numerical factorial bracket alone does **not** imply a reset for every `d<=isqrt(N)`; use the actual divisibility hypothesis. Treat improved computational speed and improved Anti-Shield capacity bounds as open experimental questions.

## 6. Suggested Lean adapter and theorem sequence

Implement new definitions in a separate namespace/module first; preserve current declarations until equivalence is compiled.

- `V4ZeroSupport.lean`: finite detection domain, zero-residual support and first/last zero with empty-set defaults.
- `V4UnitProcession.lean`: construct `unitYV4` and `unitZV4` without referring to `Nat.Prime` or a precomputed prime `Finset` in the constructors.
- `V4SquareProcession.lean`: construct `squareYV4`, `squareZV4` from the same zero support.
- `V4FirstOwnerBridge.lean`: connect the minimum detection zero to the V4 unique first owner and connect empty detection support to high-stage survivors.
- `V4ProcessionCompatibility.lean`: prove `unitYV4 N = Nat.minFac N` (for `N>=2`), `unitZV4 N = N / Nat.minFac N`, and `squareYV4 N = existingSquareY N` for the actual existing kernel definition; then prove the inverse and full-5UP coordinate projections agree.
- `V4FactorialSignatureAdapter.lean` (only as needed): transport the common zero support using proved factorial-reset hypotheses; attach factoradic/vertical relations without changing XYZ.

For natural-number subtraction, include bounds or use integer/ZMod representations; do not silently saturate `A-k` when `k>A`. No `sorry`, added mathematical axioms, `decide` or `native_decide` as theorem-closing substitutes. Record compilation provenance and `#print axioms` on key bridge results.

**Compatibility acceptance criterion:** all old Unit/Inverse/Squares values agree for every `N>=2` in theorem statements; finite tests independently check reference outputs, but tests do not replace the theorems.

## 7. Experimental acceptance gates

A small self-test should independently compare old and new constructors over bounded intervals and edge cases: `2,3,4,9,25,49,72,77,97`, primes and composite squares, and factorial/bracket endpoints. Compare first/last zero, `N=Y*Z`, `Y_Square<=Z_Square`, and square detection with `isqrt`. Verify owner layers are disjoint and empty at composite stage labels; retain factoradic and exponent data as sidecars.

After the constructors agree, benchmark an all-integer first-owner/segmented implementation against the current precomputed-prime LPF implementation. Measure runtime, memory, and logging size rather than assuming one is faster.

For Track B, use this common signature to tag base survivors and conditional tail eliminations with a **single first owner** and retain vertical exponent data separately. The target remains an independent inequality `T(E)<=B(E,m,Delta)<K_base(E)`. Exact disjoint accounting alone is not that inequality; it does not prove Goldbach.

## 8. Proposal status and preservation

This is a **proposal to refactor the construction**, not a claim that the Unit Procession's meaning has changed, V4 modules compiled, a prime-factor search became faster, or the Anti-Shield bound was established. Keep all existing ledger documents intact (copy-only); integrate only after proof and exact-regression checks.
