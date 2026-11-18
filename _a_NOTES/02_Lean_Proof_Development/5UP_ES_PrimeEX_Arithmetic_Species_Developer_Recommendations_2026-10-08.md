# 5UP / Track F Exact Sets — PrimeEX, Exponent Fields, and Constructive Arithmetic Species

**ES developer recommendations and mathematical research checkpoint**  
**Date:** 2026-10-08 (America/Phoenix)  
**Scope:** Full October 8 discussion on semiprime/composite counting, greatest-proper-factor progression, ES species #1–#8, historical September 21–25 exponential modular research, and proposed four-field `PrimeEX` / `PrimeX` signature.  
**Status legend:** **EXACT IDENTITY** = provable arithmetic fact; **PROPOSED INTERFACE** = design target, not claimed compiled; **OPEN ES BRIDGE** = mathematical work remaining for the Goldbach-facing kernel.  

## 0. Executive recommendations

1. **Preserve the distinction between owner and terminal prime.** The canonical Unit/Geometric Procession is `X=N`, `Y=LPF(N)`, `Z=N/Y`; `Z` is the **greatest proper factor** and may be composite. Repeatedly applying `Z` removes the least prime factor and eventually reaches a prime `P_n`. The terminal prime happens to equal the greatest prime factor, but it is **not** the immediate owner. Do not replace the `Z` parent relation with a greatest-prime-factor ownership relation.
2. **Retain all eight ES species through exact exponent signatures.** The squarefree branches have exact binomial populations; species #5 has two disjoint orientations, each with `n-1` members per terminal `P_n`. #8 has **closed finite identities at every fixed multiplicative depth and every fixed exponent signature**. Its *Goldbach-domain-truncated* population and constraints remain research problems.
3. **Define `PrimeEX_p(N)=(Q,r,eQ,er)` with a precise two-step quotient/remainder contract.** `er=0` is a valid *second power divisibility test only if `r=0`*. `eQ` is the second quotient—not the numerical exponent by itself—but recursively determines all further depth. Derive the exponent from consecutive zero residuals and connect it to existing `FiveUP.HasExactScaleDepth`.
4. **Keep two historical exponent meanings distinct.** September 21's derived **vertical exponent** is `max{k : B^k | N}` (after any canonical offset is removed). September 25's **generative exponent** indexes a family `X_E=M B^E+C` and its modular phase. One can be recovered from the other under normalization conditions, but they are not interchangeable.
5. **Treat “modulo one” as a historical metadata slot, never a changed modulo operation.** `N mod 1 = 0`. Suggested typed fields: `scaleExponent`, `verticalExponent`, `primeExponent`, `exponentSignature`, `exponentPhase`; do not overload `eQ` to mean exponent depth.
6. **Prove arithmetic counting before asserting ES12C capacity.** The combinatorial identities count products by factor depth, not the numbers present in a specific bounded, parity-filtered, reflected MUR physical domain. ES12C still needs exact finite truncation and a universal occupation/capacity separation.

## 1. Canonical definitions and prior interpretation corrections

Let `P_1=2 < P_2=3 < … < P_n` be the first `n` primes. For every integer `N>=2`:

- `LPF(N)` is its least prime factor.
- `Z(N)=N/LPF(N)` is the greatest **proper** divisor of `N` when `N` is composite. For a prime, `Z(N)=1` algebraically, but the prime is treated as the terminal node.
- `Z(N)/N=1/LPF(N)` for all `N>=2`. It is the **normalized** greatest-factor coordinate, not `Z(N)` itself, that is reciprocal to the LPF.
- `Omega(N)=sum_p v_p(N)` is total prime-factor multiplicity; `omega(N)=|{p:p|N}|` is distinct prime support size; `lambda(N)` is the multiset of positive prime valuations sorted descending.
- `W=2(Y+Z)` is the corrected canonical geometric perimeter. Oriented Goldbach endpoints `(M-R,M+R)` are different objects from the factor rectangle `(Y,Z)`; preserve both.

### Exact parent and child structure

The unique **parent** of a composite `N` is `Z(N)`. Its prime-factor sequence is removed in nondecreasing order. It ends at `P_n`, the greatest prime factor of the original number. We can therefore **index the root family** by `P_n` while keeping `Z` as the ownership mechanism.

Conversely, if `A>=2` is a current node, its distinct children in the full factor tree are `A*q` for primes `q <= LPF(A)`. Requiring `q < LPF(A)` restricts to the squarefree branch **when the parent is already squarefree**. Equality `q=LPF(A)` opens repeated-prime branches. Each child has one and only one `Z` parent, so ordered multiplication permutations are not counted as distinct trees.

Example with terminal root `P_4=7`:

- Squarefree: `7 -> 35 -> 105 -> 210` corresponds to append `5,3,2` in nonincreasing order.
- Repeated smaller prime: `7 -> 14 -> 28` for `28=2^2*7`.
- Repeated anchor prime: `7 -> 49 -> 98` for `98=2*7^2`.

**Corrections to earlier discussion:** (i) greatest **prime** factor is not the owner; (ii) square factors must be excluded when counting squarefree descendants; (iii) `(n-1)^x` and `(n-1)(n-2)…` count ordered selections and generally double-count integer products; (iv) zero second residual alone does not establish exponent depth; (v) global factor-depth counts are not automatically exact bounded Goldbach pair counts.

## 2. Exact counts for species #1–#7

All table counts below refer to **distinct integers having terminal prime/root `P_n`** (equivalently, greatest prime factor `P_n`), **without a numerical upper bound**. Let `k=Omega(N)` count prime factors **with multiplicity**, and use `binom(a,b)=0` when `b<0` or `b>a`.

| ES # | Arithmetic species | Exponent signature | Factor depth `k` | Exact count at root `P_n` | Qualification |
|---:|---|---|---:|---|---|
| 1 | Prime | `(1)` | 1 | **1** | The root `P_n` itself. |
| 2 | Mixed semiprime | `(1,1)` | 2 | **`n-1`** | `P_n*p_i` for `i<n`; square omitted. |
| 3 | Prime square | `(2)` | 2 | **1** | `P_n^2`. |
| 4 | Simple three-factor composite | `(1,1,1)` | 3 | **`C(n-1,2)`** | Three *distinct* primes. |
| 5 | Squarelike three-factor composite | `(2,1)` | 3 | **`2(n-1)`** | Two disjoint orientations, `n-1` each. |
| 6 | Prime cube | `(3)` | 3 | **1** | `P_n^3`. |
| 7 | Higher squarefree complex | `k` copies of 1 | `k>=4` | **`C(n-1,k-1)`** | Zero when `k>n`. |

### Species #5: why the full count is `2(n-1)`

The user's `n-1` observation is **exact for each orientation**:

- Repeated smaller prime: `p_i^2 * P_n`, `i<n` — `n-1` products.
- Repeated root prime: `p_i * P_n^2`, `i<n` — `n-1` products.

Their union comprises the entire exponent-signature `(2,1)` species at terminal root `P_n`, hence `2(n-1)`. For `P_n=7`: `28,63,175` and `98,147,245`, respectively. The first family has immediate `Z` parents `14,21,35`; the second has `Z` parent `49`. The distinction is useful for owner-depth analysis.

### Squarefree recursion (species #2, #4, #7)

For `S(n,k)=# {N: GPF(N)=P_n, Omega(N)=omega(N)=k}`:

```
S(n,1) = 1
S(n,k) = sum_{j=1}^{n-1} S(j,k-1)       (k>=2)
         = binom(n-1,k-1).
```

The user's falling product counts *ordered* distinct selections: `(n-1)(n-2)…(n-k+1)`. Divide by `(k-1)!` to count unique commutative products. The unique `Z` tree can instead enumerate them directly in canonical prime order, with no posthoc deduplication.

The total finite squarefree population rooted at `P_n` (including the prime) is:

```
sum_{k=1}^n S(n,k) = 2^(n-1).
```

### Example: `P_4=7`

| Depth / class | Count | Examples |
|---|---:|---|
| `k=1`, prime | 1 | `7` |
| `k=2`, mixed semiprime | 3 | `14,21,35` |
| `k=2`, prime square | 1 | `49` |
| `k=3`, squarefree | 3 | `42,70,105` |
| `k=3`, squarelike `(2,1)` | 6 | `28,63,98,147,175,245` |
| `k=3`, prime cube | 1 | `343` |
| `k=4`, squarefree | 1 | `210` |

The `k=3` species sum is `3+6+1=10`, consistent with the full depth-3 population formula developed below.

## 3. Species #8: exact finite identities (resolved algebraically; physical trimming remains open)

The named ES species #8 is **higher repeated-prime complex**, whose factor-depth `k>=4` has at least one repeated prime: `Omega(N)>omega(N)`. Its full exponent partition, not a single squarelike flag, is authoritative. There are infinitely many possible depths over unbounded integers, but **every fixed depth is finite and has a closed-form count** at fixed terminal root.

### 3.1 Exact count for any fixed exponent signature

Let `lambda=(e_1,...,e_d)` be a multiset of `d` positive exponents, total `k=sum e_i`, sorted descending. Let `m_a` be the multiplicity of exponent value `a` in `lambda`. Then:

```
C(n,lambda) = binom(n-1,d-1) * d! / product_{a>=1} (m_a!).
```

**Proof:** include mandatory root prime `P_n`, choose `d-1` distinct lower prime bases, and assign exponent multiset `lambda` to those `d` chosen bases. Assignment count is the multiset-permutation number `d! / product m_a!`. Unique factorization makes all products distinct. This also proves ES #1–#7 at once.

Selected depth-4 signatures:

| Signature | Class | Count at root `P_n` |
|---|---|---|
| `(1,1,1,1)` | Higher squarefree (#7) | `C(n-1,3)` |
| `(2,1,1)` | One squared base + two singleton bases | `3*C(n-1,2)` |
| `(2,2)` | Two squared distinct bases | `n-1` |
| `(3,1)` | One cubed base + one singleton | `2(n-1)` |
| `(4)` | Pure fourth power | `1` |

For `P_4=7`, these give `1+9+3+6+1=20` depth-4 products. The repeated-prime portion is `19`.

### 3.2 Exact total count by multiplicative depth

Let `A(n,k)` count **all** integers with terminal root `P_n` and `Omega(N)=k`, allowing repeated prime factors. It counts multisets of `k-1` extra primes chosen from the first `n` primes:

```
A(n,1) = 1
A(n,k) = sum_{j=1}^n A(j,k-1)
       = binom(n+k-2,k-1).
```

At depth `k>=4`, species #8 therefore has exact count:

```
R(n,k) = A(n,k) - S(n,k)
       = binom(n+k-2,k-1) - binom(n-1,k-1).
```

**Taxonomy decision:** The original #8 description includes the pure prime power `P_n^k` for `k>=4` (`lambda=(k)`). If the developer prefers to extend #3 and #6 to a separate **pure-power** category, then the *mixed repeated-prime* part of #8 is exactly:

```
R_mixed(n,k) = R(n,k) - 1     (k>=4).
```

This is an organizational refinement, not an additional mathematical uncertainty. The existing eight-way ES taxonomy should be preserved unless downstream modules intentionally adopt that split.

### 3.3 Generating-function compression of unbounded factor depths

As formal power series in an ordinary variable `t` that records `Omega`:

```
F_n(t) = sum_{k>=1} A(n,k) t^k = t/(1-t)^n
S_n(t) = sum_{k>=1} S(n,k) t^k = t(1+t)^(n-1)
R_n(t) = F_n(t) - S_n(t).
```

This is a **finite algebraic description of infinitely many exponent-depth coefficients**. It is not the same as a finite enumeration of integers up to an unbounded height. It is also not a residual period in modular arithmetic.

### 3.4 The actual open research for #8

The closed count above does **not** count only products within a finite target interval, with specified parity, with the `M-R`/`M+R` reflection relation, or within the ES `baseSafeSources`/`freshTailBlocked` candidate policies. Such restrictions must be implemented as exact **truncated species/owner cells**.

Research tasks:

- Define `SpeciesRootCell(n,lambda,H)` by exact product value `<=H`, with needed odd-source and MUR endpoint restrictions exposed separately.
- Use PrimeEX to derive exact valuations and identify repeated-prime branches, including `(2,1,1)`, `(2,2)`, `(3,1)`, `(4)`, and all partitions.
- Group by the canonical `Z` parent and prime-support/exponent signature to avoid overlap between proper-factor witnesses, repeated incidences, and first-owner labels.
- Where magnitude weighting is necessary, prove exact finite product or floor-count identities; never apply unbounded `C(n,lambda)` directly as a count of bounded physical rows.
- Derive stronger restrictions from phase, parent, parity, cutoff, or reflection, then test whether they support the ES12C global occupation/capacity certificate.

## 4. Proposed four-field PrimeEX signature (PrimeX alias)

The proposal extends the two-field modular signature at a **prime modulus** `p>=2`:

```
PrimeSig_p(N) = (Q, r)
Q  = N div p
r  = N mod p

PrimeEX_p(N) = (Q, r, eQ, er)
eQ = Q div p
 er = Q mod p
```

`eQ` and `er` are **second-level quotient and residual fields**, not automatically exponent and exponent remainder. Exact reconstruction:

```
N = p*Q + r
Q = p*eQ + er
N = p^2*eQ + p*er + r,
0 <= r < p, 0 <= er < p.
```

`PrimeEX` is best understood as one **two-level quotient/residual window** into the full modular quotient tower. An analogous structure can be defined for a composite base `B`, but keep the prime-specific ES interface typed separately from generic `ModEX_B`.

### 4.1 Exact meaning of zero residuals

For `N>0` and prime `p`:

| Test | Correct consequence |
|---|---|
| `r != 0` | `v_p(N)=0`. |
| `r = 0` | `v_p(N)>=1`. |
| `r = 0` and `er != 0` | `v_p(N)=1`. |
| `r = 0` and `er = 0` | `v_p(N)>=2`. |
| `r = er = 0` and `eQ mod p != 0` | `v_p(N)=2`. |
| `r = er = 0` and `eQ mod p = 0` | `v_p(N)>=3`. |

**Critical caveat:** `er=0` alone does not imply any factor `p` in `N`, because `r` might be nonzero. Example: for `N=12407`, `p=10` (generic-base demonstration), `Q=1240`, `r=7`, `eQ=124`, `er=0`; yet `10` does **not** divide `12407`. A prime-base example is `N=13`, `p=3`: `Q=4,r=1,eQ=1,er=1` (no zero); for `N=19`, `p=3`: `Q=6,r=1,eQ=2,er=0` (second residual zero without divisibility). This is why the first residual must be checked.

### 4.2 Computing exponent depth using `eQ`

Let `D_p(N)=v_p(N)` for prime `p`, `N>0`. The exact two-level recursion is:

```
D_p(N) = 0                if r != 0
       = 1                if r = 0 and er != 0
       = 2 + D_p(eQ)      if r = 0 and er = 0.
```

With `r=er=0`, `eQ=N/p^2>0`; recurse until the next nonzero residual. In full quotient-tower notation, exponent depth is the number of **initial consecutive zero residuals**:

```
Q_p^0(N)=N
Q_p^(j+1)(N)=floor(Q_p^j(N)/p)
R_p^j(N)=Q_p^j(N) mod p
D_p(N)=min {j>=0 : R_p^j(N) != 0}
      =max {j>=0 : p^j | N}.
```

For generic composite base `B>=2` this calculates `v_B(N)=max{e:B^e|N}`; it is **not** generally equal to any single prime valuation. `N=0` must be excluded from the maximal-depth function because every power divides zero.

### 4.3 PrimeEX examples

| `N` | `p` | `(Q,r,eQ,er)` | Additional check | Exact `v_p(N)` |
|---:|---:|---|---|---:|
| 180 | 2 | `(90,0,45,0)` | `45 mod 2 = 1` | 2 |
| 180 | 3 | `(60,0,20,0)` | `20 mod 3 = 2` | 2 |
| 180 | 5 | `(36,0,7,1)` | `er != 0` | 1 |
| 8 | 2 | `(4,0,2,0)` | `2 mod 2 = 0`; continue | 3 |
| 19 | 3 | `(6,1,2,0)` | `r != 0`: `er=0` is irrelevant | 0 |
| 7 | 7 | `(1,0,0,1)` | `er != 0` | 1 |

For `180=2^2*3^2*5`, PrimeEX yields the ES exponent signature `(2,2,1)` and `Omega=5`, `omega=3`, without needing an independent global factorization pass **provided a suitable prime-support candidate set is available**. In general, PrimeEX for just one prime cannot discover the full support; finding which primes to query is a separate problem.

### 4.4 Limits and benefits

- Four raw fields are a **two-level window**, not a constant-size encoding of arbitrarily large exponent depths by themselves. To recover depth above 2, iterate on `eQ` or store an independently certified depth.
- `(Q,r)` already determines `N`; `(eQ,er)` is redundant information arithmetically, but exposes useful second-level structure, permits local depth tests, and may accelerate repeated-modulus research.
- Parent/cofactor and exponent-depth information should be reconstructed from trusted quotient/residual APIs, not kept as inconsistent independent state.
- `PrimeEX_p` can help recognize square, cube, squarelike, and high-repeated-prime species; it does **not** alone prove an entire number prime or classify all primes without a support/completeness horizon.

## 5. September 21 exponent rules and historical “modulo one” field

These are **two complementary uses of exponent coordinates** in historical project notes and should be represented with distinct names.

### 5.1 Derived vertical depth (September 21 quotient-of-quotients)

The September 21 insight was that a base-power exponent is latent in the existing quotient/residual procession:

```
Q_B(N)=floor(N/B),  R_B(N)=N mod B
Q_B^j(N)=floor(N/B^j)
R_B(Q_B^j(N))=(floor(N/B^j) mod B).
```

For `N=M*B^e`, `B>=2`, `N>0`, and `B∤M`, the first `e` residuals are zero and the next is nonzero. Equivalently `e=max{k:B^k|N}`. This is the **vertical-shield/scale depth**. It has a horizontal counterpart: `N mod B^k=0` exactly when `B^k | N`.

For a composite anchor `B=prod_p p^(a_p)`, the largest whole-base power dividing a positive integer `N` is:

```
v_B(N) = min_{p|B} floor(v_p(N)/a_p).
```

For primorial `B` (each `a_p=1`), this reduces to the minimum valuation among supported anchor primes. An anchor multipler changes vertical valuations even if its horizontal zero-residue support remains fixed.

### 5.2 Generative exponent `E` (September 21–25 nested-anchor work)

The subsequent nested-anchor work also uses a **generative** exponent:

```
X_E = M*B^E + C.
```

For any modulus `m`, exactly:

```
X_E mod m = ((M mod m)*(B^E mod m) + C mod m) mod m.
```

If `p|B`, then for `E>=1` the residue modulo `p` is locked to `C mod p`. If `gcd(B,m)=1`, the exponent-phase is periodic and may be reduced modulo the multiplicative order `ord_m(B)`; for prime `p∤B`, `ord_p(B)` divides `p-1`. For moduli sharing factors with `B`, there may be an initial transient followed by a locked or periodic state, especially for prime-power moduli.

**Do not automatically equate the selected family index `E` with `v_B(X_E)`.** For affine families `C != 0` this can be false; the extracted depth belongs to `X_E-C` when a normalized representation is intended. A canonical `X=M B^E+C` with `0<=C<B` and `B∤M`, `X>C`, has maximal `E` for the shifted quantity `X-C`. Without normalization the same integer can admit non-unique descriptions.

Example from the September 21 record:

```
12407 = 124*10^2 + 7
X-C = 12400
12400 -> 1240 (remainder 0)
 1240 ->  124 (remainder 0)
  124 ->   12 (remainder 4)

Derived depth of 10 in X-C: 2; generative E: 2.
Derived depth of 10 in X itself: 0.
```

### 5.3 Historical slot is not a modulus

Literal ordinary arithmetic remains `N mod 1=0` and `QR_1(N)=(N,0)`. The historical **“modulo-one field”** was a useful metadata slot for exponent/valuation/generative scale information. It is neither a nonzero residue modulo 1 nor a new primitive arithmetic operation.

**Naming recommendation:**

| Field | Purpose | Formula / contract |
|---|---|---|
| `scaleExponent` | Index of an exponential family | `X_E=M*B^E+C` |
| `verticalExponent` or `verticalShieldDepth` | Divisibility depth of base `B` | `max{e:B^e|N}` on positive `N` |
| `primeExponent` | Prime factor multiplicity | `v_p(N)` |
| `exponentSignature` | Full ES species | sorted positive prime exponents |
| `exponentPhase` | Finite modular phase of an exponent | `E mod ord_m(B)` only when coprime |
| `eQ`, `er` | Second quotient/remainder window | `Q div p`, `Q mod p` |

## 6. Exact finite control of infinite exponents and what density does (not) provide

There is no finite maximum exponent over all positive integers; however **every bounded ES/Goldbach endpoint domain is finite**. If `2<=N<=H` then, for any prime `p`, `v_p(N)<=floor(log_p H)` and `Omega(N)<=floor(log_2 H)`. Thus all `lambda` occurring up to `H` can be enumerated by finitely many partitions, although that does not by itself optimize the enumeration.

The earlier suggestion to compress via **primality of exponents** can supply patterns but is not a canonical species classifier: for example exponents 4 and 6 are both composite, yet they produce distinct valuations, divisibility, and modular behavior. For determining whether an integer is a **perfect power**, use `gcd` of its positive prime exponents: an integer >1 is a nontrivial perfect power iff this gcd exceeds 1. That is a useful *projection* of the complete signature, not a replacement for it.

An important density distinction:

- **Pure perfect powers** (squares, cubes, etc.) have natural density 0.
- **Numbers with any repeated prime factor** are *not* density 0: their density is `1-1/zeta(2)=1-6/pi^2`, about 39.21% of positive integers.
- Among positive **odd** integers, the conditional proportion with some odd prime-square divisor is `1-8/pi^2`, about 18.94%.
- More generally, the proportion divisible by at least one `p^a`, for a fixed `a>=2`, is `1-1/zeta(a)`, which does approach zero as `a` grows.

These are global limiting statements and **cannot** replace finite interval/coset/Goldbach occupation counts. A fully elementary finite upper bound for the large-exponent tail is:

```
# {1<=N<=H : there is a prime p with p^a | N}
    <= sum_{p<=H^(1/a)} floor(H/p^a).
```

Restrict to odd primes for odd endpoints when appropriate. This can give a **certified bound**, but it generally overlaps prime-power classes and is not automatically an exact ES species partition.

## 7. Lean / API integration recommendation for the ES developer

### 7.1 Use existing kernel primitives first

From the Exact Species development reference, inspect and reuse rather than redefining:

- `FiveUP.midpointParitySpace`, physical endpoints and exact parity/radius bounds.
- `FiveUP.FactorialFirstOwner.IsFirstOwner` and the canonical LPF/first-owner/cofactor infrastructure.
- `FiveUP.quotientStep`, `quotientIter`, `quotientResidual`, and `FiveUP.HasExactScaleDepth` with `hasExactScaleDepth_iff`.
- Existing full prime support, `Omega`, `omega`, exponent-signature/state and arithmetic-species modules in cumulative Track F.
- `FiveUP.TrackF.ExactSpecies` (current namespace), ES11 occupation cells and ES12A depth-compatibility relations.
- ES12B `occupation_gap_of_baseSafe_capacity` / related conditional global bridge.
- Track C GPF, fresh-tail, factor-capacity, and owner-spectrum modules where applicable; their GPF rail is a **supplementary label**, not a replacement for the `Z` parent.

As recorded in the October 8 ES12C document, ES3–ES11 are cumulative within the accepted ES12A source; ES12B is installed separately. Proposed PrimeEX modules must **not** assume that historical filename-by-filename ES3–ES11 source targets are separately imported. ES12C1's audit/interface was prepared with Lean gate pending in that document; do not describe PrimeEX or the counting theorems here as already kernel-certified.

### 7.2 Candidate definitions (pseudocode; **not compiled Lean**)

```lean
-- Namespace and field names are candidates; reconcile with the live kernel.
-- Require 2 <= p for the intended prime/divisor semantics.
structure PrimeEXState where
  Q  : Nat
  r  : Nat
  eQ : Nat
  er : Nat

def primeEX (N p : Nat) : PrimeEXState :=
  let Q := N / p
  { Q := Q, r := N % p, eQ := Q / p, er := Q % p }

-- Theorem goals for p >= 2:
-- N = p^2 * (primeEX N p).eQ + p*(primeEX N p).er + (primeEX N p).r
-- p^2 | N <-> r = 0 AND er = 0
-- p^e | N AND NOT p^(e+1) | N <-> exact quotient-tower zero-depth = e
-- for prime p: exact quotient-tower depth = native prime exponent of N

-- Separate (candidate) specifications, NOT identical representations:
-- verticalExponent B N: largest power B^e dividing positive N
-- scaleExponent B M C X E: X = M * B^E + C (normalize to derive E)
-- speciesRootCell n lambda H: finite number/value cutoff and exact species
```

Note that plain `Nat / 0` and `Nat % 0` are defined in Lean but **not** part of the intended mathematical signature; require `2<=p` in theorem interfaces and/or put the modulus restriction in a bundled structure. Likewise restrict exponent-depth theorems to `N>0`.

### 7.3 Suggested proof units and gates

**Gate PEX-1 — Four-field algebra (low risk).** Define PrimeEX and prove reconstruction, residual bounds, two-level divisibility equivalence, and compatibility with the canonical `(Q,r)` signature. Add counterexamples to the false `er=0 -> exponent>=2` rule.

**Gate PEX-2 — Depth equivalence (low/medium risk).** Prove the recursive depth formula, uniqueness, termination on positive `N`, and equivalence to `HasExactScaleDepth` at prime bases. For composite bases prove `v_B(N)` separately; do not conflate with prime valuation.

**Gate PEX-3 — Species equivalence (medium risk).** Show that the valuations recovered from PrimeEX produce the *same* `(Omega,omega,lambda)` and same `ArithmeticSpecies` as the currently installed ES signatures. Reuse, rather than fork, the authoritative species classification. Tests must include primes, squares, cubes, squarelike, high squarefree, and high repeated patterns.

**Gate CNT-1 — Unique greatest-factor parent (low/medium risk).** Prove `LPF(N)` is prime, `Z(N)` is the greatest proper divisor of a composite, and `N = LPF(N)*Z(N)`; establish uniqueness of the parent and controlled termination at a prime. Characterize children as `q<=LPF(A)` with the squarefree refinement when applicable.

**Gate CNT-2 — Root/depth counting (medium risk).** Define finite families indexed by terminal prime `P_n` and `Omega=k`; prove both `S(n,k)=binom(n-1,k-1)` and `A(n,k)=binom(n+k-2,k-1)`, including recurrences and edge cases `n=1`, `k>n` for squarefree. Prove pattern-level `C(n,lambda)` using a canonical support/exponent bijection; derive the #8 repeated count as a corollary.

**Gate CNT-3 — Magnitude-truncated exact species cells (research).** Add `H` bounds and MUR-specific source/endpoint predicates *explicitly*. Verify that the resulting cells partition the finite integer/source/physical universe specified by the theorem, rather than transposing counts from an unrelated domain.

**Gate ES12C-PEX — Capacity/occupation research (open).** Feed PrimeEX owner/exponent/cofactor information and certified high-exponent tails into the accepted ES12A/ES12B occupation/capacity bridge. Preserve shared-prime versus disjoint-support cases, parity/radius restrictions, diagonal and source-prime endpoint rules, cube cutoffs, first-owner versus full-incidence distinctions, and repeated hits/overlap credit. Require a **universal** independently proved strict margin; a finite audit of cases is only experimental support.

### 7.4 Non-negotiable development policy

- No custom axioms, `sorry`, or `native_decide`; audit transitive axioms using the project's approved foundation profile.
- Do not duplicate canonical definitions under different theorem names without bridge/equivalence lemmas.
- The exact domain (all integers, odd endpoints, physical radii, lower prime source set, PrefixSet, etc.) must appear explicitly in theorem contracts.
- A CRT/full-period identity cannot be substituted for an exact short-interval MUR count.
- In tests and theorem names, distinguish `GPF` auxiliary labels from `Z` greatest-proper-factor ownership.

## 8. Concrete finite research and regression tests

1. **Combinatorial counts:** Enumerate first `n=1..8` primes and `k=1..8` via nonnegative exponent vectors with root exponent >=1. Compare (a) total `A(n,k)`, (b) squarefree `S(n,k)`, and (c) every enumerated partition `lambda` against `C(n,lambda)`. Include `n=1` and `k>n`.
2. **PrimeEX reconstruction:** Check `N=p^2*eQ+p*er+r` and the zero-depth equivalences for a range of positive integers and `p` from `2..19`. Include tests where `er=0` but `r!=0`.
3. **Ownership uniqueness:** For every composite in a finite bound, compute `Z=N/LPF(N)`, verify the parent is greatest proper divisor and that reverse generation with `q<=LPF(parent)` yields a unique path.
4. **Squarelike placement:** Check `(2,1)` separately as `p_i^2*P_n` and `p_i*P_n^2`, not just one `n-1` class. Check `(2,1,1)`, `(2,2)`, `(3,1)`, `(4)` at depth 4.
5. **Truncated/coset comparisons:** Retain owner, exponent signature, parity, product magnitude, MUR pair side and target. Quantify where unrestricted combinatorial counts differ from physical endpoint-cell counts.
6. **Exponent-phase regression:** Compare modular generation `(M B^E+C) mod m` against residue propagation; separate coprime periods from noncoprime transient/locked regimes; do not use exponent phase as a substitute for valuation depth.
7. **ES12C independent validation:** Compare proposed count/capacity bounds with baseline `baseSafeSources`, `freshTailBlocked`, `freshTailFirstMoment`, exact owner/overlap credits and cube cutoff. Freeze policies before examining pair outcomes. Retain failed/negative margins.

**Validation performed for this memo:** An independent exponent-vector enumeration verified the `C(n,lambda)` formula for **377 distinct root/signature/depth cases** across `n=1..8`, `k=1..8`, and verified **64** total/squarefree-count cases. An independent PrimeEX test verified two-field and four-field reconstruction, the `r=er=0` iff `p^2|N` condition, and recursive exponent depth for **18,000** `(base,N)` pairs (`base=2..19`, `N=1..1000`). All checked cases passed. These are finite implementation sanity checks, not Lean proofs or substitutes for universal theorems.

A useful exact small-case fixture at root `P_4=7` is:

```
Depth k=1: A=1, S=1, repeated=0
Depth k=2: A=4, S=3, repeated=1
Depth k=3: A=10, S=3, repeated=7 = squarelike 6 + cube 1
Depth k=4: A=20, S=1, repeated=19
```

## 9. Recommended integration order, acceptance criteria, and status

**Proposed order:** PrimeEX algebra -> native depth bridge -> species equivalence -> `Z` parent/root proofs -> unrestricted cardinalities (#1–#8) -> truncated exact cells -> experimental trimming -> ES12C capacity/occupation applications.

**Minimal acceptance criteria:** All formulas proven under explicit domain assumptions; every integer classified uniquely; no double count of repeated-prime orientation; exponent extraction agrees with native scale depth; inverse product construction equals `Z` ownership; derived signatures agree with existing ES; all finite cells have disjointness/exhaustiveness/cardinality theorems; build and axiom gates pass; any arithmetic estimate used toward Goldbach is proved for every midpoint in its stated domain, not inferred from samples.

**Recorded Track F status from 2026-10-08 checkpoints:** ES12A exact occupation/depth compatibility accepted, ES12B conditional capacity bridge accepted/imported; ES12C universal arithmetic construction remains open. A contemporaneous ES12C1 research note reports pilot arithmetic/finite tests and an eight-lemma interface package pending user-kernel Lean gate. The present memo introduces **candidate** additional PrimeEX and counting goals; it is not itself an ES12C closure or Lean compilation receipt.

## 10. Important downstream applications and limitations

- **ES arithmetic:** PrimeEX gives an exact two-level view of prime-power depth; pattern-count identities cover all eight species and permit a canonical `Z` tree with no permutation collisions.
- **Goldbach:** Map arithmetic species on each oriented physical endpoint pair. The distinguished `(prime,prime)` cell is Goldbach; a non-PP tiling must be analyzed under exact size, parity, and reflected phase constraints. Unrestricted factor-depth counts alone cannot rule out a hypothetical full non-PP occupation.
- **Track C:** Proper-factor witnesses and greatest-prime-factor rails may refine cells; ensure ownership labels and source-only exceptions are not mistaken for disjoint populations.
- **5iBER/HPC:** Quotient windows and zero-bit maps may provide compact, reproducible **metadata**, but redundant `eQ,er` do not mathematically compress a full integer by themselves; encoding gain must be measured end-to-end. Factorial divisor depth from older 5iBER codecs is not the same as an individual prime valuation.
- **Track B/Flicker:** An exponent phase may represent infinitely many generative exponent steps by a finite period for each coprime modulus; prime-power/noncoprime regimes need explicit preperiods and locking tests. This is a distinct notion of “compress infinity” from counting all multiplicative-depth families.
- **Ancillary mathematics:** The closed counts and ordinary generating functions are immediate candidates for formalized finite combinatorial theorems. Any new claim about Goldbach, Twin Primes, or short-window density requires separate proofs.

## 11. Decision log: what is exact, what remains research

| Assertion | Status | Required handling |
|---|---|---|
| `Z(N)=N/LPF(N)` is the greatest proper divisor for composite `N` | **EXACT IDENTITY** | Prove/bridge to current Unit geometry. |
| The `Z`-parent chain terminates at the greatest prime factor | **EXACT IDENTITY** | The root label is not the parent/owner. |
| Species #1–#7 table counts | **EXACT IDENTITY** | Fix #5 to two `n-1` orientations. |
| Any fixed `lambda` has count `C(n,lambda)` | **EXACT IDENTITY** | Formalize via support/exponent bijection. |
| Species #8 has exact total fixed-depth count `R(n,k)` | **EXACT IDENTITY** | Keep finite bounded-cell trimming distinct. |
| PrimeEX reconstruction and zero-residual rules | **EXACT IDENTITY** | `er=0` requires `r=0` for repeated divisibility. |
| `eQ` alone equals exponent depth | **INCORRECT AS STATED** | `eQ` is recursive quotient; depth is consecutive-zero count. |
| Historical modulo-one slot is nonzero modular arithmetic | **INCORRECT** | Literal `mod 1` is always zero. |
| Exponent phase finite for fixed coprime modulus | **EXACT IDENTITY** | Use multiplicative order; noncoprime needs transient. |
| All higher repeated-prime classes have small global density | **NOT GENERALLY TRUE** | Large exponent *tails* shrink; all nonsquarefree numbers have positive density. |
| New counts/PrimeEX force universal ES12C occupation gap | **OPEN ES BRIDGE** | Need strict arithmetic/finite-domain compatibility theorem. |

## 12. Source record / research provenance

This memo synthesizes the **entire October 8 conversation** plus the related research/checkpoint files below, inspected from the project's connected Google Drive. Links point to the existing research record and are not proof of a new Lean integration.

1. [5UP / 5iBER Exact Arithmetic Species — Lean Development Path (2026-10-07)](https://drive.google.com/file/d/1xDHhHaO3rbYh9giytwNDd7ssSULSyNdi/view) — canonical Unit geometry, native exponent signatures, eight species and ES0–ES12 plan.
2. [Track F ES12A Accepted Checkpoint (2026-10-08)](https://drive.google.com/file/d/1fc8umx9x8ddQn-ptWfhdqyYkoJXLhvW6/view) — occupation/depth compatibility, exact gap definitions.
3. [Track F ES12B Import Accepted Checkpoint (2026-10-08)](https://drive.google.com/file/d/1Qxu3X_YzIjjVpGboO5gAdc1Fkl1gFT-y/view) — ES12B capacity bridge and cumulative source/import status.
4. [Track F ES12C Research Goals (2026-10-08)](https://drive.google.com/file/d/1ck4YFt8hUnyeqXFIUjAjhlkP913rIkXy/view) — exact finite capacity policies, first-moment/credit research, ES12C1 open gate.
5. [5UP Exponential Modular Space Conversation Checkpoint (2026-09-21)](https://drive.google.com/file/d/1UU4E87pFAGcA4b39EZK8uI-ZLdwp4jeS/view) — quotient-of-quotients insight, zero-residual depth and affine exponent representation.
6. [5UP Nested Anchor–Counter–Exponent Phase System (2026-09-25)](https://drive.google.com/file/d/1VdTMOBCgU_FqBB38OeqNTCmUhW_2wOq2/view) — generative exponent, modular phase cycles, factorial/primorial anchor transport.
7. [5UP Factorial Reset — Updated Definitions (2026-09-22)](https://drive.google.com/file/d/1NRMm79qYaaXybxkIPPffGwjFqpsR9864/view) — quotient tower, vertical shield, correction of historical modulo-one usage.
8. [5UP ForReview Canonical Definitions (2026-10-05)](https://docs.google.com/document/d/1VTZIqZfspjfaDOfrWIKpgRbUKLCK4XJf/edit) — ownership/phase/valuation distinctions and the nonstandard modulo-one warning.
9. [5UPC 5iBER V2.1 README](https://drive.google.com/file/d/121f7O6zm7IukLBDju3LPxldieoi6UEiQ/view) — codec-specific factorial divisor depth, which must not be mistaken for prime valuation.

---

**Developer handoff summary:** Implement `PrimeEX` as an exact two-stage quotient/residual signature; derive depth from the quotient tower and bridge it to the native ES exponent signature. Prove the root/depth and per-signature counting identities, including finite formulas for all of species #8. Then address **value-bounded, parity-filtered, physically reflected** ES cells and the independent universal ES12C capacity/occupation inequality. Preserve greatest-**proper**-factor `Z` ownership and the historical generative-vs-valuation exponent distinction throughout.
