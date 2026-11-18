---
title: "5UP Track F ESR2 — Accepted Arithmetic Theorems, Identities and Methods"
date: "2026-10-13"
timezone: "America/Phoenix"
version: "1.0"
status: "Accepted receiving-kernel compilation and foundation audit"
kernel_reference: "FiberSpace-Oct13_v64_CMB"
package: "5UP_TrackF_ESR2_v0_2_0"
host_receipt: "20261014T010829282972Z"
documentation_language: "Neutral, affirmative, hypothesis-explicit"
---

# Track F ESR2 accepted arithmetic record

## 1. Acceptance and arithmetic range

The receiving-kernel run accepted ESR2 on October 13, 2026, America/Phoenix.
The supplied evidence contains 20 successful execution stages and 1,136
ordered foundation reports. ESR2 contributes 45 public theorem reports:
28 ES activation reports and 17 EX depth reports. Its ES source also contains
two auxiliary proof lemmas whose proofs are incorporated into the audited
public declarations. The public inventory comprises 44 parameterized
universal theorems and one fixed exact arithmetic identity.

**Universal arithmetic, to infinity:** every parameterized theorem recorded
below holds for all natural-number parameter choices satisfying its displayed
hypotheses. This includes arbitrary eligible carriers, prime roots, support
counts, multiplicities, anchor values and height parameters. Each height-bound
theorem holds for every admissible height H, with its family at that height
defined by the stated finite construction.

**Fixed exact arithmetic:** `primorial_30_depth_collision` certifies the
displayed identities and divisibility facts for the fixed integers 9 and 39.

**Bounded exact arithmetic controls:** the accompanying deterministic Python
controls cover all 9,999 integers from 2 through 10,000, together with the
specified shifted-floor, anchor-depth and power-bracket cases in section 5.

The theorem records retain their exact hypotheses, identities, inequalities,
carrier types and methods. Universal quantification, height-parameterized
families, fixed identities and finite arithmetic controls have explicit range
labels throughout this record.

## 2. Receiving evidence

| Evidence | Verified result |
|---|---|
| Host receipt | `20261014T010829282972Z/TrackF_ESR2_summary.json` |
| Receipt time, UTC | `2026-10-14T01:08:29.282972Z` |
| Receiving source snapshot | `FiberSpace-Oct13_v64_CMB` |
| Workstation project | `/home/js-one/Fork/FiberSpaceCombined` |
| Receiving registry | 484 Lean libraries |
| Deployment mode | Accepted compiled staging |
| Build, audit and consumer stages | 20, each with exit status 0 |
| Ordered foundation reports | 1,136 |
| New ESR2 public reports | 45 |
| Preserved active Lean/configuration files | 526 |
| Sum of recorded stage durations | 203.524 seconds |
| Peak recorded process-group PSS | 6,897,598,464 bytes |
| CPU affinity | Six cores, indices 0–5 |
| Receiving compiler | Lean `4.35.0-rc3` |
| Mathlib revision | `3cb72cfd416d1b5ec4b930d67648ef036a5df24f` |

Every ordered report was independently compared with its designated source
inventory. Every report's logical foundations belong to the approved
Lean/Mathlib basis `{propext, Classical.choice, Quot.sound}`. The before/after
active-source inventories agree with each other and the reviewed receiving
pins. Each supplied compiled artifact matches its recorded SHA-256.

| Audit suite | Accepted reports |
|---|---:|
| Existing ES | 642 |
| Track A exact prefix owner ledger | 10 |
| Track A exact placed prefix | 17 |
| Track A restricted frame | 18 |
| Track A signed target advance | 26 |
| Accepted staged Track A sources | 182 |
| Current Track BC | 147 |
| ESR1 signature-choice realization | 49 |
| ESR2 bounded signature activation | 28 |
| ESR2 bounded depth coordinates | 17 |
| **Total** | **1,136** |

The receiving consumer resolves the accepted signature realization,
root/depth catalog completeness, generated/native family equality, normalized
signature catalog membership, exact exponent residue equivalence and
below-cap visibility interfaces.

## 3. Native definitions and parameter conventions

All arithmetic parameters are natural numbers. Prime indices are zero-based:
`primeAt 0 = 2`, `primeAt 1 = 3`. Write

\[
S(n)=\operatorname{nativePrimeSupport}(n),\qquad
v_q(n)=\operatorname{nativeExponentValue}(n,q),
\]
\[
\omega(n)=|S(n)|,\qquad
\Omega(n)=\sum_{q\in S(n)}v_q(n),\qquad
g(n)=\operatorname{nativeGreatestPrimeFactor}(n).
\]

For `n ≥ 2`, the accepted reconstruction interface gives

\[
n=\prod_{q\in S(n)}q^{v_q(n)}.
\]

For eligible prime index s and support count k, define

\[
P(s,k)=\prod_{i=0}^{k-1}\operatorname{primeAt}(s+i).
\]

The supported-prime floor b is certified by `b ≤ q` for every `q ∈ S(n)`.
Index eligibility is certified separately by `primeAt s ≤ q` for every
supported prime. A fixed GPF index r specifies `g(n) = primeAt r`.

`Nat.log b H` is the natural-number logarithm used by Mathlib. Its power
adjunction supplies the accepted logarithmic ceilings. Natural-number
subtractions retain Lean's truncated-subtraction convention. The native
inequality `omega(n) ≤ Omega(n)` certifies the support/multiplicity ordering.

### 3.1 Descending shape

`normalizedNativeShape n` is the descending merge sort of the exact exponent
list indexed by increasing native prime support. It retains every repeated
entry. Its accepted properties give

\[
\operatorname{length}(\operatorname{shape}(n))=\omega(n),\qquad
\sum\operatorname{shape}(n)=\Omega(n),\qquad a\ge1
\]

for every entry a in that shape. The full native profile retains the prime
labels associated with those exponent values.

### 3.2 Root/depth catalogs

`boundedRootShapes H s r b` contains the pairs `(k,m)` satisfying

\[
1\le k\le m\le\operatorname{Nat.log}(b,H),\quad
s+k\le r+1,\quad b^m\le H,\quad
\operatorname{primeAt}(r)P(s,k-1)\le H.
\]

`activatedRootShapes H s r b` applies the additional aggregate filter

\[
b^{m-k}P(s,k)\le H.
\]

Both catalogs are constructed from declared arithmetic parameters and finite
range/filter operations. Their cardinalities are bounded by
`(Nat.log b H + 1)^2`.

For every carrier with `2 ≤ n ≤ H`, `b ≥ 2`, the certified support floor,
the stated prime-index eligibility and `g(n) = primeAt r`, the exact pair
`(omega(n), Omega(n))` belongs to both catalogs.

### 3.3 Native and generated families

`eligibleNativeFamily p k m H s b` contains the integers `2 ≤ n ≤ H` with
GPF p, distinct support count k, total multiplicity m, index eligibility s
and supported-prime floor b.

`generatedActivatedFamily` starts with ESR1's exact support/exponent-cut
choices and their distinct realized integers. It applies the same height and
support guards together with the accepted signature-floor bound. The
receiving theorem proves equality of these two finite integer families for
prime p and `1 ≤ k ≤ m`.

Their accepted upper count is

\[
\binom{\operatorname{generatorCount}(p)-1}{k-1}
\binom{m-1}{k-1}.
\]

`activatedSignatureCatalog` is the finite image of the generated family under
descending native shape normalization. Every eligible native member supplies
a member of that signature catalog, and its cardinality has the same
binomial upper bound. These counts refer to finite integer carriers and
normalized exponent signatures, respectively.

### 3.4 EX coordinates

For anchor B, define the visible prime depth

\[
V(n,q,B)=\min(v_q(n),v_q(B)).
\]

For prime q and positive n and B, the accepted threshold equivalence is

\[
a\le V(n,q,B)\quad\Longleftrightarrow\quad
q^a\mid n\ \land\ q^a\mid B.
\]

Below the anchor depth, the visible depth equals the full native exponent.
At the anchor depth, equality with the cap is equivalent to
`v_q(B) ≤ v_q(n)`. Every prime power dividing B is preserved by the anchor
residual:

\[
(n\bmod B)\bmod q^a=n\bmod q^a.
\]

Exact native exponent a is characterized by zero residue at `q^a` and
nonzero residue at `q^(a+1)`. Height H independently bounds that exponent by
`Nat.log q H` under the prime, positive-carrier and height hypotheses.

## 4. Universal arithmetic methods and derived formulas

### 4.1 Aggregate support/multiplicity floor — to infinity

For every `n ≥ 2`, every certified supported-prime floor b and every eligible
prime index s,

\[
b^{\Omega(n)-\omega(n)}P(s,\omega(n))\le n.
\]

**Method:** retain one copy of each supported prime, write the remaining
exponent as `v_q(n)-1`, sum the remaining exponents using finite-sum
subtraction, apply the supported-prime lower bound to those powers, apply
the consecutive-prime product bound to the distinct support, and finish with
exact native product reconstruction.

The universal arithmetic specializations are

\[
2^{\Omega(n)-\omega(n)}P(0,\omega(n))\le n
\quad(n\ge2),
\]
\[
3^{\Omega(n)-\omega(n)}P(1,\omega(n))\le n
\quad(n\ge2\text{ and }n\text{ odd}).
\]

These formulas instantiate the received aggregate theorem using the
supported-prime floors 2 and 3 and their respective index eligibility.

### 4.2 Logarithmic depth ceiling — to infinity

For every `2 ≤ n ≤ H`, every `b ≥ 2`, and every certified supported-prime
floor b,

\[
\Omega(n)\le\operatorname{Nat.log}(b,H).
\]

**Method:** the accepted native product floor gives `b^Omega(n) ≤ n ≤ H`;
Mathlib's power/logarithm adjunction yields the ceiling.

The support bound `omega(n) ≤ Omega(n)` and the finite catalog constructions
then give catalog completeness for every admissible height H and GPF root.

### 4.3 Signature normalization — to infinity

For every native carrier, descending normalization preserves the exponent
list as a permutation, preserves its length and sum, and retains its positive
entries. **Method:** merge-sort permutation and order certificates, finite
support reindexing and the accepted positivity of supported native exponents.

### 4.4 Exact finite-family realization — arbitrary height

For every prime p, every `1 ≤ k ≤ m`, and all height, eligibility and floor
parameters, the eligible native family equals the corresponding generated
activated family. **Method:** ESR1's exact native membership equivalence,
elementwise finite-set extensionality and the accepted native signature floor.

The binomial upper counts follow by finite filtering and the ESR1 exact choice
count. The normalized catalog upper count follows by finite-image
cardinality. The inactive-group hypothesis supplies an empty native-family
certificate through catalog completeness.

### 4.5 Native exponent and anchor coordinates — to infinity

The accepted EX identities apply throughout the natural-number domains
specified in their formal statements. **Methods:** Euclidean quotient and
residual reconstruction, the divisibility/zero-residue equivalence, exact
prime-power valuation bounds, nested modular reduction for dividing moduli,
minimum-order identities and power/logarithm adjunction.

For every `q ≥ 2` and `H ≥ 1`, the unique size bracket is

\[
q^a\le H<q^{a+1},\qquad a=\operatorname{Nat.log}(q,H).
\]

The associated quotient/residual identity exactly reconstructs H using
modulus `q^Nat.log(q,H)`.

## 5. Exact arithmetic controls and fixed instances

The deterministic controls use integer trial-division factorization, integer
power comparisons, complete finite permutations of the displayed exponent
tuples, and exact quotient/remainder arithmetic.

| Control population | Exact range or count |
|---|---|
| Integer species census | Every integer `2 ≤ n ≤ 10,000`; 9,999 integers |
| Shifted support floors | 18,330 eligible cases at `(start,b) = (0,2), (1,3), (2,5)` |
| Anchor/prime depth cases | 16,000 cases: `1 ≤ n ≤ 1,000`, anchors `{1,30,60,720}`, primes `{2,3,5,7}` |
| Prime-power thresholds per anchor | Exponents from 0 through `v_q(B)+1` |
| Size brackets | 60 cases: 12 specified heights and five prime bases |
| Prime equality instance | Endpoint 3 with prime divisor 3 |
| Activation boundary instances | Depth-two floor 9 at heights 8 and 9 |

The size-bracket heights are
`{1,2,8,9,30,60,81,135,225,315,720,1000}` and the prime bases are
`{2,3,5,7,13}`.

### 5.1 Sorted odd-prime assignment products

| Exponent shape | Exact product on the first eligible odd primes | Value |
|---|---|---:|
| `(4)` | `3^4` | 81 |
| `(3,1)` | `3^3 * 5` | 135 |
| `(2,2)` | `3^2 * 5^2` | 225 |
| `(2,1,1)` | `3^2 * 5 * 7` | 315 |

For each displayed shape, exact integer arithmetic evaluates the product and
complete exponent-assignment permutations recover the same minimum on
those bases. The accepted native signature-floor interfaces receive these
shape minima under their eligible-support hypotheses.

### 5.2 Fixed primorial-residue identity

\[
9\bmod30=39\bmod30=9,\qquad
v_3(9)=2,\qquad v_3(39)=1.
\]

The named Lean theorem certifies equal residues modulo 30, divisibility of 9
by `3^2`, and the residue distinction `39 mod 9 = 3`. The native
exponent values above follow from the exact factorizations `9=3^2` and
`39=3*13`. **Method:** kernel-checked arithmetic normalization for the named
identity, together with exact finite integer factorization for its displayed
valuation instances.

## 6. Complete public theorem statements and methods

The next sections reproduce all 45 public theorem signatures from the
accepted ESR2 sources. Formal membership complements, divisibility frontier
conditions and nonzero hypotheses retain their exact mathematical symbols.
Each accompanying description states the established result affirmatively.

The ES namespace is `FiveUP.TrackF.ExactSpecies.BoundedActivationESR2`.
The EX namespace is `FiveUP.TrackF.ExactSpecies.BoundedDepthESR2`.

All parameterized signatures carry universal natural-number quantification,
to infinity, under the displayed hypotheses. The fixed 9/39 identity carries
its displayed exact arithmetic scope.

### TrackF_ES_BoundedSignatureActivation

Namespace: `FiveUP.TrackF.ExactSpecies.BoundedActivationESR2`.

#### 1. `normalizedNativeShape_perm`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem normalizedNativeShape_perm (n : ℕ) :
    (normalizedNativeShape n).Perm (List.ofFn (sortedNativeExponent n))
```

**Proof method:** Merge-sort permutation certificate applied to the exact native exponent list.

#### 2. `normalizedNativeShape_length`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem normalizedNativeShape_length (n : ℕ) :
    (normalizedNativeShape n).length = omega5UP n
```

**Proof method:** Permutation preserves list length; the finite support index has length omega5UP n.

#### 3. `normalizedNativeShape_descending`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem normalizedNativeShape_descending (n : ℕ) :
    (normalizedNativeShape n).SortedGE
```

**Proof method:** The descending merge-sort order certificate supplies SortedGE.

#### 4. `sortedNativeExponent_sum`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem sortedNativeExponent_sum (n : ℕ) :
    (List.ofFn (sortedNativeExponent n)).sum = bigOmega5UP n
```

**Proof method:** Finite-list summation is reindexed through the native support order embedding, yielding the defining native multiplicity sum.

#### 5. `normalizedNativeShape_sum`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem normalizedNativeShape_sum (n : ℕ) :
    (normalizedNativeShape n).sum = bigOmega5UP n
```

**Proof method:** Permutation invariance of list sum is composed with the exact sorted-native-exponent sum.

#### 6. `normalizedNativeShape_positive`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem normalizedNativeShape_positive (n : ℕ) :
    ∀ a ∈ normalizedNativeShape n, 1 ≤ a
```

**Proof method:** Permutation preserves membership; each represented supported prime has native exponent at least one.

#### 7. `native_aggregate_floor`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem native_aggregate_floor {n b start : ℕ} (hn : 2 ≤ n)
    (hFloor : ∀ p ∈ nativePrimeSupport n, b ≤ p)
    (hEligible : ∀ p ∈ nativePrimeSupport n, primeAt start ≤ p) :
    b ^ (bigOmega5UP n - omega5UP n) * primeBlockProduct start (omega5UP n) ≤ n
```

**Proof method:** Split each positive native exponent into one retained prime and its remaining power; bound remaining powers by b, distinct prime products by the eligible consecutive-prime block, and reconstruct n exactly.

#### 8. `native_depth_le_log_height`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem native_depth_le_log_height {n H b : ℕ}
    (hn : 2 ≤ n) (hHeight : n ≤ H) (hb : 2 ≤ b)
    (hFloor : ∀ p ∈ nativePrimeSupport n, b ≤ p) :
    bigOmega5UP n ≤ Nat.log b H
```

**Proof method:** Compose the accepted uniform product floor with n <= H, then apply Nat.le_log_of_pow_le.

#### 9. `native_depth_le_height`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem native_depth_le_height {n H b : ℕ}
    (hn : 2 ≤ n) (hHeight : n ≤ H) (hb : 2 ≤ b)
    (hFloor : ∀ p ∈ nativePrimeSupport n, b ≤ p) :
    bigOmega5UP n ≤ H
```

**Proof method:** Induction establishes m <= 2^m; supported-prime power monotonicity and the accepted product floor transfer this bound through n <= H.

#### 10. `native_support_count_le_depth`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem native_support_count_le_depth (n : ℕ) :
    omega5UP n ≤ bigOmega5UP n
```

**Proof method:** Finite summation of the lower bound one for every supported native exponent bounds the support cardinality by total multiplicity.

#### 11. `boundedRootShapes_card_le`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem boundedRootShapes_card_le (H start r b : ℕ) :
    (boundedRootShapes H start r b).card ≤ (Nat.log b H + 1) * (Nat.log b H + 1)
```

**Proof method:** A filtered finite product has cardinality bounded by the product of the two logarithmic-range cardinalities.

#### 12. `mem_boundedRootShapes_iff`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem mem_boundedRootShapes_iff {H start r b k m : ℕ} :
    (k, m) ∈ boundedRootShapes H start r b ↔
      k ≤ Nat.log b H ∧ m ≤ Nat.log b H ∧ 1 ≤ k ∧ k ≤ m ∧
      start + k ≤ r + 1 ∧ b ^ m ≤ H ∧
      primeAt r * primeBlockProduct start (k - 1) ≤ H
```

**Proof method:** Expand finite filter, product and range membership; simplify the resulting natural-number inequalities.

#### 13. `native_shape_mem_boundedRootShapes`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem native_shape_mem_boundedRootShapes
    {n H start r b : ℕ}
    (hn : 2 ≤ n) (hHeight : n ≤ H) (hb : 2 ≤ b)
    (hRoot : nativeGreatestPrimeFactor n = primeAt r)
    (hEligible : ∀ p ∈ nativePrimeSupport n, primeAt start ≤ p)
    (hFloor : ∀ p ∈ nativePrimeSupport n, b ≤ p) :
    (omega5UP n, bigOmega5UP n) ∈ boundedRootShapes H start r b
```

**Proof method:** Combine logarithmic depth, positive support, support/multiplicity order, eligible-prime rank, uniform power floor and GPF/consecutive-support floor.

#### 14. `not_mem_boundedRootShapes_of_depth`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem not_mem_boundedRootShapes_of_depth
    {H start r b k m : ℕ} (h : H < b ^ m) :
    (k, m) ∉ boundedRootShapes H start r b
```

**Proof method:** The catalog power inequality supplies the depth-exclusion certificate under the displayed strict height hypothesis.

#### 15. `not_mem_boundedRootShapes_of_rank`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem not_mem_boundedRootShapes_of_rank
    {H start r b k m : ℕ} (h : r + 1 < start + k) :
    (k, m) ∉ boundedRootShapes H start r b
```

**Proof method:** The catalog rank inequality supplies the rank-exclusion certificate under the displayed strict rank hypothesis.

#### 16. `not_mem_boundedRootShapes_of_minimum`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem not_mem_boundedRootShapes_of_minimum
    {H start r b k m : ℕ}
    (h : H < primeAt r * primeBlockProduct start (k - 1)) :
    (k, m) ∉ boundedRootShapes H start r b
```

**Proof method:** The root/support product inequality supplies the minimum-exclusion certificate under the displayed strict height hypothesis.

#### 17. `native_shape_mem_two`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem native_shape_mem_two
    {n H start r : ℕ} (hn : 2 ≤ n) (hHeight : n ≤ H)
    (hRoot : nativeGreatestPrimeFactor n = primeAt r)
    (hEligible : ∀ p ∈ nativePrimeSupport n, primeAt start ≤ p) :
    (omega5UP n, bigOmega5UP n) ∈ boundedRootShapes H start r 2
```

**Proof method:** Instantiate native catalog completeness with the universal supported-prime floor two.

#### 18. `native_shape_mem_three`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem native_shape_mem_three
    {n H start r : ℕ} (hn : 2 ≤ n) (hHeight : n ≤ H) (hOdd : Odd n)
    (hRoot : nativeGreatestPrimeFactor n = primeAt r)
    (hEligible : ∀ p ∈ nativePrimeSupport n, primeAt start ≤ p) :
    (omega5UP n, bigOmega5UP n) ∈ boundedRootShapes H start r 3
```

**Proof method:** Instantiate native catalog completeness with the odd-carrier supported-prime floor three.

#### 19. `native_signature_active_under_height`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem native_signature_active_under_height
    {n H start : ℕ} (hn : 2 ≤ n) (hHeight : n ≤ H)
    (hEligible : ∀ p ∈ nativePrimeSupport n, primeAt start ≤ p) :
    nativeSignatureFloor n start ≤ H
```

**Proof method:** Compose the accepted native signature-floor inequality with the carrier height inequality.

#### 20. `fixed_root_signature_active_under_height`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem fixed_root_signature_active_under_height
    {n H g start : ℕ} (hn : 2 ≤ n) (hHeight : n ≤ H)
    (hg : g ∈ nativePrimeSupport n)
    (hEligible : ∀ p ∈ (nativePrimeSupport n).erase g, primeAt start ≤ p) :
    fixedRootSignatureFloor n g start ≤ H
```

**Proof method:** Compose the accepted fixed-root signature-floor inequality with the carrier height inequality, retaining the selected supported root and tail eligibility.

#### 21. `activatedRootShapes_subset`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem activatedRootShapes_subset (H start r b : ℕ) :
    activatedRootShapes H start r b ⊆ boundedRootShapes H start r b
```

**Proof method:** Finite filtering supplies inclusion in the underlying root/depth catalog.

#### 22. `activatedRootShapes_card_le`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem activatedRootShapes_card_le (H start r b : ℕ) :
    (activatedRootShapes H start r b).card ≤ (Nat.log b H + 1) ^ 2
```

**Proof method:** Compose finite-set cardinality monotonicity with the root/depth catalog bound and rewrite the product as a square.

#### 23. `native_shape_mem_activatedRootShapes`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem native_shape_mem_activatedRootShapes {n H start r b : ℕ}
    (hn : 2 ≤ n) (hHeight : n ≤ H) (hb : 2 ≤ b)
    (hRoot : nativeGreatestPrimeFactor n = primeAt r)
    (hEligible : ∀ p ∈ nativePrimeSupport n, primeAt start ≤ p)
    (hFloor : ∀ p ∈ nativePrimeSupport n, b ≤ p) :
    (omega5UP n, bigOmega5UP n) ∈ activatedRootShapes H start r b
```

**Proof method:** Combine native root/depth catalog completeness with the aggregate support/multiplicity floor and the declared height.

#### 24. `eligibleNativeFamily_eq_generated`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem eligibleNativeFamily_eq_generated (p k m H start b : ℕ)
    (hp : Nat.Prime p) (hk : 1 ≤ k) (hkm : k ≤ m) :
    eligibleNativeFamily p k m H start b =
      generatedActivatedFamily p k m H start b hp hk hkm
```

**Proof method:** Apply finite-set extensionality, ESR1 exact signature-carrier membership and the accepted signature-floor inequality to identify both finite carrier families.

#### 25. `eligibleNativeFamily_card_le`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem eligibleNativeFamily_card_le (p k m H start b : ℕ)
    (hp : Nat.Prime p) (hk : 1 ≤ k) (hkm : k ≤ m) :
    (eligibleNativeFamily p k m H start b).card ≤
      (FiveUP.TrackA.PrimorialPopulationV060.generatorCount p - 1).choose (k - 1) *
        (m - 1).choose (k - 1)
```

**Proof method:** Finite filtering bounds the eligible native family by ESR1 bounded native cardinality, which receives the exact binomial choice count.

#### 26. `eligibleNativeFamily_empty_of_inactive`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem eligibleNativeFamily_empty_of_inactive {H start r b k m : ℕ}
    (hb : 2 ≤ b) (hInactive : (k, m) ∉ activatedRootShapes H start r b) :
    eligibleNativeFamily (primeAt r) k m H start b = ∅
```

**Proof method:** Native catalog completeness transfers the displayed inactive-group certificate into an empty finite native family.

#### 27. `native_shape_mem_activatedSignatureCatalog`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem native_shape_mem_activatedSignatureCatalog {n p k m H start b : ℕ}
    (hp : Nat.Prime p) (hk : 1 ≤ k) (hkm : k ≤ m)
    (hn : n ∈ eligibleNativeFamily p k m H start b) :
    normalizedNativeShape n ∈ activatedSignatureCatalog p k m H start b hp hk hkm
```

**Proof method:** Use generated/native family equality and exhibit the native carrier as the finite-image representative of its normalized shape.

#### 28. `activatedSignatureCatalog_card_le`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem activatedSignatureCatalog_card_le (p k m H start b : ℕ)
    (hp : Nat.Prime p) (hk : 1 ≤ k) (hkm : k ≤ m) :
    (activatedSignatureCatalog p k m H start b hp hk hkm).card ≤
      (FiveUP.TrackA.PrimorialPopulationV060.generatorCount p - 1).choose (k - 1) *
        (m - 1).choose (k - 1)
```

**Proof method:** Finite-image cardinality is bounded by generated-family cardinality; generated/native equality then transfers the binomial family bound.

### TrackF_EX_BoundedDepthCoordinates

Namespace: `FiveUP.TrackF.ExactSpecies.BoundedDepthESR2`.

#### 29. `quotient_residual_exact`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem quotient_residual_exact (n B : ℕ) :
    B * (n / B) + n % B = n
```

**Proof method:** Mathlib Nat.mod_add_div, with commutative rearrangement, gives exact Euclidean reconstruction.

#### 30. `power_visible_iff_zero_residue`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem power_visible_iff_zero_residue (n q a : ℕ) :
    q ^ a ∣ n ↔ n % (q ^ a) = 0
```

**Proof method:** Mathlib Nat.dvd_iff_mod_eq_zero identifies divisibility with zero residual at the chosen prime power.

#### 31. `exact_power_frontier_iff_residues`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem exact_power_frontier_iff_residues (n q a : ℕ) :
    (q ^ a ∣ n ∧ ¬ q ^ (a + 1) ∣ n) ↔
      (n % (q ^ a) = 0 ∧ n % (q ^ (a + 1)) ≠ 0)
```

**Proof method:** Apply the divisibility/residue equivalence at the current power and successor power to identify the exact frontier.

#### 32. `anchor_residue_preserves_power`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem anchor_residue_preserves_power {n B q a : ℕ} (h : q ^ a ∣ B) :
    n % B % (q ^ a) = n % (q ^ a)
```

**Proof method:** Apply Nat.mod_mod_of_dvd using the certified prime-power divisor of the anchor.

#### 33. `anchor_power_dvd_iff_residue`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem anchor_power_dvd_iff_residue {n B q a : ℕ} (h : q ^ a ∣ B) :
    q ^ a ∣ n ↔ (n % B) % (q ^ a) = 0
```

**Proof method:** Compose anchor residue preservation with the prime-power zero-residue equivalence.

#### 34. `native_exponent_frontier_iff`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem native_exponent_frontier_iff {n q a : ℕ}
    (hp : Nat.Prime q) (hn : n ≠ 0) :
    nativeExponentValue n q = a ↔ q ^ a ∣ n ∧ ¬ q ^ (a + 1) ∣ n
```

**Proof method:** Mathlib prime-power/padic-valuation equivalence translates both power conditions into exponent bounds; natural-number order yields equality.

#### 35. `native_exponent_iff_residues`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem native_exponent_iff_residues {n q a : ℕ}
    (hp : Nat.Prime q) (hn : n ≠ 0) :
    nativeExponentValue n q = a ↔
      n % (q ^ a) = 0 ∧ n % (q ^ (a + 1)) ≠ 0
```

**Proof method:** Compose exact native exponent characterization with the exact power-frontier residue equivalence.

#### 36. `visibleDepth_le_native`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem visibleDepth_le_native (n q B : ℕ) :
    visibleDepth n q B ≤ nativeExponentValue n q
```

**Proof method:** The defining minimum is bounded by its native-carrier argument.

#### 37. `visibleDepth_le_anchor`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem visibleDepth_le_anchor (n q B : ℕ) :
    visibleDepth n q B ≤ nativeExponentValue B q
```

**Proof method:** The defining minimum is bounded by its anchor argument.

#### 38. `visibleDepth_at_least_iff`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem visibleDepth_at_least_iff {n q B a : ℕ}
    (hp : Nat.Prime q) (hn : n ≠ 0) (hB : B ≠ 0) :
    a ≤ visibleDepth n q B ↔ q ^ a ∣ n ∧ q ^ a ∣ B
```

**Proof method:** Expand the minimum threshold into two exponent inequalities, then translate each into prime-power divisibility for the positive carrier and anchor.

#### 39. `visibleDepth_eq_native_below_cap`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem visibleDepth_eq_native_below_cap {n q B : ℕ}
    (h : visibleDepth n q B < nativeExponentValue B q) :
    visibleDepth n q B = nativeExponentValue n q
```

**Proof method:** Expand the minimum and use the strict below-cap inequality to identify its carrier-depth value.

#### 40. `visibleDepth_eq_cap_iff`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem visibleDepth_eq_cap_iff (n q B : ℕ) :
    visibleDepth n q B = nativeExponentValue B q ↔
      nativeExponentValue B q ≤ nativeExponentValue n q
```

**Proof method:** Expand the minimum and apply natural-number order to characterize equality with its anchor-depth value.

#### 41. `native_exponent_le_log_height`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem native_exponent_le_log_height {n q H : ℕ}
    (hp : Nat.Prime q) (hn : n ≠ 0) (hH : n ≤ H) :
    nativeExponentValue n q ≤ Nat.log q H
```

**Proof method:** The prime power at the native valuation divides the positive carrier; divisor size and carrier height bound that power, then logarithmic adjunction gives the exponent ceiling.

#### 42. `height_power_bracket`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem height_power_bracket {q H : ℕ} (hq : 2 ≤ q) (hH : 1 ≤ H) :
    q ^ Nat.log q H ≤ H ∧ H < q ^ (Nat.log q H + 1)
```

**Proof method:** Apply Mathlib lower power/log and strict successor power/log bounds at positive height and base at least two.

#### 43. `height_power_bracket_unique`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem height_power_bracket_unique {q H a : ℕ}
    (hLower : q ^ a ≤ H) (hUpper : H < q ^ (a + 1)) :
    a = Nat.log q H
```

**Proof method:** Apply Nat.log_eq_of_pow_le_of_lt_pow to the two displayed bracket inequalities.

#### 44. `bracket_quotient_residual`

**Arithmetic range:** Universal over natural-number parameters, to infinity, under the displayed hypotheses.

```lean
theorem bracket_quotient_residual (q H : ℕ) :
    q ^ Nat.log q H * (H / q ^ Nat.log q H) + H % q ^ Nat.log q H = H
```

**Proof method:** Instantiate exact quotient/residual reconstruction with modulus q^Nat.log(q,H).

#### 45. `primorial_30_depth_collision`

**Arithmetic range:** Fixed exact arithmetic at the displayed integers.

```lean
theorem primorial_30_depth_collision :
    9 % 30 = 39 % 30 ∧ (3 : ℕ)^2 ∣ 9 ∧ ¬ (3 : ℕ)^2 ∣ 39
```

**Proof method:** Kernel-checked norm_num arithmetic certifies the equal fixed residues and the displayed prime-power frontier facts.

## 7. Auxiliary proof lemmas — universal arithmetic, to infinity

The ES source contains the following two auxiliary lemmas. Their methods participate in the corresponding accepted public proof chains.

### `prod_uniform_powers`

```lean
private theorem prod_uniform_powers (s : Finset ℕ) (b : ℕ) (e : ℕ → ℕ) :
    (∏ p ∈ s, b ^ e p) = b ^ (∑ p ∈ s, e p)
```

**Arithmetic range:** Universal over the displayed natural-number, function and finite-set parameters, to infinity.

**Proof method:** Finite-set induction, product/sum insertion identities and pow_add identify a product of common-base powers with the power of the exponent sum.

### `exponent_le_two_pow`

```lean
private theorem exponent_le_two_pow (m : ℕ) : m ≤ 2 ^ m
```

**Arithmetic range:** Universal over the displayed natural-number, function and finite-set parameters, to infinity.

**Proof method:** Natural-number induction uses positivity of 2^m and the successor-power identity to establish the bound at every exponent.

## 8. Accepted source and artifact pins

The accepted source package is `5UP_TrackF_ESR2_v0_2_0.zip`. Its source and output custody is recorded below.

| Module | Source SHA-256 | Compiled artifact SHA-256 |
|---|---|---|
| `TrackF_ES_SignatureChoiceRealization` | `5cc1493632aad44f04c917e64ac516a845b2218e1e810750928f573d5ecf1f1c` | `d01453212276c5615fe1a3bfd791d36f7f5c51db482adb91b7aaed1057c2e7f9` |
| `TrackF_ES_BoundedSignatureActivation` | `14d32c1e76675d3b847086695b625d5de773489f9b3364a3132b1f2a88c81e30` | `57fc1fe72151b19299c53025683cb5b5bee8cb00f4fa0d5eafcba982a76d14be` |
| `TrackF_EX_BoundedDepthCoordinates` | `0c5e223c70cf620e42b547c326e90b58fe1406f5c077e00f50adca9969cb322d` | `bb5041fd33cd4e7fcc8754335fcb3e02c9b59d02d2f7806ae26664c99bcd5419` |

The host receipt, ordered audit logs, compiled artifacts, consumer log and before/after active-source inventories are contained in `20261014T010829282972Z.zip`. The supplied console transcript is `Pasted text(20261014-011352).txt`.

The accepted source package retains the complete Lean proof bodies, source inventories and deterministic finite-control methods. This record provides the exact public theorem statements, arithmetic ranges and proof methods for the 45 accepted ESR2 declarations, together with its two auxiliary proof lemmas.
