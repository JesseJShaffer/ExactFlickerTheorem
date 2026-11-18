# 5UP / MUR — Factorial Anchor → Reverse Coset → Primorial Bridge

**Ledger date:** 2026-09-22  
**Status:** Research / proof-development path  
**Purpose:** Test whether factorial anchors can replace prime-dependent primorial anchors at the foundational modular-geometry layer, while recovering the primorial arithmetically from exact quotient/residual signatures.

---

## 1. Core Idea

A primorial anchor

\[
P_n=\prod_{\substack{p\le n\\p\ \mathrm{prime}}} p
\]

is an exact modular reset for all prime moduli up to \(n\), but constructing it computationally requires identifying those primes first.

A factorial anchor

\[
F_n=n!
\]

requires no primality classification. It satisfies

\[
d\mid n!\qquad (1\le d\le n),
\]

so it is a universal modular reset for every modulus \(d\le n\).

The proposed bridge is:

\[
\boxed{
n!
\rightarrow
\text{reverse coset signatures}
\rightarrow
\text{exact divisor / primality classification}
\rightarrow
n\#
}
\]

This changes the construction order from “known primes → primorial → modular structure” to “prime-free factorial anchor → arithmetic signatures → primes → derived primorial.”

---

## 2. Epistemic Status

### Established arithmetic facts

1. For every integer \(d\) with \(1\le d\le n\),
   \[
   d\mid n!.
   \]

2. Therefore, for \(0\le k\le n\),
   \[
   n!-k\equiv -k\pmod d.
   \]

3. Hence
   \[
   d\mid(n!-k)\iff d\mid k.
   \]

4. For \(k\ge2\),
   \[
   k\text{ is prime}
   \iff
   \forall d,\;2\le d<k\Rightarrow k\bmod d\ne0.
   \]

5. In the full quotient/residual signature
   \[
   k=dq_d+r_d,\qquad 0\le r_d<d,
   \]
   every \(k\) has \((q_k,r_k)=(1,0)\) at modulus \(d=k\).  
   It is prime exactly when there is no earlier zero residual for \(2\le d<k\).

### Research hypotheses / proof obligations

- The existing 5UP/MUR reverse-coset and palindromic arguments may require only a common modular reset anchor, not the *minimal* primorial period.
- If so, \(n!\) may substitute for \(n\#\) through a significant portion of the current proof.
- Composite moduli in the factorial anchor are redundant as divisibility obstructions. This is harmless for exact zero/nonzero incidence, but may be unsafe for weighted density products or inclusion–exclusion unless redundancy is removed.
- The prime-indexed minimal generator layer should therefore be *derived* after the universal factorial layer rather than assumed at the beginning.

---

# Step-by-Step Research and Proof Path

## Step 1 — Freeze the Exact Definitions

Define the following objects independently of primality.

### 1.1 Factorial anchor

\[
F(n):=n!
\]

### 1.2 Full modular signature

For \(k\ge2\),

\[
\operatorname{Sig}(k)
=
\{(d,\lfloor k/d\rfloor,k\bmod d):2\le d\le k\}.
\]

Retain both **quotient** and **residual** fields.

### 1.3 Zero-residual support

\[
Z(k):=\{d:2\le d\le k,\;k\bmod d=0\}.
\]

### 1.4 Singular-terminal-zero property

\[
\operatorname{STZ}(k)
:\iff
Z(k)=\{k\}.
\]

Equivalent operational wording:

> The only quotient/residual element with residual \(0\) is the terminal \((1,0)\) element at modulus \(k\).

### 1.5 Reverse factorial coset signature

For \(k\le n\),

\[
\operatorname{RevSig}_n(k,d)
:=
(n!-k)\bmod d.
\]

Do **not** redefine the modulo-1 field or conflate it with a multiplier.

**Deliverable:** a notation/definition audit compatible with current 5UP, 5iBER, MUR, quotient/residual, and reverse-coset terminology.

---

## Step 2 — Prove the Universal Factorial Reset

Target theorem:

\[
2\le d\le n
\Rightarrow
d\mid n!.
\]

Then derive:

\[
(n!-k)\bmod d=(-k)\bmod d
\]

and, most importantly,

\[
(n!-k)\bmod d=0
\iff
k\bmod d=0.
\]

This is the exact bridge showing that reverse motion from the factorial anchor preserves the divisor-incidence pattern.

### Lean target lemmas

Possible theorem decomposition:

- `dvd_factorial_of_le`
- `reverse_factorial_mod_eq_neg`
- `reverse_factorial_zero_iff`
- `reverse_factorial_dvd_iff`

Prefer existing Mathlib factorial divisibility lemmas where available rather than reproving elementary factorial theory.

**Success criterion:** no `sorry`, no `decide`/`native_decide`, no custom axioms.

---

## Step 3 — Prove the Singular-(1,0) Primality Characterization

Formal target:

\[
\operatorname{STZ}(k)\iff \operatorname{Nat.Prime}(k)
\qquad(k\ge2).
\]

Forward direction:

- If an earlier modulus \(d\), \(2\le d<k\), has residual \(0\), then \(d\mid k\), so \(k\) is not prime.

Reverse direction:

- If \(k\) is composite, it has a proper divisor \(d\) with \(2\le d<k\), producing an additional zero-residual signature entry.

### Stronger form useful for the reverse coset

For \(n\ge k\ge2\),

\[
\operatorname{Prime}(k)
\iff
\forall d,\;2\le d<k
\Rightarrow
(n!-k)\bmod d\ne0.
\]

**Deliverable:** exact theorem connecting the reverse factorial coset to primality without a precomputed prime set.

---

## Step 4 — Derive the Prime Generator Set Arithmetically

Define

\[
G_n
=
\{k\in[2,n]:\operatorname{STZ}(k)\}.
\]

This definition uses only quotient/residual arithmetic.

Prove:

\[
k\in G_n\iff k\le n\land \operatorname{Prime}(k).
\]

Then:

\[
G_n=\{p\le n:p\text{ prime}\}.
\]

This should become the bridge between the universal modular layer and the prime-generator layer.

**Research question:** Can the existing `primeGenerators`, `prime_sieve_set`, or related 5UP definitions be refactored so that this arithmetic set is the construction and the `Nat.Prime` version is a proved characterization?

---

## Step 5 — Recover the Primorial from the Factorial Layer

Define the derived anchor

\[
P_F(n):=\prod_{k\in G_n}k.
\]

Prove

\[
P_F(n)
=
\prod_{\substack{p\le n\\p\text{ prime}}}p
=
n\#.
\]

This gives a certified arithmetic route:

\[
n!\rightarrow G_n\rightarrow n\#.
\]

### Secondary identity to research

\[
\operatorname{rad}(n!)=n\#.
\]

This is mathematically related but should be treated as a supporting identity, not as the primary construction if `rad` itself is defined through prime factors.

**Success criterion:** primorial recovery is a theorem, not an input assumption.

---

## Step 6 — Determine Exactly Where Minimal Period Is Required

Audit every current MUR/5UP theorem that uses a primorial anchor.

For each theorem classify the dependency as one of:

1. **Common-reset only**  
   Requires merely \(d\mid A\) for each active modulus \(d\).

2. **CRT / coprime-generator dependent**  
   Requires prime or pairwise-coprime moduli.

3. **Minimal-period dependent**  
   Requires the least common period, not merely a multiple.

4. **Density / weight dependent**  
   Uses products such as
   \[
   \prod_p(1-1/p)
   \]
   and therefore cannot simply replace primes by all integers.

5. **Geometric-coordinate dependent**  
   Uses only the location of zero/residual phase resets.

Create a theorem dependency table:

| Existing theorem/module | Current primorial use | Factorial substitute? | Additional bridge needed |
|---|---|---:|---|
| Reverse-coset symmetry | reset / phase | TBD | prove common-reset suffices |
| Palindromic residue structure | reset / periodicity | TBD | determine minimality requirement |
| CRT coordinate reconstruction | coprime structure | probably derived-prime layer | use \(G_n\) |
| Sieve density weights | prime-indexed weights | not directly | recover \(G_n\) first |
| LPF obstruction incidence | divisibility | likely candidate | prove exact equivalence |

**This audit is a central research task.**

---

## Step 7 — Research the Relevant Classical Structures

The objective is not to replace 5UP terminology, but to determine what existing mathematics can discharge proof obligations.

Research:

### 7.1 Factorial divisibility and common modular periods
- \(d\mid n!\) for \(d\le n\)
- \( \mathrm{lcm}(1,\dots,n)\mid n! \)
- common period vs minimal period

### 7.2 Primorials and square-free kernels
- primorial definition
- radical / square-free kernel of \(n!\)
- distinct prime divisors of \(n!\)

### 7.3 Reduced residue systems and wheel sieves
- residue classes coprime to a primorial
- relation between factorial-period residue geometry and prime-generated wheel periods

### 7.4 Chinese Remainder Theorem
- exactly which components require pairwise coprimality
- whether factorial geometry can be projected to a prime/coprime generator basis after \(G_n\) is derived

### 7.5 Divisor-lattice interpretation
- zero-residual locations as the divisor set of \(k\)
- terminal singular zero as an exact primality predicate

### 7.6 Jacobsthal-type gap functions
- only if useful to surviving-residue gap questions
- distinguish primorial Jacobsthal structure from claims about actual prime gaps

### 7.7 Formalization support in Mathlib
Search for existing Lean theorems for:
- divisibility of factorial
- `Nat.Prime` divisor characterizations
- modular arithmetic under subtraction
- products over filtered `Finset`s
- radical / prime-factor products if available
- LCM of initial intervals

**Research output:** a source/theorem map, not merely prose notes.

---

## Step 8 — Build a Small Exact Computational Experiment

Create a deterministic Python experiment for moderate \(n\) that:

1. Constructs \(n!\) without a prime list.
2. For every \(2\le k\le n\), computes the full quotient/residual signature.
3. Computes the reverse signature of \(n!-k\).
4. Verifies
   \[
   k\bmod d=0
   \iff
   (n!-k)\bmod d=0.
   \]
5. Classifies `STZ(k)`.
6. Compares `STZ(k)` with a trusted deterministic primality check for validation only.
7. Multiplies all `STZ(k)` values.
8. Confirms the product equals the conventionally computed primorial.

### Important experimental rule

The conventional prime test is a **validator**, not an input to the factorial-anchor construction.

### Additional measurements

- Number of redundant composite zero-residual moduli.
- Difference between \(n!\), \(\mathrm{lcm}(1,\dots,n)\), and \(n\#\).
- Period reduction when projecting from all moduli to the derived prime basis.
- Whether 5UP coordinates computed from zero/nonzero incidence are invariant under this projection.

---

## Step 9 — Test the Reverse-Coset / Palindromic Claim Precisely

Do not rely on visual symmetry alone.

For a common anchor \(A\) divisible by all active moduli, prove or disprove the exact coordinate relation:

\[
(A-k)\bmod d=(-k)\bmod d.
\]

Then state the corresponding residue reflection:

\[
r\mapsto
\begin{cases}
0,&r=0,\\
d-r,&r\ne0.
\end{cases}
\]

Determine which 5UP geometric claims depend only on this reflection and which depend on the primorial being a minimal CRT period.

**Deliverable:** a theorem-by-theorem symmetry audit.

---

## Step 10 — Integrate with 5iBER

Treat the factorial state as a higher-redundancy bundle and the prime-generator state as a reduced basis.

Candidate interpretation:

- **Factorial bundle:** all modular fibers \(d=2,\dots,n\).
- **Zero-support relation:** identifies exact divisor incidence.
- **STZ predicate:** selects irreducible/prime generators.
- **Prime projection:** projects the factorial bundle onto the prime-indexed fiber set.
- **Primorial anchor:** period of the reduced square-free prime layer.

Research whether this projection can be formulated as a 5iBER relation rather than as a separate ad hoc construction.

**Goal:** preserve 5UP as the umbrella framework and use 5iBER as the relational/fibered bridge.

---

## Step 11 — Integrate with the Current Lean Kernel

Recommended module sequence:

1. `FactorialAnchor.lean`
   - factorial reset
   - divisibility lemmas

2. `FactorialReverseCoset.lean`
   - reverse residue equivalence
   - zero-support preservation

3. `SignaturePrimality.lean`
   - full signature
   - singular terminal zero
   - equivalence with `Nat.Prime`

4. `DerivedPrimeGenerators.lean`
   - arithmetic generator set
   - equivalence to current prime set

5. `FactorialPrimorialBridge.lean`
   - product equality
   - derived primorial

6. `AnchorSubstitutionAudit.lean`
   - abstract “common reset anchor” interface where possible
   - instantiate with both factorial and primorial

7. Existing MUR/LPF modules
   - migrate only after theorem compatibility is demonstrated

### Kernel requirements

- No `sorry`
- No `axiom` introduced to bridge missing mathematics
- No `decide` / `native_decide` as proof substitutes
- Computational experiments remain outside the theorem kernel

---

## Step 12 — Refactor to an Abstract Anchor Interface if Successful

If the audit confirms that many lemmas use only common divisibility, define an abstract anchor property:

\[
\operatorname{CommonAnchor}(A,n)
:\iff
\forall d,\;2\le d\le n\Rightarrow d\mid A.
\]

Then prove:

- `CommonAnchor (n!) n`
- appropriate `CommonAnchor` theorem for the existing primorial/LCM anchor
- reverse-zero-support lemmas once at the abstract level

This would make the proof architecture stronger:

\[
\text{abstract anchor theorem}
\Rightarrow
\begin{cases}
\text{factorial instance}\\
\text{primorial instance}
\end{cases}
\]

and expose precisely where later theorems need the stronger prime/minimal-period structure.

---

# Research Questions to Resolve

1. Do the current reverse-coset lemmas require only a common reset, or the minimal primorial period?
2. Which palindromic claims survive unchanged when \(n\#\) is replaced by \(n!\)?
3. Can quotient information add useful structure beyond the zero-residual divisor support?
4. Can the derived generator set \(G_n\) replace direct use of `Nat.Prime` in the constructive layer?
5. Is \(\mathrm{lcm}(1,\dots,n)\) an advantageous intermediate anchor between \(n!\) and \(n\#\)?
6. Which MUR density arguments necessarily require prime-indexed weights?
7. Can the factorial bundle → prime projection be expressed naturally in 5iBER?
8. Does the existing LPF-stage kernel already contain abstractions that make the anchor substitution local rather than global?
9. Can the reverse-coset theorem be strengthened from zero-support equivalence to an exact quotient/residual transformation?
10. Does any claimed Goldbach coverage theorem accidentally depend on prime identification earlier than the new construction permits?

---

# Failure / Falsification Conditions

The factorial-anchor route should be considered unsuitable for a particular theorem if any of the following is demonstrated:

- The theorem needs the *minimal* period and fails for an arbitrary multiple of that period.
- Composite-modulus redundancy changes a weighted count that the theorem treats as exact.
- The proof requires pairwise coprime coordinates before the derived-prime projection is available.
- A quotient-sensitive relation is not preserved by the reverse factorial transformation even though zero-residual support is preserved.
- Replacing the primorial with the factorial alters a 5UP coordinate invariant essential to the theorem.

These are localization conditions, not reasons to discard the factorial construction globally.

---

# Immediate Next Actions

1. Search Mathlib for the exact factorial-divisibility and prime-divisor characterization theorem names.
2. Implement `FactorialAnchor.lean`.
3. Implement `FactorialReverseCoset.lean`.
4. Formalize `STZ`.
5. Prove `STZ ↔ Nat.Prime`.
6. Define `derivedPrimeGenerators`.
7. Prove equality with the current prime generator set.
8. Prove the derived product equals the existing primorial definition.
9. Audit the current reverse-coset/palindromic modules against an abstract `CommonAnchor`.
10. Run the exact Python comparison experiment.
11. Record which existing MUR modules can be generalized immediately.
12. Only then attempt substitution in the main Goldbach/MUR proof chain.

---

# Desired Outcome

A successful result would establish the following architecture:

\[
\boxed{
\text{integer arithmetic only}
\rightarrow
n!
\rightarrow
\text{full/reverse signatures}
\rightarrow
\text{divisor support}
\rightarrow
\text{prime generators}
\rightarrow
n\#
\rightarrow
\text{prime-indexed MUR geometry}
}
\]

The key gain is architectural: the foundational anchor can be constructed without first supplying the prime set, while the prime set and primorial are recovered as proved arithmetic consequences.
