# Step 1 Lean Handoff: Expanding Prime Signatures

Date: 2026-09-11

Target: add a self-contained Step 1 module to the existing 5UP-MUR-Space Lean project. Use no axioms and no `sorry`.

## Proof boundary

This module should prove exact one-endpoint generator identities only:

1. the floor pulse is a divisibility indicator;
2. a candidate in the generator window survives iff it is prime;
3. the first surviving offset is the next-prime gap;
4. phase coordinates obey an exact shift recurrence;
5. the domain-labelled expanding signature is injective on primes;
6. the complete hit set reconstructs multiplicity and least-prime ownership.

Do not assert that signature uniqueness implies Goldbach. The existing paired objects (`pairedObstructionOffsets`, `lpfSlice`, and the signed-defect ledger) remain downstream.

## Recommended module

Suggested filename: `Step1PrimeSignatures.lean`

Suggested namespace: `FiveUP.PrimeSignatures`

Import `Mathlib` first. Add narrower imports only after the file builds.

## Definition order

### 1. Floor pulse

```lean
def generatorPulse (q p d : ℕ) : ℕ :=
  (p + d) / q - (p + d - 1) / q
```

Primary theorem:

```lean
theorem generatorPulse_eq_indicator
    (q p d : ℕ) (hq : 0 < q) :
    generatorPulse q p d = if q ∣ p + d then 1 else 0 := by
  ...
```

Corollaries:

```lean
theorem generatorPulse_eq_one_iff_dvd ... :
    generatorPulse q p d = 1 ↔ q ∣ p + d := by ...

theorem generatorPulse_eq_zero_iff_not_dvd ... :
    generatorPulse q p d = 0 ↔ ¬ q ∣ p + d := by ...
```

Keep the positivity hypothesis explicit. Do not define the pulse at `q=0` as if it had divisibility semantics.

### 2. Active prime moduli

```lean
def activePrimeModuli (p : ℕ) : Finset ℕ :=
  (Finset.range p).filter Nat.Prime
```

Required membership theorem:

```lean
theorem mem_activePrimeModuli_iff (p q : ℕ) :
    q ∈ activePrimeModuli p ↔ Nat.Prime q ∧ q < p := by
  simp [activePrimeModuli]
```

### 3. Full and decision hit sets

```lean
def allWaveHits (p d : ℕ) : Finset ℕ :=
  (activePrimeModuli p).filter (fun q => q ∣ p + d)

def decisionHits (p d : ℕ) : Finset ℕ :=
  (allWaveHits p d).filter (fun q => q * q ≤ p + d)
```

Use `q*q ≤ n` instead of introducing square-root coercion issues prematurely.

Basic semantics:

```lean
theorem mem_allWaveHits_iff ... :
    q ∈ allWaveHits p d ↔ Nat.Prime q ∧ q < p ∧ q ∣ p + d := by ...

theorem mem_decisionHits_iff ... :
    q ∈ decisionHits p d ↔
      Nat.Prime q ∧ q < p ∧ q ∣ p + d ∧ q * q ≤ p + d := by ...
```

### 4. Survivor predicate and data

Use a proposition for proofs and a Boolean/Natural wrapper only for extraction:

```lean
def GeneratorSurvives (p d : ℕ) : Prop :=
  allWaveHits p d = ∅

def generatorSurvivorBit (p d : ℕ) : ℕ :=
  if GeneratorSurvives p d then 1 else 0
```

Reconstruction theorem:

```lean
theorem generatorSurvivorBit_eq_one_iff ... :
    generatorSurvivorBit p d = 1 ↔ GeneratorSurvives p d := by ...
```

### 5. Multiplicity and least owner

```lean
def waveMultiplicity (p d : ℕ) : ℕ :=
  (allWaveHits p d).card

def leastWaveOwner (p d : ℕ) : Option ℕ :=
  if h : (allWaveHits p d).Nonempty
  then some ((allWaveHits p d).min' h)
  else none
```

Prove:

```lean
theorem waveMultiplicity_eq_zero_iff ... :
    waveMultiplicity p d = 0 ↔ GeneratorSurvives p d := by ...

theorem leastWaveOwner_spec ... :
    leastWaveOwner p d = some q →
      q ∈ allWaveHits p d ∧ ∀ r ∈ allWaveHits p d, q ≤ r := by ...
```

This is the one-endpoint precursor of the existing unique least-obstruction slices.

## Central survivor theorem

Target statement:

```lean
theorem generatorSurvives_iff_prime
    {p d : ℕ}
    (hp : Nat.Prime p)
    (hp3 : 3 ≤ p)
    (hd1 : 1 ≤ d)
    (hdp : d < p) :
    GeneratorSurvives p d ↔ Nat.Prime (p + d) := by
  ...
```

Recommended proof split:

### Prime implies survival

If an active prime `q` divides `p+d` and `p+d` is prime, use prime-divides-prime equality. The alternative equality `q=p+d` contradicts `q<p<p+d`.

### Survival implies prime

Assume `p+d` is not prime. Establish `2 ≤ p+d`. Use `Nat.minFac` or the Mathlib composite-factor theorem to obtain a prime `q` such that

```lean
q ∣ p + d
q * q ≤ p + d
```

Then prove `q < p` from

```lean
p + d < 2 * p
2 * p < p * p
```

for `p≥3`. This puts `q` into `allWaveHits p d`, contradicting survival.

It may be easier to prove the arithmetic lemma separately:

```lean
lemma small_factor_lt_generator
    {p d q : ℕ}
    (hp3 : 3 ≤ p)
    (hdp : d < p)
    (hq_sq : q * q ≤ p + d)
    (hq2 : 2 ≤ q) :
    q < p := by
  nlinarith
```

Check the exact natural-number inequalities; if `nlinarith` does not close them, first cast to integers or prove `p+d < p*p` and use monotonicity.

## Next-prime gap

Define the finite survivor offsets:

```lean
def survivorOffsets (p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (p - 1)).filter (GeneratorSurvives p)
```

Use Bertrand's theorem from Mathlib to prove nonemptiness for prime `p≥3`. Then define:

```lean
noncomputable def nextPrimeGap (p : ℕ) : ℕ :=
  if h : (survivorOffsets p).Nonempty
  then (survivorOffsets p).min' h
  else 0
```

Targets:

```lean
theorem nextPrimeGap_mem ... :
    nextPrimeGap p ∈ survivorOffsets p := by ...

theorem nextPrimeGap_minimal ... :
    1 ≤ d → d < nextPrimeGap p → ¬ GeneratorSurvives p d := by ...

theorem prime_add_nextPrimeGap ... :
    Nat.Prime (p + nextPrimeGap p) := by ...

theorem no_prime_between_gap ... :
    1 ≤ d → d < nextPrimeGap p → ¬ Nat.Prime (p + d) := by ...
```

Together these characterize `p + nextPrimeGap p` as the next prime without relying on an informal search interpretation.

The generator sum/product theorem should be proved only after the minimal-gap object exists. For a finite range whose first survivor occurs at `g`, prove that the cumulative prefix product has value `1` exactly for indices below `g` and `0` thereafter.

## Phase state

```lean
def phaseResidue (q p : ℕ) : ℕ := p % q

def nextStrikePhase (q p : ℕ) : ℕ := (-p : ZMod q).val
```

Alternatively use `(q - p % q) % q` in naturals if that produces a simpler executable definition.

Target transition theorems:

```lean
theorem phaseResidue_add (q p g : ℕ) :
    phaseResidue q (p + g) = (phaseResidue q p + g) % q := by ...

theorem nextStrikePhase_add
    (q p g : ℕ) (hq : 0 < q) :
    nextStrikePhase q (p + g) =
      (nextStrikePhase q p + q - (g % q)) % q := by ...
```

For a next-prime gap `g<p`:

```lean
theorem appended_residue (p g : ℕ) (hg : g < p) :
    phaseResidue p (p + g) = g := by ...

theorem appended_nextStrikePhase
    (p g : ℕ) (hg0 : 0 < g) (hgp : g < p) :
    nextStrikePhase p (p + g) = p - g := by ...
```

## Expanding signature and injectivity

Avoid proving injectivity by comparing large dependent vectors first. Isolate the signature domain:

```lean
def signatureDomain (p : ℕ) : Finset ℕ := activePrimeModuli p
```

Prove the domain theorem:

```lean
theorem signatureDomain_injective_on_primes
    {p r : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r)
    (hdom : signatureDomain p = signatureDomain r) :
    p = r := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hpr | hrp
  · have : p ∈ signatureDomain r :=
      (mem_activePrimeModuli_iff r p).2 ⟨hp, hpr⟩
    rw [← hdom] at this
    exact (mem_activePrimeModuli_iff p p).1 this |>.2.false
  · ...
```

Then define the actual residue map over that domain. Any equality notion for complete signatures must include equality of the labelled domain. The final injectivity theorem should reduce immediately to `signatureDomain_injective_on_primes`.

Document explicitly that this is exact but domain-driven. The phase values are still needed for the transition and complementary-obstruction analysis; they are not what proves injectivity.

## Projection collision controls

Formalize at least one exact counterexample so that later code cannot accidentally promote wheel uniqueness:

```lean
example : 19 % 210 = 229 % 210 := by decide
example : Nat.Prime 19 := by norm_num
example : Nat.Prime 229 := by norm_num
```

Likewise, the local histories from `11→13` and `17→19` have the same full hit record `{2,3}` followed by an empty terminal record. This can remain a finite `example`; it is a guardrail, not a main theorem.

## Recommended build order

1. `generatorPulse_eq_indicator`
2. hit-set membership lemmas
3. survivor-bit reconstruction
4. `generatorSurvives_iff_prime`
5. multiplicity and owner lemmas
6. finite survivor-offset nonemptiness
7. next-gap minimality and next-prime characterization
8. phase transition lemmas
9. signature-domain injectivity
10. collision control examples

After every theorem group, run `lake build Step1PrimeSignatures` and record the exact build result. Do not import this module into the main Goldbach proof chain until it builds without warnings that change semantics and without any unproved declarations.
