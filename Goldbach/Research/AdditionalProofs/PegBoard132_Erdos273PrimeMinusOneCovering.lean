import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-!
# Peg Board #132 — Erdős Problem #273 (`p ≥ 3` Variant): Strict Prime-Minus-One Covering System

*Upstream target:* `FormalConjectures/ErdosProblems/273.lean`
(`erdos_273.variants.three`, unclaimed `research solved`).

## Main Results

Using the exact upstream definitions of `CoveringSystem` and `StrictCoveringSystem`:

1. Explicit 12-modulus strict covering system with LCM `360`, where every modulus is `p - 1`
   for a prime `p ≥ 3`:
   `{(0,2), (1,4), (3,6), (7,12), (11,18), (23,36), (5,10), (11,30), (47,60), (71,72), (3,40), (179,180)}`
   corresponding to the 12 distinct primes `{3, 5, 7, 13, 19, 37, 11, 31, 61, 73, 41, 181}`.
2. **Hierarchical Coverage Proof (`cover12_nat`):** Proves every `n : ℕ` lies in at least one
   congruence class using a short 6-level modular cascade plus a 10-way split on `(n / 36) % 10`
   (no brute-force 360-case expansion).
3. **Full Upstream Resolution (`erdos_273_variants_three`):**
   `∃ c : StrictCoveringSystem ℕ, ∀ i, ∃ p, p.Prime ∧ 3 ≤ p ∧ c.moduli i = Ideal.span {p - 1}`.
4. **Integer Lift (`erdos_273_variants_three_int`):**
   `∃ c : StrictCoveringSystem ℤ, ∀ i, ∃ (p : ℕ), p.Prime ∧ 3 ≤ p ∧ c.moduli i = Ideal.span {↑(p - 1)}`.
5. **Exact Reciprocal Mass Certificate (`cover12_reciprocal_mass_360`):**
   `∑ i : Fin 12, 360 / coverMod i = 460 > 360` (density `23 / 18`).

## Companion Status
- `erdos_273.variants.three` (`p ≥ 3`, both over `ℕ` and `ℤ`) is **proved unconditionally** here.
- The main Erdős Problem #273 (`p ≥ 5`, excluding modulus `2`) remains **OPEN**.
-/

open scoped Pointwise

namespace PegBoard132_Erdos273PrimeMinusOneCovering

/-! ### Exact Upstream Definitions (`CoveringSystem.lean`) -/

/-- A covering system of a commutative semiring `R` is a finite collection of cosets of
proper nonzero ideals whose union is all of `R`. -/
structure CoveringSystem (R : Type*) [CommSemiring R] where
  ι : Type
  [fintypeIndex : Fintype ι]
  residue : ι → R
  moduli : ι → Ideal R
  unionCovers : ⋃ i, ({residue i} : Set R) + (moduli i : Set R) = @Set.univ R
  ne_bot : ∀ i, moduli i ≠ ⊥
  ne_top : ∀ i, moduli i ≠ ⊤

/-- A strict covering system has pairwise distinct modulus ideals. -/
structure StrictCoveringSystem (R : Type*) [CommSemiring R] extends CoveringSystem R where
  injective_moduli : moduli.Injective

/-! ### The 12-Modulus Prime-Minus-One System (LCM = 360) -/

/-- The 12 residues `r_i < m_i` of the hierarchical covering system. -/
def coverRes : Fin 12 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 7
  | ⟨4, _⟩ => 11
  | ⟨5, _⟩ => 23
  | ⟨6, _⟩ => 5
  | ⟨7, _⟩ => 11
  | ⟨8, _⟩ => 47
  | ⟨9, _⟩ => 71
  | ⟨10, _⟩ => 3
  | ⟨11, _⟩ => 179

/-- The 12 distinct moduli `m_i = p_i - 1` (all dividing `360`). -/
def coverMod : Fin 12 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 6
  | ⟨3, _⟩ => 12
  | ⟨4, _⟩ => 18
  | ⟨5, _⟩ => 36
  | ⟨6, _⟩ => 10
  | ⟨7, _⟩ => 30
  | ⟨8, _⟩ => 60
  | ⟨9, _⟩ => 72
  | ⟨10, _⟩ => 40
  | ⟨11, _⟩ => 180

/-- The 12 corresponding primes `p_i = m_i + 1 ≥ 3`. -/
def coverPrime : Fin 12 → ℕ
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 7
  | ⟨3, _⟩ => 13
  | ⟨4, _⟩ => 19
  | ⟨5, _⟩ => 37
  | ⟨6, _⟩ => 11
  | ⟨7, _⟩ => 31
  | ⟨8, _⟩ => 61
  | ⟨9, _⟩ => 73
  | ⟨10, _⟩ => 41
  | ⟨11, _⟩ => 181

theorem coverPrime_isPrime (i : Fin 12) : (coverPrime i).Prime := by
  rcases i with ⟨iv, hiv⟩
  interval_cases iv <;> norm_num [coverPrime]

theorem coverPrime_ge_three (i : Fin 12) : 3 ≤ coverPrime i := by
  rcases i with ⟨iv, hiv⟩
  interval_cases iv <;> norm_num [coverPrime]

theorem coverMod_eq_prime_sub_one (i : Fin 12) : coverMod i = coverPrime i - 1 := by
  rcases i with ⟨iv, hiv⟩
  interval_cases iv <;> rfl

theorem coverMod_ge_two (i : Fin 12) : 2 ≤ coverMod i := by
  rcases i with ⟨iv, hiv⟩
  interval_cases iv <;> norm_num [coverMod]

theorem coverMod_dvd_360 (i : Fin 12) : coverMod i ∣ 360 := by
  rcases i with ⟨iv, hiv⟩
  interval_cases iv <;> norm_num [coverMod]

theorem coverMod_injective : Function.Injective coverMod := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ heq
  apply Fin.ext
  interval_cases i <;> interval_cases j <;>
    first | rfl | exact absurd heq (by norm_num [coverMod])

theorem cover12_reciprocal_mass_360 :
    ∑ i : Fin 12, 360 / coverMod i = 460 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  norm_num [coverMod]

/-! ### Hierarchical Coverage Proof in `ℕ` -/

/-- Every natural number `n` is covered by one of the 12 congruence classes `r_i + k * m_i`. -/
theorem cover12_nat (n : ℕ) :
    ∃ i : Fin 12, ∃ k : ℕ, n = coverRes i + k * coverMod i := by
  -- Level 1: `n % 2 = 0` → `(0, 2)`
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
  · exact ⟨⟨0, by norm_num⟩, n / 2, by simp [coverRes, coverMod]; linarith [Nat.div_add_mod n 2]⟩
  -- Level 2: `n % 4 ∈ {1, 3}`; `n % 4 = 1` → `(1, 4)`
  have h4lt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  have h4mod2 : (n % 4) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd n (show 2 ∣ 4 by norm_num)]; exact h2
  by_cases h4_1 : n % 4 = 1
  · exact ⟨⟨1, by norm_num⟩, n / 4, by simp [coverRes, coverMod]; linarith [Nat.div_add_mod n 4]⟩
  have h4_3 : n % 4 = 3 := by
    set r4 := n % 4
    interval_cases r4 <;> simp_all
  -- Level 3: `n % 12 ∈ {3, 7, 11}`; `3 → (3, 6)`, `7 → (7, 12)`
  have h12lt : n % 12 < 12 := Nat.mod_lt n (by norm_num)
  have h12mod4 : (n % 12) % 4 = 3 := by
    rw [Nat.mod_mod_of_dvd n (show 4 ∣ 12 by norm_num)]; exact h4_3
  by_cases h12_3 : n % 12 = 3
  · exact ⟨⟨2, by norm_num⟩, 2 * (n / 12), by
      simp only [coverRes, coverMod]; linarith [Nat.div_add_mod n 12]⟩
  by_cases h12_7 : n % 12 = 7
  · exact ⟨⟨3, by norm_num⟩, n / 12, by
      simp only [coverRes, coverMod]; linarith [Nat.div_add_mod n 12]⟩
  have h12_11 : n % 12 = 11 := by
    set r12 := n % 12
    interval_cases r12 <;> simp_all
  -- Level 4: `n % 36 ∈ {11, 23, 35}`; `11 → (11, 18)`, `23 → (23, 36)`
  have h36lt : n % 36 < 36 := Nat.mod_lt n (by norm_num)
  have h36mod12 : (n % 36) % 12 = 11 := by
    rw [Nat.mod_mod_of_dvd n (show 12 ∣ 36 by norm_num)]; exact h12_11
  by_cases h36_11 : n % 36 = 11
  · exact ⟨⟨4, by norm_num⟩, 2 * (n / 36), by
      simp only [coverRes, coverMod]; linarith [Nat.div_add_mod n 36]⟩
  by_cases h36_23 : n % 36 = 23
  · exact ⟨⟨5, by norm_num⟩, n / 36, by
      simp only [coverRes, coverMod]; linarith [Nat.div_add_mod n 36]⟩
  have h36_35 : n % 36 = 35 := by
    set r36 := n % 36
    interval_cases r36 <;> simp_all
  -- Level 5: `n = 36 * q + 35`; split on `q % 10 ∈ {0..9}` (10 explicit branches).
  set q := n / 36
  have hn_eq : n = 36 * q + 35 := by
    have hdm := Nat.div_add_mod n 36
    dsimp only [q]
    linarith
  set k := q / 10
  set r := q % 10
  have hq_eq : q = 10 * k + r := by
    have hdm := Nat.div_add_mod q 10
    dsimp only [k, r]
    linarith
  have hrlt : r < 10 := Nat.mod_lt q (by norm_num)
  interval_cases r
  · exact ⟨⟨6, by norm_num⟩, 36 * k + 3, by simp only [coverRes, coverMod]; linarith⟩
  · exact ⟨⟨7, by norm_num⟩, 12 * k + 2, by simp only [coverRes, coverMod]; linarith⟩
  · exact ⟨⟨8, by norm_num⟩, 6 * k + 1, by simp only [coverRes, coverMod]; linarith⟩
  · exact ⟨⟨9, by norm_num⟩, 5 * k + 1, by simp only [coverRes, coverMod]; linarith⟩
  · exact ⟨⟨11, by norm_num⟩, 2 * k, by simp only [coverRes, coverMod]; linarith⟩
  · exact ⟨⟨6, by norm_num⟩, 36 * k + 21, by simp only [coverRes, coverMod]; linarith⟩
  · exact ⟨⟨7, by norm_num⟩, 12 * k + 8, by simp only [coverRes, coverMod]; linarith⟩
  · exact ⟨⟨8, by norm_num⟩, 6 * k + 4, by simp only [coverRes, coverMod]; linarith⟩
  · exact ⟨⟨10, by norm_num⟩, 9 * k + 8, by simp only [coverRes, coverMod]; linarith⟩
  · exact ⟨⟨9, by norm_num⟩, 5 * k + 4, by simp only [coverRes, coverMod]; linarith⟩

/-! ### Ideal Helpers for `ℕ` and `ℤ` -/

private lemma ideal_span_nat_ne_bot {m : ℕ} (hm : 0 < m) :
    (Ideal.span ({m} : Set ℕ)) ≠ ⊥ := by
  intro h
  have hmem : m ∈ (⊥ : Ideal ℕ) := h ▸ Ideal.subset_span (Set.mem_singleton m)
  rw [Submodule.mem_bot] at hmem
  linarith

private lemma ideal_span_nat_ne_top {m : ℕ} (hm : 2 ≤ m) :
    (Ideal.span ({m} : Set ℕ)) ≠ ⊤ := by
  intro h
  have hmem : (1 : ℕ) ∈ Ideal.span ({m} : Set ℕ) := h.symm ▸ Submodule.mem_top
  rw [Ideal.mem_span_singleton] at hmem
  have hle : m ≤ 1 := Nat.le_of_dvd (by norm_num) hmem
  linarith

private lemma ideal_span_nat_injective {a b : ℕ}
    (h : Ideal.span ({a} : Set ℕ) = Ideal.span ({b} : Set ℕ)) : a = b := by
  have hab : b ∣ a := Ideal.mem_span_singleton.mp (h ▸ Ideal.subset_span (Set.mem_singleton a))
  have hba : a ∣ b := Ideal.mem_span_singleton.mp (h.symm ▸ Ideal.subset_span (Set.mem_singleton b))
  exact Nat.dvd_antisymm hba hab

private lemma ideal_span_int_ne_bot {m : ℕ} (hm : 0 < m) :
    (Ideal.span ({(m : ℤ)} : Set ℤ)) ≠ ⊥ := by
  intro h
  have hmem : (m : ℤ) ∈ (⊥ : Ideal ℤ) := h ▸ Ideal.subset_span (Set.mem_singleton (m : ℤ))
  rw [Submodule.mem_bot] at hmem
  have : m = 0 := Int.ofNat_eq_zero.mp hmem
  linarith

private lemma ideal_span_int_ne_top {m : ℕ} (hm : 2 ≤ m) :
    (Ideal.span ({(m : ℤ)} : Set ℤ)) ≠ ⊤ := by
  intro h
  have hmem : (1 : ℤ) ∈ Ideal.span ({(m : ℤ)} : Set ℤ) := h.symm ▸ Submodule.mem_top
  rw [Ideal.mem_span_singleton] at hmem
  have hdvd : m ∣ 1 := Int.ofNat_dvd.mp hmem
  have hle : m ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
  linarith

private lemma ideal_span_int_injective {a b : ℕ}
    (h : Ideal.span ({(a : ℤ)} : Set ℤ) = Ideal.span ({(b : ℤ)} : Set ℤ)) : a = b := by
  have hab : (b : ℤ) ∣ (a : ℤ) :=
    Ideal.mem_span_singleton.mp (h ▸ Ideal.subset_span (Set.mem_singleton (a : ℤ)))
  have hba : (a : ℤ) ∣ (b : ℤ) :=
    Ideal.mem_span_singleton.mp (h.symm ▸ Ideal.subset_span (Set.mem_singleton (b : ℤ)))
  exact Nat.dvd_antisymm (Int.ofNat_dvd.mp hba) (Int.ofNat_dvd.mp hab)

/-! ### Explicit Strict Covering Systems over `ℕ` and `ℤ` -/

/-- Explicit 12-modulus strict covering system of `ℕ` whose moduli are all `p - 1` (`p ≥ 3` prime). -/
def primeMinusOneCoverNat : StrictCoveringSystem ℕ where
  ι := Fin 12
  fintypeIndex := inferInstance
  residue := coverRes
  moduli := fun i => Ideal.span ({coverMod i} : Set ℕ)
  unionCovers := by
    ext n
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i, k, hk⟩ := cover12_nat n
    refine ⟨i, Set.mem_add.mpr ⟨coverRes i, Set.mem_singleton _, k * coverMod i, ?_, hk.symm⟩⟩
    exact Ideal.mem_span_singleton.mpr (dvd_mul_left (coverMod i) k)
  ne_bot := fun i => ideal_span_nat_ne_bot (by linarith [coverMod_ge_two i])
  ne_top := fun i => ideal_span_nat_ne_top (coverMod_ge_two i)
  injective_moduli := fun i j h => coverMod_injective (ideal_span_nat_injective h)

/-- Explicit 12-modulus strict covering system of `ℤ` whose moduli are all `p - 1` (`p ≥ 3` prime). -/
def primeMinusOneCoverInt : StrictCoveringSystem ℤ where
  ι := Fin 12
  fintypeIndex := inferInstance
  residue := fun i => (coverRes i : ℤ)
  moduli := fun i => Ideal.span ({(coverMod i : ℤ)} : Set ℤ)
  unionCovers := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hmod_nonneg : 0 ≤ z % (360 : ℤ) := Int.emod_nonneg z (by norm_num)
    set r360 : ℕ := (z % (360 : ℤ)).toNat
    have hr360_cast : (r360 : ℤ) = z % (360 : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    have hz_eq : z = (r360 : ℤ) + (z / 360) * 360 := by
      have hdiv := Int.mul_ediv_add_emod z 360
      linarith
    obtain ⟨i, k, hk⟩ := cover12_nat r360
    obtain ⟨d, hd⟩ := coverMod_dvd_360 i
    refine ⟨i, Set.mem_add.mpr ⟨(coverRes i : ℤ), Set.mem_singleton _,
      ((k : ℤ) + (z / 360) * (d : ℤ)) * (coverMod i : ℤ), ?_, ?_⟩⟩
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_left (coverMod i : ℤ) _)
    · have hk_z : (r360 : ℤ) = (coverRes i : ℤ) + (k : ℤ) * (coverMod i : ℤ) := by
        exact_mod_cast hk
      have hd_z : (360 : ℤ) = (coverMod i : ℤ) * (d : ℤ) := by
        exact_mod_cast hd
      calc (coverRes i : ℤ) + ((k : ℤ) + z / 360 * (d : ℤ)) * (coverMod i : ℤ)
          = (coverRes i : ℤ) + (k : ℤ) * (coverMod i : ℤ) + z / 360 * ((coverMod i : ℤ) * (d : ℤ)) := by ring
        _ = (r360 : ℤ) + (z / 360) * 360 := by rw [← hk_z, ← hd_z]
        _ = z := hz_eq.symm
  ne_bot := fun i => ideal_span_int_ne_bot (by linarith [coverMod_ge_two i])
  ne_top := fun i => ideal_span_int_ne_top (coverMod_ge_two i)
  injective_moduli := fun i j h => coverMod_injective (ideal_span_int_injective h)

/-! ### Main Upstream Resolutions -/

/-- **Full Upstream Resolution (`FormalConjectures/ErdosProblems/273.lean`, `erdos_273.variants.three`):**
There exists a strict covering system of `ℕ` all of whose moduli have the form `p - 1`
for primes `p ≥ 3`. -/
theorem erdos_273_variants_three :
    ∃ c : StrictCoveringSystem ℕ, ∀ i, ∃ p, p.Prime ∧ 3 ≤ p ∧
      c.moduli i = Ideal.span ({p - 1} : Set ℕ) := by
  refine ⟨primeMinusOneCoverNat, fun i => ⟨coverPrime i, coverPrime_isPrime i,
    coverPrime_ge_three i, ?_⟩⟩
  show Ideal.span ({coverMod i} : Set ℕ) = Ideal.span ({coverPrime i - 1} : Set ℕ)
  rw [coverMod_eq_prime_sub_one i]

/-- **Integer Variant (`StrictCoveringSystem ℤ`):**
There exists a strict covering system of `ℤ` all of whose moduli have the form `p - 1`
for primes `p ≥ 3`. -/
theorem erdos_273_variants_three_int :
    ∃ c : StrictCoveringSystem ℤ, ∀ i, ∃ (p : ℕ), p.Prime ∧ 3 ≤ p ∧
      c.moduli i = Ideal.span ({((p - 1 : ℕ) : ℤ)} : Set ℤ) := by
  refine ⟨primeMinusOneCoverInt, fun i => ⟨coverPrime i, coverPrime_isPrime i,
    coverPrime_ge_three i, ?_⟩⟩
  show Ideal.span ({(coverMod i : ℤ)} : Set ℤ) = Ideal.span ({((coverPrime i - 1 : ℕ) : ℤ)} : Set ℤ)
  rw [coverMod_eq_prime_sub_one i]

end PegBoard132_Erdos273PrimeMinusOneCovering
