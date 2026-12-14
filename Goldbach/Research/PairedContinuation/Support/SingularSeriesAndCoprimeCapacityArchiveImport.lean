import Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet
import LegendreClosure.Gate1WPhaseTemplates

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Support.SingularSeriesAndCoprimeCapacityArchiveImport

open scoped BigOperators

/-!
# Package 6A Archive Import (Support): `K09-007` Pure-`ℚ` Singular-Series `C(k) ≥ 131/100` & Primitive Coprime Radius Capacity (`ExactGap/09, 11D, 12`)

`LAW-5`-clean (`< 900` lines, pure `ℕ`/`ℤ`/`ℚ`, zero Real/Complex imports, zero forbidden tactics/overrides)
support library imported from `PartialResearchData/{PlainLanguage-In progress, ExactGapSaturationTesting}`:
1. **`K09-007` Pure-`ℚ` Singular-Series Baseline & `13/10` Surplus:**
   Ordered inverse-density telescope, local factorization `b(p) = c(p) * i(p) ≤ f_k(p)`,
   unconditional rational floor `131 / 100 ≤ C(k)` for ALL `k ≥ 2`, and `13 * L(k) ≤ 10 * A(k)` for ALL `k ≥ 131`.
2. **Primitive Coprime Radius Capacity (`ExactGap/09`, `11D`, `12`):**
   Every positive Goldbach radius obeys `Nat.Coprime M r`, exact capacity `φ(M) - 1` (even `M ≥ 4`)
   and `φ(M) / 2 - 1` (odd `M ≥ 5`), `105` CRT-matched Mod-210 parity pairs, and one-sided `√E`-pivot.
-/

-- ============================================================================
-- Section 1: `K09-007` Pure-`ℚ` Singular-Series `C(k) ≥ 131/100` & `13 L ≤ 10 A`
-- ============================================================================

/-- Ordered inverse-density summand `(1 / p) * ∏_{q ∈ s, q < p} (1 - 1 / q)` in `ℚ`. -/
def orderedInvDensityTerm (s : Finset ℕ) (p : ℕ) : ℚ :=
  (1 / (p : ℚ)) * ∏ q ∈ s.filter (· < p), (1 - 1 / (q : ℚ))

/-- Ordered inverse-density sum `σ(s) = ∑_{p ∈ s} d_s(p)` in `ℚ`. -/
def orderedInvDensitySum (s : Finset ℕ) : ℚ :=
  ∑ p ∈ s, orderedInvDensityTerm s p

/-- **`K09-007` Ordered Inverse-Density Telescope (Pure `ℚ`):**
    `1 - ∑_{p ∈ s} (1 / p) ∏_{q ∈ s, q < p} (1 - 1 / q) = ∏_{p ∈ s} (1 - 1 / p)`. -/
theorem k09_007_ordered_inverse_density_telescope (s : Finset ℕ) :
    1 - orderedInvDensitySum s = ∏ p ∈ s, (1 - 1 / (p : ℚ)) := by
  suffices h : ∀ n : ℕ, ∀ t : Finset ℕ, t.card = n →
      1 - orderedInvDensitySum t = ∏ p ∈ t, (1 - 1 / (p : ℚ)) from h s.card s rfl
  intro n
  induction n with
  | zero =>
    intro t ht
    rw [Finset.card_eq_zero.mp ht]
    simp [orderedInvDensitySum]
  | succ m ih =>
    intro t ht
    have hne : t.Nonempty := Finset.card_pos.mp (by rw [ht]; exact Nat.succ_pos m)
    set a := t.min' hne
    have ha_mem : a ∈ t := Finset.min'_mem t hne
    set r := t.erase a
    have ha_nmem : a ∉ r := Finset.notMem_erase a t
    have ht_eq : insert a r = t := Finset.insert_erase ha_mem
    have hr_card : r.card = m := by
      change (t.erase a).card = m
      rw [Finset.card_erase_of_mem ha_mem, ht]
      exact Nat.add_sub_cancel m 1
    have ha_lt : ∀ q ∈ r, a < q := by
      intro q hq
      have hqt : q ∈ t := Finset.mem_of_mem_erase hq
      have hne_qa : q ≠ a := Finset.ne_of_mem_erase hq
      have hle : a ≤ q := Finset.min'_le t q hqt
      exact Nat.lt_of_le_of_ne hle hne_qa.symm
    have hterm_a : orderedInvDensityTerm t a = 1 / (a : ℚ) := by
      unfold orderedInvDensityTerm
      have hemp : t.filter (· < a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro q hq
        exact not_lt_of_ge (Finset.min'_le t q hq)
      rw [hemp, Finset.prod_empty, mul_one]
    have hterm_r : ∀ q ∈ r, orderedInvDensityTerm t q =
        (1 - 1 / (a : ℚ)) * orderedInvDensityTerm r q := by
      intro q hq
      unfold orderedInvDensityTerm
      have hfilt : t.filter (· < q) = insert a (r.filter (· < q)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, r, Finset.mem_erase]
        constructor
        · intro ⟨hxt, hxq⟩
          by_cases hxa : x = a
          · exact Or.inl hxa
          · exact Or.inr ⟨⟨hxa, hxt⟩, hxq⟩
        · rintro (rfl | ⟨⟨_, hxt⟩, hxq⟩)
          · exact ⟨ha_mem, ha_lt q hq⟩
          · exact ⟨hxt, hxq⟩
      have ha_nfilt : a ∉ r.filter (· < q) := fun h => ha_nmem (Finset.mem_filter.mp h).1
      rw [hfilt, Finset.prod_insert ha_nfilt]
      ring
    have hsum_split : orderedInvDensitySum t =
        1 / (a : ℚ) + (1 - 1 / (a : ℚ)) * orderedInvDensitySum r := by
      unfold orderedInvDensitySum
      rw [← ht_eq, Finset.sum_insert ha_nmem, ht_eq, hterm_a, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun q hq => hterm_r q hq
    have ihr := ih r hr_card
    rw [hsum_split, ← ht_eq, Finset.prod_insert ha_nmem, ← ihr]
    ring

/-- Square-root-complete prime set `P_k = {p ∈ [2, √(2k)] : p.Prime}`. -/
def sqrtPrimes (k : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (Nat.sqrt (2 * k))).filter Nat.Prime

/-- Independent local factor `i(p) = (1 - 1/p)^2`. -/
def indepLocalFactor (p : ℕ) : ℚ :=
  (1 - 1 / (p : ℚ)) ^ 2

/-- Baseline correlated local factor `b(2) = 1/2`, `b(p) = 1 - 2/p` (`p ≠ 2`). -/
def baseCorrLocalFactor (p : ℕ) : ℚ :=
  if p = 2 then 1 / 2 else 1 - 2 / (p : ℚ)

/-- Actual target-correlated local factor `f_k(p)`. -/
def corrLocalFactor (k p : ℕ) : ℚ :=
  if p ∣ 2 * k then 1 - 1 / (p : ℚ) else 1 - 2 / (p : ℚ)

/-- Singular-series local correction `c(2) = 2`, `c(p) = 1 - 1/(p-1)^2` (`p ≠ 2`). -/
def singularCorrFactor (p : ℕ) : ℚ :=
  if p = 2 then 2 else 1 - 1 / ((p : ℚ) - 1) ^ 2

/-- Truncated singular-series baseline `C(k) = ∏_{p ∈ P_k} c(p)` in `ℚ`. -/
def singularSeriesPrefix (k : ℕ) : ℚ :=
  ∏ p ∈ sqrtPrimes k, singularCorrFactor p

/-- Independent Goldbach model `L(k) = k * (∏_{p ∈ P_k} (1 - 1/p))^2` in `ℚ`. -/
def indepGoldbachLimit (k : ℕ) : ℚ :=
  (k : ℚ) * (∏ p ∈ sqrtPrimes k, (1 - 1 / (p : ℚ))) ^ 2

/-- Correlated Goldbach main term `A(k) = (k - 1) * ∏_{p ∈ P_k} f_k(p)` in `ℚ`. -/
def corrGoldbachMain (k : ℕ) : ℚ :=
  ((k - 1 : ℕ) : ℚ) * ∏ p ∈ sqrtPrimes k, corrLocalFactor k p

/-- **`K09-007` Local Factorization & Baseline Comparison:**
    For every `p ≥ 2`, `b(p) = c(p) * i(p)` and `0 ≤ b(p) ≤ f_k(p)`. -/
theorem k09_007_local_factor_identity (k : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    baseCorrLocalFactor p = singularCorrFactor p * indepLocalFactor p ∧
    0 ≤ baseCorrLocalFactor p ∧
    baseCorrLocalFactor p ≤ corrLocalFactor k p := by
  by_cases hp2 : p = 2
  · subst hp2
    have hdvd : (2 : ℕ) ∣ 2 * k := dvd_mul_right 2 k
    simp [baseCorrLocalFactor, singularCorrFactor, indepLocalFactor, corrLocalFactor, hdvd]
    norm_num
  · have hp3 : 3 ≤ p := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hp (Ne.symm hp2))
    have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by linarith : 0 < p)
    have hp_ne : (p : ℚ) ≠ 0 := ne_of_gt hp_pos
    have hpm1_ne : (p : ℚ) - 1 ≠ 0 := by
      have : (2 : ℚ) ≤ (p : ℚ) - 1 := by
        have : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
        linarith
      linarith
    simp only [baseCorrLocalFactor, singularCorrFactor, indepLocalFactor, corrLocalFactor,
      hp2, ite_false]
    refine ⟨?_, ?_, ?_⟩
    · field_simp [hp_ne, hpm1_ne]
      ring
    · have h2p : (2 : ℚ) / (p : ℚ) ≤ 1 := by
        rw [div_le_one hp_pos]
        exact_mod_cast hp
      linarith
    · split_ifs
      · have : (1 : ℚ) / (p : ℚ) ≤ 2 / (p : ℚ) :=
          div_le_div_of_nonneg_right (by norm_num) (le_of_lt hp_pos)
        linarith
      · exact le_refl _

/-- Generalized Bernoulli inequality in `ℚ`: `1 - ∑ a ≤ ∏ (1 - a)` for `0 ≤ a x ≤ 1`. -/
private theorem bernoulli_prod_ge_one_sub_sum (S : Finset ℕ) (a : ℕ → ℚ)
    (ha : ∀ x ∈ S, 0 ≤ a x ∧ a x ≤ 1) :
    1 - ∑ x ∈ S, a x ≤ ∏ x ∈ S, (1 - a x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    have hax := ha x (Finset.mem_insert_self x T)
    have hT : ∀ y ∈ T, 0 ≤ a y ∧ a y ≤ 1 := fun y hy => ha y (Finset.mem_insert_of_mem hy)
    have ihT := ih hT
    have hsum_nn : 0 ≤ ∑ y ∈ T, a y := Finset.sum_nonneg fun y hy => (hT y hy).1
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hmul : (1 - a x) * (1 - ∑ y ∈ T, a y) ≤ (1 - a x) * ∏ y ∈ T, (1 - a y) :=
      mul_le_mul_of_nonneg_left ihT (by linarith [hax.2])
    have hextra : 0 ≤ a x * ∑ y ∈ T, a y := mul_nonneg hax.1 hsum_nn
    linarith

/-- Odd reciprocal-square tail telescope in `ℚ`: `∑_{j=24}^K 1 / (4 * j^2) ≤ 1 / 92`. -/
private theorem odd_tail_inv_sq_sum_le (K : ℕ) :
    ∑ j ∈ Finset.Icc 24 K, (1 : ℚ) / (4 * (j : ℚ) ^ 2) ≤ 1 / 92 := by
  have hterm : ∀ j ∈ Finset.Icc 24 K,
      (1 : ℚ) / (4 * (j : ℚ) ^ 2) ≤ (1 / 4 : ℚ) * (1 / ((j : ℚ) - 1) - 1 / (j : ℚ)) := by
    intro j hj
    have hj24 : 24 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_pos : (0 : ℚ) < (j : ℚ) := by exact_mod_cast (by linarith : 0 < j)
    have hjm1_pos : (0 : ℚ) < (j : ℚ) - 1 := by
      have : (24 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj24
      linarith
    have hdiff : (1 / 4 : ℚ) * (1 / ((j : ℚ) - 1) - 1 / (j : ℚ)) -
        1 / (4 * (j : ℚ) ^ 2) = 1 / (4 * ((j : ℚ) - 1) * (j : ℚ) ^ 2) := by
      have hj_ne : (j : ℚ) ≠ 0 := ne_of_gt hj_pos
      have hjm1_ne : (j : ℚ) - 1 ≠ 0 := ne_of_gt hjm1_pos
      field_simp [hj_ne, hjm1_ne]
      ring
    have hpos : (0 : ℚ) ≤ 1 / (4 * ((j : ℚ) - 1) * (j : ℚ) ^ 2) := by positivity
    linarith
  have htel : ∀ M : ℕ, ∑ j ∈ Finset.Icc 24 M, ((1 : ℚ) / ((j : ℚ) - 1) - 1 / (j : ℚ)) ≤ 1 / 23 := by
    intro M
    by_cases hlt : M < 24
    · rw [Finset.Icc_eq_empty (Nat.not_le_of_lt hlt), Finset.sum_empty]; norm_num
    · have hex : ∀ m : ℕ, 24 ≤ m →
          ∑ j ∈ Finset.Icc 24 m, ((1 : ℚ) / ((j : ℚ) - 1) - 1 / (j : ℚ)) = 1 / 23 - 1 / (m : ℚ) := by
        intro m hm
        induction m with
        | zero => linarith
        | succ s ihs =>
          by_cases hs24 : s + 1 = 24
          · rw [hs24, Finset.Icc_self, Finset.sum_singleton]; norm_num
          · have hs_ge : 24 ≤ s := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hm (Ne.symm hs24))
            have hsp : Finset.Icc 24 (s + 1) = insert (s + 1) (Finset.Icc 24 s) := by
              ext x
              simp only [Finset.mem_Icc, Finset.mem_insert]
              constructor
              · intro ⟨h1, h2⟩
                rcases eq_or_lt_of_le h2 with rfl | hxlt
                · exact Or.inl rfl
                · exact Or.inr ⟨h1, Nat.le_of_lt_succ hxlt⟩
              · rintro (rfl | ⟨h1, h2⟩)
                · exact ⟨by linarith, le_refl _⟩
                · exact ⟨h1, by linarith⟩
            have hns : s + 1 ∉ Finset.Icc 24 s := by simp
            rw [hsp, Finset.sum_insert hns, ihs hs_ge]
            push_cast
            ring
      rw [hex M (Nat.le_of_not_lt hlt)]
      have : (0 : ℚ) ≤ 1 / (M : ℚ) := by positivity
      linarith
  calc ∑ j ∈ Finset.Icc 24 K, (1 : ℚ) / (4 * (j : ℚ) ^ 2)
      ≤ ∑ j ∈ Finset.Icc 24 K, (1 / 4 : ℚ) * (1 / ((j : ℚ) - 1) - 1 / (j : ℚ)) :=
        Finset.sum_le_sum hterm
    _ = (1 / 4 : ℚ) * ∑ j ∈ Finset.Icc 24 K, (1 / ((j : ℚ) - 1) - 1 / (j : ℚ)) := by
        rw [Finset.mul_sum]
    _ ≤ (1 / 4 : ℚ) * (1 / 23) := mul_le_mul_of_nonneg_left (htel K) (by norm_num)
    _ = 1 / 92 := by norm_num

/-- Odd prime prefix `3..47` (`14` primes) certifying `C(k) ≥ 131/100` in pure `ℚ`. -/
private def oddPrimePrefix47 : Finset ℕ :=
  {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47}

/-- Pure `ℚ` finite product comparison: `0 ≤ f ≤ g → ∏ f ≤ ∏ g`. -/
private theorem rat_prod_le_prod {α : Type*} [DecidableEq α] (S : Finset α) (f g : α → ℚ)
    (hf0 : ∀ x ∈ S, 0 ≤ f x) (hfg : ∀ x ∈ S, f x ≤ g x) :
    ∏ x ∈ S, f x ≤ ∏ x ∈ S, g x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hfx := hf0 x (Finset.mem_insert_self x T)
    have hle := hfg x (Finset.mem_insert_self x T)
    have hT0 : ∀ y ∈ T, 0 ≤ f y := fun y hy => hf0 y (Finset.mem_insert_of_mem hy)
    have hTfg : ∀ y ∈ T, f y ≤ g y := fun y hy => hfg y (Finset.mem_insert_of_mem hy)
    have hpf : 0 ≤ ∏ y ∈ T, f y := Finset.prod_nonneg hT0
    have hpg : 0 ≤ ∏ y ∈ T, g y := Finset.prod_nonneg fun y hy => le_trans (hT0 y hy) (hTfg y hy)
    exact mul_le_mul hle (ih hT0 hTfg) hpf (le_trans hfx hle)

/-- **`K09-007` Pure-`ℚ` Unconditional Singular-Series Floor (`C(k) ≥ 131/100` for ALL `k ≥ 2`):** -/
theorem k09_007_singular_series_ge_131_100 {k : ℕ} (hk : 2 ≤ k) :
    (131 : ℚ) / 100 ≤ singularSeriesPrefix k := by
  have h2_mem : 2 ∈ sqrtPrimes k := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl 2, ?_⟩, Nat.prime_two⟩
    exact Nat.le_sqrt.mpr (by linarith)
  set S_odd := (sqrtPrimes k).erase 2
  set S_lo := S_odd.filter (fun p => p ≤ 47)
  set S_hi := S_odd.filter (fun p => ¬ p ≤ 47)
  have hdisj : Disjoint S_lo S_hi := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : S_lo ∪ S_hi = S_odd := by
    ext p
    simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
    by_cases h : p ≤ 47 <;> simp [h]
  have hsplit : singularSeriesPrefix k =
      2 * (∏ p ∈ S_lo, singularCorrFactor p) * (∏ p ∈ S_hi, singularCorrFactor p) := by
    unfold singularSeriesPrefix
    rw [← Finset.mul_prod_erase _ _ h2_mem]
    have hc2 : singularCorrFactor 2 = 2 := by simp [singularCorrFactor]
    rw [hc2]
    change 2 * (∏ p ∈ S_odd, singularCorrFactor p) = _
    rw [← hunion, Finset.prod_union hdisj, mul_assoc]
  have hcf_bounds : ∀ p : ℕ, 3 ≤ p → 0 ≤ singularCorrFactor p ∧ singularCorrFactor p ≤ 1 := by
    intro p hp3
    have hne2 : p ≠ 2 := by intro h; linarith
    simp only [singularCorrFactor, hne2, ite_false]
    have hge2 : (2 : ℚ) ≤ (p : ℚ) - 1 := by
      have : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
      linarith
    have hsq_ge4 : (4 : ℚ) ≤ ((p : ℚ) - 1) ^ 2 := by nlinarith
    have hinv_le : (1 : ℚ) / ((p : ℚ) - 1) ^ 2 ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) hsq_ge4
    have hinv_nn : (0 : ℚ) ≤ 1 / ((p : ℚ) - 1) ^ 2 := by positivity
    exact ⟨by linarith, by linarith⟩
  have hSlo_sub : S_lo ⊆ oddPrimePrefix47 := by
    intro p hp
    have hp_odd : p ∈ S_odd := (Finset.mem_filter.mp hp).1
    have hp_le47 : p ≤ 47 := (Finset.mem_filter.mp hp).2
    have hp_ne2 : p ≠ 2 := Finset.ne_of_mem_erase hp_odd
    have hp_mem : p ∈ sqrtPrimes k := Finset.mem_of_mem_erase hp_odd
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp_mem).2
    have hp_ge3 : 3 ≤ p := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hp_pr.two_le (Ne.symm hp_ne2))
    have hndvd2 : p % 2 ≠ 0 := by
      intro h0
      have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
      exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_pr).mp hd).symm
    have hcases : p = 3 ∨ p = 5 ∨ (p % 3 ≠ 0 ∧ p % 5 ≠ 0) := by
      by_cases h3 : p = 3
      · exact Or.inl h3
      · by_cases h5 : p = 5
        · exact Or.inr (Or.inl h5)
        · refine Or.inr (Or.inr ⟨?_, ?_⟩)
          · intro h0
            have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
            exact h3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp_pr).mp hd).symm
          · intro h0
            have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h0
            exact h5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp_pr).mp hd).symm
    have hmem_or : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨
        p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 := by
      rcases hcases with rfl | rfl | ⟨h3, h5⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · have hdiv6 : 6 * (p / 6) + p % 6 = p := Nat.div_add_mod p 6
        have hm2 : (p % 6) % 2 ≠ 0 := by
          rw [Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 6)]
          exact hndvd2
        have hm3 : (p % 6) % 3 ≠ 0 := by
          rw [Nat.mod_mod_of_dvd p (by norm_num : 3 ∣ 6)]
          exact h3
        have hmod6 : p % 6 = 1 ∨ p % 6 = 5 := by
          have hlt6 := Nat.mod_lt p (by norm_num : 0 < 6)
          generalize p % 6 = r at hlt6 hm2 hm3 ⊢
          match r, hlt6, hm2, hm3 with
          | 0, _, h, _ | 2, _, h, _ | 4, _, h, _ => norm_num at h
          | 3, _, _, h => norm_num at h
          | 1, _, _, _ => exact Or.inl rfl
          | 5, _, _, _ => exact Or.inr rfl
          | _ + 6, h, _, _ => linarith
        have hq8 : p / 6 < 8 := by linarith [Nat.zero_le (p % 6)]
        rcases hmod6 with hm | hm
        · rw [hm] at hdiv6
          generalize p / 6 = q at hdiv6 hq8
          rw [← hdiv6] at hp_ge3 h5 ⊢
          clear hdiv6
          match q, hq8, hp_ge3, h5 with
          | 0, _, h, _ => linarith
          | 4, _, _, h => norm_num at h
          | 1, _, _, _ | 2, _, _, _ | 3, _, _, _ | 5, _, _, _ | 6, _, _, _ | 7, _, _, _ => simp
          | _ + 8, h, _, _ => linarith
        · rw [hm] at hdiv6
          generalize p / 6 = q at hdiv6 hq8
          rw [← hdiv6] at h5 ⊢
          clear hdiv6
          match q, hq8, h5 with
          | 0, _, h | 5, _, h => norm_num at h
          | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 6, _, _ | 7, _, _ => simp
          | _ + 8, h, _ => linarith
    simp only [oddPrimePrefix47, Finset.mem_insert, Finset.mem_singleton]
    exact hmem_or
  have hlo_ge : ∏ p ∈ oddPrimePrefix47, singularCorrFactor p ≤ ∏ p ∈ S_lo, singularCorrFactor p := by
    have hmul := Finset.prod_sdiff hSlo_sub (f := singularCorrFactor)
    rw [← hmul]
    have hpre3 : ∀ p ∈ oddPrimePrefix47, 3 ≤ p := by
      intro p hp
      simp only [oddPrimePrefix47, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num
    have hsdiff_le1 : ∏ p ∈ oddPrimePrefix47 \ S_lo, singularCorrFactor p ≤ 1 := by
      have h1 := rat_prod_le_prod (oddPrimePrefix47 \ S_lo) singularCorrFactor (fun _ => (1 : ℚ))
        (fun p hp => (hcf_bounds p (hpre3 p (Finset.mem_sdiff.mp hp).1)).1)
        (fun p hp => (hcf_bounds p (hpre3 p (Finset.mem_sdiff.mp hp).1)).2)
      simpa using h1
    have hSlo_nn : 0 ≤ ∏ p ∈ S_lo, singularCorrFactor p := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp_odd := (Finset.mem_filter.mp hp).1
      have hp_pr := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp_odd)).2
      exact (hcf_bounds p (Nat.succ_le_of_lt
        (Nat.lt_of_le_of_ne hp_pr.two_le (Ne.symm (Finset.ne_of_mem_erase hp_odd))))).1
    calc (∏ x ∈ oddPrimePrefix47 \ S_lo, singularCorrFactor x) * ∏ x ∈ S_lo, singularCorrFactor x
        ≤ 1 * ∏ x ∈ S_lo, singularCorrFactor x := mul_le_mul_of_nonneg_right hsdiff_le1 hSlo_nn
      _ = ∏ x ∈ S_lo, singularCorrFactor x := one_mul _
  have hhi_ge : (91 : ℚ) / 92 ≤ ∏ p ∈ S_hi, singularCorrFactor p := by
    have hrew : ∏ p ∈ S_hi, singularCorrFactor p =
        ∏ p ∈ S_hi, (1 - (1 : ℚ) / ((p : ℚ) - 1) ^ 2) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hgt : 47 < p := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
      have hne2 : p ≠ 2 := by intro h; linarith
      simp only [singularCorrFactor, hne2, ite_false]
    rw [hrew]
    have hbern : 1 - ∑ p ∈ S_hi, (1 : ℚ) / ((p : ℚ) - 1) ^ 2 ≤
        ∏ p ∈ S_hi, (1 - (1 : ℚ) / ((p : ℚ) - 1) ^ 2) := by
      refine bernoulli_prod_ge_one_sub_sum S_hi (fun p => (1 : ℚ) / ((p : ℚ) - 1) ^ 2) ?_
      intro p hp
      have hgt : 47 < p := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
      have hge2 : (2 : ℚ) ≤ (p : ℚ) - 1 := by
        have : (48 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hgt
        linarith
      have hsq : (1 : ℚ) ≤ ((p : ℚ) - 1) ^ 2 := by nlinarith
      exact ⟨by positivity, div_le_one_of_le₀ hsq (by positivity)⟩
    have hsum_le : ∑ p ∈ S_hi, (1 : ℚ) / ((p : ℚ) - 1) ^ 2 ≤
        ∑ j ∈ Finset.Icc 24 (Nat.sqrt (2 * k) / 2), (1 : ℚ) / (4 * (j : ℚ) ^ 2) := by
      have hinj : ∀ p ∈ S_hi, p % 2 = 1 ∧ 24 ≤ p / 2 ∧ p / 2 ≤ Nat.sqrt (2 * k) / 2 := by
        intro p hp
        have hp_odd := (Finset.mem_filter.mp hp).1
        have hgt : 47 < p := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
        have hp_mem := Finset.mem_of_mem_erase hp_odd
        have hp_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).2
        have hp_pr := (Finset.mem_filter.mp hp_mem).2
        have hp2 : p % 2 = 1 := Nat.odd_iff.mp (hp_pr.odd_of_ne_two (by intro h; linarith))
        exact ⟨hp2, show 48 / 2 ≤ p / 2 from Nat.div_le_div_right (Nat.succ_le_of_lt hgt),
          Nat.div_le_div_right hp_le⟩
      have hterm_eq : ∀ p ∈ S_hi,
          (1 : ℚ) / (4 * ((p / 2 : ℕ) : ℚ) ^ 2) = (1 : ℚ) / ((p : ℚ) - 1) ^ 2 := by
        intro p hp
        have h1 := (hinj p hp).1
        have hp_eq : (p : ℚ) - 1 = 2 * ((p / 2 : ℕ) : ℚ) := by
          have : p = 2 * (p / 2) + 1 := by rw [← h1]; exact (Nat.div_add_mod p 2).symm
          have hq : (p : ℚ) = 2 * ((p / 2 : ℕ) : ℚ) + 1 := by exact_mod_cast this
          linarith
        rw [hp_eq]; ring
      have hmap2 : ∑ p ∈ S_hi, (1 : ℚ) / ((p : ℚ) - 1) ^ 2 =
          ∑ j ∈ S_hi.image (fun p : ℕ => p / 2), (1 : ℚ) / (4 * (j : ℚ) ^ 2) := by
        calc ∑ p ∈ S_hi, (1 : ℚ) / ((p : ℚ) - 1) ^ 2
            = ∑ p ∈ S_hi, (1 : ℚ) / (4 * ((p / 2 : ℕ) : ℚ) ^ 2) :=
              Finset.sum_congr rfl fun p hp => (hterm_eq p hp).symm
          _ = ∑ j ∈ S_hi.image (fun p : ℕ => p / 2), (1 : ℚ) / (4 * (j : ℚ) ^ 2) := by
              symm
              refine Finset.sum_image fun p₁ hp₁ p₂ hp₂ heq => ?_
              calc p₁ = 2 * (p₁ / 2) + p₁ % 2 := (Nat.div_add_mod p₁ 2).symm
                _ = 2 * (p₂ / 2) + p₂ % 2 := by rw [heq, (hinj p₁ hp₁).1, (hinj p₂ hp₂).1]
                _ = p₂ := Nat.div_add_mod p₂ 2
      rw [hmap2]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro j hj
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_Icc.mpr ⟨(hinj p hp).2.1, (hinj p hp).2.2⟩
    have htail := odd_tail_inv_sq_sum_le (Nat.sqrt (2 * k) / 2)
    linarith
  have hnum : (131 : ℚ) / 100 ≤ 2 * (∏ p ∈ oddPrimePrefix47, singularCorrFactor p) * (91 / 92) := by
    norm_num [oddPrimePrefix47, singularCorrFactor]
  have hlo_nn : 0 ≤ ∏ p ∈ oddPrimePrefix47, singularCorrFactor p := by
    norm_num [oddPrimePrefix47, singularCorrFactor]
  have hSlo_nn : 0 ≤ ∏ p ∈ S_lo, singularCorrFactor p := le_trans hlo_nn hlo_ge
  rw [hsplit]
  calc (131 : ℚ) / 100
      ≤ 2 * (∏ p ∈ oddPrimePrefix47, singularCorrFactor p) * (91 / 92) := hnum
    _ ≤ 2 * (∏ p ∈ S_lo, singularCorrFactor p) * (91 / 92) := by
        nlinarith
    _ ≤ 2 * (∏ p ∈ S_lo, singularCorrFactor p) * (∏ p ∈ S_hi, singularCorrFactor p) :=
        mul_le_mul_of_nonneg_left hhi_ge (by linarith)

/-- **`K09-007` Unconditional `13/10` Surplus Ratio for ALL `k ≥ 131` (Pure `ℚ`):**
    `13 * L(k) ≤ 10 * A(k)` for every `k ≥ 131`! -/
theorem k09_007_surplus_ratio_13_10 {k : ℕ} (hk : 131 ≤ k) :
    13 * indepGoldbachLimit k ≤ 10 * corrGoldbachMain k := by
  have hC : (131 : ℚ) / 100 ≤ singularSeriesPrefix k := k09_007_singular_series_ge_131_100 (by linarith)
  have hprod_le : singularSeriesPrefix k * (∏ p ∈ sqrtPrimes k, (1 - 1 / (p : ℚ))) ^ 2 ≤
      ∏ p ∈ sqrtPrimes k, corrLocalFactor k p := by
    have h1 : singularSeriesPrefix k * (∏ p ∈ sqrtPrimes k, (1 - 1 / (p : ℚ))) ^ 2 =
        ∏ p ∈ sqrtPrimes k, baseCorrLocalFactor p := by
      unfold singularSeriesPrefix
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
      exact (k09_007_local_factor_identity k hp2).1.symm
    rw [h1]
    exact rat_prod_le_prod (sqrtPrimes k) baseCorrLocalFactor (corrLocalFactor k)
      (fun p hp => (k09_007_local_factor_identity k (Finset.mem_filter.mp hp).2.two_le).2.1)
      (fun p hp => (k09_007_local_factor_identity k (Finset.mem_filter.mp hp).2.two_le).2.2)
  have hsq_nn : 0 ≤ (∏ p ∈ sqrtPrimes k, (1 - 1 / (p : ℚ))) ^ 2 := sq_nonneg _
  have hkm1_eq : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    have : 1 ≤ k := by linarith
    exact Nat.cast_sub this
  have hlin : (13 : ℚ) * (k : ℚ) ≤ 10 * ((k - 1 : ℕ) : ℚ) * ((131 : ℚ) / 100) := by
    rw [hkm1_eq]
    have hk_q : (131 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith
  have hkm1_nn : (0 : ℚ) ≤ ((k - 1 : ℕ) : ℚ) := by positivity
  unfold indepGoldbachLimit corrGoldbachMain
  calc 13 * ((k : ℚ) * (∏ p ∈ sqrtPrimes k, (1 - 1 / (p : ℚ))) ^ 2)
      = (13 * (k : ℚ)) * (∏ p ∈ sqrtPrimes k, (1 - 1 / (p : ℚ))) ^ 2 := by ring
    _ ≤ (10 * ((k - 1 : ℕ) : ℚ) * ((131 : ℚ) / 100)) *
          (∏ p ∈ sqrtPrimes k, (1 - 1 / (p : ℚ))) ^ 2 :=
        mul_le_mul_of_nonneg_right hlin hsq_nn
    _ ≤ (10 * ((k - 1 : ℕ) : ℚ) * singularSeriesPrefix k) *
          (∏ p ∈ sqrtPrimes k, (1 - 1 / (p : ℚ))) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ hsq_nn
        exact mul_le_mul_of_nonneg_left hC (by positivity)
    _ = 10 * ((k - 1 : ℕ) : ℚ) *
          (singularSeriesPrefix k * (∏ p ∈ sqrtPrimes k, (1 - 1 / (p : ℚ))) ^ 2) := by ring
    _ ≤ 10 * ((k - 1 : ℕ) : ℚ) * ∏ p ∈ sqrtPrimes k, corrLocalFactor k p :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = 10 * (((k - 1 : ℕ) : ℚ) * ∏ p ∈ sqrtPrimes k, corrLocalFactor k p) := by ring

-- ============================================================================
-- Section 2: Primitive Coprime Radius Capacity & Mod-210 Parity (`ExactGap/09, 11D, 12`)
-- ============================================================================

private theorem mod_two_eq_zero_or_one (n : ℕ) : n % 2 = 0 ∨ n % 2 = 1 := by
  have hlt := Nat.mod_lt n (by norm_num : 0 < 2)
  generalize n % 2 = r at hlt ⊢
  match r, hlt with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr rfl
  | _ + 2, h => linarith

private theorem sub_mod_two_of_le {a b : ℕ} (h : b ≤ a) :
    (a - b) % 2 = if a % 2 = b % 2 then 0 else 1 := by
  have hadd : (a - b) + b = a := Nat.sub_add_cancel h
  have hmod : a % 2 = ((a - b) % 2 + b % 2) % 2 := by
    conv_lhs => rw [← hadd]
    exact Nat.add_mod (a - b) b 2
  rcases mod_two_eq_zero_or_one a with ha | ha <;>
  rcases mod_two_eq_zero_or_one b with hb | hb <;>
  rcases mod_two_eq_zero_or_one (a - b) with hc | hc <;>
  (rw [ha, hb, hc] at hmod ⊢; simp at hmod ⊢)

/-- Primitive odd-endpoint Goldbach radii `r ∈ [1, M - 3]` coprime to `M` with `M - r` odd. -/
def primitiveOddRadii (M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (M - 3)).filter fun r => Nat.Coprime M r ∧ (M - r) % 2 = 1

/-- Every positive Goldbach prime pair `(M - r, M + r)` (`1 ≤ r`) forces `Nat.Coprime M r`. -/
theorem primitive_goldbach_radius_coprime {M r : ℕ} (hr : 1 ≤ r)
    (hpL : (M - r).Prime) (hpU : (M + r).Prime) : Nat.Coprime M r := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne1
  set q := (Nat.gcd M r).minFac
  have hq_pr : q.Prime := Nat.minFac_prime hne1
  have hqM : q ∣ M := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left M r)
  have hqr : q ∣ r := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right M r)
  have hqL : q ∣ M - r := Nat.dvd_sub hqM hqr
  have hqU : q ∣ M + r := dvd_add hqM hqr
  have heqL : q = M - r := (Nat.prime_dvd_prime_iff_eq hq_pr hpL).mp hqL
  have heqU : q = M + r := (Nat.prime_dvd_prime_iff_eq hq_pr hpU).mp hqU
  have hle : M - r ≤ M := Nat.sub_le M r
  linarith

/-- Helper: coprime elements in `Icc 1 (M - 1)` have exact cardinality `Nat.totient M` (`M ≥ 2`). -/
private theorem card_coprime_Icc_eq_totient {M : ℕ} (hM : 2 ≤ M) :
    ((Finset.Icc 1 (M - 1)).filter (Nat.Coprime M)).card = Nat.totient M := by
  have hM1 : M - 1 + 1 = M := Nat.sub_add_cancel (by linarith : 1 ≤ M)
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · intro ⟨⟨_, hle⟩, hcop⟩; exact ⟨by linarith, hcop⟩
  · intro ⟨hlt, hcop⟩
    refine ⟨⟨?_, by linarith⟩, hcop⟩
    by_contra h0
    have hr_lt1 : r < 1 := Nat.lt_of_not_ge h0
    have hr0 : r = 0 := by linarith
    rw [hr0, Nat.coprime_zero_right] at hcop; linarith

/-- **Primitive Coprime Radius Capacity Theorem (`ExactGap/09` — Even `M ≥ 4`):**
    `(primitiveOddRadii M).card = φ(M) - 1`. -/
theorem primitiveOddRadii_card_even {M : ℕ} (hM : 4 ≤ M) (hEv : M % 2 = 0) :
    (primitiveOddRadii M).card = Nat.totient M - 1 := by
  have hM1 : M - 1 + 1 = M := Nat.sub_add_cancel (by linarith : 1 ≤ M)
  have hM2 : M - 2 + 2 = M := Nat.sub_add_cancel (by linarith : 2 ≤ M)
  have hM3 : M - 3 + 3 = M := Nat.sub_add_cancel (by linarith : 3 ≤ M)
  have hfull := card_coprime_Icc_eq_totient (by linarith : 2 ≤ M)
  have hcopM1 : Nat.Coprime M (M - 1) := by
    have h1 : M = (M - 1) + 1 := hM1.symm
    conv_lhs => rw [h1]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hM1_mem : M - 1 ∈ (Finset.Icc 1 (M - 1)).filter (Nat.Coprime M) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith, le_refl _⟩, hcopM1⟩
  have heq : primitiveOddRadii M =
      ((Finset.Icc 1 (M - 1)).filter (Nat.Coprime M)).erase (M - 1) := by
    ext r
    simp only [primitiveOddRadii, Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase]
    constructor
    · intro ⟨⟨h1, h3⟩, hcop, _⟩; exact ⟨by intro h; linarith, ⟨h1, by linarith⟩, hcop⟩
    · intro ⟨hne, ⟨h1, hle⟩, hcop⟩
      have hodd_r : r % 2 = 1 := by
        by_contra hevr
        have hr0 : r % 2 = 0 := (mod_two_eq_zero_or_one r).resolve_right hevr
        have h2M : 2 ∣ M := Nat.dvd_of_mod_eq_zero hEv
        have h2r : 2 ∣ r := Nat.dvd_of_mod_eq_zero hr0
        have h2g : 2 ∣ Nat.gcd M r := Nat.dvd_gcd h2M h2r
        rw [hcop.gcd_eq_one] at h2g
        have h2le1 : 2 ≤ 1 := Nat.le_of_dvd (by norm_num) h2g
        linarith
      have hne2 : r ≠ M - 2 := by
        intro hEq
        have hpar2 : (M - 2) % 2 = 0 := by
          rw [sub_mod_two_of_le (by linarith : 2 ≤ M), hEv]
          simp
        rw [hEq, hpar2] at hodd_r
        cases hodd_r
      have hr_le3 : r ≤ M - 3 := by
        have hlt1 : r < M - 1 := Nat.lt_of_le_of_ne hle hne
        have hle2 : r ≤ M - 2 := by linarith
        have hlt2 : r < M - 2 := Nat.lt_of_le_of_ne hle2 hne2
        linarith
      have hpar_sub : (M - r) % 2 = 1 := by
        rw [sub_mod_two_of_le (by linarith : r ≤ M), hEv, hodd_r]
        simp
      exact ⟨⟨h1, hr_le3⟩, hcop, hpar_sub⟩
  rw [heq, Finset.card_erase_of_mem hM1_mem, hfull]

private theorem coprime_sub_of_coprime {M r : ℕ} (hr : r ≤ M) (hcop : Nat.Coprime M r) :
    Nat.Coprime M (M - r) := by
  refine Nat.coprime_of_dvd' fun p _ hpM hpSub => ?_
  have hpr : p ∣ r := by
    have hadd : (M - r) + r = M := Nat.sub_add_cancel hr
    exact (Nat.dvd_add_right hpSub).mp (hadd.symm ▸ hpM)
  have h1 : p ∣ Nat.gcd M r := Nat.dvd_gcd hpM hpr
  rwa [hcop.gcd_eq_one] at h1

/-- **Primitive Coprime Radius Capacity Theorem (`ExactGap/09` — Odd `M ≥ 5`):**
    `2 * (primitiveOddRadii M).card + 2 = φ(M)` (i.e., `|primitiveOddRadii M| = φ(M) / 2 - 1`). -/
theorem primitiveOddRadii_card_odd {M : ℕ} (hM : 5 ≤ M) (hOdd : M % 2 = 1) :
    2 * (primitiveOddRadii M).card + 2 = Nat.totient M := by
  have hM1 : M - 1 + 1 = M := Nat.sub_add_cancel (by linarith : 1 ≤ M)
  have hM2 : M - 2 + 2 = M := Nat.sub_add_cancel (by linarith : 2 ≤ M)
  have hM3 : M - 3 + 3 = M := Nat.sub_add_cancel (by linarith : 3 ≤ M)
  set U := (Finset.Icc 1 (M - 1)).filter (Nat.Coprime M)
  set U_ev := U.filter (fun r => r % 2 = 0)
  set U_od := U.filter (fun r => r % 2 = 1)
  have hfull : U.card = Nat.totient M := card_coprime_Icc_eq_totient (by linarith)
  have hpart : U_ev.card + U_od.card = U.card := by
    have hdisj : Disjoint U_ev U_od := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      have a1 := (Finset.mem_filter.mp h1).2
      have a2 := (Finset.mem_filter.mp h2).2
      linarith
    have hun : U_ev ∪ U_od = U := by
      ext r
      simp only [U_ev, U_od, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases he : r % 2 = 0
        · exact Or.inl ⟨h, he⟩
        · exact Or.inr ⟨h, (mod_two_eq_zero_or_one r).resolve_left he⟩
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  have hbij : U_ev.card = U_od.card := by
    refine Finset.card_bij (fun r _ => M - r) ?_ ?_ ?_
    · intro r hr
      obtain ⟨hrU, hrEv⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrIcc, hrCop⟩ := Finset.mem_filter.mp hrU
      obtain ⟨h1, hle⟩ := Finset.mem_Icc.mp hrIcc
      have hr_le : r ≤ M := by linarith
      have hsub : M - r + r = M := Nat.sub_add_cancel hr_le
      have hcop_sub : Nat.Coprime M (M - r) := coprime_sub_of_coprime hr_le hrCop
      have hpar : (M - r) % 2 = 1 := by
        rw [sub_mod_two_of_le hr_le, hOdd, hrEv]
        simp
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩, hcop_sub⟩, hpar⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1).1).2
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr₂).1).1).2
      have hs1 : M - r₁ + r₁ = M := Nat.sub_add_cancel (by linarith)
      have hs2 : M - r₂ + r₂ = M := Nat.sub_add_cancel (by linarith)
      linarith
    · intro r hr
      obtain ⟨hrU, hrOd⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrIcc, hrCop⟩ := Finset.mem_filter.mp hrU
      obtain ⟨h1, hle⟩ := Finset.mem_Icc.mp hrIcc
      have hr_le : r ≤ M := by linarith
      have hsub : M - r + r = M := Nat.sub_add_cancel hr_le
      have hcop_sub : Nat.Coprime M (M - r) := coprime_sub_of_coprime hr_le hrCop
      have hpar : (M - r) % 2 = 0 := by
        rw [sub_mod_two_of_le hr_le, hOdd, hrOd]
        simp
      exact ⟨M - r, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩, hcop_sub⟩, hpar⟩, Nat.sub_sub_self hr_le⟩
  have hM1_mem : M - 1 ∈ U_ev := by
    have hcopM1 : Nat.Coprime M (M - 1) := by
      have h1 : M = (M - 1) + 1 := hM1.symm
      conv_lhs => rw [h1]
      exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
    have hparM1 : (M - 1) % 2 = 0 := by
      rw [sub_mod_two_of_le (by linarith : 1 ≤ M), hOdd]
      simp
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by linarith, le_refl _⟩, hcopM1⟩, hparM1⟩
  have heq : primitiveOddRadii M = U_ev.erase (M - 1) := by
    ext r
    simp only [primitiveOddRadii, U_ev, U, Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase]
    constructor
    · intro ⟨⟨h1, h3⟩, hcop, hpar⟩
      have hrEv : r % 2 = 0 := by
        have hs := sub_mod_two_of_le (by linarith : r ≤ M)
        rw [hOdd, hpar] at hs
        rcases mod_two_eq_zero_or_one r with h0 | h1p
        · exact h0
        · rw [h1p] at hs
          simp at hs
      exact ⟨by intro h; linarith, ⟨⟨h1, by linarith⟩, hcop⟩, hrEv⟩
    · intro ⟨hne, ⟨⟨h1, hle⟩, hcop⟩, hev⟩
      have hne2 : r ≠ M - 2 := by
        intro hEq
        have hpar2 : (M - 2) % 2 = 1 := by
          rw [sub_mod_two_of_le (by linarith : 2 ≤ M), hOdd]
          simp
        rw [hEq, hpar2] at hev
        cases hev
      have hr_le3 : r ≤ M - 3 := by
        have hlt1 : r < M - 1 := Nat.lt_of_le_of_ne hle hne
        have hle2 : r ≤ M - 2 := by linarith
        have hlt2 : r < M - 2 := Nat.lt_of_le_of_ne hle2 hne2
        linarith
      have hpar_sub : (M - r) % 2 = 1 := by
        rw [sub_mod_two_of_le (by linarith : r ≤ M), hOdd, hev]
        simp
      exact ⟨⟨h1, hr_le3⟩, hcop, hpar_sub⟩
  have hcard_er : (primitiveOddRadii M).card = U_ev.card - 1 := by
    rw [heq, Finset.card_erase_of_mem hM1_mem]
  have hUev_pos : 1 ≤ U_ev.card := Finset.card_pos.mpr ⟨M - 1, hM1_mem⟩
  have hUev_sub : U_ev.card - 1 + 1 = U_ev.card := Nat.sub_add_cancel hUev_pos
  linarith

/-- **`ExactGap/11D` 105 CRT-Matched Mod-210 Parity Pairs:**
    Every `a < 105` pairs with `a + 105` toggling parity while preserving exact `mod 3, 5, 7` residues. -/
theorem mod210_crt_matched_parity_pairs (a : ℕ) :
    (a + 105) % 2 ≠ a % 2 ∧
    (a + 105) % 3 = a % 3 ∧
    (a + 105) % 5 = a % 5 ∧
    (a + 105) % 7 = a % 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.add_mod]
    rcases mod_two_eq_zero_or_one a with h | h <;> (rw [h]; norm_num)
  · rw [show (105 : ℕ) = 3 * 35 by norm_num, Nat.add_mul_mod_self_left]
  · rw [show (105 : ℕ) = 5 * 21 by norm_num, Nat.add_mul_mod_self_left]
  · rw [show (105 : ℕ) = 7 * 15 by norm_num, Nat.add_mul_mod_self_left]

/-- **`ExactGap/12` One-Sided `√E`-Pivot Zero Self-Prime Exception:**
    For any `E ≥ 6` and prime `p` with `p^2 < E`, `E - p > √E` (so no sieve prime `q ≤ √E` can equal `E - p`). -/
theorem one_sided_sqrt_pivot_no_self_prime {E p : ℕ} (hE : 6 ≤ E) (hp : p.Prime)
    (hp_sq : p ^ 2 < E) :
    Nat.sqrt E < E - p ∧ ∀ q : ℕ, q.Prime → q ≤ Nat.sqrt E → q ≠ E - p := by
  have hp_le_s : p ≤ Nat.sqrt E := Nat.le_sqrt.mpr (by rw [← sq]; exact le_of_lt hp_sq)
  have hs_ge2 : 2 ≤ Nat.sqrt E := Nat.le_sqrt.mpr (by linarith)
  have hsq_le : Nat.sqrt E * Nat.sqrt E ≤ E := Nat.sqrt_le E
  have hlt : Nat.sqrt E < E - p := by
    have hp_le_E : p ≤ E := by nlinarith
    have hsub_add : (E - p) + p = E := Nat.sub_add_cancel hp_le_E
    by_cases h2 : Nat.sqrt E = 2
    · have : p ≤ 2 := by linarith
      have : p = 2 := by have := hp.two_le; linarith
      linarith
    · have : 3 ≤ Nat.sqrt E := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hs_ge2 (Ne.symm h2))
      nlinarith
  exact ⟨hlt, fun q _ hq => ne_of_lt (lt_of_le_of_lt hq hlt)⟩



end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Support.SingularSeriesAndCoprimeCapacityArchiveImport
