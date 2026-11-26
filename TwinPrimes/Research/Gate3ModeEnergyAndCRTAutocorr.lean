module

public import TwinPrimes.Research.HarmonicParsevalAndSubPoissonInheritance

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Gate3ModeEnergyAndCRTAutocorr

open ExactFlickerTheorem.TwinPrimes.TwinWaveFunctions
open ExactFlickerTheorem.TwinPrimes.Research.HarmonicAntiSyncFourSpeciesCRT
open ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionAndWindowVariance
open ExactFlickerTheorem.TwinPrimes.Research.Gate23FubiniCancellationAndSubPoissonBounds
open ExactFlickerTheorem.TwinPrimes.Research.HarmonicParsevalAndSubPoissonInheritance

@[expose] public section

attribute [local instance 10] Classical.propDecidable

-- ============================================================================
-- SECTION 1: FACTORIZED PARSEVAL MODE ENERGY & UNIVERSAL |D|=1 CEILING
-- ============================================================================

/-- Prime-local autocorrelation of the centered zero-mean pair wave:
    `γ_q(d) = ∑_{r < q} c_q(r) * c_q((r + d) % q)`. -/
def centeredWaveAutocorr (step b₁ b₂ q d : ℕ) : ℤ :=
  ∑ r ∈ Finset.range q,
    centeredPairWave step b₁ b₂ q r * centeredPairWave step b₁ b₂ q ((r + d) % q)

/-- Pure-`ℤ` sliding-window second-moment Fubini expansion for ANY periodic function `g : ℕ → ℤ`. -/
theorem sum_sq_window_int_eq_autocorr_sum {P : ℕ} (hP : 0 < P) (L : ℕ) (g : ℕ → ℤ) :
    (∑ a ∈ Finset.range P, (∑ i ∈ Finset.range L, g ((a + i) % P)) ^ 2) =
      (L : ℤ) * (∑ a ∈ Finset.range P, g a ^ 2) +
      2 * ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℤ) *
        (∑ a ∈ Finset.range P, g a * g ((a + d) % P)) := by
  have hshift_prod : ∀ i j : ℕ, i ≤ j →
      (∑ a ∈ Finset.range P, g ((a + i) % P) * g ((a + j) % P)) =
      ∑ a ∈ Finset.range P, g a * g ((a + (j - i)) % P) := by
    intro i j hij
    have hmod_step : ∀ a : ℕ, g ((a + i) % P) * g ((a + j) % P) =
        g ((a + i) % P) * g (((a + i) % P + (j - i)) % P) := by
      intro a
      congr 2
      have hsub : a + i + (j - i) = a + j := by linarith [Nat.sub_add_cancel hij]
      rw [Nat.add_mod ((a + i) % P) (j - i) P, Nat.mod_mod, ← Nat.add_mod, hsub]
    rw [Finset.sum_congr rfl fun a _ => hmod_step a]
    exact sum_range_cyclic_shift_int hP i (fun x => g x * g ((x + (j - i)) % P))
  have hexp : (∑ a ∈ Finset.range P, (∑ i ∈ Finset.range L, g ((a + i) % P)) ^ 2) =
      ∑ p ∈ Finset.range L ×ˢ Finset.range L,
        ∑ a ∈ Finset.range P, g ((a + p.1) % P) * g ((a + p.2) % P) := by
    have hsq : ∀ a ∈ Finset.range P,
        (∑ i ∈ Finset.range L, g ((a + i) % P)) ^ 2 =
        ∑ p ∈ Finset.range L ×ˢ Finset.range L, g ((a + p.1) % P) * g ((a + p.2) % P) := by
      intro a _
      rw [sq, Finset.sum_mul, Finset.sum_product]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
  rw [hexp]
  set S := Finset.range L ×ˢ Finset.range L
  set S_eq := S.filter (fun p => p.1 = p.2)
  set S_lt := S.filter (fun p => p.1 < p.2)
  set S_gt := S.filter (fun p => p.2 < p.1)
  have hpart1 : (∑ p ∈ S, ∑ a ∈ Finset.range P, g ((a + p.1) % P) * g ((a + p.2) % P)) =
      (∑ p ∈ S_eq, ∑ a ∈ Finset.range P, g ((a + p.1) % P) * g ((a + p.2) % P)) +
      (∑ p ∈ S.filter (fun p => ¬ (p.1 = p.2)),
        ∑ a ∈ Finset.range P, g ((a + p.1) % P) * g ((a + p.2) % P)) :=
    (Finset.sum_filter_add_sum_filter_not S (fun p => p.1 = p.2) _).symm
  have hpart2 : (∑ p ∈ S.filter (fun p => ¬ (p.1 = p.2)),
        ∑ a ∈ Finset.range P, g ((a + p.1) % P) * g ((a + p.2) % P)) =
      (∑ p ∈ S_lt, ∑ a ∈ Finset.range P, g ((a + p.1) % P) * g ((a + p.2) % P)) +
      (∑ p ∈ S_gt, ∑ a ∈ Finset.range P, g ((a + p.1) % P) * g ((a + p.2) % P)) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not (S.filter (fun p => ¬ (p.1 = p.2)))
      (fun p => p.1 < p.2) (fun p => ∑ a ∈ Finset.range P, g ((a + p.1) % P) * g ((a + p.2) % P))).symm
    have hf1 : (S.filter (fun p => ¬ (p.1 = p.2))).filter (fun p => p.1 < p.2) = S_lt := by
      ext p; simp only [S_lt, Finset.mem_filter]; constructor
      · rintro ⟨⟨hp, _⟩, hlt⟩; exact ⟨hp, hlt⟩
      · rintro ⟨hp, hlt⟩; exact ⟨⟨hp, ne_of_lt hlt⟩, hlt⟩
    have hf2 : (S.filter (fun p => ¬ (p.1 = p.2))).filter (fun p => ¬ (p.1 < p.2)) = S_gt := by
      ext p; simp only [S_gt, Finset.mem_filter]; constructor
      · rintro ⟨⟨hp, hne⟩, hnlt⟩
        exact ⟨hp, lt_of_le_of_ne (Nat.le_of_not_gt hnlt) (Ne.symm hne)⟩
      · rintro ⟨hp, hgt⟩
        exact ⟨⟨hp, ne_of_gt hgt⟩, not_lt.mpr (le_of_lt hgt)⟩
    rw [hf1, hf2] at hsplit; exact hsplit
  have hdiag : (∑ p ∈ S_eq, ∑ a ∈ Finset.range P, g ((a + p.1) % P) * g ((a + p.2) % P)) =
      (L : ℤ) * (∑ a ∈ Finset.range P, g a ^ 2) := by
    have hbij : (∑ p ∈ S_eq, ∑ a ∈ Finset.range P, g ((a + p.1) % P) * g ((a + p.2) % P)) =
        ∑ i ∈ Finset.range L, ∑ a ∈ Finset.range P, g a ^ 2 := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · rintro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
        dsimp only at heq
        have he1 := (Finset.mem_filter.mp h1).2
        have he2 := (Finset.mem_filter.mp h2).2
        exact Prod.ext heq (by linarith)
      · intro i hi
        exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hi⟩, rfl⟩, rfl⟩
      · intro p hp
        have he := (Finset.mem_filter.mp hp).2
        rw [← he]
        have hsq' : ∀ a ∈ Finset.range P, g ((a + p.1) % P) * g ((a + p.1) % P) = g ((a + p.1) % P) ^ 2 :=
          fun a _ => (sq _).symm
        rw [Finset.sum_congr rfl hsq']
        exact sum_range_cyclic_shift_int hP p.1 (fun x => g x ^ 2)
    rw [hbij, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hgt_eq_lt : (∑ p ∈ S_gt, ∑ a ∈ Finset.range P, g ((a + p.1) % P) * g ((a + p.2) % P)) =
      ∑ p ∈ S_lt, ∑ a ∈ Finset.range P, g ((a + p.1) % P) * g ((a + p.2) % P) := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ hp
      obtain ⟨hmem, hgt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, hi⟩, hgt⟩
    · rintro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · rintro ⟨i, j⟩ hp
      obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hmem
      exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, hi⟩, hlt⟩, rfl⟩
    · rintro ⟨i, j⟩ _
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hlt_eq : (∑ p ∈ S_lt, ∑ a ∈ Finset.range P, g ((a + p.1) % P) * g ((a + p.2) % P)) =
      ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℤ) * (∑ a ∈ Finset.range P, g a * g ((a + d) % P)) := by
    have hbij : (∑ p ∈ S_lt, ∑ a ∈ Finset.range P, g ((a + p.1) % P) * g ((a + p.2) % P)) =
        ∑ d ∈ Finset.Ico 1 L, ∑ i ∈ Finset.range (L - d),
          ∑ a ∈ Finset.range P, g a * g ((a + d) % P) := by
      trans (∑ x ∈ (Finset.Ico 1 L).sigma (fun d => Finset.range (L - d)),
          ∑ a ∈ Finset.range P, g a * g ((a + x.1) % P))
      · refine Finset.sum_bij (fun p _ => (⟨p.2 - p.1, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
        · rintro ⟨i, j⟩ hp
          obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hp
          obtain ⟨hi, hj⟩ := Finset.mem_product.mp hmem
          have hiL : i < L := Finset.mem_range.mp hi
          have hjL : j < L := Finset.mem_range.mp hj
          have hsub : i + (j - i) = j := by linarith [Nat.sub_add_cancel (le_of_lt hlt)]
          refine Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨by linarith, by linarith⟩,
            Finset.mem_range.mpr ?_⟩
          have hsub2 := Nat.sub_add_cancel (show j - i ≤ L by linarith)
          linarith
        · rintro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
          have hlt1 : i1 < j1 := (Finset.mem_filter.mp h1).2
          have hlt2 : i2 < j2 := (Finset.mem_filter.mp h2).2
          have hd_eq : j1 - i1 = j2 - i2 := congrArg Sigma.fst heq
          have hi_eq : i1 = i2 := by
            have h := congrArg Sigma.snd heq; simpa using h
          have h1' := Nat.sub_add_cancel (le_of_lt hlt1)
          have h2' := Nat.sub_add_cancel (le_of_lt hlt2)
          exact Prod.ext hi_eq (by linarith)
        · rintro ⟨d, i⟩ hdi
          obtain ⟨hd, hi⟩ := Finset.mem_sigma.mp hdi
          obtain ⟨hd1, hdL⟩ := Finset.mem_Ico.mp hd
          have hi_lt : i < L - d := Finset.mem_range.mp hi
          have hsub := Nat.sub_add_cancel (le_of_lt hdL)
          refine ⟨(i, i + d), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by linarith), Finset.mem_range.mpr (by linarith)⟩,
            by linarith⟩, ?_⟩
          ext
          · exact Nat.add_sub_cancel_left i d
          · simp
        · rintro ⟨i, j⟩ hp
          have hlt : i < j := (Finset.mem_filter.mp hp).2
          exact hshift_prod i j (le_of_lt hlt)
      · exact Finset.sum_sigma (Finset.Ico 1 L) (fun d => Finset.range (L - d))
          (fun x => ∑ a ∈ Finset.range P, g a * g ((a + x.1) % P))
    rw [hbij]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hpart1, hpart2, hdiag, hgt_eq_lt, hlt_eq]
  ring

/-- **`R8.1a`:** Exact 3-Value Formula for Prime-Local Centered-Wave Autocorrelation `γ_q(d)`:
    1. `γ_q(d) = q * (q * (q - ν(q; d)) - (q - 2)^2)`;
    2. `q ∣ d` (`ν = 2`) ⇒ `γ_q(d) = 2 * q * (q - 2)`;
    3. `¬ (q ∣ d)` and `q ∣ (step * d ± g)` (`ν = 3`) ⇒ `γ_q(d) = q * (q - 4)`;
    4. Non-resonant (`ν = 4`) ⇒ `γ_q(d) = -4 * q < 0`! -/
theorem centeredWaveAutocorr_exact_values
    {step b₁ b₂ q d : ℕ} (hb : b₁ ≤ b₂) (hq_pr : Nat.Prime q) (hq5 : 5 ≤ q)
    (hcop : Nat.Coprime step q) (hgap : ¬ (q ∣ (b₂ - b₁))) :
    let ν := twinAutocorrForbiddenCount step (b₂ - b₁) q d
    centeredWaveAutocorr step b₁ b₂ q d =
      (q : ℤ) * ((q : ℤ) * ((q - ν : ℕ) : ℤ) - ((q - 2 : ℕ) : ℤ) ^ 2) ∧
    (q ∣ d → centeredWaveAutocorr step b₁ b₂ q d = 2 * (q : ℤ) * ((q - 2 : ℕ) : ℤ)) ∧
    (¬ (q ∣ d) →
      (((q : ℤ) ∣ (step : ℤ) * (d : ℤ) - ((b₂ - b₁ : ℕ) : ℤ)) ∨
       ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) + ((b₂ - b₁ : ℕ) : ℤ))) →
      centeredWaveAutocorr step b₁ b₂ q d = (q : ℤ) * ((q - 4 : ℕ) : ℤ)) ∧
    (¬ (q ∣ d) →
      ¬ (((q : ℤ) ∣ (step : ℤ) * (d : ℤ) - ((b₂ - b₁ : ℕ) : ℤ)) ∨
         ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) + ((b₂ - b₁ : ℕ) : ℤ))) →
      centeredWaveAutocorr step b₁ b₂ q d = -(4 * (q : ℤ))) := by
  dsimp only
  set g := b₂ - b₁
  set ν := twinAutocorrForbiddenCount step g q d
  have hQ1 : ∀ r ∈ ({q} : Finset ℕ), Nat.Prime r ∧ 5 ≤ r ∧ Nat.Coprime step r ∧ ¬ (r ∣ g) := by
    intro r hr; rw [Finset.mem_singleton.mp hr]; exact ⟨hq_pr, hq5, hcop, hgap⟩
  have hexp := centeredPairWave_zero_mean_and_window_powerset_expansion {q} (L := 1) hb hQ1
  have hloc : ∀ x : ℕ, centeredPairWave step b₁ b₂ q x =
      (q : ℤ) * (if ¬ (q ∣ (step * x + b₁)) ∧ ¬ (q ∣ (step * x + b₂)) then (1 : ℤ) else 0) -
      ((q - 2 : ℕ) : ℤ) := by
    intro x
    have h := hexp.1 q (Finset.mem_singleton_self q) x
    linarith
  set ind : ℕ → ℤ := fun x =>
    if ¬ (q ∣ (step * x + b₁)) ∧ ¬ (q ∣ (step * x + b₂)) then 1 else 0
  have hsum_ind : (∑ r ∈ Finset.range q, ind r) = ((q - 2 : ℕ) : ℤ) := by
    have h0 := hexp.2.1 q (Finset.mem_singleton_self q)
    have hrew : (∑ r ∈ Finset.range q, centeredPairWave step b₁ b₂ q r) =
        (q : ℤ) * (∑ r ∈ Finset.range q, ind r) - (q : ℤ) * ((q - 2 : ℕ) : ℤ) := by
      rw [Finset.sum_congr rfl fun r _ => hloc r, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hrew] at h0
    have hq_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq_pr.pos
    nlinarith
  have hsum_ind_shift : (∑ r ∈ Finset.range q, ind ((r + d) % q)) = ((q - 2 : ℕ) : ℤ) := by
    rw [sum_range_cyclic_shift_int hq_pr.pos d ind, hsum_ind]
  have hsum_prod : (∑ r ∈ Finset.range q, ind r * ind ((r + d) % q)) = ((q - ν : ℕ) : ℤ) := by
    have hcrt := closed_form_crt_twin_autocorrelation ({q} : Finset ℕ) hb d hQ1
    simp only [Finset.prod_singleton] at hcrt
    unfold periodicAutocorr harmonicBothOpenInd at hcrt
    have hnat_eq : (∑ r ∈ Finset.range q,
        (if ∀ p ∈ ({q} : Finset ℕ), ¬ (p ∣ (step * r + b₁)) ∧ ¬ (p ∣ (step * r + b₂)) then 1 else 0) *
        (if ∀ p ∈ ({q} : Finset ℕ), ¬ (p ∣ (step * ((r + d) % q) + b₁)) ∧ ¬ (p ∣ (step * ((r + d) % q) + b₂))
          then 1 else 0)) = q - ν := hcrt
    have hz : (((∑ r ∈ Finset.range q,
        (if ∀ p ∈ ({q} : Finset ℕ), ¬ (p ∣ (step * r + b₁)) ∧ ¬ (p ∣ (step * r + b₂)) then (1 : ℕ) else 0) *
        (if ∀ p ∈ ({q} : Finset ℕ), ¬ (p ∣ (step * ((r + d) % q) + b₁)) ∧ ¬ (p ∣ (step * ((r + d) % q) + b₂))
          then 1 else 0) : ℕ)) : ℤ) = ((q - ν : ℕ) : ℤ) := by exact_mod_cast hnat_eq
    rw [Nat.cast_sum] at hz
    rw [← hz]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [ind]
    simp only [Finset.mem_singleton, forall_eq, Nat.cast_mul]
    split_ifs <;> simp
  have hmain : centeredWaveAutocorr step b₁ b₂ q d =
      (q : ℤ) * ((q : ℤ) * ((q - ν : ℕ) : ℤ) - ((q - 2 : ℕ) : ℤ) ^ 2) := by
    unfold centeredWaveAutocorr
    have hterm : ∀ r ∈ Finset.range q,
        centeredPairWave step b₁ b₂ q r * centeredPairWave step b₁ b₂ q ((r + d) % q) =
        (q : ℤ) ^ 2 * (ind r * ind ((r + d) % q)) -
        (q : ℤ) * ((q - 2 : ℕ) : ℤ) * ind r -
        (q : ℤ) * ((q - 2 : ℕ) : ℤ) * ind ((r + d) % q) +
        ((q - 2 : ℕ) : ℤ) ^ 2 := by
      intro r _
      rw [hloc r, hloc ((r + d) % q)]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum_prod, hsum_ind, hsum_ind_shift]
    ring
  have hlaws := crt_autocorr_generic_anti_bunching_and_resonance_laws hq5
  refine ⟨hmain, fun hqd => ?_, fun hnd hor => ?_, fun hnd hnor => ?_⟩
  · have hν : ν = 2 := by unfold ν twinAutocorrForbiddenCount; simp only [eq_true hqd, ↓reduceIte]
    rw [hmain, hν]
    have hz : ((q * (q - 2) : ℕ) : ℤ) = (((q - 2) ^ 2 + 2 * (q - 2) : ℕ) : ℤ) := by
      exact_mod_cast hlaws.2.2.1.1
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at hz
    linear_combination (q : ℤ) * hz
  · have hν : ν = 3 := by
      unfold ν twinAutocorrForbiddenCount
      simp only [eq_false hnd, eq_true hor, ↓reduceIte]
    rw [hmain, hν]
    have hz : ((q * (q - 3) : ℕ) : ℤ) = (((q - 2) ^ 2 + (q - 4) : ℕ) : ℤ) := by
      exact_mod_cast hlaws.2.1.1
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] at hz
    linear_combination (q : ℤ) * hz
  · have hν : ν = 4 := by
      unfold ν twinAutocorrForbiddenCount
      simp only [eq_false hnd, eq_false hnor, ↓reduceIte]
    rw [hmain, hν]
    have hz : ((q * (q - 4) + 4 : ℕ) : ℤ) = (((q - 2) ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast hlaws.1.1
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at hz
    linear_combination (q : ℤ) * hz

/-- **`R8.1b`:** Exact CRT Factorization of Lagged Harmonic Mode Sums for ANY `D ⊆ Q`. -/
theorem crt_mode_lag_sum_factorization
    (Q : Finset ℕ) {step b₁ b₂ d : ℕ}
    (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    ∀ D : Finset ℕ, D ⊆ Q →
      let P := ∏ q ∈ Q, q
      (∑ a ∈ Finset.range P,
        modeWaveProd step b₁ b₂ D a * modeWaveProd step b₁ b₂ D ((a + d) % P)) =
      (∏ q ∈ (Q \ D), (q : ℤ)) * (∏ q ∈ D, centeredWaveAutocorr step b₁ b₂ q d) := by
  have hper_c : ∀ (q x : ℕ), centeredPairWave step b₁ b₂ q x = centeredPairWave step b₁ b₂ q (x % q) := by
    intro q x; unfold centeredPairWave
    have hd1 : (q ∣ (step * x + b₁)) ↔ (q ∣ (step * (x % q) + b₁)) := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
        Nat.add_mod (step * x) b₁ q, Nat.mul_mod step x q,
        Nat.add_mod (step * (x % q)) b₁ q, Nat.mul_mod step (x % q) q, Nat.mod_mod]
    have hd2 : (q ∣ (step * x + b₂)) ↔ (q ∣ (step * (x % q) + b₂)) := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
        Nat.add_mod (step * x) b₂ q, Nat.mul_mod step x q,
        Nat.add_mod (step * (x % q)) b₂ q, Nat.mul_mod step (x % q) q, Nat.mod_mod]
    by_cases h : ¬ (q ∣ (step * x + b₁)) ∧ ¬ (q ∣ (step * x + b₂))
    · have h' : ¬ (q ∣ (step * (x % q) + b₁)) ∧ ¬ (q ∣ (step * (x % q) + b₂)) :=
        ⟨fun h1 => h.1 (hd1.mpr h1), fun h2 => h.2 (hd2.mpr h2)⟩
      simp only [eq_true h, eq_true h', ↓reduceIte]
    · have h' : ¬ (¬ (q ∣ (step * (x % q) + b₁)) ∧ ¬ (q ∣ (step * (x % q) + b₂))) :=
        fun ha => h ⟨fun h1 => ha.1 (hd1.mp h1), fun h2 => ha.2 (hd2.mp h2)⟩
      simp only [eq_false h, eq_false h', ↓reduceIte]
  induction Q using Finset.induction_on with
  | empty =>
    intro D hD
    have hD0 : D = ∅ := Finset.subset_empty.mp hD
    subst hD0
    simp [modeWaveProd]
  | @insert q0 Q' hq0nQ' ih =>
    intro D hD
    dsimp only
    have hq0 := hQ q0 (Finset.mem_insert_self q0 Q')
    have hQ' : ∀ q ∈ Q', Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)) :=
      fun q hq => hQ q (Finset.mem_insert_of_mem hq)
    set P' := ∏ r ∈ Q', r
    have hP_eq : ∏ r ∈ insert q0 Q', r = q0 * P' := Finset.prod_insert hq0nQ'
    have hP'_pos : 0 < P' := Finset.prod_pos fun r hr => (hQ' r hr).1.pos
    have hcop : Nat.Coprime q0 P' := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      have hne : q0 ≠ r := fun h => hq0nQ' (h ▸ hr)
      exact (Nat.coprime_primes hq0.1 (hQ' r hr).1).mpr hne
    -- CRT sum bijection on range (q0 * P') ↔ range q0 ×ˢ range P'
    have hcrt_bij : ∀ F : ℕ → ℕ → ℤ,
        (∑ a ∈ Finset.range (q0 * P'), F (a % q0) (a % P')) =
        (∑ x ∈ Finset.range q0, ∑ y ∈ Finset.range P', F x y) := by
      intro F
      trans (∑ p ∈ Finset.range q0 ×ˢ Finset.range P', F p.1 p.2)
      · refine Finset.sum_bij (fun a _ => (a % q0, a % P')) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro a _
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hq0.1.pos),
            Finset.mem_range.mpr (Nat.mod_lt a hP'_pos)⟩
        · intro a1 ha1 a2 ha2 heq
          have h1 : a1 < q0 * P' := Finset.mem_range.mp ha1
          have h2 : a2 < q0 * P' := Finset.mem_range.mp ha2
          have hm := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
            ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
          change a1 % (q0 * P') = a2 % (q0 * P') at hm
          rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm
        · rintro ⟨x, y⟩ hxy
          obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
          have hx_lt : x < q0 := Finset.mem_range.mp hx
          have hy_lt : y < P' := Finset.mem_range.mp hy
          set cr := Nat.chineseRemainder hcop x y
          set c := cr.val % (q0 * P')
          have hc_lt : c < q0 * P' := Nat.mod_lt cr.val (Nat.mul_pos hq0.1.pos hP'_pos)
          have hcx : c % q0 = x := by
            calc c % q0 = cr.val % q0 := Nat.mod_mod_of_dvd cr.val (dvd_mul_right q0 P')
              _ = x % q0 := cr.property.1
              _ = x := Nat.mod_eq_of_lt hx_lt
          have hcy : c % P' = y := by
            calc c % P' = cr.val % P' := Nat.mod_mod_of_dvd cr.val (dvd_mul_left P' q0)
              _ = y % P' := cr.property.2
              _ = y := Nat.mod_eq_of_lt hy_lt
          exact ⟨c, Finset.mem_range.mpr hc_lt, Prod.ext hcx hcy⟩
      · exact Finset.sum_product (Finset.range q0) (Finset.range P') (fun p => F p.1 p.2)
    have hmod_Q' : ∀ (S : Finset ℕ) (hS : S ⊆ Q') (a : ℕ),
        modeWaveProd step b₁ b₂ S a = modeWaveProd step b₁ b₂ S (a % P') ∧
        modeWaveProd step b₁ b₂ S ((a + d) % (q0 * P')) = modeWaveProd step b₁ b₂ S ((a % P' + d) % P') := by
      intro S hS a
      constructor
      · unfold modeWaveProd
        refine Finset.prod_congr rfl fun r hr => ?_
        have hrP' : r ∣ P' := Finset.dvd_prod_of_mem id (hS hr)
        rw [hper_c r a, hper_c r (a % P'), Nat.mod_mod_of_dvd a hrP']
      · unfold modeWaveProd
        refine Finset.prod_congr rfl fun r hr => ?_
        have hrP' : r ∣ P' := Finset.dvd_prod_of_mem id (hS hr)
        have hrP : r ∣ q0 * P' := dvd_mul_of_dvd_right hrP' q0
        rw [hper_c r ((a + d) % (q0 * P')), Nat.mod_mod_of_dvd (a + d) hrP,
          hper_c r ((a % P' + d) % P'), Nat.mod_mod_of_dvd (a % P' + d) hrP',
          Nat.add_mod a d r, Nat.add_mod (a % P') d r, Nat.mod_mod_of_dvd a hrP']
    rw [hP_eq]
    by_cases hq0D : q0 ∈ D
    · set D' := D.erase q0
      have hD'_sub : D' ⊆ Q' := by
        intro r hr
        have ⟨hne, hrD⟩ := Finset.mem_erase.mp hr
        rcases Finset.mem_insert.mp (hD hrD) with rfl | hr'
        · exact False.elim (hne rfl)
        · exact hr'
      have hD_eq : D = insert q0 D' := (Finset.insert_erase hq0D).symm
      have hq0nD' : q0 ∉ D' := Finset.notMem_erase q0 D
      have hsdiff : insert q0 Q' \ D = Q' \ D' := by
        ext r; simp only [Finset.mem_sdiff, Finset.mem_insert, D', Finset.mem_erase]
        constructor
        · rintro ⟨rfl | hr', hnr⟩
          · exact False.elim (hnr hq0D)
          · exact ⟨hr', fun ⟨_, hrD⟩ => hnr hrD⟩
        · rintro ⟨hr', hnr⟩
          refine ⟨Or.inr hr', fun hrD => hnr ⟨fun h => hq0nQ' (h ▸ hr'), hrD⟩⟩
      have hterm : ∀ a : ℕ,
          modeWaveProd step b₁ b₂ D a * modeWaveProd step b₁ b₂ D ((a + d) % (q0 * P')) =
          (centeredPairWave step b₁ b₂ q0 (a % q0) *
            centeredPairWave step b₁ b₂ q0 ((a % q0 + d) % q0)) *
          (modeWaveProd step b₁ b₂ D' (a % P') *
            modeWaveProd step b₁ b₂ D' ((a % P' + d) % P')) := by
        intro a
        have hm1 : modeWaveProd step b₁ b₂ D a =
            centeredPairWave step b₁ b₂ q0 (a % q0) * modeWaveProd step b₁ b₂ D' (a % P') := by
          unfold modeWaveProd
          rw [hD_eq, Finset.prod_insert hq0nD', hper_c q0 a]
          congr 1; exact (hmod_Q' D' hD'_sub a).1
        have hm2 : modeWaveProd step b₁ b₂ D ((a + d) % (q0 * P')) =
            centeredPairWave step b₁ b₂ q0 ((a % q0 + d) % q0) *
            modeWaveProd step b₁ b₂ D' ((a % P' + d) % P') := by
          unfold modeWaveProd
          rw [hD_eq, Finset.prod_insert hq0nD']
          congr 1
          · rw [hper_c q0 ((a + d) % (q0 * P')), Nat.mod_mod_of_dvd (a + d) (dvd_mul_right q0 P'),
              hper_c q0 ((a % q0 + d) % q0), Nat.mod_mod,
              Nat.add_mod a d q0, Nat.add_mod (a % q0) d q0, Nat.mod_mod]
          · exact (hmod_Q' D' hD'_sub a).2
        rw [hm1, hm2]; ring
      rw [Finset.sum_congr rfl fun a _ => hterm a,
        hcrt_bij (fun x y => (centeredPairWave step b₁ b₂ q0 x *
            centeredPairWave step b₁ b₂ q0 ((x + d) % q0)) *
          (modeWaveProd step b₁ b₂ D' y * modeWaveProd step b₁ b₂ D' ((y + d) % P')))]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      rw [ih hQ' D' hD'_sub, hsdiff, hD_eq, Finset.prod_insert hq0nD']
      unfold centeredWaveAutocorr; ring
    · have hD_sub : D ⊆ Q' := by
        intro r hr
        rcases Finset.mem_insert.mp (hD hr) with rfl | hr'
        · exact False.elim (hq0D hr)
        · exact hr'
      have hsdiff : insert q0 Q' \ D = insert q0 (Q' \ D) := by
        ext r; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hr', hnr⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hr', hnr⟩
        · rintro (rfl | ⟨hr', hnr⟩)
          · exact ⟨Or.inl rfl, hq0D⟩
          · exact ⟨Or.inr hr', hnr⟩
      have hq0n_sd : q0 ∉ Q' \ D := fun h => hq0nQ' (Finset.mem_sdiff.mp h).1
      have hterm : ∀ a : ℕ,
          modeWaveProd step b₁ b₂ D a * modeWaveProd step b₁ b₂ D ((a + d) % (q0 * P')) =
          modeWaveProd step b₁ b₂ D (a % P') * modeWaveProd step b₁ b₂ D ((a % P' + d) % P') := by
        intro a
        rw [(hmod_Q' D hD_sub a).1, (hmod_Q' D hD_sub a).2]
      rw [Finset.sum_congr rfl fun a _ => hterm a,
        hcrt_bij (fun _ y => modeWaveProd step b₁ b₂ D y * modeWaveProd step b₁ b₂ D ((y + d) % P')),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ih hQ' D hD_sub, hsdiff, Finset.prod_insert hq0n_sd]
      ring

/-- **`R8.1c`:** Exact Closed-Form Parseval Mode Energy Factorization for EVERY `D ⊆ Q`:
    `∑_{a < P} W_D(a)^2 = (∏_{q ∈ Q \ D} q) * (L * ∏_{q ∈ D} (2 q (q - 2)) + 2 ∑_{d=1}^{L-1} (L - d) ∏_{q ∈ D} γ_q(d))`. -/
theorem mode_energy_crt_factorization
    (Q D : Finset ℕ) {step b₁ b₂ L : ℕ} (hb : b₁ ≤ b₂)
    (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)))
    (hD : D ⊆ Q) :
    let P := ∏ q ∈ Q, q
    (∑ a ∈ Finset.range P, (modeWindowSum P L step b₁ b₂ D a) ^ 2) =
      (∏ q ∈ (Q \ D), (q : ℤ)) *
        ((L : ℤ) * (∏ q ∈ D, (2 * (q : ℤ) * ((q - 2 : ℕ) : ℤ))) +
         2 * ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℤ) *
           (∏ q ∈ D, centeredWaveAutocorr step b₁ b₂ q d)) := by
  dsimp only
  set P := ∏ q ∈ Q, q
  have hP_pos : 0 < P := Finset.prod_pos fun q hq => (hQ q hq).1.pos
  unfold modeWindowSum
  rw [sum_sq_window_int_eq_autocorr_sum hP_pos L (modeWaveProd step b₁ b₂ D)]
  have h0 : (∑ a ∈ Finset.range P, modeWaveProd step b₁ b₂ D a ^ 2) =
      (∏ q ∈ (Q \ D), (q : ℤ)) * (∏ q ∈ D, (2 * (q : ℤ) * ((q - 2 : ℕ) : ℤ))) := by
    have hsq : ∀ a ∈ Finset.range P,
        modeWaveProd step b₁ b₂ D a ^ 2 =
        modeWaveProd step b₁ b₂ D a * modeWaveProd step b₁ b₂ D ((a + 0) % P) := by
      intro a ha
      rw [Nat.add_zero, Nat.mod_eq_of_lt (Finset.mem_range.mp ha), sq]
    rw [Finset.sum_congr rfl hsq, crt_mode_lag_sum_factorization Q (d := 0) hQ D hD]
    congr 1
    refine Finset.prod_congr rfl fun q hq => ?_
    obtain ⟨hq_pr, hq5, hcop, hgap⟩ := hQ q (hD hq)
    exact (centeredWaveAutocorr_exact_values (d := 0) hb hq_pr hq5 hcop hgap).2.1 (dvd_zero q)
  have hlag : ∀ d ∈ Finset.Ico 1 L,
      ((L - d : ℕ) : ℤ) * (∑ a ∈ Finset.range P,
        modeWaveProd step b₁ b₂ D a * modeWaveProd step b₁ b₂ D ((a + d) % P)) =
      (∏ q ∈ (Q \ D), (q : ℤ)) *
        (((L - d : ℕ) : ℤ) * (∏ q ∈ D, centeredWaveAutocorr step b₁ b₂ q d)) := by
    intro d _
    rw [crt_mode_lag_sum_factorization Q (d := d) hQ D hD]; ring
  rw [h0, Finset.sum_congr rfl hlag, ← Finset.mul_sum]
  ring

/-- **`R8.2`:** Universal Single-Prime Parseval Mode Energy Ceiling (INDEPENDENT of `L`!):
    For ANY prime `q ∈ Q` (`q ≥ 5`, `Coprime step q`, `¬ q ∣ g`) and ANY window length `L : ℕ`,
    letting `r = L % q`:
    1. Exact modulo-`q` reduction: `∑_{a < P} W_{{q}}(a; L)^2 = (∏_{p ∈ Q \ {q}} p) * ∑_{a < q} W_{{q}}(a; r)^2`;
    2. **Universal Pure-`ℤ` Bound:** `∑_{a < q} W_{{q}}(a; r)^2 ≤ 4 * q * r * (q - r) ≤ q^3`!
    3. **Global `|D| = 1` Parseval Mode Sum Ceiling:**
       `∑_{q ∈ Q} (∏_{p ∈ Q \ {q}} (p - 2))^2 * ∑_{a < P} W_{{q}}(a)^2 ≤ ∑_{q ∈ Q} (∏_{p ∈ Q \ {q}} (p - 2))^2 * (∏_{p ∈ Q \ {q}} p) * (4 * q * (L % q) * (q - L % q)) ≤ ∑_{q ∈ Q} ... * q^3`! -/
theorem single_prime_parseval_mode_energy_universal_bound
    (Q : Finset ℕ) {step b₁ b₂ L : ℕ} (hb : b₁ ≤ b₂)
    (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    let P := ∏ q ∈ Q, q
    (∀ q ∈ Q,
      let r := L % q
      (∑ a ∈ Finset.range P, (modeWindowSum P L step b₁ b₂ {q} a) ^ 2) =
        (∏ p ∈ (Q \ {q}), (p : ℤ)) *
          (∑ a ∈ Finset.range q, (modeWindowSum q r step b₁ b₂ {q} a) ^ 2) ∧
      (∑ a ∈ Finset.range q, (modeWindowSum q r step b₁ b₂ {q} a) ^ 2) ≤
        4 * (q : ℤ) * (r : ℤ) * ((q : ℤ) - (r : ℤ)) ∧
      4 * (q : ℤ) * (r : ℤ) * ((q : ℤ) - (r : ℤ)) ≤ (q : ℤ) ^ 3) ∧
    (∑ q ∈ Q, (modeComplementWeight Q {q}) ^ 2 *
        (∑ a ∈ Finset.range P, (modeWindowSum P L step b₁ b₂ {q} a) ^ 2)) ≤
      ∑ q ∈ Q, (modeComplementWeight Q {q}) ^ 2 * (∏ p ∈ (Q \ {q}), (p : ℤ)) *
        (4 * (q : ℤ) * ((L % q : ℕ) : ℤ) * ((q : ℤ) - ((L % q : ℕ) : ℤ))) ∧
    (∑ q ∈ Q, (modeComplementWeight Q {q}) ^ 2 * (∏ p ∈ (Q \ {q}), (p : ℤ)) *
        (4 * (q : ℤ) * ((L % q : ℕ) : ℤ) * ((q : ℤ) - ((L % q : ℕ) : ℤ)))) ≤
      ∑ q ∈ Q, (modeComplementWeight Q {q}) ^ 2 * (∏ p ∈ (Q \ {q}), (p : ℤ)) * (q : ℤ) ^ 3 := by
  dsimp only
  set P := ∏ q ∈ Q, q
  have hsingle : ∀ q ∈ Q,
      let r := L % q
      (∑ a ∈ Finset.range P, (modeWindowSum P L step b₁ b₂ {q} a) ^ 2) =
        (∏ p ∈ (Q \ {q}), (p : ℤ)) *
          (∑ a ∈ Finset.range q, (modeWindowSum q r step b₁ b₂ {q} a) ^ 2) ∧
      (∑ a ∈ Finset.range q, (modeWindowSum q r step b₁ b₂ {q} a) ^ 2) ≤
        4 * (q : ℤ) * (r : ℤ) * ((q : ℤ) - (r : ℤ)) ∧
      4 * (q : ℤ) * (r : ℤ) * ((q : ℤ) - (r : ℤ)) ≤ (q : ℤ) ^ 3 := by
    intro q hq
    dsimp only
    obtain ⟨hq_pr, hq5, hcop, hgap⟩ := hQ q hq
    set r := L % q
    have hr_lt : r < q := Nat.mod_lt L hq_pr.pos
    -- Step 1: W_{{q}}(L) = W_{{q}}(L % q) by induction on k = L / q using R7.3 periodicity!
    have hper_k : ∀ k a : ℕ,
        modeWindowSum P (r + q * k) step b₁ b₂ {q} a = modeWindowSum P r step b₁ b₂ {q} a := by
      intro k
      induction k with
      | zero => intro a; simp
      | succ m ih =>
        intro a
        have hrew : r + q * (m + 1) = (r + q * m) + q := by ring
        rw [hrew, (exact_pure_int_parseval_window_variance_decomposition Q (L := r + q * m) hb hQ).2 q hq a,
          ih a]
    have hL_eq : r + q * (L / q) = L := by
      have h := Nat.div_add_mod L q; dsimp only [r]; linarith
    have hW_red : ∀ a : ℕ, modeWindowSum P L step b₁ b₂ {q} a = modeWindowSum P r step b₁ b₂ {q} a := by
      intro a; rw [← hL_eq]; exact hper_k (L / q) a
    -- Step 2: Reduce ∑_{a < P} W_{{q}}(a; r)^2 to (∏_{p ∈ Q \ {q}} p) * ∑_{a < q} W_{{q}}(a; r)^2 via R8.1c!
    have hQ_sing : ∀ p ∈ ({q} : Finset ℕ), Nat.Prime p ∧ 5 ≤ p ∧ Nat.Coprime step p ∧ ¬ (p ∣ (b₂ - b₁)) := by
      intro p hp; rw [Finset.mem_singleton.mp hp]; exact ⟨hq_pr, hq5, hcop, hgap⟩
    have hfac_Q := mode_energy_crt_factorization Q {q} (L := r) hb hQ (Finset.singleton_subset_iff.mpr hq)
    have hfac_q := mode_energy_crt_factorization {q} {q} (L := r) hb hQ_sing (Finset.Subset.refl _)
    have hq_prod : ∏ p ∈ ({q} : Finset ℕ), p = q := Finset.prod_singleton _ _
    rw [hq_prod, Finset.sdiff_self, Finset.prod_empty, one_mul] at hfac_q
    have hred_eq : (∑ a ∈ Finset.range P, (modeWindowSum P L step b₁ b₂ {q} a) ^ 2) =
        (∏ p ∈ (Q \ {q}), (p : ℤ)) *
          (∑ a ∈ Finset.range q, (modeWindowSum q r step b₁ b₂ {q} a) ^ 2) := by
      rw [Finset.sum_congr rfl fun a _ => by rw [hW_red a], hfac_Q, hfac_q]
    -- Step 3: Universal bound ∑_{a < q} W_{{q}}(a; r)^2 ≤ 4 * q * r * (q - r) ≤ q^3!
    set hitInd : ℕ → ℕ := fun x =>
      if ¬ (¬ (q ∣ (step * x + b₁)) ∧ ¬ (q ∣ (step * x + b₂))) then 1 else 0
    have hhit_total : (∑ x ∈ Finset.range q, hitInd x) = 2 := by
      have hopen := (affine_single_prime_full_period_counts hq_pr hcop hb hgap).2.2.2.2
      rw [Finset.card_filter] at hopen
      have hsum_q : (∑ x ∈ Finset.range q,
          (if ¬ (q ∣ (step * x + b₁)) ∧ ¬ (q ∣ (step * x + b₂)) then 1 else 0)) +
          (∑ x ∈ Finset.range q, hitInd x) = q := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ x ∈ Finset.range q,
            (if ¬ (q ∣ (step * x + b₁)) ∧ ¬ (q ∣ (step * x + b₂)) then 1 else 0) + hitInd x = 1 := by
          intro x _; dsimp only [hitInd]; split_ifs <;> simp
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      have hq2 := Nat.sub_add_cancel (show 2 ≤ q by linarith)
      linarith
    set H : ℕ → ℕ := fun a => ∑ i ∈ Finset.range r, hitInd ((a + i) % q)
    have hH_le2 : ∀ a : ℕ, H a ≤ 2 := by
      intro a
      have hinj : Set.InjOn (fun i => (a + i) % q) (Finset.range r : Set ℕ) := by
        intro i1 hi1 i2 hi2 heq
        have h1 : i1 < q := lt_trans (Finset.mem_range.mp hi1) hr_lt
        have h2 : i2 < q := lt_trans (Finset.mem_range.mp hi2) hr_lt
        have hle_eq : ∀ u v : ℕ, u ≤ v → v < q → (a + u) % q = (a + v) % q → u = v := by
          intro u v huv hvq hm
          have hsum : (a + u) + (v - u) = a + v := by linarith [Nat.sub_add_cancel huv]
          have h1' : (a + u) % q = ((a + u) + (v - u)) % q := by rw [hsum, hm]
          have h2' : ((a + u) % q + (v - u) % q) % q = (a + u) % q := by
            rw [← Nat.add_mod, ← h1']
          have hlt1 : (a + u) % q < q := Nat.mod_lt _ hq_pr.pos
          have hlt2 : (v - u) % q < q := Nat.mod_lt _ hq_pr.pos
          have hd : q ∣ v - u := by
            by_cases hs : (a + u) % q + (v - u) % q < q
            · rw [Nat.mod_eq_of_lt hs] at h2'; exact Nat.dvd_of_mod_eq_zero (by linarith)
            · have hge := Nat.le_of_not_gt hs
              have hsub_lt : (a + u) % q + (v - u) % q - q < q := by linarith [Nat.sub_add_cancel hge]
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at h2'
              linarith [Nat.sub_add_cancel hge]
          have hlt_sub : v - u < q := lt_of_le_of_lt (Nat.sub_le v u) hvq
          have h0 : v - u = 0 := by
            rcases eq_or_lt_of_le (Nat.zero_le (v - u)) with hz | hpos
            · exact hz.symm
            · exfalso; linarith [Nat.le_of_dvd hpos hd]
          linarith [Nat.sub_add_cancel huv]
        rcases le_total i1 i2 with hle | hge
        · exact hle_eq i1 i2 hle h2 heq
        · exact (hle_eq i2 i1 hge h1 heq.symm).symm
      have himg_eq : H a = ∑ x ∈ (Finset.range r).image (fun i => (a + i) % q), hitInd x :=
        (Finset.sum_image hinj).symm
      have himg_sub : (Finset.range r).image (fun i => (a + i) % q) ⊆ Finset.range q := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_range.mpr (Nat.mod_lt _ hq_pr.pos)
      rw [himg_eq, ← hhit_total]
      exact Finset.sum_le_sum_of_subset himg_sub
    have hsum_H : (∑ a ∈ Finset.range q, (H a : ℤ)) = 2 * (r : ℤ) := by
      have hnat : (∑ a ∈ Finset.range q, H a) = 2 * r := by
        dsimp only [H]
        rw [Finset.sum_comm]
        have hinner : ∀ i ∈ Finset.range r, (∑ a ∈ Finset.range q, hitInd ((a + i) % q)) = 2 := by
          intro i _
          rw [sum_range_cyclic_shift hq_pr.pos i hitInd, hhit_total]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
      have hz : ((∑ a ∈ Finset.range q, H a : ℕ) : ℤ) = ((2 * r : ℕ) : ℤ) := by exact_mod_cast hnat
      rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] at hz
      exact hz
    have hW_as_H : ∀ a : ℕ, modeWindowSum q r step b₁ b₂ {q} a = 2 * (r : ℤ) - (q : ℤ) * (H a : ℤ) := by
      intro a
      unfold modeWindowSum modeWaveProd
      have hpt : ∀ i ∈ Finset.range r,
          (∏ p ∈ ({q} : Finset ℕ), centeredPairWave step b₁ b₂ p ((a + i) % q)) =
          2 - (q : ℤ) * (hitInd ((a + i) % q) : ℤ) := by
        intro i _
        rw [Finset.prod_singleton]
        unfold centeredPairWave
        dsimp only [hitInd]
        have hq2 : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := Nat.cast_sub (by linarith)
        by_cases ho : ¬ (q ∣ (step * ((a + i) % q) + b₁)) ∧ ¬ (q ∣ (step * ((a + i) % q) + b₂))
        · simp only [eq_true ho, not_true_eq_false, ↓reduceIte, Nat.cast_zero, mul_zero, sub_zero]
        · simp only [eq_false ho, not_false_eq_true, ↓reduceIte, Nat.cast_one, mul_one, hq2]; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.mul_sum]
      have hH_cast : (∑ i ∈ Finset.range r, (hitInd ((a + i) % q) : ℤ)) = (H a : ℤ) := by
        dsimp only [H]; rw [Nat.cast_sum]
      rw [hH_cast]; ring
    have hH2_le : (∑ a ∈ Finset.range q, (H a : ℤ) ^ 2) ≤ 4 * (r : ℤ) := by
      have hpt : ∀ a ∈ Finset.range q, (H a : ℤ) ^ 2 ≤ 2 * (H a : ℤ) := by
        intro a _
        have hle : (H a : ℤ) ≤ 2 := by exact_mod_cast hH_le2 a
        have hnn : (0 : ℤ) ≤ (H a : ℤ) := Nat.cast_nonneg _
        nlinarith
      calc (∑ a ∈ Finset.range q, (H a : ℤ) ^ 2)
          ≤ ∑ a ∈ Finset.range q, (2 * (H a : ℤ)) := Finset.sum_le_sum hpt
        _ = 2 * ∑ a ∈ Finset.range q, (H a : ℤ) := (Finset.mul_sum _ _ _).symm
        _ = 4 * (r : ℤ) := by rw [hsum_H]; ring
    have hbd1 : (∑ a ∈ Finset.range q, (modeWindowSum q r step b₁ b₂ {q} a) ^ 2) ≤
        4 * (q : ℤ) * (r : ℤ) * ((q : ℤ) - (r : ℤ)) := by
      have hexp_sq : (∑ a ∈ Finset.range q, (modeWindowSum q r step b₁ b₂ {q} a) ^ 2) =
          (q : ℤ) ^ 2 * (∑ a ∈ Finset.range q, (H a : ℤ) ^ 2) - 4 * (r : ℤ) ^ 2 * (q : ℤ) := by
        have hpt : ∀ a ∈ Finset.range q, (modeWindowSum q r step b₁ b₂ {q} a) ^ 2 =
            4 * (r : ℤ) ^ 2 - 4 * (r : ℤ) * (q : ℤ) * (H a : ℤ) + (q : ℤ) ^ 2 * (H a : ℤ) ^ 2 := by
          intro a _; rw [hW_as_H a]; ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
          hsum_H]
        ring
      rw [hexp_sq]
      have hq2_nn : (0 : ℤ) ≤ (q : ℤ) ^ 2 := sq_nonneg _
      nlinarith
    have hbd2 : 4 * (q : ℤ) * (r : ℤ) * ((q : ℤ) - (r : ℤ)) ≤ (q : ℤ) ^ 3 := by
      have hq_nn : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
      have hsq_nn : (0 : ℤ) ≤ ((q : ℤ) - 2 * (r : ℤ)) ^ 2 := sq_nonneg _
      have hid : (q : ℤ) ^ 3 - 4 * (q : ℤ) * (r : ℤ) * ((q : ℤ) - (r : ℤ)) =
          (q : ℤ) * ((q : ℤ) - 2 * (r : ℤ)) ^ 2 := by ring
      nlinarith
    exact ⟨hred_eq, hbd1, hbd2⟩
  refine ⟨hsingle, ?_, ?_⟩
  · refine Finset.sum_le_sum fun q hq => ?_
    obtain ⟨hred, hbd1, _⟩ := hsingle q hq
    rw [hred, ← mul_assoc]
    have hc_nn : (0 : ℤ) ≤ (modeComplementWeight Q {q}) ^ 2 * (∏ p ∈ (Q \ {q}), (p : ℤ)) := by
      have h1 : (0 : ℤ) ≤ (modeComplementWeight Q {q}) ^ 2 := sq_nonneg _
      have h2 : (0 : ℤ) ≤ ∏ p ∈ (Q \ {q}), (p : ℤ) := Finset.prod_nonneg fun p _ => Nat.cast_nonneg p
      exact mul_nonneg h1 h2
    exact mul_le_mul_of_nonneg_left hbd1 hc_nn
  · refine Finset.sum_le_sum fun q hq => ?_
    obtain ⟨_, _, hbd2⟩ := hsingle q hq
    have hc_nn : (0 : ℤ) ≤ (modeComplementWeight Q {q}) ^ 2 * (∏ p ∈ (Q \ {q}), (p : ℤ)) := by
      have h1 : (0 : ℤ) ≤ (modeComplementWeight Q {q}) ^ 2 := sq_nonneg _
      have h2 : (0 : ℤ) ≤ ∏ p ∈ (Q \ {q}), (p : ℤ) := Finset.prod_nonneg fun p _ => Nat.cast_nonneg p
      exact mul_nonneg h1 h2
    exact mul_le_mul_of_nonneg_left hbd2 hc_nn


end

#print axioms sum_sq_window_int_eq_autocorr_sum
#print axioms centeredWaveAutocorr_exact_values
#print axioms crt_mode_lag_sum_factorization
#print axioms mode_energy_crt_factorization
#print axioms single_prime_parseval_mode_energy_universal_bound

end ExactFlickerTheorem.TwinPrimes.Research.Gate3ModeEnergyAndCRTAutocorr
