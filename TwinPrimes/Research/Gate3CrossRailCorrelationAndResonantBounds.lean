module

public import TwinPrimes.Research.HarmonicParsevalAndSubPoissonInheritance

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Gate3CrossRailCorrelationAndResonantBounds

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

/-- Cross-rail forward autocorrelation `C^+_{M,P}(d) = ∑_{a < P} f_M(a) * f_P((a + d) % P)`. -/
def crossRailAutocorrPlus (P : ℕ) (fM fP : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∑ a ∈ Finset.range P, fM a * fP ((a + d) % P)

/-- Cross-rail backward autocorrelation `C^-_{M,P}(d) = ∑_{a < P} f_M((a + d) % P) * f_P(a)`. -/
def crossRailAutocorrMinus (P : ℕ) (fM fP : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∑ a ∈ Finset.range P, fM ((a + d) % P) * fP a

/-- Window-clipped bilateral covariance `Δ_corr(a) = L * N_Tw(a) - N_M(a) * N_P(a)`
    (pointwise equal to `L * Jb(a) - Tm(a) * Tp(a)`). -/
def windowBilateralCovInt (P L : ℕ) (fM fP fTw : ℕ → ℕ) (a : ℕ) : ℤ :=
  (L : ℤ) * (slidingWindowCount P L fTw a : ℤ) -
    (slidingWindowCount P L fM a : ℤ) * (slidingWindowCount P L fP a : ℤ)

/-- Scaled period covariance `Cov_a(N_M, N_P) = ∑_{a < P} (P * N_M(a) - L * S_M) * (P * N_P(a) - L * S_P)`. -/
def crossRailWindowCovInt (P L : ℕ) (fM fP : ℕ → ℕ) : ℤ :=
  ∑ a ∈ Finset.range P,
    ((P : ℤ) * (slidingWindowCount P L fM a : ℤ) - (L : ℤ) * (periodicTotal P fM : ℤ)) *
    ((P : ℤ) * (slidingWindowCount P L fP a : ℤ) - (L : ℤ) * (periodicTotal P fP : ℤ))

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

-- ============================================================================
-- SECTION 2: CLOSED-FORM CROSS-RAIL AUTOCORRELATIONS & BILATERAL COVARIANCE
-- ============================================================================

/-- **`R8.3`:** Exact Closed-Form CRT Cross-Rail Autocorrelations `C^+_{M,P}(d)` & `C^-_{M,P}(d)`:
    1. `C^+_{M,P}(d) = ∏_{q ∈ Q} (q - if q ∣ (step * d + g) then 1 else 2) ≥ Tw`;
    2. `C^-_{M,P}(d) = ∏_{q ∈ Q} (q - if (q : ℤ) ∣ (step * d - g) then 1 else 2) ≥ Tw`;
    3. On single-hit lags (`step * L + g < q` & `step * d ≠ g`), BOTH equal `Tw` EXACTLY! -/
theorem closed_form_crt_cross_rail_autocorrelations
    (Q : Finset ℕ) {step b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (d : ℕ)
    (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    let P := ∏ q ∈ Q, q
    let Tw := ∏ q ∈ Q, (q - 2)
    let g := b₂ - b₁
    let fM := harmonicSingleOpenInd Q step b₁
    let fP := harmonicSingleOpenInd Q step b₂
    crossRailAutocorrPlus P fM fP d =
      ∏ q ∈ Q, (q - if q ∣ (step * d + g) then 1 else 2) ∧
    crossRailAutocorrMinus P fM fP d =
      ∏ q ∈ Q, (q - if (q : ℤ) ∣ ((step : ℤ) * (d : ℤ) - (g : ℤ)) then 1 else 2) ∧
    Tw ≤ crossRailAutocorrPlus P fM fP d ∧
    Tw ≤ crossRailAutocorrMinus P fM fP d := by
  dsimp only
  set P := ∏ q ∈ Q, q
  set Tw := ∏ q ∈ Q, (q - 2)
  set g := b₂ - b₁
  set fM := harmonicSingleOpenInd Q step b₁
  set fP := harmonicSingleOpenInd Q step b₂
  have hQ_pr : ∀ q ∈ Q, Nat.Prime q := fun q hq => (hQ q hq).1
  have hper_dvd : ∀ (c q j : ℕ), (q ∣ (step * j + c)) ↔ (q ∣ (step * (j % q) + c)) := by
    intro c q j
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
      Nat.add_mod (step * j) c q, Nat.mul_mod step j q,
      Nat.add_mod (step * (j % q)) c q, Nat.mul_mod step (j % q) q, Nat.mod_mod]
  -- Forward cross-rail C^+(d)
  have hplus : crossRailAutocorrPlus P fM fP d =
      ∏ q ∈ Q, (q - if q ∣ (step * d + g) then 1 else 2) := by
    have hcard : crossRailAutocorrPlus P fM fP d =
        ((Finset.range P).filter (fun j =>
          ∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + (step * d + b₂))))).card := by
      unfold crossRailAutocorrPlus fM fP harmonicSingleOpenInd
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hshift : ∀ q ∈ Q, (q ∣ (step * ((j + d) % P) + b₂)) ↔ (q ∣ (step * j + (step * d + b₂))) := by
        intro q hq
        have hqP : q ∣ P := Finset.dvd_prod_of_mem id hq
        rw [hper_dvd b₂ q ((j + d) % P), Nat.mod_mod_of_dvd (j + d) hqP, ← hper_dvd b₂ q (j + d)]
        have : step * (j + d) + b₂ = step * j + (step * d + b₂) := by ring
        rw [this]
      have hiff : ((∀ q ∈ Q, ¬ (q ∣ (step * j + b₁))) ∧
          (∀ q ∈ Q, ¬ (q ∣ (step * ((j + d) % P) + b₂)))) ↔
          (∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + (step * d + b₂)))) := by
        constructor
        · rintro ⟨h1, h2⟩ q hq; exact ⟨h1 q hq, fun hd => h2 q hq ((hshift q hq).mpr hd)⟩
        · intro ha; exact ⟨fun q hq => (ha q hq).1, fun q hq hd => (ha q hq).2 ((hshift q hq).mp hd)⟩
      by_cases h1 : ∀ q ∈ Q, ¬ (q ∣ (step * j + b₁))
      · by_cases h2 : ∀ q ∈ Q, ¬ (q ∣ (step * ((j + d) % P) + b₂))
        · have h3 := hiff.mp ⟨h1, h2⟩
          simp only [eq_true h1, eq_true h2, eq_true h3, ↓reduceIte, mul_one]
        · have h3 : ¬ (∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + (step * d + b₂)))) :=
            fun ha => h2 (hiff.mpr ha).2
          simp only [eq_false h2, eq_false h3, ↓reduceIte, mul_zero]
      · have h3 : ¬ (∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + (step * d + b₂)))) :=
          fun ha => h1 (hiff.mpr ha).1
        simp only [eq_false h1, eq_false h3, ↓reduceIte, zero_mul]
    rw [hcard, crt_periodic_filter_card_prod Q hQ_pr
      (fun q j => ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + (step * d + b₂))))
      (fun q _ j => and_congr (not_congr (hper_dvd b₁ q j)) (not_congr (hper_dvd (step * d + b₂) q j)))]
    refine Finset.prod_congr rfl fun q hq => ?_
    obtain ⟨hq_pr, _, hcop, _⟩ := hQ q hq
    have hle_b1 : b₁ ≤ step * d + b₂ := le_trans hb (Nat.le_add_left b₂ (step * d))
    have hdiff_eq : (step * d + b₂) - b₁ = step * d + g := by
      have h1 := Nat.sub_add_cancel hb
      have h2 := Nat.sub_add_cancel hle_b1
      dsimp only [g]; linarith
    by_cases hd : q ∣ (step * d + g)
    · simp only [eq_true hd, ↓reduceIte]
      have hsame_f : (Finset.range q).filter (fun j =>
          ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + (step * d + b₂)))) =
          (Finset.range q).filter (fun j => ¬ (q ∣ (step * j + b₁))) := by
        refine Finset.filter_congr fun j _ => ?_
        have hrew : step * j + (step * d + b₂) = (step * j + b₁) + (step * d + g) := by
          have := Nat.sub_add_cancel hb; dsimp only [g]; linarith
        rw [hrew, Nat.dvd_add_left hd]; exact and_self_iff
      rw [hsame_f]
      have hgap1 : ¬ (q ∣ ((b₁ + 1) - b₁)) := by rw [Nat.add_sub_cancel_left]; exact hq_pr.not_dvd_one
      exact (affine_single_prime_full_period_counts hq_pr hcop (Nat.le_add_right b₁ 1) hgap1).2.1
    · simp only [eq_false hd, ↓reduceIte]
      have hnd : ¬ (q ∣ ((step * d + b₂) - b₁)) := by rwa [hdiff_eq]
      exact (affine_single_prime_full_period_counts hq_pr hcop hle_b1 hnd).2.2.2.2
  -- Backward cross-rail C^-(d)
  have hminus : crossRailAutocorrMinus P fM fP d =
      ∏ q ∈ Q, (q - if (q : ℤ) ∣ ((step : ℤ) * (d : ℤ) - (g : ℤ)) then 1 else 2) := by
    have hcard : crossRailAutocorrMinus P fM fP d =
        ((Finset.range P).filter (fun j =>
          ∀ q ∈ Q, ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + b₂)))).card := by
      unfold crossRailAutocorrMinus fM fP harmonicSingleOpenInd
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hshift : ∀ q ∈ Q, (q ∣ (step * ((j + d) % P) + b₁)) ↔ (q ∣ (step * j + (step * d + b₁))) := by
        intro q hq
        have hqP : q ∣ P := Finset.dvd_prod_of_mem id hq
        rw [hper_dvd b₁ q ((j + d) % P), Nat.mod_mod_of_dvd (j + d) hqP, ← hper_dvd b₁ q (j + d)]
        have : step * (j + d) + b₁ = step * j + (step * d + b₁) := by ring
        rw [this]
      have hiff : ((∀ q ∈ Q, ¬ (q ∣ (step * ((j + d) % P) + b₁))) ∧
          (∀ q ∈ Q, ¬ (q ∣ (step * j + b₂)))) ↔
          (∀ q ∈ Q, ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + b₂))) := by
        constructor
        · rintro ⟨h1, h2⟩ q hq; exact ⟨fun hd => h1 q hq ((hshift q hq).mpr hd), h2 q hq⟩
        · intro ha; exact ⟨fun q hq hd => (ha q hq).1 ((hshift q hq).mp hd), fun q hq => (ha q hq).2⟩
      by_cases h1 : ∀ q ∈ Q, ¬ (q ∣ (step * ((j + d) % P) + b₁))
      · by_cases h2 : ∀ q ∈ Q, ¬ (q ∣ (step * j + b₂))
        · have h3 := hiff.mp ⟨h1, h2⟩
          simp only [eq_true h1, eq_true h2, eq_true h3, ↓reduceIte, mul_one]
        · have h3 : ¬ (∀ q ∈ Q, ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + b₂))) :=
            fun ha => h2 (hiff.mpr ha).2
          simp only [eq_false h2, eq_false h3, ↓reduceIte, mul_zero]
      · have h3 : ¬ (∀ q ∈ Q, ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + b₂))) :=
          fun ha => h1 (hiff.mpr ha).1
        simp only [eq_false h1, eq_false h3, ↓reduceIte, zero_mul]
    rw [hcard, crt_periodic_filter_card_prod Q hQ_pr
      (fun q j => ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + b₂)))
      (fun q _ j => and_congr (not_congr (hper_dvd (step * d + b₁) q j)) (not_congr (hper_dvd b₂ q j)))]
    refine Finset.prod_congr rfl fun q hq => ?_
    obtain ⟨hq_pr, _, hcop, _⟩ := hQ q hq
    have hg_z : (g : ℤ) = (b₂ : ℤ) - (b₁ : ℤ) := Nat.cast_sub hb
    by_cases hd : (q : ℤ) ∣ ((step : ℤ) * (d : ℤ) - (g : ℤ))
    · simp only [eq_true hd, ↓reduceIte]
      have hsame_f : (Finset.range q).filter (fun j =>
          ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + b₂))) =
          (Finset.range q).filter (fun j => ¬ (q ∣ (step * j + b₂))) := by
        refine Finset.filter_congr fun j _ => ?_
        have hiff_d : (q ∣ (step * j + (step * d + b₁))) ↔ (q ∣ (step * j + b₂)) := by
          have hz1 : ((step * j + (step * d + b₁) : ℕ) : ℤ) =
              ((step * j + b₂ : ℕ) : ℤ) + ((step : ℤ) * (d : ℤ) - (g : ℤ)) := by
            push_cast; rw [hg_z]; ring
          constructor
          · intro h1
            have h1z : (q : ℤ) ∣ ((step * j + (step * d + b₁) : ℕ) : ℤ) := by exact_mod_cast h1
            rw [hz1] at h1z
            exact_mod_cast (dvd_add_left hd).mp h1z
          · intro h2
            have h2z : (q : ℤ) ∣ ((step * j + b₂ : ℕ) : ℤ) := by exact_mod_cast h2
            have hsum : (q : ℤ) ∣ ((step * j + b₂ : ℕ) : ℤ) + ((step : ℤ) * (d : ℤ) - (g : ℤ)) :=
              dvd_add h2z hd
            rw [← hz1] at hsum
            exact_mod_cast hsum
        rw [hiff_d]; exact and_self_iff
      rw [hsame_f]
      have hgap1 : ¬ (q ∣ ((b₂ + 1) - b₂)) := by rw [Nat.add_sub_cancel_left]; exact hq_pr.not_dvd_one
      exact (affine_single_prime_full_period_counts hq_pr hcop (Nat.le_add_right b₂ 1) hgap1).2.1
    · simp only [eq_false hd, ↓reduceIte]
      rcases le_total b₂ (step * d + b₁) with hle | hge
      · have hcomm : (Finset.range q).filter (fun j =>
            ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + b₂))) =
            (Finset.range q).filter (fun j =>
            ¬ (q ∣ (step * j + b₂)) ∧ ¬ (q ∣ (step * j + (step * d + b₁)))) :=
          Finset.filter_congr fun _ _ => and_comm
        rw [hcomm]
        have hnd : ¬ (q ∣ ((step * d + b₁) - b₂)) := by
          intro hnat
          have hz : (q : ℤ) ∣ (((step * d + b₁) - b₂ : ℕ) : ℤ) := by exact_mod_cast hnat
          have hsub : (((step * d + b₁) - b₂ : ℕ) : ℤ) = (step : ℤ) * (d : ℤ) - (g : ℤ) := by
            rw [Nat.cast_sub hle, hg_z]; push_cast; ring
          rw [hsub] at hz; exact hd hz
        exact (affine_single_prime_full_period_counts hq_pr hcop hle hnd).2.2.2.2
      · have hnd : ¬ (q ∣ (b₂ - (step * d + b₁))) := by
          intro hnat
          have hz : (q : ℤ) ∣ ((b₂ - (step * d + b₁) : ℕ) : ℤ) := by exact_mod_cast hnat
          have hsub : ((b₂ - (step * d + b₁) : ℕ) : ℤ) = -((step : ℤ) * (d : ℤ) - (g : ℤ)) := by
            rw [Nat.cast_sub hge, hg_z]; push_cast; ring
          rw [hsub] at hz; exact hd (dvd_neg.mp hz)
        exact (affine_single_prime_full_period_counts hq_pr hcop hge hnd).2.2.2.2
  have hge_plus : Tw ≤ crossRailAutocorrPlus P fM fP d := by
    rw [hplus]
    exact Finset.prod_le_prod fun q _ => by
      split_ifs
      · exact Nat.sub_le_sub_left (by norm_num) q
      · exact le_rfl
  have hge_minus : Tw ≤ crossRailAutocorrMinus P fM fP d := by
    rw [hminus]
    exact Finset.prod_le_prod fun q _ => by
      split_ifs
      · exact Nat.sub_le_sub_left (by norm_num) q
      · exact le_rfl
  exact ⟨hplus, hminus, hge_plus, hge_minus⟩

/-- General Fubini cross-rail product expansion on `Finset.range P`:
    `∑_{a < P} N_M(a) * N_P(a) = L * ∑_{a < P} f_M(a) * f_P(a) + ∑_{d=1}^{L-1} (L - d) * (C^+_{M,P}(d) + C^-_{M,P}(d))`. -/
theorem sliding_window_cross_product_autocorr_identity
    {P : ℕ} (hP : 0 < P) (L : ℕ) (fM fP : ℕ → ℕ) :
    (∑ a ∈ Finset.range P, slidingWindowCount P L fM a * slidingWindowCount P L fP a) =
      L * (∑ a ∈ Finset.range P, fM a * fP a) +
      ∑ d ∈ Finset.Ico 1 L, (L - d) *
        (crossRailAutocorrPlus P fM fP d + crossRailAutocorrMinus P fM fP d) := by
  have hshift_lt : ∀ i j : ℕ, i ≤ j →
      (∑ a ∈ Finset.range P, fM ((a + i) % P) * fP ((a + j) % P)) =
      crossRailAutocorrPlus P fM fP (j - i) := by
    intro i j hij
    have hmod_step : ∀ a : ℕ, fM ((a + i) % P) * fP ((a + j) % P) =
        fM ((a + i) % P) * fP (((a + i) % P + (j - i)) % P) := by
      intro a; congr 2
      have hsub : a + i + (j - i) = a + j := by linarith [Nat.sub_add_cancel hij]
      rw [Nat.add_mod ((a + i) % P) (j - i) P, Nat.mod_mod, ← Nat.add_mod, hsub]
    rw [Finset.sum_congr rfl fun a _ => hmod_step a]
    exact sum_range_cyclic_shift hP i (fun x => fM x * fP ((x + (j - i)) % P))
  have hshift_gt : ∀ i j : ℕ, j ≤ i →
      (∑ a ∈ Finset.range P, fM ((a + i) % P) * fP ((a + j) % P)) =
      crossRailAutocorrMinus P fM fP (i - j) := by
    intro i j hji
    have hmod_step : ∀ a : ℕ, fM ((a + i) % P) * fP ((a + j) % P) =
        fM (((a + j) % P + (i - j)) % P) * fP ((a + j) % P) := by
      intro a; congr 2
      have hsub : a + j + (i - j) = a + i := by linarith [Nat.sub_add_cancel hji]
      rw [Nat.add_mod ((a + j) % P) (i - j) P, Nat.mod_mod, ← Nat.add_mod, hsub]
    rw [Finset.sum_congr rfl fun a _ => hmod_step a]
    exact sum_range_cyclic_shift hP j (fun x => fM ((x + (i - j)) % P) * fP x)
  have hexp : (∑ a ∈ Finset.range P, slidingWindowCount P L fM a * slidingWindowCount P L fP a) =
      ∑ p ∈ Finset.range L ×ˢ Finset.range L,
        ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P) := by
    have hprod : ∀ a ∈ Finset.range P,
        slidingWindowCount P L fM a * slidingWindowCount P L fP a =
        ∑ p ∈ Finset.range L ×ˢ Finset.range L, fM ((a + p.1) % P) * fP ((a + p.2) % P) := by
      intro a _
      unfold slidingWindowCount
      rw [Finset.sum_mul, Finset.sum_product]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl hprod, Finset.sum_comm]
  rw [hexp]
  set S := Finset.range L ×ˢ Finset.range L
  set S_eq := S.filter (fun p => p.1 = p.2)
  set S_lt := S.filter (fun p => p.1 < p.2)
  set S_gt := S.filter (fun p => p.2 < p.1)
  have hpart1 : (∑ p ∈ S, ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P)) =
      (∑ p ∈ S_eq, ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P)) +
      (∑ p ∈ S.filter (fun p => ¬ (p.1 = p.2)),
        ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P)) :=
    (Finset.sum_filter_add_sum_filter_not S (fun p => p.1 = p.2) _).symm
  have hpart2 : (∑ p ∈ S.filter (fun p => ¬ (p.1 = p.2)),
        ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P)) =
      (∑ p ∈ S_lt, ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P)) +
      (∑ p ∈ S_gt, ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P)) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not (S.filter (fun p => ¬ (p.1 = p.2)))
      (fun p => p.1 < p.2) (fun p => ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P))).symm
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
  have hdiag : (∑ p ∈ S_eq, ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P)) =
      L * (∑ a ∈ Finset.range P, fM a * fP a) := by
    have hbij : (∑ p ∈ S_eq, ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P)) =
        ∑ _i ∈ Finset.range L, ∑ a ∈ Finset.range P, fM a * fP a := by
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
        exact sum_range_cyclic_shift hP p.1 (fun x => fM x * fP x)
    rw [hbij, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hlt_eq : (∑ p ∈ S_lt, ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P)) =
      ∑ d ∈ Finset.Ico 1 L, (L - d) * crossRailAutocorrPlus P fM fP d := by
    have hbij : (∑ p ∈ S_lt, ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P)) =
        ∑ d ∈ Finset.Ico 1 L, ∑ _i ∈ Finset.range (L - d), crossRailAutocorrPlus P fM fP d := by
      trans (∑ x ∈ (Finset.Ico 1 L).sigma (fun d => Finset.range (L - d)),
          crossRailAutocorrPlus P fM fP x.1)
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
          have hi_eq : i1 = i2 := by have h := congrArg Sigma.snd heq; simpa using h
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
          exact hshift_lt i j (le_of_lt (Finset.mem_filter.mp hp).2)
      · exact Finset.sum_sigma (Finset.Ico 1 L) (fun d => Finset.range (L - d))
          (fun x => crossRailAutocorrPlus P fM fP x.1)
    rw [hbij]
    exact Finset.sum_congr rfl fun d _ => by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hgt_eq : (∑ p ∈ S_gt, ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P)) =
      ∑ d ∈ Finset.Ico 1 L, (L - d) * crossRailAutocorrMinus P fM fP d := by
    have hbij : (∑ p ∈ S_gt, ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P)) =
        ∑ d ∈ Finset.Ico 1 L, ∑ _j ∈ Finset.range (L - d), crossRailAutocorrMinus P fM fP d := by
      trans (∑ x ∈ (Finset.Ico 1 L).sigma (fun d => Finset.range (L - d)),
          crossRailAutocorrMinus P fM fP x.1)
      · refine Finset.sum_bij (fun p _ => (⟨p.1 - p.2, p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
        · rintro ⟨i, j⟩ hp
          obtain ⟨hmem, hgt⟩ := Finset.mem_filter.mp hp
          obtain ⟨hi, hj⟩ := Finset.mem_product.mp hmem
          have hiL : i < L := Finset.mem_range.mp hi
          have hjL : j < L := Finset.mem_range.mp hj
          have hsub : j + (i - j) = i := by linarith [Nat.sub_add_cancel (le_of_lt hgt)]
          refine Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨by linarith, by linarith⟩,
            Finset.mem_range.mpr ?_⟩
          have hsub2 := Nat.sub_add_cancel (show i - j ≤ L by linarith)
          linarith
        · rintro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
          have hgt1 : j1 < i1 := (Finset.mem_filter.mp h1).2
          have hgt2 : j2 < i2 := (Finset.mem_filter.mp h2).2
          have hd_eq : i1 - j1 = i2 - j2 := congrArg Sigma.fst heq
          have hj_eq : j1 = j2 := by have h := congrArg Sigma.snd heq; simpa using h
          have h1' := Nat.sub_add_cancel (le_of_lt hgt1)
          have h2' := Nat.sub_add_cancel (le_of_lt hgt2)
          exact Prod.ext (by linarith) hj_eq
        · rintro ⟨d, j⟩ hdj
          obtain ⟨hd, hj⟩ := Finset.mem_sigma.mp hdj
          obtain ⟨hd1, hdL⟩ := Finset.mem_Ico.mp hd
          have hj_lt : j < L - d := Finset.mem_range.mp hj
          have hsub := Nat.sub_add_cancel (le_of_lt hdL)
          refine ⟨(j + d, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by linarith), Finset.mem_range.mpr (by linarith)⟩,
            by linarith⟩, ?_⟩
          ext
          · exact Nat.add_sub_cancel_left j d
          · simp
        · rintro ⟨i, j⟩ hp
          exact hshift_gt i j (le_of_lt (Finset.mem_filter.mp hp).2)
      · exact Finset.sum_sigma (Finset.Ico 1 L) (fun d => Finset.range (L - d))
          (fun x => crossRailAutocorrMinus P fM fP x.1)
    rw [hbij]
    exact Finset.sum_congr rfl fun d _ => by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hpart1, hpart2, hdiag, hlt_eq, hgt_eq, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun d _ => (mul_add _ _ _).symm

/-- **`R8.4`:** Exact Window-Clipped Bilateral Covariance Period-Sum Law & Single-Hit Zero-Drift Theorem:
    1. Pointwise identity: `Δ_corr(a) = L * Jb(a) - Tm(a) * Tp(a) = L * N_Tw(a) - N_M(a) * N_P(a)`;
    2. Exact period-sum law:
       `∑_{a < P} Δ_corr(a) = ∑_{d=1}^{L-1} (L - d) * (2 * Tw - C^+_{M,P}(d) - C^-_{M,P}(d)) ≤ 0`;
    3. **Single-Hit Zero-Drift Law:** whenever `∀ q ∈ Q, step * L + (b₂ - b₁) < q` and
       `∀ d ∈ Ico 1 L, step * d ≠ b₂ - b₁`, `∑_{a < P} Δ_corr(a) = 0` EXACTLY! -/
theorem window_bilateral_covariance_exact_period_sum_and_zero_drift
    (Q : Finset ℕ) {step b₁ b₂ L : ℕ} (hb : b₁ ≤ b₂)
    (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    let P := ∏ q ∈ Q, q
    let Tw := ∏ q ∈ Q, (q - 2)
    let fM := harmonicSingleOpenInd Q step b₁
    let fP := harmonicSingleOpenInd Q step b₂
    let fTw := harmonicBothOpenInd Q step b₁ b₂
    (∀ a : ℕ,
      let NM := slidingWindowCount P L fM a
      let NP := slidingWindowCount P L fP a
      let NTw := slidingWindowCount P L fTw a
      (L : ℤ) * ((L : ℤ) - (NM : ℤ) - (NP : ℤ) + (NTw : ℤ)) -
        ((L : ℤ) - (NM : ℤ)) * ((L : ℤ) - (NP : ℤ)) =
        windowBilateralCovInt P L fM fP fTw a) ∧
    (∑ a ∈ Finset.range P, windowBilateralCovInt P L fM fP fTw a) =
      ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℤ) *
        (2 * (Tw : ℤ) - (crossRailAutocorrPlus P fM fP d : ℤ) -
          (crossRailAutocorrMinus P fM fP d : ℤ)) ∧
    (∑ a ∈ Finset.range P, windowBilateralCovInt P L fM fP fTw a) ≤ 0 ∧
    ((∀ q ∈ Q, step * L + (b₂ - b₁) < q) →
     (∀ d ∈ Finset.Ico 1 L, step * d ≠ b₂ - b₁) →
     (∑ a ∈ Finset.range P, windowBilateralCovInt P L fM fP fTw a) = 0) := by
  dsimp only
  set P := ∏ q ∈ Q, q
  set Tw := ∏ q ∈ Q, (q - 2)
  set g := b₂ - b₁
  set fM := harmonicSingleOpenInd Q step b₁
  set fP := harmonicSingleOpenInd Q step b₂
  set fTw := harmonicBothOpenInd Q step b₁ b₂
  have hP_pos : 0 < P := Finset.prod_pos fun q hq => (hQ q hq).1.pos
  have hpoint : ∀ a : ℕ,
      (L : ℤ) * ((L : ℤ) - (slidingWindowCount P L fM a : ℤ) -
          (slidingWindowCount P L fP a : ℤ) + (slidingWindowCount P L fTw a : ℤ)) -
        ((L : ℤ) - (slidingWindowCount P L fM a : ℤ)) *
          ((L : ℤ) - (slidingWindowCount P L fP a : ℤ)) =
        windowBilateralCovInt P L fM fP fTw a := by
    intro a; unfold windowBilateralCovInt; ring
  have hf_mul : ∀ j : ℕ, fM j * fP j = fTw j := by
    intro j
    unfold fM fP fTw harmonicSingleOpenInd harmonicBothOpenInd
    have hiff : ((∀ q ∈ Q, ¬ (q ∣ (step * j + b₁))) ∧ (∀ q ∈ Q, ¬ (q ∣ (step * j + b₂)))) ↔
        (∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂))) :=
      ⟨fun ⟨h1, h2⟩ q hq => ⟨h1 q hq, h2 q hq⟩, fun h => ⟨fun q hq => (h q hq).1, fun q hq => (h q hq).2⟩⟩
    by_cases h1 : ∀ q ∈ Q, ¬ (q ∣ (step * j + b₁))
    · by_cases h2 : ∀ q ∈ Q, ¬ (q ∣ (step * j + b₂))
      · have h3 := hiff.mp ⟨h1, h2⟩
        simp only [eq_true h1, eq_true h2, eq_true h3, ↓reduceIte, mul_one]
      · have h3 : ¬ (∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂))) :=
          fun ha => h2 (hiff.mpr ha).2
        simp only [eq_false h2, eq_false h3, ↓reduceIte, mul_zero]
    · have h3 : ¬ (∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂))) :=
        fun ha => h1 (hiff.mpr ha).1
      simp only [eq_false h1, eq_false h3, ↓reduceIte, zero_mul]
  have hSf_Tw : periodicTotal P fTw = Tw :=
    (closed_form_harmonic_window_survival_and_zero_desert_criterion Q (L := L) hb hQ).1
  have hsum_Tw : (∑ a ∈ Finset.range P, (slidingWindowCount P L fTw a : ℤ)) = (L : ℤ) * (Tw : ℤ) := by
    have h01 : ∀ j < P, fTw j = 0 ∨ fTw j = 1 := fun j _ => by
      unfold fTw harmonicBothOpenInd; split_ifs <;> simp
    have hnat := (sliding_window_mean_variance_and_autocorr_identity (L := L) hP_pos fTw h01).1
    rw [hSf_Tw] at hnat
    have hz : ((∑ a ∈ Finset.range P, slidingWindowCount P L fTw a : ℕ) : ℤ) = ((L * Tw : ℕ) : ℤ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sum, Nat.cast_mul] at hz; exact hz
  have hsum_MP : (∑ a ∈ Finset.range P,
      (slidingWindowCount P L fM a : ℤ) * (slidingWindowCount P L fP a : ℤ)) =
      (L : ℤ) * (Tw : ℤ) + ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℤ) *
        ((crossRailAutocorrPlus P fM fP d : ℤ) + (crossRailAutocorrMinus P fM fP d : ℤ)) := by
    have hnat := sliding_window_cross_product_autocorr_identity hP_pos L fM fP
    have hdiag_eq : (∑ a ∈ Finset.range P, fM a * fP a) = Tw := by
      rw [Finset.sum_congr rfl fun a _ => hf_mul a]; exact hSf_Tw
    rw [hdiag_eq] at hnat
    have hz : ((∑ a ∈ Finset.range P, slidingWindowCount P L fM a * slidingWindowCount P L fP a : ℕ) : ℤ) =
        ((L * Tw + ∑ d ∈ Finset.Ico 1 L, (L - d) *
          (crossRailAutocorrPlus P fM fP d + crossRailAutocorrMinus P fM fP d) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_sum] at hz
    simpa only [Nat.cast_mul, Nat.cast_add] using hz
  have hL2_tri : (L : ℤ) ^ 2 - (L : ℤ) = 2 * ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℤ) := by
    have hnat := two_mul_sum_Ico_sub L
    have hz : ((2 * ∑ d ∈ Finset.Ico 1 L, (L - d) : ℕ) : ℤ) = ((L * (L - 1) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at hz
    have hL2 : ((L * (L - 1) : ℕ) : ℤ) + (L : ℤ) = (L : ℤ) ^ 2 := by
      cases L with
      | zero => simp
      | succ k => rw [Nat.add_sub_cancel k 1]; push_cast; ring
    linarith
  have hsum_eq : (∑ a ∈ Finset.range P, windowBilateralCovInt P L fM fP fTw a) =
      ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℤ) *
        (2 * (Tw : ℤ) - (crossRailAutocorrPlus P fM fP d : ℤ) -
          (crossRailAutocorrMinus P fM fP d : ℤ)) := by
    unfold windowBilateralCovInt
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_Tw, hsum_MP]
    have htw_tri : (L : ℤ) * ((L : ℤ) * (Tw : ℤ)) - (L : ℤ) * (Tw : ℤ) =
        ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℤ) * (2 * (Tw : ℤ)) := by
      rw [← Finset.sum_mul]
      linear_combination (Tw : ℤ) * hL2_tri
    have hsub_sum :
        (∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℤ) * (2 * (Tw : ℤ))) -
        (∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℤ) *
          ((crossRailAutocorrPlus P fM fP d : ℤ) + (crossRailAutocorrMinus P fM fP d : ℤ))) =
        ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℤ) *
          (2 * (Tw : ℤ) - (crossRailAutocorrPlus P fM fP d : ℤ) -
            (crossRailAutocorrMinus P fM fP d : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun d _ => by ring
    linarith
  have hle0 : (∑ a ∈ Finset.range P, windowBilateralCovInt P L fM fP fTw a) ≤ 0 := by
    rw [hsum_eq]
    refine Finset.sum_nonpos fun d _ => ?_
    have hcr := closed_form_crt_cross_rail_autocorrelations Q hb d hQ
    have h1 : (Tw : ℤ) ≤ (crossRailAutocorrPlus P fM fP d : ℤ) := by exact_mod_cast hcr.2.2.1
    have h2 : (Tw : ℤ) ≤ (crossRailAutocorrMinus P fM fP d : ℤ) := by exact_mod_cast hcr.2.2.2
    have hnn : (0 : ℤ) ≤ ((L - d : ℕ) : ℤ) := Nat.cast_nonneg _
    nlinarith
  refine ⟨hpoint, hsum_eq, hle0, fun hcut hne_g => ?_⟩
  rw [hsum_eq]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hcr := closed_form_crt_cross_rail_autocorrelations Q hb d hQ
  have hnd_all : ∀ q ∈ Q, ¬ (q ∣ (step * d + g)) ∧ ¬ ((q : ℤ) ∣ ((step : ℤ) * (d : ℤ) - (g : ℤ))) := by
    intro q hq
    have hstep : 0 < step := by
      rcases Nat.eq_zero_or_pos step with rfl | hpos
      · exfalso; have hq1 : q = 1 := by simpa [Nat.Coprime] using (hQ q hq).2.2.1
        linarith [(hQ q hq).2.1]
      · exact hpos
    have hq_cut := hcut q hq
    have hsd_lt : step * d + g < q := by
      have : step * d ≤ step * L := Nat.mul_le_mul_left step (le_of_lt (Finset.mem_Ico.mp hd).2)
      linarith
    have hnd_p : ¬ (q ∣ (step * d + g)) := by
      intro h
      have hpos : 0 < step * d + g := by
        have hd1 := (Finset.mem_Ico.mp hd).1; nlinarith
      linarith [Nat.le_of_dvd hpos h]
    have hnd_m : ¬ ((q : ℤ) ∣ ((step : ℤ) * (d : ℤ) - (g : ℤ))) := by
      intro h
      rcases lt_or_gt_of_ne (hne_g d hd) with hlt | hgt
      · have hneg : (q : ℤ) ∣ (g : ℤ) - (step : ℤ) * (d : ℤ) := by
          have : (g : ℤ) - (step : ℤ) * (d : ℤ) = -((step : ℤ) * (d : ℤ) - (g : ℤ)) := by ring
          rw [this]; exact dvd_neg.mpr h
        have hsub : ((g - step * d : ℕ) : ℤ) = (g : ℤ) - (step : ℤ) * (d : ℤ) := by
          rw [Nat.cast_sub (le_of_lt hlt)]; push_cast; rfl
        rw [← hsub] at hneg
        have hnat : q ∣ g - step * d := by exact_mod_cast hneg
        linarith [Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hnat, Nat.sub_le g (step * d)]
      · have hsub : ((step * d - g : ℕ) : ℤ) = (step : ℤ) * (d : ℤ) - (g : ℤ) := by
          rw [Nat.cast_sub (le_of_lt hgt)]; push_cast; rfl
        rw [← hsub] at h
        have hnat : q ∣ step * d - g := by exact_mod_cast h
        linarith [Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hnat, Nat.sub_le (step * d) g]
    exact ⟨hnd_p, hnd_m⟩
  have hcp : crossRailAutocorrPlus P fM fP d = Tw := by
    rw [hcr.1]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hnd1 := (hnd_all q hq).1; dsimp only [g] at hnd1
    simp only [eq_false hnd1, ↓reduceIte]
  have hcm : crossRailAutocorrMinus P fM fP d = Tw := by
    rw [hcr.2.1]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hnd2 := (hnd_all q hq).2; dsimp only [g] at hnd2
    simp only [eq_false hnd2, ↓reduceIte]
  rw [hcp, hcm]; ring

-- ============================================================================
-- SECTION 3: POPULATION-COVARIANCE BRIDGE & SINGLE-RAIL BISECTED INHERITANCE
-- ============================================================================

/-- **`R8.5`:** Exact Population-Covariance Bridge, Cross-Rail AM-GM Variance Bound, and
    Unconditional `R4.5` Anti-Synchronization Floor on Window-Clipped Bilateral Covariance:
    1. `Var_single(fM) = Var_single(fP)`;
    2. **Exact Bridge:** `P^2 * ∑_{a < P} Δ_corr(a) = P * L^2 * (P * Tw - φ^2) - Cov_a(N_M, N_P)`;
    3. **AM-GM Sandwich:** `|Cov_a(N_M, N_P)| ≤ Var_single(L; Q)`;
    4. **Unconditional `R4.5` Floor:**
       `4 * P^2 * ∑_{a < P} Δ_corr(a) ≥ -P * L^2 * φ^2 - 4 * Var_single(L; Q)` (strict `>` if `0 < L`)! -/
theorem window_bilateral_cov_population_bridge_and_single_rail_bound
    (Q : Finset ℕ) {step b₁ b₂ L : ℕ} (hb : b₁ ≤ b₂)
    (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    let P := ∏ q ∈ Q, q
    let Phi := ∏ q ∈ Q, (q - 1)
    let Tw := ∏ q ∈ Q, (q - 2)
    let fM := harmonicSingleOpenInd Q step b₁
    let fP := harmonicSingleOpenInd Q step b₂
    let fTw := harmonicBothOpenInd Q step b₁ b₂
    windowClippingVarianceInt P L fM = windowClippingVarianceInt P L fP ∧
    (P : ℤ) ^ 2 * (∑ a ∈ Finset.range P, windowBilateralCovInt P L fM fP fTw a) =
      (P : ℤ) * (L : ℤ) ^ 2 * ((P : ℤ) * (Tw : ℤ) - (Phi : ℤ) ^ 2) -
        crossRailWindowCovInt P L fM fP ∧
    -windowClippingVarianceInt P L fM ≤ crossRailWindowCovInt P L fM fP ∧
    crossRailWindowCovInt P L fM fP ≤ windowClippingVarianceInt P L fM ∧
    (-(P : ℤ) * (L : ℤ) ^ 2 * (Phi : ℤ) ^ 2 - 4 * windowClippingVarianceInt P L fM ≤
      4 * (P : ℤ) ^ 2 * (∑ a ∈ Finset.range P, windowBilateralCovInt P L fM fP fTw a)) ∧
    (0 < L → -(P : ℤ) * (L : ℤ) ^ 2 * (Phi : ℤ) ^ 2 - 4 * windowClippingVarianceInt P L fM <
      4 * (P : ℤ) ^ 2 * (∑ a ∈ Finset.range P, windowBilateralCovInt P L fM fP fTw a)) := by
  dsimp only
  set P := ∏ q ∈ Q, q
  set Phi := ∏ q ∈ Q, (q - 1)
  set Tw := ∏ q ∈ Q, (q - 2)
  set fM := harmonicSingleOpenInd Q step b₁
  set fP := harmonicSingleOpenInd Q step b₂
  set fTw := harmonicBothOpenInd Q step b₁ b₂
  have hP_pos : 0 < P := Finset.prod_pos fun q hq => (hQ q hq).1.pos
  have hQ3 : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q :=
    fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1, (hQ q hq).2.2.1⟩
  have hSf_single : ∀ b : ℕ, periodicTotal P (harmonicSingleOpenInd Q step b) = Phi := by
    intro b
    have hcf : periodicTotal P (harmonicSingleOpenInd Q step b) =
        ((Finset.range P).filter (fun j => ∀ q ∈ Q, ¬ (q ∣ (step * j + b)))).card := by
      unfold periodicTotal harmonicSingleOpenInd; rw [Finset.card_filter]
    rw [hcf]
    have hper : ∀ q ∈ Q, ∀ j : ℕ, (¬ (q ∣ (step * j + b))) ↔ (¬ (q ∣ (step * (j % q) + b))) := by
      intro q _ j; refine not_congr ?_
      rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
        Nat.add_mod (step * j) b q, Nat.mul_mod step j q,
        Nat.add_mod (step * (j % q)) b q, Nat.mul_mod step (j % q) q, Nat.mod_mod]
    rw [crt_periodic_filter_card_prod Q (fun q hq => (hQ q hq).1)
      (fun q j => ¬ (q ∣ (step * j + b))) hper]
    refine Finset.prod_congr rfl fun q hq => ?_
    obtain ⟨hq_pr, _, hcop, _⟩ := hQ q hq
    have hgap1 : ¬ (q ∣ ((b + 1) - b)) := by rw [Nat.add_sub_cancel_left]; exact hq_pr.not_dvd_one
    exact (affine_single_prime_full_period_counts hq_pr hcop (Nat.le_add_right b 1) hgap1).2.1
  have hSfM : periodicTotal P fM = Phi := hSf_single b₁
  have hSfP : periodicTotal P fP = Phi := hSf_single b₂
  have h01M : ∀ j < P, fM j = 0 ∨ fM j = 1 := fun j _ => by
    unfold fM harmonicSingleOpenInd; split_ifs <;> simp
  have h01P : ∀ j < P, fP j = 0 ∨ fP j = 1 := fun j _ => by
    unfold fP harmonicSingleOpenInd; split_ifs <;> simp
  have h01Tw : ∀ j < P, fTw j = 0 ∨ fTw j = 1 := fun j _ => by
    unfold fTw harmonicBothOpenInd; split_ifs <;> simp
  have hbaseM := sliding_window_mean_variance_and_autocorr_identity (L := L) hP_pos fM h01M
  have hbaseP := sliding_window_mean_variance_and_autocorr_identity (L := L) hP_pos fP h01P
  have hbaseTw := sliding_window_mean_variance_and_autocorr_identity (L := L) hP_pos fTw h01Tw
  have hvar_eq : windowClippingVarianceInt P L fM = windowClippingVarianceInt P L fP := by
    rw [hbaseM.2.2.1, hbaseP.2.2.1, hSfM, hSfP]
    congr 2
    have hM2_eq : (∑ a ∈ Finset.range P, slidingWindowCount P L fM a ^ 2) =
        ∑ a ∈ Finset.range P, slidingWindowCount P L fP a ^ 2 := by
      rw [hbaseM.2.2.2, hbaseP.2.2.2, hSfM, hSfP]
      congr 2
      refine Finset.sum_congr rfl fun d _ => ?_
      congr 1
      rw [closed_form_crt_single_rail_autocorrelation Q (b := b₁) d hQ3,
        closed_form_crt_single_rail_autocorrelation Q (b := b₂) d hQ3]
    have hz : ((∑ a ∈ Finset.range P, slidingWindowCount P L fM a ^ 2 : ℕ) : ℤ) =
        ((∑ a ∈ Finset.range P, slidingWindowCount P L fP a ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast hM2_eq
    rw [Nat.cast_sum, Nat.cast_sum] at hz
    simpa only [Nat.cast_pow] using hz
  have hSfTw : periodicTotal P fTw = Tw :=
    (closed_form_harmonic_window_survival_and_zero_desert_criterion Q (L := L) hb hQ).1
  have hsumM_z : (∑ a ∈ Finset.range P, (slidingWindowCount P L fM a : ℤ)) = (L : ℤ) * (Phi : ℤ) := by
    have hz : ((∑ a ∈ Finset.range P, slidingWindowCount P L fM a : ℕ) : ℤ) = ((L * Phi : ℕ) : ℤ) := by
      exact_mod_cast (hSfM ▸ hbaseM.1)
    rw [Nat.cast_sum, Nat.cast_mul] at hz; exact hz
  have hsumP_z : (∑ a ∈ Finset.range P, (slidingWindowCount P L fP a : ℤ)) = (L : ℤ) * (Phi : ℤ) := by
    have hz : ((∑ a ∈ Finset.range P, slidingWindowCount P L fP a : ℕ) : ℤ) = ((L * Phi : ℕ) : ℤ) := by
      exact_mod_cast (hSfP ▸ hbaseP.1)
    rw [Nat.cast_sum, Nat.cast_mul] at hz; exact hz
  have hsumTw_z : (∑ a ∈ Finset.range P, (slidingWindowCount P L fTw a : ℤ)) = (L : ℤ) * (Tw : ℤ) := by
    have hz : ((∑ a ∈ Finset.range P, slidingWindowCount P L fTw a : ℕ) : ℤ) = ((L * Tw : ℕ) : ℤ) := by
      exact_mod_cast (hSfTw ▸ hbaseTw.1)
    rw [Nat.cast_sum, Nat.cast_mul] at hz; exact hz
  have hcov_exp : crossRailWindowCovInt P L fM fP =
      (P : ℤ) ^ 2 * (∑ a ∈ Finset.range P,
        (slidingWindowCount P L fM a : ℤ) * (slidingWindowCount P L fP a : ℤ)) -
      (P : ℤ) * ((L : ℤ) * (Phi : ℤ)) ^ 2 := by
    unfold crossRailWindowCovInt
    rw [hSfM, hSfP]
    have hpt : ∀ a ∈ Finset.range P,
        ((P : ℤ) * (slidingWindowCount P L fM a : ℤ) - (L : ℤ) * (Phi : ℤ)) *
        ((P : ℤ) * (slidingWindowCount P L fP a : ℤ) - (L : ℤ) * (Phi : ℤ)) =
        (P : ℤ) ^ 2 * ((slidingWindowCount P L fM a : ℤ) * (slidingWindowCount P L fP a : ℤ)) -
        (P : ℤ) * (L : ℤ) * (Phi : ℤ) * (slidingWindowCount P L fM a : ℤ) -
        (P : ℤ) * (L : ℤ) * (Phi : ℤ) * (slidingWindowCount P L fP a : ℤ) +
        ((L : ℤ) * (Phi : ℤ)) ^ 2 := fun a _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsumM_z, hsumP_z]
    ring
  have hbridge : (P : ℤ) ^ 2 * (∑ a ∈ Finset.range P, windowBilateralCovInt P L fM fP fTw a) =
      (P : ℤ) * (L : ℤ) ^ 2 * ((P : ℤ) * (Tw : ℤ) - (Phi : ℤ) ^ 2) -
        crossRailWindowCovInt P L fM fP := by
    unfold windowBilateralCovInt
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsumTw_z, hcov_exp]
    ring
  have hamgm_up : crossRailWindowCovInt P L fM fP ≤ windowClippingVarianceInt P L fM := by
    have h2 : 2 * crossRailWindowCovInt P L fM fP ≤
        windowClippingVarianceInt P L fM + windowClippingVarianceInt P L fP := by
      unfold crossRailWindowCovInt windowClippingVarianceInt
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      have hsq : (0 : ℤ) ≤
          (((P : ℤ) * (slidingWindowCount P L fM a : ℤ) - (L : ℤ) * (periodicTotal P fM : ℤ)) -
           ((P : ℤ) * (slidingWindowCount P L fP a : ℤ) - (L : ℤ) * (periodicTotal P fP : ℤ))) ^ 2 :=
        sq_nonneg _
      linarith
    linarith
  have hamgm_lo : -windowClippingVarianceInt P L fM ≤ crossRailWindowCovInt P L fM fP := by
    have h2 : -(windowClippingVarianceInt P L fM + windowClippingVarianceInt P L fP) ≤
        2 * crossRailWindowCovInt P L fM fP := by
      unfold crossRailWindowCovInt windowClippingVarianceInt
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      have hsum_nn : (0 : ℤ) ≤ ∑ a ∈ Finset.range P,
          (((P : ℤ) * (slidingWindowCount P L fM a : ℤ) - (L : ℤ) * (periodicTotal P fM : ℤ)) +
           ((P : ℤ) * (slidingWindowCount P L fP a : ℤ) - (L : ℤ) * (periodicTotal P fP : ℤ))) ^ 2 :=
        Finset.sum_nonneg fun a _ => sq_nonneg _
      have hexp : (∑ a ∈ Finset.range P,
          (((P : ℤ) * (slidingWindowCount P L fM a : ℤ) - (L : ℤ) * (periodicTotal P fM : ℤ)) +
           ((P : ℤ) * (slidingWindowCount P L fP a : ℤ) - (L : ℤ) * (periodicTotal P fP : ℤ))) ^ 2) =
          (∑ a ∈ Finset.range P,
            (((P : ℤ) * (slidingWindowCount P L fM a : ℤ) - (L : ℤ) * (periodicTotal P fM : ℤ)) ^ 2 +
             ((P : ℤ) * (slidingWindowCount P L fP a : ℤ) - (L : ℤ) * (periodicTotal P fP : ℤ)) ^ 2)) +
          ∑ a ∈ Finset.range P,
            2 * (((P : ℤ) * (slidingWindowCount P L fM a : ℤ) - (L : ℤ) * (periodicTotal P fM : ℤ)) *
                 ((P : ℤ) * (slidingWindowCount P L fP a : ℤ) - (L : ℤ) * (periodicTotal P fP : ℤ))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      linarith
    linarith
  have h34_nat : 3 * Phi ^ 2 < 4 * (P * Tw) :=
    (prime_tail_anti_synchronization_product_floor Q (by norm_num : 5 ≤ 5)
      (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1⟩)).2.2.2.2
  have h34_z : 3 * (Phi : ℤ) ^ 2 < 4 * ((P : ℤ) * (Tw : ℤ)) := by
    have hz : ((3 * Phi ^ 2 : ℕ) : ℤ) < ((4 * (P * Tw) : ℕ) : ℤ) := by exact_mod_cast h34_nat
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul] at hz
    exact hz
  have hfloor_le : -(P : ℤ) * (L : ℤ) ^ 2 * (Phi : ℤ) ^ 2 - 4 * windowClippingVarianceInt P L fM ≤
      4 * (P : ℤ) ^ 2 * (∑ a ∈ Finset.range P, windowBilateralCovInt P L fM fP fTw a) := by
    have hPL2_nn : (0 : ℤ) ≤ (P : ℤ) * (L : ℤ) ^ 2 := by positivity
    have hterm : -(Phi : ℤ) ^ 2 ≤ 4 * ((P : ℤ) * (Tw : ℤ) - (Phi : ℤ) ^ 2) := by linarith
    have hmul : (P : ℤ) * (L : ℤ) ^ 2 * (-(Phi : ℤ) ^ 2) ≤
        (P : ℤ) * (L : ℤ) ^ 2 * (4 * ((P : ℤ) * (Tw : ℤ) - (Phi : ℤ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hterm hPL2_nn
    linarith
  refine ⟨hvar_eq, hbridge, hamgm_lo, hamgm_up, hfloor_le, fun hLpos => ?_⟩
  have hPL2_pos : (0 : ℤ) < (P : ℤ) * (L : ℤ) ^ 2 := by
    have h1 : (0 : ℤ) < (P : ℤ) := by exact_mod_cast hP_pos
    have h2 : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hLpos
    positivity
  have hterm : -(Phi : ℤ) ^ 2 < 4 * ((P : ℤ) * (Tw : ℤ) - (Phi : ℤ) ^ 2) := by linarith
  have hmul : (P : ℤ) * (L : ℤ) ^ 2 * (-(Phi : ℤ) ^ 2) <
      (P : ℤ) * (L : ℤ) ^ 2 * (4 * ((P : ℤ) * (Tw : ℤ) - (Phi : ℤ) ^ 2)) :=
    mul_lt_mul_of_pos_left hterm hPL2_pos
  linarith

/-- **`R8.6`:** Single-Rail Bisected Sub-Poisson Convex Inheritance Theorem:
    For ANY disjoint split `Q = Q₁ ∪ Q₂` where `Q₂` satisfies ONLY `∀ q ∈ Q₂, L ≤ q`:
    1. `Var_single(L; Q₁ ∪ Q₂) ≤ P₂ · φ₂² · Var_single(L; Q₁) + P₁² · P₂ · L · φ₁ · φ₂ · (P₂ - φ₂)`;
    2. **Sub-Poisson Preservation:** `Var_single(L; Q₁) ≤ P₁² · L · φ₁ ⇒ Var_single(L; Q₁ ∪ Q₂) ≤ P² · L · φ`! -/
theorem single_rail_bisected_sub_poisson_convex_inheritance
    (Q₁ Q₂ : Finset ℕ) {step b L : ℕ} (hdisj : Disjoint Q₁ Q₂)
    (hQ1 : ∀ q ∈ Q₁, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q)
    (hQ2 : ∀ q ∈ Q₂, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ L ≤ q) :
    let P₁ := ∏ q ∈ Q₁, q
    let Phi₁ := ∏ q ∈ Q₁, (q - 1)
    let P₂ := ∏ q ∈ Q₂, q
    let Phi₂ := ∏ q ∈ Q₂, (q - 1)
    let Q := Q₁ ∪ Q₂
    let P := ∏ q ∈ Q, q
    let Phi := ∏ q ∈ Q, (q - 1)
    let f1 := harmonicSingleOpenInd Q₁ step b
    let f12 := harmonicSingleOpenInd Q step b
    windowClippingVarianceInt P L f12 ≤
      (P₂ : ℤ) * (Phi₂ : ℤ) ^ 2 * windowClippingVarianceInt P₁ L f1 +
      (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (L : ℤ) * (Phi₁ : ℤ) * (Phi₂ : ℤ) * ((P₂ : ℤ) - (Phi₂ : ℤ)) ∧
    (windowClippingVarianceInt P₁ L f1 ≤ (P₁ : ℤ) ^ 2 * (L : ℤ) * (Phi₁ : ℤ) →
      windowClippingVarianceInt P L f12 ≤ (P : ℤ) ^ 2 * (L : ℤ) * (Phi : ℤ)) := by
  dsimp only
  set P₁ := ∏ q ∈ Q₁, q
  set Phi₁ := ∏ q ∈ Q₁, (q - 1)
  set P₂ := ∏ q ∈ Q₂, q
  set Phi₂ := ∏ q ∈ Q₂, (q - 1)
  set Tw₂ := ∏ q ∈ Q₂, (q - 2)
  set Q := Q₁ ∪ Q₂
  set P := ∏ q ∈ Q, q
  set Phi := ∏ q ∈ Q, (q - 1)
  set f1 := harmonicSingleOpenInd Q₁ step b
  set f12 := harmonicSingleOpenInd Q step b
  have hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q := by
    intro q hq
    rcases Finset.mem_union.mp hq with h1 | h2
    · exact hQ1 q h1
    · exact ⟨(hQ2 q h2).1, (hQ2 q h2).2.1, (hQ2 q h2).2.2.1⟩
  have hP₁_pos : 0 < P₁ := Finset.prod_pos fun q hq => (hQ1 q hq).1.pos
  have hP_pos : 0 < P := Finset.prod_pos fun q hq => (hQ q hq).1.pos
  have hP_mul : P = P₁ * P₂ := Finset.prod_union hdisj
  have hPhi_mul : Phi = Phi₁ * Phi₂ := Finset.prod_union hdisj
  have hSf_gen : ∀ (R : Finset ℕ), (∀ q ∈ R, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q) →
      periodicTotal (∏ q ∈ R, q) (harmonicSingleOpenInd R step b) = ∏ q ∈ R, (q - 1) := by
    intro R hR
    have hcf : periodicTotal (∏ q ∈ R, q) (harmonicSingleOpenInd R step b) =
        ((Finset.range (∏ q ∈ R, q)).filter (fun j => ∀ q ∈ R, ¬ (q ∣ (step * j + b)))).card := by
      unfold periodicTotal harmonicSingleOpenInd; rw [Finset.card_filter]
    rw [hcf]
    have hper : ∀ q ∈ R, ∀ j : ℕ, (¬ (q ∣ (step * j + b))) ↔ (¬ (q ∣ (step * (j % q) + b))) := by
      intro q _ j; refine not_congr ?_
      rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
        Nat.add_mod (step * j) b q, Nat.mul_mod step j q,
        Nat.add_mod (step * (j % q)) b q, Nat.mul_mod step (j % q) q, Nat.mod_mod]
    rw [crt_periodic_filter_card_prod R (fun q hq => (hR q hq).1)
      (fun q j => ¬ (q ∣ (step * j + b))) hper]
    refine Finset.prod_congr rfl fun q hq => ?_
    obtain ⟨hq_pr, _, hcop⟩ := hR q hq
    have hgap1 : ¬ (q ∣ ((b + 1) - b)) := by rw [Nat.add_sub_cancel_left]; exact hq_pr.not_dvd_one
    exact (affine_single_prime_full_period_counts hq_pr hcop (Nat.le_add_right b 1) hgap1).2.1
  have h01_1 : ∀ j < P₁, f1 j = 0 ∨ f1 j = 1 := fun j _ => by
    unfold f1 harmonicSingleOpenInd; split_ifs <;> simp
  have h01_12 : ∀ j < P, f12 j = 0 ∨ f12 j = 1 := fun j _ => by
    unfold f12 harmonicSingleOpenInd; split_ifs <;> simp
  have hb1 := sliding_window_mean_variance_and_autocorr_identity (L := L) hP₁_pos f1 h01_1
  have hb12 := sliding_window_mean_variance_and_autocorr_identity (L := L) hP_pos f12 h01_12
  set S1 := ∑ d ∈ Finset.Ico 1 L, (L - d) * ∏ q ∈ Q₁, (q - if q ∣ d then 1 else 2)
  set S12 := ∑ d ∈ Finset.Ico 1 L, (L - d) * ∏ q ∈ Q, (q - if q ∣ d then 1 else 2)
  have hS12_eq : S12 = S1 * Tw₂ := by
    dsimp only [S12, S1, Tw₂]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.prod_union hdisj, ← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun q hq => ?_
    obtain ⟨hd1, hdL⟩ := Finset.mem_Ico.mp hd
    have hnd : ¬ (q ∣ d) := fun h => by linarith [Nat.le_of_dvd (by linarith) h, (hQ2 q hq).2.2.2]
    simp only [eq_false hnd, ↓reduceIte]
  have hPTw_le : P₂ * Tw₂ ≤ Phi₂ ^ 2 := by
    dsimp only [P₂, Tw₂, Phi₂]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    exact Finset.prod_le_prod fun q hq =>
      le_of_lt (crt_autocorr_generic_anti_bunching_and_resonance_laws (hQ2 q hq).2.1).2.2.2.2
  have hPTw_z : (P₂ : ℤ) * (Tw₂ : ℤ) ≤ (Phi₂ : ℤ) ^ 2 := by
    have hz : ((P₂ * Tw₂ : ℕ) : ℤ) ≤ ((Phi₂ ^ 2 : ℕ) : ℤ) := by exact_mod_cast hPTw_le
    rw [Nat.cast_mul, Nat.cast_pow] at hz; exact hz
  have hvar1 : windowClippingVarianceInt P₁ L f1 =
      (P₁ : ℤ) ^ 2 * ((L : ℤ) * (Phi₁ : ℤ) + 2 * (S1 : ℤ)) - (P₁ : ℤ) * ((L : ℤ) * (Phi₁ : ℤ)) ^ 2 := by
    have hM2 := hb1.2.2.2
    rw [hSf_gen Q₁ hQ1] at hM2
    have hsum_eq : (∑ d ∈ Finset.Ico 1 L, (L - d) * periodicAutocorr P₁ f1 d) = S1 :=
      Finset.sum_congr rfl fun d _ => by
        rw [closed_form_crt_single_rail_autocorrelation Q₁ d hQ1]
    rw [hsum_eq] at hM2
    rw [hb1.2.2.1, hSf_gen Q₁ hQ1]
    have hM2_z : (∑ a ∈ Finset.range P₁, (slidingWindowCount P₁ L f1 a : ℤ) ^ 2) =
        (L : ℤ) * (Phi₁ : ℤ) + 2 * (S1 : ℤ) := by
      have hz : ((∑ a ∈ Finset.range P₁, slidingWindowCount P₁ L f1 a ^ 2 : ℕ) : ℤ) =
          ((L * Phi₁ + 2 * S1 : ℕ) : ℤ) := by exact_mod_cast hM2
      rw [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hz
      simpa only [Nat.cast_pow] using hz
    rw [hM2_z]
  have hvar12 : windowClippingVarianceInt P L f12 =
      (P : ℤ) ^ 2 * ((L : ℤ) * (Phi : ℤ) + 2 * ((S1 : ℤ) * (Tw₂ : ℤ))) -
      (P : ℤ) * ((L : ℤ) * (Phi : ℤ)) ^ 2 := by
    have hM2 := hb12.2.2.2
    rw [hSf_gen Q hQ] at hM2
    have hsum_eq : (∑ d ∈ Finset.Ico 1 L, (L - d) * periodicAutocorr P f12 d) = S12 :=
      Finset.sum_congr rfl fun d _ => by
        rw [closed_form_crt_single_rail_autocorrelation Q d hQ]
    rw [hsum_eq, hS12_eq] at hM2
    rw [hb12.2.2.1, hSf_gen Q hQ]
    have hM2_z : (∑ a ∈ Finset.range P, (slidingWindowCount P L f12 a : ℤ) ^ 2) =
        (L : ℤ) * (Phi : ℤ) + 2 * ((S1 : ℤ) * (Tw₂ : ℤ)) := by
      have hz : ((∑ a ∈ Finset.range P, slidingWindowCount P L f12 a ^ 2 : ℕ) : ℤ) =
          ((L * Phi + 2 * (S1 * Tw₂) : ℕ) : ℤ) := by exact_mod_cast hM2
      rw [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hz
      simpa only [Nat.cast_pow] using hz
    rw [hM2_z]
  have hPz : (P : ℤ) = (P₁ : ℤ) * (P₂ : ℤ) := by exact_mod_cast hP_mul
  have hPhiz : (Phi : ℤ) = (Phi₁ : ℤ) * (Phi₂ : ℤ) := by exact_mod_cast hPhi_mul
  have hdiff_id :
      (P₂ : ℤ) * (Phi₂ : ℤ) ^ 2 * windowClippingVarianceInt P₁ L f1 +
      (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (L : ℤ) * (Phi₁ : ℤ) * (Phi₂ : ℤ) * ((P₂ : ℤ) - (Phi₂ : ℤ)) -
      windowClippingVarianceInt P L f12 =
      2 * (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (S1 : ℤ) * ((Phi₂ : ℤ) ^ 2 - (P₂ : ℤ) * (Tw₂ : ℤ)) := by
    rw [hvar1, hvar12, hPz, hPhiz]; ring
  have hmain : windowClippingVarianceInt P L f12 ≤
      (P₂ : ℤ) * (Phi₂ : ℤ) ^ 2 * windowClippingVarianceInt P₁ L f1 +
      (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (L : ℤ) * (Phi₁ : ℤ) * (Phi₂ : ℤ) * ((P₂ : ℤ) - (Phi₂ : ℤ)) := by
    have hnn : (0 : ℤ) ≤ 2 * (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (S1 : ℤ) * ((Phi₂ : ℤ) ^ 2 - (P₂ : ℤ) * (Tw₂ : ℤ)) := by
      have h1 : (0 : ℤ) ≤ (Phi₂ : ℤ) ^ 2 - (P₂ : ℤ) * (Tw₂ : ℤ) := by linarith
      positivity
    linarith
  refine ⟨hmain, fun hsub1 => ?_⟩
  have hmul_le : (P₂ : ℤ) * (Phi₂ : ℤ) ^ 2 * windowClippingVarianceInt P₁ L f1 ≤
      (P₂ : ℤ) * (Phi₂ : ℤ) ^ 2 * ((P₁ : ℤ) ^ 2 * (L : ℤ) * (Phi₁ : ℤ)) :=
    mul_le_mul_of_nonneg_left hsub1 (by positivity)
  have hsum_eq :
      (P₂ : ℤ) * (Phi₂ : ℤ) ^ 2 * ((P₁ : ℤ) ^ 2 * (L : ℤ) * (Phi₁ : ℤ)) +
      (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (L : ℤ) * (Phi₁ : ℤ) * (Phi₂ : ℤ) * ((P₂ : ℤ) - (Phi₂ : ℤ)) =
      (P : ℤ) ^ 2 * (L : ℤ) * (Phi : ℤ) := by
    rw [hPz, hPhiz]; ring
  linarith

-- ============================================================================
-- SECTION 4: EXACT ONE-PRIME FANO RECURRENCE & SINGLE-PRIME SUB-POISSON LAW
-- ============================================================================

/-- Prime-local one-step variance kernel `w_q(d) = q * (q - ν(q; d)) - (q - 2)^2`
    (`-4` on non-resonant lags, `+(q - 4)` on cross-resonant lags, `+2(q - 2)` on `q ∣ d`). -/
def onePrimeStepKernel (step g q d : ℕ) : ℤ :=
  (q : ℤ) * ((q - twinAutocorrForbiddenCount step g q d : ℕ) : ℤ) - ((q - 2 : ℕ) : ℤ) ^ 2

/-- **`R8.7`:** Exact Pure-`ℤ` One-Prime Variance Recurrence & Zero-Mean Step Kernel
    (generalizes `R7.6` to ARBITRARY RESONANT OR NON-RESONANT primes `q ∉ Q`!):
    1. **Exact Zero-Mean Kernel:** `∑_{d < q} w_q(d) = 0`;
    2. **Exact One-Prime Recurrence:**
       `Var(L; insert q Q) = q*(q-2)^2 * Var(L; Q) + 2*P^2*q*L*Tw*(q-2) + 2*P^2*q * ∑_{1≤d<L} (L - d) * C_Q(d) * w_q(d)`;
    3. **Resonant Sub-Poisson Induction Step:** whenever `Var(L; Q) ≤ P^2 * L * Tw` AND
       `∑_{1≤d<L} (L - d) * C_Q(d) * w_q(d) ≤ 0`, we get `Var(L; insert q Q) ≤ P'^2 * L * Tw'`! -/
theorem one_prime_variance_step_recurrence_and_zero_mean_kernel
    (Q : Finset ℕ) {q step b₁ b₂ L : ℕ} (hqnQ : q ∉ Q) (hb : b₁ ≤ b₂)
    (hQ : ∀ r ∈ Q, Nat.Prime r ∧ 5 ≤ r ∧ Nat.Coprime step r ∧ ¬ (r ∣ (b₂ - b₁)))
    (hq : Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    let P := ∏ r ∈ Q, r
    let Tw := ∏ r ∈ Q, (r - 2)
    let Q' := insert q Q
    let P' := ∏ r ∈ Q', r
    let Tw' := ∏ r ∈ Q', (r - 2)
    let f := harmonicBothOpenInd Q step b₁ b₂
    let f' := harmonicBothOpenInd Q' step b₁ b₂
    let Δ_step : ℤ := ∑ d ∈ Finset.Ico 1 L,
      ((L - d : ℕ) : ℤ) *
        ((∏ r ∈ Q, (r - twinAutocorrForbiddenCount step (b₂ - b₁) r d) : ℕ) : ℤ) *
        onePrimeStepKernel step (b₂ - b₁) q d
    (∑ d ∈ Finset.range q, onePrimeStepKernel step (b₂ - b₁) q d) = 0 ∧
    windowClippingVarianceInt P' L f' =
      (q : ℤ) * ((q - 2 : ℕ) : ℤ) ^ 2 * windowClippingVarianceInt P L f +
      2 * (P : ℤ) ^ 2 * (q : ℤ) * (L : ℤ) * (Tw : ℤ) * ((q - 2 : ℕ) : ℤ) +
      2 * (P : ℤ) ^ 2 * (q : ℤ) * Δ_step ∧
    (windowClippingVarianceInt P L f ≤ (P : ℤ) ^ 2 * (L : ℤ) * (Tw : ℤ) →
      Δ_step ≤ 0 →
      windowClippingVarianceInt P' L f' ≤ (P' : ℤ) ^ 2 * (L : ℤ) * (Tw' : ℤ)) := by
  dsimp only
  set P := ∏ r ∈ Q, r
  set Tw := ∏ r ∈ Q, (r - 2)
  set Q' := insert q Q
  set P' := ∏ r ∈ Q', r
  set Tw' := ∏ r ∈ Q', (r - 2)
  set f := harmonicBothOpenInd Q step b₁ b₂
  set f' := harmonicBothOpenInd Q' step b₁ b₂
  set g := b₂ - b₁
  set Δ_step : ℤ := ∑ d ∈ Finset.Ico 1 L,
    ((L - d : ℕ) : ℤ) *
      ((∏ r ∈ Q, (r - twinAutocorrForbiddenCount step g r d) : ℕ) : ℤ) *
      onePrimeStepKernel step g q d
  have hQ' : ∀ r ∈ Q', Nat.Prime r ∧ 5 ≤ r ∧ Nat.Coprime step r ∧ ¬ (r ∣ g) := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hrQ
    · exact hq
    · exact hQ r hrQ
  -- 1. Zero mean of w_q(d) over range q via γ_q(d) = q * w_q(d) and zero mean of c_q!
  have hzero_w : (∑ d ∈ Finset.range q, onePrimeStepKernel step g q d) = 0 := by
    have hmul : (q : ℤ) * (∑ d ∈ Finset.range q, onePrimeStepKernel step g q d) = 0 := by
      rw [Finset.mul_sum]
      have hrew : (∑ d ∈ Finset.range q, (q : ℤ) * onePrimeStepKernel step g q d) =
          ∑ d ∈ Finset.range q, centeredWaveAutocorr step b₁ b₂ q d := by
        refine Finset.sum_congr rfl fun d _ => ?_
        unfold onePrimeStepKernel
        exact (centeredWaveAutocorr_exact_values (d := d) hb hq.1 hq.2.1 hq.2.2.1 hq.2.2.2).1.symm
      rw [hrew]
      unfold centeredWaveAutocorr
      rw [Finset.sum_comm]
      have hinner : ∀ r ∈ Finset.range q,
          (∑ d ∈ Finset.range q, centeredPairWave step b₁ b₂ q r *
            centeredPairWave step b₁ b₂ q ((r + d) % q)) = 0 := by
        intro r _
        rw [← Finset.mul_sum]
        have hcomm : (∑ d ∈ Finset.range q, centeredPairWave step b₁ b₂ q ((r + d) % q)) =
            ∑ d ∈ Finset.range q, centeredPairWave step b₁ b₂ q ((d + r) % q) :=
          Finset.sum_congr rfl fun d _ => by rw [Nat.add_comm]
        rw [hcomm, sum_range_cyclic_shift_int hq.1.pos r (centeredPairWave step b₁ b₂ q)]
        have hQ1 : ∀ p ∈ ({q} : Finset ℕ), Nat.Prime p ∧ 5 ≤ p ∧ Nat.Coprime step p ∧ ¬ (p ∣ g) := by
          intro p hp; rw [Finset.mem_singleton.mp hp]; exact hq
        rw [(centeredPairWave_zero_mean_and_window_powerset_expansion {q} (L := 1) hb hQ1).2.1 q
          (Finset.mem_singleton_self q), mul_zero]
      exact Finset.sum_eq_zero hinner
    have hq_ne : (q : ℤ) ≠ 0 := by exact_mod_cast hq.1.ne_zero
    exact (mul_eq_zero.mp hmul).resolve_left hq_ne
  -- 2. Exact one-prime variance recurrence
  have hP'_eq : P' = q * P := Finset.prod_insert hqnQ
  have hTw'_eq : Tw' = (q - 2) * Tw := Finset.prod_insert hqnQ
  have hP'_z : (P' : ℤ) = (q : ℤ) * (P : ℤ) := by exact_mod_cast hP'_eq
  have hTw'_z : (Tw' : ℤ) = ((q - 2 : ℕ) : ℤ) * (Tw : ℤ) := by exact_mod_cast hTw'_eq
  have hcrit := closed_form_harmonic_window_survival_and_zero_desert_criterion Q (L := L) hb hQ
  have hcrit' := closed_form_harmonic_window_survival_and_zero_desert_criterion Q' (L := L) hb hQ'
  set SQ := ∑ d ∈ Finset.Ico 1 L, (L - d) * ∏ r ∈ Q, (r - twinAutocorrForbiddenCount step g r d)
  set SQ' := ∑ d ∈ Finset.Ico 1 L, (L - d) * ∏ r ∈ Q', (r - twinAutocorrForbiddenCount step g r d)
  have hvarQ : windowClippingVarianceInt P L f =
      (P : ℤ) ^ 2 * ((L : ℤ) * (Tw : ℤ) + 2 * (SQ : ℤ)) - (P : ℤ) * ((L : ℤ) * (Tw : ℤ)) ^ 2 := by
    rw [hcrit.2.2.1]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; rfl
  have hvarQ' : windowClippingVarianceInt P' L f' =
      (P' : ℤ) ^ 2 * ((L : ℤ) * (Tw' : ℤ) + 2 * (SQ' : ℤ)) - (P' : ℤ) * ((L : ℤ) * (Tw' : ℤ)) ^ 2 := by
    rw [hcrit'.2.2.1]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; rfl
  have hS_rel : (q : ℤ) * (SQ' : ℤ) - ((q - 2 : ℕ) : ℤ) ^ 2 * (SQ : ℤ) = Δ_step := by
    have hSQ_z : (SQ : ℤ) = ∑ d ∈ Finset.Ico 1 L,
        ((L - d : ℕ) : ℤ) * ((∏ r ∈ Q, (r - twinAutocorrForbiddenCount step g r d) : ℕ) : ℤ) := by
      dsimp only [SQ]; rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun d _ => Nat.cast_mul _ _
    have hSQ'_z : (SQ' : ℤ) = ∑ d ∈ Finset.Ico 1 L,
        ((L - d : ℕ) : ℤ) *
        (((q - twinAutocorrForbiddenCount step g q d : ℕ) : ℤ) *
         ((∏ r ∈ Q, (r - twinAutocorrForbiddenCount step g r d) : ℕ) : ℤ)) := by
      dsimp only [SQ']; rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Nat.cast_mul, Finset.prod_insert hqnQ, Nat.cast_mul]
    rw [hSQ_z, hSQ'_z, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    dsimp only [Δ_step]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold onePrimeStepKernel; ring
  have hq2_z : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := Nat.cast_sub (by linarith [hq.2.1])
  have hrec : windowClippingVarianceInt P' L f' =
      (q : ℤ) * ((q - 2 : ℕ) : ℤ) ^ 2 * windowClippingVarianceInt P L f +
      2 * (P : ℤ) ^ 2 * (q : ℤ) * (L : ℤ) * (Tw : ℤ) * ((q - 2 : ℕ) : ℤ) +
      2 * (P : ℤ) ^ 2 * (q : ℤ) * Δ_step := by
    rw [hvarQ, hvarQ', hP'_z, hTw'_z, ← hS_rel, hq2_z]; ring
  refine ⟨hzero_w, hrec, fun hsub hΔ => ?_⟩
  have hmul : (q : ℤ) * ((q - 2 : ℕ) : ℤ) ^ 2 * windowClippingVarianceInt P L f ≤
      (q : ℤ) * ((q - 2 : ℕ) : ℤ) ^ 2 * ((P : ℤ) ^ 2 * (L : ℤ) * (Tw : ℤ)) :=
    mul_le_mul_of_nonneg_left hsub (by positivity)
  have hΔ_term : 2 * (P : ℤ) ^ 2 * (q : ℤ) * Δ_step ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hΔ
  have htarget :
      (q : ℤ) * ((q - 2 : ℕ) : ℤ) ^ 2 * ((P : ℤ) ^ 2 * (L : ℤ) * (Tw : ℤ)) +
      2 * (P : ℤ) ^ 2 * (q : ℤ) * (L : ℤ) * (Tw : ℤ) * ((q - 2 : ℕ) : ℤ) =
      (P' : ℤ) ^ 2 * (L : ℤ) * (Tw' : ℤ) := by
    rw [hP'_z, hTw'_z, hq2_z]; ring
  linarith

/-- **`R8.8`:** Unconditional Strict Sub-Poisson Law for EVERY Single Prime `q ≥ 5` and EVERY `L ≥ 1`:
    `Var(L; {q}) < q^2 * L * (q - 2)` (`Fano(L; {q}) < 1`, even for adjacent hit pairs)! -/
theorem single_prime_strict_sub_poisson_all_lengths
    {q step b₁ b₂ L : ℕ} (hb : b₁ ≤ b₂) (hL : 0 < L)
    (hq : Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    windowClippingVarianceInt q L (harmonicBothOpenInd {q} step b₁ b₂) <
      (q : ℤ) ^ 2 * (L : ℤ) * ((q - 2 : ℕ) : ℤ) := by
  have hQ1 : ∀ r ∈ ({q} : Finset ℕ), Nat.Prime r ∧ 5 ≤ r ∧ Nat.Coprime step r ∧ ¬ (r ∣ (b₂ - b₁)) := by
    intro r hr; rw [Finset.mem_singleton.mp hr]; exact hq
  have hparseval := (exact_pure_int_parseval_window_variance_decomposition {q} (L := L) hb hQ1).1
  have hpow : ({q} : Finset ℕ).powerset.erase ∅ = {{q}} := by
    ext D; simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_singleton,
      Finset.subset_singleton_iff]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · exact False.elim (hne rfl)
      · rfl
    · rintro rfl
      exact ⟨Finset.singleton_ne_empty q, Or.inr rfl⟩
  have hP1 : (∏ r ∈ ({q} : Finset ℕ), r) = q := Finset.prod_singleton _ _
  rw [hP1, hpow, Finset.sum_singleton] at hparseval
  have hw1 : modeComplementWeight {q} {q} = 1 := by
    unfold modeComplementWeight; rw [Finset.sdiff_self, Finset.prod_empty]
  rw [hw1, one_pow, one_mul] at hparseval
  have hub := (single_prime_parseval_mode_energy_universal_bound {q} (L := L) hb hQ1).1 q
    (Finset.mem_singleton_self q)
  dsimp only at hub
  rw [hP1, Finset.sdiff_self, Finset.prod_empty, one_mul] at hub
  have hvar_le_4 : windowClippingVarianceInt q L (harmonicBothOpenInd {q} step b₁ b₂) ≤
      4 * (q : ℤ) * ((L % q : ℕ) : ℤ) * ((q : ℤ) - ((L % q : ℕ) : ℤ)) := by
    rw [hparseval, hub.1]; exact hub.2.1
  have hvar_le_q3 : windowClippingVarianceInt q L (harmonicBothOpenInd {q} step b₁ b₂) ≤ (q : ℤ) ^ 3 :=
    le_trans hvar_le_4 hub.2.2
  have hq5_z : (5 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq.2.1
  have hq2_z : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := Nat.cast_sub (by linarith [hq.2.1])
  rcases le_or_gt q L with hqL | hLq
  · have hqL_z : (q : ℤ) ≤ (L : ℤ) := by exact_mod_cast hqL
    have hq2_pos : (0 : ℤ) < (q : ℤ) ^ 2 := by positivity
    have h1 : (q : ℤ) ^ 3 ≤ (q : ℤ) ^ 2 * (L : ℤ) := by nlinarith
    have h2 : (q : ℤ) ^ 2 * (L : ℤ) < (q : ℤ) ^ 2 * (L : ℤ) * ((q : ℤ) - 2) := by
      have hq2L_pos : (0 : ℤ) < (q : ℤ) ^ 2 * (L : ℤ) := by nlinarith
      nlinarith
    rw [hq2_z]; linarith
  · have hmod : L % q = L := Nat.mod_eq_of_lt hLq
    rw [hmod] at hvar_le_4
    have hL_pos_z : (1 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL
    have hLq_z : (L : ℤ) < (q : ℤ) := by exact_mod_cast hLq
    by_cases hq7 : 7 ≤ q
    · have hq7_z : (7 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq7
      have h1 : 4 * (q : ℤ) * (L : ℤ) * ((q : ℤ) - (L : ℤ)) < 4 * (q : ℤ) ^ 2 * (L : ℤ) := by
        have hqL_pos : (0 : ℤ) < (q : ℤ) * (L : ℤ) := by nlinarith
        nlinarith
      have h2 : 4 * (q : ℤ) ^ 2 * (L : ℤ) < (q : ℤ) ^ 2 * (L : ℤ) * ((q : ℤ) - 2) := by
        have hq2L_pos : (0 : ℤ) < (q : ℤ) ^ 2 * (L : ℤ) := by positivity
        nlinarith
      rw [hq2_z]; linarith
    · -- Since q is prime and 5 ≤ q < 7, q = 5!
      have hq_eq5 : q = 5 := by
        have hlt7 : q < 7 := Nat.lt_of_not_ge hq7
        have hne6 : q ≠ 6 := by
          intro h6; subst h6
          have h2 : 2 ∣ 6 := by norm_num
          rcases hq.1.eq_one_or_self_of_dvd 2 h2 with h | h <;> norm_num at h
        have h56 : q = 5 ∨ q = 6 := by
          rcases eq_or_lt_of_le hq.2.1 with h5 | hgt5
          · exact Or.inl h5.symm
          · exact Or.inr (by linarith)
        exact h56.resolve_right hne6
      subst hq_eq5
      by_cases hL1 : L = 1
      · subst hL1
        have hcrit := (closed_form_harmonic_window_survival_and_zero_desert_criterion {5} (L := 1) hb hQ1).2.2.1
        simp only [Finset.prod_singleton, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero] at hcrit
        rw [hcrit]; norm_num
      · have hL2 : (2 : ℤ) ≤ (L : ℤ) := by
          have : 2 ≤ L := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hL) with h | h
            · exact False.elim (hL1 h.symm)
            · exact h
          exact_mod_cast this
        rw [hq2_z]; norm_num at *; nlinarith

end

#print axioms sum_sq_window_int_eq_autocorr_sum
#print axioms centeredWaveAutocorr_exact_values
#print axioms crt_mode_lag_sum_factorization
#print axioms mode_energy_crt_factorization
#print axioms single_prime_parseval_mode_energy_universal_bound
#print axioms closed_form_crt_cross_rail_autocorrelations
#print axioms sliding_window_cross_product_autocorr_identity
#print axioms window_bilateral_covariance_exact_period_sum_and_zero_drift
#print axioms window_bilateral_cov_population_bridge_and_single_rail_bound
#print axioms single_rail_bisected_sub_poisson_convex_inheritance
#print axioms one_prime_variance_step_recurrence_and_zero_mean_kernel
#print axioms single_prime_strict_sub_poisson_all_lengths

end ExactFlickerTheorem.TwinPrimes.Research.Gate3CrossRailCorrelationAndResonantBounds
