module

public import TwinPrimes.Research.Gate4JacobsthalCharacterConservation

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Gate3InterChannelAndHigherMomentsPrelims

open ExactFlickerTheorem.TwinPrimes.Research.PolignacFirstOwnerAndPhaseEnergy
open ExactFlickerTheorem.TwinPrimes.Research.HarmonicAntiSyncFourSpeciesCRT
open ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionAndWindowVariance
open ExactFlickerTheorem.TwinPrimes.Research.Gate23FubiniCancellationAndSubPoissonBounds
open ExactFlickerTheorem.TwinPrimes.Research.HarmonicParsevalAndSubPoissonInheritance
open ExactFlickerTheorem.TwinPrimes.Research.Gate3ModeEnergyAndCRTAutocorr
open ExactFlickerTheorem.TwinPrimes.Research.Gate3CrossRailCovAndOnePrimeStep
open ExactFlickerTheorem.TwinPrimes.Research.Gate3HalfResonantAndFejerBounds
open ExactFlickerTheorem.TwinPrimes.Research.Gate3SelbergMirrorDriftAndSuperLength
open ExactFlickerTheorem.TwinPrimes.Research.Gate3SlackAndGate4Korial3SiegelParity
open ExactFlickerTheorem.TwinPrimes.Research.Gate3FTDMChannelBankSelection
open ExactFlickerTheorem.TwinPrimes.Research.Gate4JacobsthalCharacterConservation

@[expose] public section

attribute [local instance 10] Classical.propDecidable

-- ============================================================================
-- SECTION 1 (GATE 3): FTDM INTER-CHANNEL COVARIANCE, SLACK BOOST & MODE SPLIT
-- ============================================================================

/-- Exact off-diagonal inter-channel covariance sum over a full period `P_sel * P_rem`
    for a channel bank `S_ch` with inverse `v` (`(P_sel * v) % P_rem = 1 % P_rem`). -/
def ftdmInterChannelCovInt (P_sel P_rem Tw_rem m v : ℕ) (S_ch : Finset ℕ) (f_ch : ℕ → ℕ) : ℤ :=
  ∑ a ∈ Finset.range (P_sel * P_rem),
    ∑ r₁ ∈ S_ch, ∑ r₂ ∈ S_ch.erase r₁,
      ((P_rem : ℤ) * (slidingWindowCount P_rem m f_ch (((a + (r₁ + P_sel - a % P_sel) % P_sel) * v) % P_rem) : ℤ) -
        (m : ℤ) * (Tw_rem : ℤ)) *
      ((P_rem : ℤ) * (slidingWindowCount P_rem m f_ch (((a + (r₂ + P_sel - a % P_sel) % P_sel) * v) % P_rem) : ℤ) -
        (m : ℤ) * (Tw_rem : ℤ))

/-- Pure-`ℤ` `k`-th central moment of the sliding window of length `L` over period `P`
    (for `k = 2`, literally `windowClippingVarianceInt P L f`). -/
def windowCentralMomentInt (P L k : ℕ) (f : ℕ → ℕ) : ℤ :=
  ∑ a ∈ Finset.range P,
    ((P : ℤ) * (slidingWindowCount P L f a : ℤ) - (L : ℤ) * (periodicTotal P f : ℤ)) ^ k

/-- Helper: pure-`ℤ` square-of-sum decomposition `(∑_{r ∈ S} z r)^2 = ∑_{r ∈ S} (z r)^2 + ∑_{r₁ ∈ S} ∑_{r₂ ∈ S.erase r₁} z r₁ * z r₂`. -/
private theorem finset_sq_sum_eq_diag_add_offdiag {α : Type*} [DecidableEq α] (S : Finset α) (z : α → ℤ) :
    (∑ r ∈ S, z r) ^ 2 =
      (∑ r ∈ S, (z r) ^ 2) + ∑ r₁ ∈ S, ∑ r₂ ∈ S.erase r₁, z r₁ * z r₂ := by
  rw [sq, Finset.sum_mul]
  have hrow : ∀ r₁ ∈ S, z r₁ * (∑ r₂ ∈ S, z r₂) =
      (z r₁) ^ 2 + ∑ r₂ ∈ S.erase r₁, z r₁ * z r₂ := by
    intro r₁ hr₁
    rw [Finset.mul_sum, ← Finset.add_sum_erase S (fun r₂ => z r₁ * z r₂) hr₁, sq]
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]

/-- Helper: per-channel period sum over `Finset.range (P_sel * P_rem)` equals `P_sel` times the `P_rem` period sum. -/
private theorem sum_range_mul_channel_shift_int
    {P_sel P_rem v : ℕ} (hPsel : 0 < P_sel) (hPrem : 0 < P_rem)
    (hv : (P_sel * v) % P_rem = 1 % P_rem) (r : ℕ) (g : ℕ → ℤ) :
    (∑ a ∈ Finset.range (P_sel * P_rem),
      g (((a + (r + P_sel - a % P_sel) % P_sel) * v) % P_rem)) =
      (P_sel : ℤ) * (∑ u ∈ Finset.range P_rem, g u) := by
  -- Biject `a ∈ range (P_sel * P_rem)` with `(r_a, q_a) ∈ range P_sel ×ˢ range P_rem` via `a = q_a * P_sel + r_a`
  have hprod : (∑ a ∈ Finset.range (P_sel * P_rem),
      g (((a + (r + P_sel - a % P_sel) % P_sel) * v) % P_rem)) =
      ∑ ra ∈ Finset.range P_sel, ∑ qa ∈ Finset.range P_rem,
        g ((((qa * P_sel + ra) + (r + P_sel - (qa * P_sel + ra) % P_sel) % P_sel) * v) % P_rem) := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => p.2 * P_sel + p.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨ra, qa⟩ hp
      obtain ⟨hra, hqa⟩ := Finset.mem_product.mp hp
      have hra_lt : ra < P_sel := Finset.mem_range.mp hra
      have hqa_lt : qa < P_rem := Finset.mem_range.mp hqa
      have h1 : (qa + 1) * P_sel ≤ P_rem * P_sel := Nat.mul_le_mul_right P_sel (Nat.succ_le_of_lt hqa_lt)
      exact Finset.mem_range.mpr (by nlinarith)
    · rintro ⟨ra1, qa1⟩ hp1 ⟨ra2, qa2⟩ hp2 heq
      dsimp only at heq
      have hra1 : ra1 < P_sel := Finset.mem_range.mp (Finset.mem_product.mp hp1).1
      have hra2 : ra2 < P_sel := Finset.mem_range.mp (Finset.mem_product.mp hp2).1
      have hq : qa1 = qa2 := by
        have h1 := congrArg (· / P_sel) heq
        rw [mul_comm qa1 P_sel, mul_comm qa2 P_sel,
          Nat.mul_add_div hPsel, Nat.mul_add_div hPsel,
          Nat.div_eq_of_lt hra1, Nat.div_eq_of_lt hra2, add_zero, add_zero] at h1
        exact h1
      subst hq
      exact Prod.ext (by linarith) rfl
    · intro a ha
      have ha_lt : a < P_sel * P_rem := Finset.mem_range.mp ha
      refine ⟨(a % P_sel, a / P_sel),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hPsel),
          Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hPsel).mpr (by rwa [mul_comm]))⟩, ?_⟩
      dsimp only
      rw [mul_comm (a / P_sel) P_sel]
      exact Nat.div_add_mod a P_sel
  rw [hprod]
  have hinner : ∀ ra ∈ Finset.range P_sel,
      (∑ qa ∈ Finset.range P_rem,
        g ((((qa * P_sel + ra) + (r + P_sel - (qa * P_sel + ra) % P_sel) % P_sel) * v) % P_rem)) =
      ∑ u ∈ Finset.range P_rem, g u := by
    intro ra hra
    have hra_lt : ra < P_sel := Finset.mem_range.mp hra
    set c := ra + (r + P_sel - ra) % P_sel
    have hstep : ∀ qa : ℕ,
        (((qa * P_sel + ra) + (r + P_sel - (qa * P_sel + ra) % P_sel) % P_sel) * v) % P_rem =
        (qa + c * v) % P_rem := by
      intro qa
      have hmod_ra : (qa * P_sel + ra) % P_sel = ra := by
        rw [mul_comm qa P_sel, Nat.mul_add_mod, Nat.mod_eq_of_lt hra_lt]
      rw [hmod_ra]
      have hrew : (qa * P_sel + ra + (r + P_sel - ra) % P_sel) * v =
          (P_sel * v) * qa + c * v := by dsimp only [c]; ring
      rw [hrew, Nat.add_mod, Nat.mul_mod (P_sel * v) qa P_rem, hv, ← Nat.mul_mod, one_mul, ← Nat.add_mod]
    rw [Finset.sum_congr rfl fun qa _ => by rw [hstep qa]]
    exact sum_range_cyclic_shift_int hPrem (c * v) g
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **`R12.1`:** Exact FTDM Inter-Channel Covariance Variance & Sub-Poisson Slack Boost Theorem:
    For ANY disjoint prime sets `Q_sel, Q_rem` (`q ≥ 5`, `Coprime step q`, `¬ q ∣ (b₂ - b₁)`),
    ANY `m : ℕ`, and ANY modular inverse `v` (`(P_sel * v) % P_rem = 1 % P_rem`), setting
    `S_live = liveFTDMChannels Q_sel step b₁ b₂`, `L = m * P_sel`:
    1. **Exact Per-Channel Full-Period Variance Invariance:**
       for EVERY channel `r`, `∑_{a < P} Z_r(a)^2 = P_sel * Var_int(m; Q_rem)`;
    2. **Exact Inter-Channel Variance Identity:**
       `Var_int(m * P_sel; Q) = P_sel^3 * Tw_sel * Var_int(m; Q_rem) + P_sel^2 * InterChannelCov`;
    3. **Exact Sub-Poisson Slack Boost Identity:**
       `Slack(m * P_sel; Q) = P_sel^3 * Tw_sel * Slack(m; Q_rem) - P_sel^2 * InterChannelCov`;
    4. **Destructive-Interference Inheritance:**
       `0 ≤ Slack(m; Q_rem) ∧ InterChannelCov ≤ 0 → 0 ≤ Slack(m * P_sel; Q)`! -/
theorem ftdm_inter_channel_covariance_variance_and_slack_boost
    (Q_sel Q_rem : Finset ℕ) {step b₁ b₂ m v : ℕ}
    (hdisj : Disjoint Q_sel Q_rem) (hb : b₁ ≤ b₂)
    (hQsel : ∀ q ∈ Q_sel, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)))
    (hQrem : ∀ q ∈ Q_rem, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)))
    (hv : ((∏ q ∈ Q_sel, q) * v) % (∏ q ∈ Q_rem, q) = 1 % (∏ q ∈ Q_rem, q)) :
    let P_sel := ∏ q ∈ Q_sel, q
    let Tw_sel := ∏ q ∈ Q_sel, (q - 2)
    let P_rem := ∏ q ∈ Q_rem, q
    let Tw_rem := ∏ q ∈ Q_rem, (q - 2)
    let Q := Q_sel ∪ Q_rem
    let P := ∏ q ∈ Q, q
    let Tw := ∏ q ∈ Q, (q - 2)
    let f_all := harmonicBothOpenInd Q step b₁ b₂
    let f_ch := harmonicBothOpenInd Q_rem (step * P_sel) b₁ b₂
    let S_live := liveFTDMChannels Q_sel step b₁ b₂
    let I_cov := ftdmInterChannelCovInt P_sel P_rem Tw_rem m v S_live f_ch
    (∀ r : ℕ,
      (∑ a ∈ Finset.range P,
        ((P_rem : ℤ) * (slidingWindowCount P_rem m f_ch (((a + (r + P_sel - a % P_sel) % P_sel) * v) % P_rem) : ℤ) -
          (m : ℤ) * (Tw_rem : ℤ)) ^ 2) =
        (P_sel : ℤ) * windowClippingVarianceInt P_rem m f_ch) ∧
    windowClippingVarianceInt P (m * P_sel) f_all =
      (P_sel : ℤ) ^ 3 * (Tw_sel : ℤ) * windowClippingVarianceInt P_rem m f_ch +
      (P_sel : ℤ) ^ 2 * I_cov ∧
    subPoissonSlackInt P (m * P_sel) Tw f_all =
      (P_sel : ℤ) ^ 3 * (Tw_sel : ℤ) * subPoissonSlackInt P_rem m Tw_rem f_ch -
      (P_sel : ℤ) ^ 2 * I_cov ∧
    (0 ≤ subPoissonSlackInt P_rem m Tw_rem f_ch → I_cov ≤ 0 →
      0 ≤ subPoissonSlackInt P (m * P_sel) Tw f_all) := by
  dsimp only
  set P_sel := ∏ q ∈ Q_sel, q
  set Tw_sel := ∏ q ∈ Q_sel, (q - 2)
  set P_rem := ∏ q ∈ Q_rem, q
  set Tw_rem := ∏ q ∈ Q_rem, (q - 2)
  set Q := Q_sel ∪ Q_rem
  set P := ∏ q ∈ Q, q
  set Tw := ∏ q ∈ Q, (q - 2)
  set f_all := harmonicBothOpenInd Q step b₁ b₂
  set f_ch := harmonicBothOpenInd Q_rem (step * P_sel) b₁ b₂
  set S_live := liveFTDMChannels Q_sel step b₁ b₂
  set I_cov := ftdmInterChannelCovInt P_sel P_rem Tw_rem m v S_live f_ch
  have hPsel_pos : 0 < P_sel := Finset.prod_pos fun q hq => (hQsel q hq).1.pos
  have hPrem_pos : 0 < P_rem := Finset.prod_pos fun q hq => (hQrem q hq).1.pos
  have hP_eq : P = P_sel * P_rem := Finset.prod_union hdisj
  have hTw_eq : Tw = Tw_sel * Tw_rem := Finset.prod_union hdisj
  have hQ_all : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)) := by
    intro q hq
    rcases Finset.mem_union.mp hq with h1 | h2
    · exact hQsel q h1
    · exact hQrem q h2
  have hQrem_ch : ∀ q ∈ Q_rem,
      Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime (step * P_sel) q ∧ ¬ (q ∣ (b₂ - b₁)) := by
    intro q hq
    obtain ⟨hq_pr, hq5, hcop_sq, hgap_q⟩ := hQrem q hq
    have hcop_Psel_q : Nat.Coprime P_sel q := by
      refine Nat.Coprime.prod_left fun q1 hq1 => ?_
      have hne : q1 ≠ q := Finset.disjoint_left.mp hdisj hq1 ∘ (· ▸ hq)
      exact (Nat.coprime_primes (hQsel q1 hq1).1 hq_pr).mpr hne
    exact ⟨hq_pr, hq5, hcop_sq.mul_left hcop_Psel_q, hgap_q⟩
  have hSf_all : periodicTotal P f_all = Tw :=
    (closed_form_harmonic_window_survival_and_zero_desert_criterion Q (L := m * P_sel) hb hQ_all).1
  have hSf_rem : periodicTotal P_rem f_ch = Tw_rem :=
    (closed_form_harmonic_window_survival_and_zero_desert_criterion Q_rem (L := m) hb hQrem_ch).1
  -- Extract R11.3 decomposition & match inverse v with v₀ mod P_rem
  obtain ⟨hlive_card, v₀, hv₀, hdecomp₀, _⟩ :=
    ftdm_channel_bank_exact_decomposition_and_distinct_shifts Q_sel Q_rem (m := m) hdisj hb hQsel hQrem
  have hv_eq_mod : v % P_rem = v₀ % P_rem := by
    have h2 : ((P_sel * v₀) * v) % P_rem = ((P_sel * v) * v₀) % P_rem := by congr 1; ring
    rw [Nat.mul_mod (P_sel * v₀), hv₀, ← Nat.mul_mod, one_mul,
      Nat.mul_mod (P_sel * v), hv, ← Nat.mul_mod, one_mul] at h2
    exact h2
  have hdecomp : ∀ a : ℕ, slidingWindowCount P (m * P_sel) f_all a =
      ∑ r ∈ S_live, slidingWindowCount P_rem m f_ch (((a + (r + P_sel - a % P_sel) % P_sel) * v) % P_rem) := by
    intro a; rw [hdecomp₀ a]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1; rw [Nat.mul_mod _ v, hv_eq_mod, ← Nat.mul_mod]
  -- Part 1: Per-channel full-period variance invariance
  have hper_ch : ∀ r : ℕ,
      (∑ a ∈ Finset.range P,
        ((P_rem : ℤ) * (slidingWindowCount P_rem m f_ch (((a + (r + P_sel - a % P_sel) % P_sel) * v) % P_rem) : ℤ) -
          (m : ℤ) * (Tw_rem : ℤ)) ^ 2) =
        (P_sel : ℤ) * windowClippingVarianceInt P_rem m f_ch := by
    intro r
    rw [hP_eq]
    have hsum := sum_range_mul_channel_shift_int hPsel_pos hPrem_pos hv r
      (fun u => ((P_rem : ℤ) * (slidingWindowCount P_rem m f_ch u : ℤ) - (m : ℤ) * (Tw_rem : ℤ)) ^ 2)
    rw [hsum]
    unfold windowClippingVarianceInt; rw [hSf_rem]
  -- Part 2: Exact Inter-Channel Variance Identity
  have hvar : windowClippingVarianceInt P (m * P_sel) f_all =
      (P_sel : ℤ) ^ 3 * (Tw_sel : ℤ) * windowClippingVarianceInt P_rem m f_ch +
      (P_sel : ℤ) ^ 2 * I_cov := by
    set Z : ℕ → ℕ → ℤ := fun a r =>
      (P_rem : ℤ) * (slidingWindowCount P_rem m f_ch (((a + (r + P_sel - a % P_sel) % P_sel) * v) % P_rem) : ℤ) -
        (m : ℤ) * (Tw_rem : ℤ)
    have hP_z : (P : ℤ) = (P_sel : ℤ) * (P_rem : ℤ) := by exact_mod_cast hP_eq
    have hTw_z : (Tw : ℤ) = (Tw_sel : ℤ) * (Tw_rem : ℤ) := by exact_mod_cast hTw_eq
    have hcard_z : (S_live.card : ℤ) = (Tw_sel : ℤ) := by exact_mod_cast hlive_card
    have hlin : ∀ a : ℕ, (P : ℤ) * (slidingWindowCount P (m * P_sel) f_all a : ℤ) -
        ((m * P_sel : ℕ) : ℤ) * (Tw : ℤ) = (P_sel : ℤ) * (∑ r ∈ S_live, Z a r) := by
      intro a
      rw [hdecomp a, Nat.cast_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, hcard_z, hP_z, hTw_z, Nat.cast_mul]
      ring
    conv_lhs => unfold windowClippingVarianceInt; rw [hSf_all]
    have hsq_a : ∀ a ∈ Finset.range P,
        ((P : ℤ) * (slidingWindowCount P (m * P_sel) f_all a : ℤ) - ((m * P_sel : ℕ) : ℤ) * (Tw : ℤ)) ^ 2 =
        (P_sel : ℤ) ^ 2 * ((∑ r ∈ S_live, (Z a r) ^ 2) + ∑ r₁ ∈ S_live, ∑ r₂ ∈ S_live.erase r₁, Z a r₁ * Z a r₂) := by
      intro a _
      rw [hlin a, mul_pow, finset_sq_sum_eq_diag_add_offdiag S_live (Z a)]
    rw [Finset.sum_congr rfl hsq_a, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm]
    have hdiag : (∑ r ∈ S_live, ∑ a ∈ Finset.range P, (Z a r) ^ 2) =
        (Tw_sel : ℤ) * ((P_sel : ℤ) * windowClippingVarianceInt P_rem m f_ch) := by
      rw [Finset.sum_congr rfl fun r _ => hper_ch r, Finset.sum_const, nsmul_eq_mul, hcard_z]
    have hoff : (∑ a ∈ Finset.range P, ∑ r₁ ∈ S_live, ∑ r₂ ∈ S_live.erase r₁, Z a r₁ * Z a r₂) = I_cov := by
      unfold I_cov ftdmInterChannelCovInt; rw [hP_eq]
    rw [hdiag, hoff]; ring
  -- Part 3: Exact Sub-Poisson Slack Boost Identity
  have hslack : subPoissonSlackInt P (m * P_sel) Tw f_all =
      (P_sel : ℤ) ^ 3 * (Tw_sel : ℤ) * subPoissonSlackInt P_rem m Tw_rem f_ch -
      (P_sel : ℤ) ^ 2 * I_cov := by
    have hP_z : (P : ℤ) = (P_sel : ℤ) * (P_rem : ℤ) := by exact_mod_cast hP_eq
    have hTw_z : (Tw : ℤ) = (Tw_sel : ℤ) * (Tw_rem : ℤ) := by exact_mod_cast hTw_eq
    unfold subPoissonSlackInt
    rw [hvar, hP_z, hTw_z, Nat.cast_mul]; ring
  refine ⟨hper_ch, hvar, hslack, fun hsp hneg => ?_⟩
  rw [hslack]
  have h1 : (0 : ℤ) ≤ (P_sel : ℤ) ^ 3 * (Tw_sel : ℤ) * subPoissonSlackInt P_rem m Tw_rem f_ch :=
    mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) (Nat.cast_nonneg _)) hsp
  have h2 : (0 : ℤ) ≤ -((P_sel : ℤ) ^ 2 * I_cov) := by
    have : (P_sel : ℤ) ^ 2 * I_cov ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg
    linarith
  linarith

/-- **`R12.2`:** Exact Frame-Locked Parseval Pure-`Q_rem` vs. Mixed-Mode Energy Split:
    For ANY disjoint `Q_sel, Q_rem` and frame-locked window length `L = m * P_sel`:
    every nonempty pure-`Q_sel` mode vanishes (`R11.2`), splitting `Var_int(m * P_sel; Q)` EXACTLY into:
    `Var_int(m * P_sel; Q) = P_sel * Tw_sel^2 * Var_int(m * P_sel; Q_rem) + MixedModeEnergy`,
    with `0 ≤ MixedModeEnergy` (so `P_sel * Tw_sel^2 * Var_int(m * P_sel; Q_rem) ≤ Var_int(m * P_sel; Q)`)! -/
theorem ftdm_frame_locked_parseval_pure_and_mixed_mode_split
    (Q_sel Q_rem : Finset ℕ) {step b₁ b₂ m : ℕ}
    (hdisj : Disjoint Q_sel Q_rem) (hb : b₁ ≤ b₂)
    (hQsel : ∀ q ∈ Q_sel, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)))
    (hQrem : ∀ q ∈ Q_rem, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    let P_sel := ∏ q ∈ Q_sel, q
    let Tw_sel := ∏ q ∈ Q_sel, (q - 2)
    let P_rem := ∏ q ∈ Q_rem, q
    let Q := Q_sel ∪ Q_rem
    let P := ∏ q ∈ Q, q
    let L := m * P_sel
    let f_all := harmonicBothOpenInd Q step b₁ b₂
    let f_rem := harmonicBothOpenInd Q_rem step b₁ b₂
    let M_mixed := (Q.powerset.erase ∅).filter (fun D => (D ∩ Q_sel).Nonempty ∧ (D ∩ Q_rem).Nonempty)
    let E_mixed : ℤ := ∑ D ∈ M_mixed,
      (modeComplementWeight Q D) ^ 2 * (∑ a ∈ Finset.range P, (modeWindowSum P L step b₁ b₂ D a) ^ 2)
    windowClippingVarianceInt P L f_all =
      (P_sel : ℤ) * (Tw_sel : ℤ) ^ 2 * windowClippingVarianceInt P_rem L f_rem + E_mixed ∧
    0 ≤ E_mixed ∧
    (P_sel : ℤ) * (Tw_sel : ℤ) ^ 2 * windowClippingVarianceInt P_rem L f_rem ≤
      windowClippingVarianceInt P L f_all := by
  dsimp only
  set P_sel := ∏ q ∈ Q_sel, q
  set Tw_sel := ∏ q ∈ Q_sel, (q - 2)
  set P_rem := ∏ q ∈ Q_rem, q
  set Q := Q_sel ∪ Q_rem
  set P := ∏ q ∈ Q, q
  set L := m * P_sel
  set f_all := harmonicBothOpenInd Q step b₁ b₂
  set f_rem := harmonicBothOpenInd Q_rem step b₁ b₂
  set M_all := Q.powerset.erase ∅
  set M_sel := Q_sel.powerset.erase ∅
  set M_rem := Q_rem.powerset.erase ∅
  set M_mixed := M_all.filter (fun D => (D ∩ Q_sel).Nonempty ∧ (D ∩ Q_rem).Nonempty)
  set term : Finset ℕ → ℤ := fun D =>
    (modeComplementWeight Q D) ^ 2 * (∑ a ∈ Finset.range P, (modeWindowSum P L step b₁ b₂ D a) ^ 2)
  have hQ_all : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)) := by
    intro q hq
    rcases Finset.mem_union.mp hq with h1 | h2
    · exact hQsel q h1
    · exact hQrem q h2
  -- Partition M_all = M_sel ⊔ M_rem ⊔ M_mixed!
  have hdisj_sr : Disjoint M_sel M_rem := by
    refine Finset.disjoint_left.mpr fun D h1 h2 => ?_
    have hD_ne : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase h1)
    obtain ⟨q, hq⟩ := hD_ne
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_powerset.mp (Finset.mem_of_mem_erase h1) hq)
      (Finset.mem_powerset.mp (Finset.mem_of_mem_erase h2) hq)
  have hdisj_srm : Disjoint (M_sel ∪ M_rem) M_mixed := by
    refine Finset.disjoint_left.mpr fun D hsr hm => ?_
    obtain ⟨_, hms, hmr⟩ := Finset.mem_filter.mp hm
    rcases Finset.mem_union.mp hsr with hs | hr
    · obtain ⟨q, hq⟩ := hmr
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hs) (Finset.mem_inter.mp hq).1)
        (Finset.mem_inter.mp hq).2
    · obtain ⟨q, hq⟩ := hms
      exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hq).2
        (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hr) (Finset.mem_inter.mp hq).1)
  have hunion_all : (M_sel ∪ M_rem) ∪ M_mixed = M_all := by
    ext D
    simp only [Finset.mem_union, M_mixed, M_sel, M_rem, M_all, Finset.mem_filter,
      Finset.mem_erase, Finset.mem_powerset]
    constructor
    · rintro ((⟨hne, hsub⟩ | ⟨hne, hsub⟩) | ⟨⟨hne, hsub⟩, _⟩)
      · exact ⟨hne, Finset.Subset.trans hsub Finset.subset_union_left⟩
      · exact ⟨hne, Finset.Subset.trans hsub Finset.subset_union_right⟩
      · exact ⟨hne, hsub⟩
    · rintro ⟨hne, hsub⟩
      by_cases hs : (D ∩ Q_sel).Nonempty
      · by_cases hr : (D ∩ Q_rem).Nonempty
        · exact Or.inr ⟨⟨hne, hsub⟩, hs, hr⟩
        · left; left; refine ⟨hne, fun q hq => ?_⟩
          rcases Finset.mem_union.mp (hsub hq) with h1 | h2
          · exact h1
          · exact False.elim (hr ⟨q, Finset.mem_inter.mpr ⟨hq, h2⟩⟩)
      · left; right; refine ⟨hne, fun q hq => ?_⟩
        rcases Finset.mem_union.mp (hsub hq) with h1 | h2
        · exact False.elim (hs ⟨q, Finset.mem_inter.mpr ⟨hq, h1⟩⟩)
        · exact h2
  -- Pure-Q_sel sum vanishes identically by R11.2!
  have hsel_zero : (∑ D ∈ M_sel, term D) = 0 := by
    refine Finset.sum_eq_zero fun D hD => ?_
    have hD_ne : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hD)
    have hD_sub : D ⊆ Q_sel := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hD)
    have hvan := (ftdm_multiStrand_parseval_and_frame_lock_mode_vanishing Q (L := L) hb hQ_all).2.2
      Q_sel D Finset.subset_union_left hD_sub hD_ne (dvd_mul_left P_sel m)
    dsimp only [term]
    have h0 : (∑ a ∈ Finset.range P, (modeWindowSum P L step b₁ b₂ D a) ^ 2) = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [hvan a]; ring
    rw [h0, mul_zero]
  -- Pure-Q_rem sum equals P_sel * Tw_sel^2 * Var_int(P_rem, L, f_rem) by R8.1c + R7.2!
  have hrem_eq : (∑ D ∈ M_rem, term D) =
      (P_sel : ℤ) * (Tw_sel : ℤ) ^ 2 * windowClippingVarianceInt P_rem L f_rem := by
    rw [(exact_pure_int_parseval_window_variance_decomposition Q_rem (L := L) hb hQrem).1,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun D hD => ?_
    have hD_rem : D ⊆ Q_rem := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hD)
    have hD_Q : D ⊆ Q := Finset.Subset.trans hD_rem Finset.subset_union_right
    have hsdiff_eq : Q \ D = Q_sel ∪ (Q_rem \ D) := by
      ext q; simp only [Q, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hnd⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h2, hnd⟩
      · rintro (h1 | ⟨h2, hnd⟩)
        · exact ⟨Or.inl h1, fun hd => Finset.disjoint_left.mp hdisj h1 (hD_rem hd)⟩
        · exact ⟨Or.inr h2, hnd⟩
    have hdisj_sd : Disjoint Q_sel (Q_rem \ D) :=
      Finset.disjoint_left.mpr fun q h1 h2 => Finset.disjoint_left.mp hdisj h1 (Finset.mem_sdiff.mp h2).1
    have hwt : modeComplementWeight Q D = (Tw_sel : ℤ) * modeComplementWeight Q_rem D := by
      unfold modeComplementWeight
      rw [hsdiff_eq, Finset.prod_union hdisj_sd]
      congr 1; exact (Nat.cast_prod _ _).symm
    have henergy_Q := mode_energy_crt_factorization Q D (L := L) hb hQ_all hD_Q
    have henergy_rem := mode_energy_crt_factorization Q_rem D (L := L) hb hQrem hD_rem
    have hprod_sd : (∏ q ∈ (Q \ D), (q : ℤ)) = (P_sel : ℤ) * (∏ q ∈ (Q_rem \ D), (q : ℤ)) := by
      rw [hsdiff_eq, Finset.prod_union hdisj_sd]
      congr 1; exact (Nat.cast_prod _ _).symm
    have henergy_rel : (∑ a ∈ Finset.range P, (modeWindowSum P L step b₁ b₂ D a) ^ 2) =
        (P_sel : ℤ) * (∑ a ∈ Finset.range P_rem, (modeWindowSum P_rem L step b₁ b₂ D a) ^ 2) := by
      rw [henergy_Q, henergy_rem, hprod_sd]; ring
    dsimp only [term]
    rw [hwt, henergy_rel]; ring
  have hsplit : windowClippingVarianceInt P L f_all =
      (P_sel : ℤ) * (Tw_sel : ℤ) ^ 2 * windowClippingVarianceInt P_rem L f_rem +
      ∑ D ∈ M_mixed, term D := by
    rw [(exact_pure_int_parseval_window_variance_decomposition Q (L := L) hb hQ_all).1]
    change (∑ D ∈ M_all, term D) = _
    rw [← hunion_all, Finset.sum_union hdisj_srm, Finset.sum_union hdisj_sr, hsel_zero, zero_add, hrem_eq]
  have hmixed_nn : 0 ≤ ∑ D ∈ M_mixed, term D :=
    Finset.sum_nonneg fun D _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact ⟨hsplit, hmixed_nn, by linarith⟩

-- ============================================================================
-- SECTION 2 (GATE 3): 2^t-TH CENTRAL MOMENTS & HIGHER-MOMENT ORIGIN TRANSFER
-- ============================================================================

/-- Pure-`ℤ` finite Cauchy–Schwarz `(∑ g)^2 ≤ |S| * ∑ g^2` (self-contained helper). -/
private theorem finset_sq_sum_le_card_mul_sum_sq' {α : Type*} (S : Finset α) (g : α → ℤ) :
    (∑ x ∈ S, g x) ^ 2 ≤ (S.card : ℤ) * ∑ x ∈ S, (g x) ^ 2 := by
  have hnn : (0 : ℤ) ≤ ∑ x ∈ S, ∑ y ∈ S, (g x - g y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexp : (∑ x ∈ S, ∑ y ∈ S, (g x - g y) ^ 2) =
      2 * ((S.card : ℤ) * ∑ x ∈ S, (g x) ^ 2) - 2 * (∑ x ∈ S, g x) ^ 2 := by
    have hinner : ∀ x ∈ S, (∑ y ∈ S, (g x - g y) ^ 2) =
        (S.card : ℤ) * (g x) ^ 2 - 2 * g x * (∑ y ∈ S, g y) + ∑ y ∈ S, (g y) ^ 2 := by
      intro x _
      have hterm : ∀ y ∈ S, (g x - g y) ^ 2 = (g x) ^ 2 - 2 * g x * g y + (g y) ^ 2 :=
        fun y _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul]
      have hmul : (∑ y ∈ S, 2 * g x * g y) = 2 * g x * ∑ y ∈ S, g y := by rw [Finset.mul_sum]
      rw [hmul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : (∑ x ∈ S, 2 * g x * ∑ y ∈ S, g y) = 2 * (∑ x ∈ S, g x) ^ 2 := by
      have hrew : ∀ x ∈ S, 2 * g x * ∑ y ∈ S, g y = g x * (2 * ∑ y ∈ S, g y) := fun x _ => by ring
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul]; ring
    rw [hmid]; ring
  linarith

private theorem pow_two_pow_nonneg (x : ℤ) {t : ℕ} (ht : 1 ≤ t) :
    0 ≤ x ^ (2 ^ t) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  rw [pow_succ, pow_mul]
  exact sq_nonneg _

/-- **`R12.3`:** Pure-`ℤ` `2^t`-th Power-Mean Inequality & Higher-Moment Markov Zero-Desert Bound:
    1. For ANY finite set `S`, `g : α → ℤ`, and `t ≥ 1` (`p = 2, 4, 8, 16, ...`):
       `(∑ x ∈ S, g x) ^ (2 ^ t) ≤ (S.card : ℤ) ^ (2 ^ t - 1) * ∑ x ∈ S, (g x) ^ (2 ^ t)`;
    2. For ANY `P, L : ℕ`, `f : ℕ → ℕ`, and `t ≥ 1`:
       `S_zero.card * (L * S_f) ^ (2 ^ t) ≤ windowCentralMomentInt P L (2 ^ t) f`
       and `windowCentralMomentInt P L (2 ^ t) f < (L * S_f) ^ (2 ^ t) → S_zero = ∅`! -/
theorem power_of_two_sum_ineq_and_higher_moment_zero_desert_bound
    {α : Type*} (S : Finset α) (g : α → ℤ) {t : ℕ} (ht : 1 ≤ t)
    (P L : ℕ) (f : ℕ → ℕ) :
    let S_zero := (Finset.range P).filter (fun a => slidingWindowCount P L f a = 0)
    (∑ x ∈ S, g x) ^ (2 ^ t) ≤ (S.card : ℤ) ^ (2 ^ t - 1) * ∑ x ∈ S, (g x) ^ (2 ^ t) ∧
    (S_zero.card : ℤ) * ((L : ℤ) * (periodicTotal P f : ℤ)) ^ (2 ^ t) ≤
      windowCentralMomentInt P L (2 ^ t) f ∧
    (windowCentralMomentInt P L (2 ^ t) f < ((L : ℤ) * (periodicTotal P f : ℤ)) ^ (2 ^ t) →
      S_zero = ∅) := by
  dsimp only
  set S_zero := (Finset.range P).filter (fun a => slidingWindowCount P L f a = 0)
  -- Part 1: Induction on k where t = k + 1!
  have hpm : (∑ x ∈ S, g x) ^ (2 ^ t) ≤ (S.card : ℤ) ^ (2 ^ t - 1) * ∑ x ∈ S, (g x) ^ (2 ^ t) := by
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
    clear ht
    induction k with
    | zero =>
      simpa using finset_sq_sum_le_card_mul_sum_sq' S g
    | succ m ih =>
      have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ 2 (by norm_num)
      have hnn_lhs : 0 ≤ (∑ x ∈ S, g x) ^ (2 ^ (m + 1)) := pow_two_pow_nonneg _ (Nat.succ_le_succ (Nat.zero_le m))
      have hsq1 : ((∑ x ∈ S, g x) ^ (2 ^ (m + 1))) ^ 2 ≤
          ((S.card : ℤ) ^ (2 ^ (m + 1) - 1) * ∑ x ∈ S, (g x) ^ (2 ^ (m + 1))) ^ 2 := by
        rw [sq, sq]; exact mul_self_le_mul_self hnn_lhs ih
      have hcs := finset_sq_sum_le_card_mul_sum_sq' S (fun x => (g x) ^ (2 ^ (m + 1)))
      have hpow_step : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) * 2 := pow_succ 2 (m + 1)
      have hsub_step : (2 ^ (m + 1) - 1) * 2 + 1 = 2 ^ (m + 1 + 1) - 1 := by
        have h1' := Nat.sub_add_cancel h1
        have h2 : 1 ≤ 2 ^ (m + 1 + 1) := Nat.one_le_pow _ 2 (by norm_num)
        have h2' := Nat.sub_add_cancel h2
        linarith
      calc (∑ x ∈ S, g x) ^ (2 ^ (m + 1 + 1))
          = ((∑ x ∈ S, g x) ^ (2 ^ (m + 1))) ^ 2 := by rw [hpow_step, pow_mul]
        _ ≤ ((S.card : ℤ) ^ (2 ^ (m + 1) - 1) * ∑ x ∈ S, (g x) ^ (2 ^ (m + 1))) ^ 2 := hsq1
        _ = (S.card : ℤ) ^ ((2 ^ (m + 1) - 1) * 2) * (∑ x ∈ S, (g x) ^ (2 ^ (m + 1))) ^ 2 := by
            rw [mul_pow, ← pow_mul]
        _ ≤ (S.card : ℤ) ^ ((2 ^ (m + 1) - 1) * 2) *
              ((S.card : ℤ) * ∑ x ∈ S, ((g x) ^ (2 ^ (m + 1))) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (pow_nonneg (Nat.cast_nonneg _) _)
        _ = (S.card : ℤ) ^ ((2 ^ (m + 1) - 1) * 2 + 1) *
              ∑ x ∈ S, (g x) ^ (2 ^ (m + 1 + 1)) := by
            rw [← mul_assoc, ← pow_succ]
            congr 1
            refine Finset.sum_congr rfl fun x _ => by rw [← pow_mul, ← hpow_step]
        _ = (S.card : ℤ) ^ (2 ^ (m + 1 + 1) - 1) * ∑ x ∈ S, (g x) ^ (2 ^ (m + 1 + 1)) := by
            rw [hsub_step]
  -- Part 2: Markov 2^t-th moment bound on S_zero
  have hmarkov : (S_zero.card : ℤ) * ((L : ℤ) * (periodicTotal P f : ℤ)) ^ (2 ^ t) ≤
      windowCentralMomentInt P L (2 ^ t) f := by
    have heven : ∀ z : ℤ, (-z) ^ (2 ^ t) = z ^ (2 ^ t) := by
      intro z
      obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
      rw [pow_succ', pow_mul, pow_mul, neg_sq]
    have hzero_sum : (∑ a ∈ S_zero,
        ((P : ℤ) * (slidingWindowCount P L f a : ℤ) - (L : ℤ) * (periodicTotal P f : ℤ)) ^ (2 ^ t)) =
        (S_zero.card : ℤ) * ((L : ℤ) * (periodicTotal P f : ℤ)) ^ (2 ^ t) := by
      have hconst : ∀ a ∈ S_zero,
          ((P : ℤ) * (slidingWindowCount P L f a : ℤ) - (L : ℤ) * (periodicTotal P f : ℤ)) ^ (2 ^ t) =
          ((L : ℤ) * (periodicTotal P f : ℤ)) ^ (2 ^ t) := by
        intro a ha
        have h0 : slidingWindowCount P L f a = 0 := (Finset.mem_filter.mp ha).2
        rw [h0, Nat.cast_zero, mul_zero, zero_sub, heven]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rw [← hzero_sum]
    unfold windowCentralMomentInt
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun a _ _ => pow_two_pow_nonneg _ ht
  refine ⟨hpm, hmarkov, fun hlt => ?_⟩
  by_contra hne
  have hpos : 1 ≤ S_zero.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  have hpos_z : (1 : ℤ) ≤ (S_zero.card : ℤ) := by exact_mod_cast hpos
  have hnn_rhs : (0 : ℤ) ≤ ((L : ℤ) * (periodicTotal P f : ℤ)) ^ (2 ^ t) := pow_two_pow_nonneg _ ht
  have h1 : ((L : ℤ) * (periodicTotal P f : ℤ)) ^ (2 ^ t) ≤
      (S_zero.card : ℤ) * ((L : ℤ) * (periodicTotal P f : ℤ)) ^ (2 ^ t) := by
    calc ((L : ℤ) * (periodicTotal P f : ℤ)) ^ (2 ^ t)
        = 1 * ((L : ℤ) * (periodicTotal P f : ℤ)) ^ (2 ^ t) := (one_mul _).symm
      _ ≤ (S_zero.card : ℤ) * ((L : ℤ) * (periodicTotal P f : ℤ)) ^ (2 ^ t) :=
          mul_le_mul_of_nonneg_right hpos_z hnn_rhs
  linarith

/-- **`R12.4`:** Higher-Moment (`2^t`) FTDM Channel-Bank Origin-Window Cardinality Bounds
    (Valid for EVERY Window Shift `a : ℕ`, Including `a = 0`, and EVERY `t ≥ 1`: `p = 2, 4, 8, 16, ...`!):
    Upgrades `R11.4` from 2nd-moment Cauchy–Schwarz to arbitrary `2^t`-th central moments, smashing
    through `P_rem^2` regimes where `p = 2` is blind (Probe 19B: `LB(p=2)=0 → LB(p=16)=498` on `P = 37,182,145`!):
    1. **Exact `2^t`-th Moment Two-Sided Pointwise Cardinality Bound:**
       `(P_rem * N_sel(a) - m * |S_ch| * Tw_rem)^(2^t) ≤ |S_ch|^(2^t - 1) * M_{2^t}(m; Q_rem)`;
    2. **Strict Non-Extinction at EVERY `a`:**
       `M_{2^t}(m; Q_rem) < |S_ch| * (m * Tw_rem)^(2^t) → 1 ≤ N_sel(a) ∧ 1 ≤ N_Tw(a; m * P_sel)`;
    3. **Quantitative Floor `B < N_sel(a)` at EVERY `a`:**
       for ANY `B` with `P_rem * B < m * |S_ch| * Tw_rem`,
       `|S_ch|^(2^t - 1) * M_{2^t}(m; Q_rem) < (m * |S_ch| * Tw_rem - P_rem * B)^(2^t) → B < N_sel(a)`! -/
theorem ftdm_channel_selection_higher_moment_origin_bounds
    (Q_sel Q_rem S_ch : Finset ℕ) {step b₁ b₂ m v t : ℕ} (ht : 1 ≤ t)
    (hdisj : Disjoint Q_sel Q_rem) (hb : b₁ ≤ b₂)
    (hQsel : ∀ q ∈ Q_sel, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)))
    (hQrem : ∀ q ∈ Q_rem, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)))
    (hSch : S_ch ⊆ liveFTDMChannels Q_sel step b₁ b₂)
    (hPle : (∏ q ∈ Q_sel, q) ≤ ∏ q ∈ Q_rem, q)
    (hv : ((∏ q ∈ Q_sel, q) * v) % (∏ q ∈ Q_rem, q) = 1 % (∏ q ∈ Q_rem, q))
    (a : ℕ) :
    let P_sel := ∏ q ∈ Q_sel, q
    let P_rem := ∏ q ∈ Q_rem, q
    let Tw_rem := ∏ q ∈ Q_rem, (q - 2)
    let Q := Q_sel ∪ Q_rem
    let P := ∏ q ∈ Q, q
    let f_all := harmonicBothOpenInd Q step b₁ b₂
    let f_ch := harmonicBothOpenInd Q_rem (step * P_sel) b₁ b₂
    let shiftOf := fun r => ((a + (r + P_sel - a % P_sel) % P_sel) * v) % P_rem
    let N_sel := ∑ r ∈ S_ch, slidingWindowCount P_rem m f_ch (shiftOf r)
    ((P_rem : ℤ) * (N_sel : ℤ) - (m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ)) ^ (2 ^ t) ≤
      (S_ch.card : ℤ) ^ (2 ^ t - 1) * windowCentralMomentInt P_rem m (2 ^ t) f_ch ∧
    (windowCentralMomentInt P_rem m (2 ^ t) f_ch <
        (S_ch.card : ℤ) * ((m : ℤ) * (Tw_rem : ℤ)) ^ (2 ^ t) →
      1 ≤ N_sel ∧ 1 ≤ slidingWindowCount P (m * P_sel) f_all a) ∧
    (∀ B : ℕ, P_rem * B < m * S_ch.card * Tw_rem →
      (S_ch.card : ℤ) ^ (2 ^ t - 1) * windowCentralMomentInt P_rem m (2 ^ t) f_ch <
        ((m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ) - (P_rem : ℤ) * (B : ℤ)) ^ (2 ^ t) →
      B < N_sel ∧ B < slidingWindowCount P (m * P_sel) f_all a) := by
  dsimp only
  set P_sel := ∏ q ∈ Q_sel, q
  set P_rem := ∏ q ∈ Q_rem, q
  set Tw_rem := ∏ q ∈ Q_rem, (q - 2)
  set Q := Q_sel ∪ Q_rem
  set P := ∏ q ∈ Q, q
  set f_all := harmonicBothOpenInd Q step b₁ b₂
  set f_ch := harmonicBothOpenInd Q_rem (step * P_sel) b₁ b₂
  set shiftOf : ℕ → ℕ := fun r => ((a + (r + P_sel - a % P_sel) % P_sel) * v) % P_rem
  set N_sel := ∑ r ∈ S_ch, slidingWindowCount P_rem m f_ch (shiftOf r)
  have hPrem_pos : 0 < P_rem := Finset.prod_pos fun q hq => (hQrem q hq).1.pos
  have hN_le_full : N_sel ≤ slidingWindowCount P (m * P_sel) f_all a :=
    (ftdm_channel_selection_pigeonhole_and_cauchy_schwarz_origin_bounds
      Q_sel Q_rem S_ch hdisj hb hQsel hQrem hSch hPle hv a).1
  obtain ⟨_, v₀, hv₀, _, hinj₀⟩ :=
    ftdm_channel_bank_exact_decomposition_and_distinct_shifts Q_sel Q_rem (m := m) hdisj hb hQsel hQrem
  have hv_eq_mod : v % P_rem = v₀ % P_rem := by
    have h2 : ((P_sel * v₀) * v) % P_rem = ((P_sel * v) * v₀) % P_rem := by congr 1; ring
    rw [Nat.mul_mod (P_sel * v₀), hv₀, ← Nat.mul_mod, one_mul,
      Nat.mul_mod (P_sel * v), hv, ← Nat.mul_mod, one_mul] at h2
    exact h2
  have hshift_inj : Set.InjOn shiftOf (S_ch : Set ℕ) := by
    intro r1 hr1 r2 hr2 heq
    have hsub : S_ch ⊆ Finset.range P_sel := Finset.Subset.trans hSch (Finset.filter_subset _ _)
    have heq' : ((a + (r1 + P_sel - a % P_sel) % P_sel) * v₀) % P_rem =
        ((a + (r2 + P_sel - a % P_sel) % P_sel) * v₀) % P_rem := by
      dsimp only [shiftOf] at heq
      rw [Nat.mul_mod _ v, hv_eq_mod, ← Nat.mul_mod] at heq
      rw [Nat.mul_mod _ v, hv_eq_mod, ← Nat.mul_mod] at heq
      exact heq
    exact hinj₀ hPle a (hsub hr1) (hsub hr2) heq'
  have himg_sub : S_ch.image shiftOf ⊆ Finset.range P_rem := by
    intro u hu
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_range.mpr (Nat.mod_lt _ hPrem_pos)
  have hQrem_ch : ∀ q ∈ Q_rem,
      Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime (step * P_sel) q ∧ ¬ (q ∣ (b₂ - b₁)) := by
    intro q hq
    obtain ⟨hq_pr, hq5, hcop_sq, hgap_q⟩ := hQrem q hq
    have hcop_Psel_q : Nat.Coprime P_sel q := by
      refine Nat.Coprime.prod_left fun q1 hq1 => ?_
      have hne : q1 ≠ q := Finset.disjoint_left.mp hdisj hq1 ∘ (· ▸ hq)
      exact (Nat.coprime_primes (hQsel q1 hq1).1 hq_pr).mpr hne
    exact ⟨hq_pr, hq5, hcop_sq.mul_left hcop_Psel_q, hgap_q⟩
  have hSf_rem : periodicTotal P_rem f_ch = Tw_rem :=
    (closed_form_harmonic_window_survival_and_zero_desert_criterion Q_rem (L := m) hb hQrem_ch).1
  set g : ℕ → ℤ := fun u => (P_rem : ℤ) * (slidingWindowCount P_rem m f_ch u : ℤ) - (m : ℤ) * (Tw_rem : ℤ)
  have hsum_g : (∑ r ∈ S_ch, g (shiftOf r)) =
      (P_rem : ℤ) * (N_sel : ℤ) - (m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ) := by
    dsimp only [g, N_sel]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    push_cast; ring
  have hpm := (power_of_two_sum_ineq_and_higher_moment_zero_desert_bound
    S_ch (fun r => g (shiftOf r)) ht P_rem m f_ch).1
  have hsub_mom : (∑ r ∈ S_ch, (g (shiftOf r)) ^ (2 ^ t)) ≤ windowCentralMomentInt P_rem m (2 ^ t) f_ch := by
    rw [← Finset.sum_image (f := fun u => (g u) ^ (2 ^ t)) hshift_inj]
    unfold windowCentralMomentInt
    rw [hSf_rem]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => pow_two_pow_nonneg _ ht
  have hbound : ((P_rem : ℤ) * (N_sel : ℤ) - (m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ)) ^ (2 ^ t) ≤
      (S_ch.card : ℤ) ^ (2 ^ t - 1) * windowCentralMomentInt P_rem m (2 ^ t) f_ch := by
    rw [← hsum_g]
    exact le_trans hpm (mul_le_mul_of_nonneg_left hsub_mom (pow_nonneg (Nat.cast_nonneg _) _))
  have heven : ∀ z : ℤ, (-z) ^ (2 ^ t) = z ^ (2 ^ t) := by
    intro z
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
    rw [pow_succ', pow_mul, pow_mul, neg_sq]
  have hfloor : ∀ B : ℕ, P_rem * B < m * S_ch.card * Tw_rem →
      (S_ch.card : ℤ) ^ (2 ^ t - 1) * windowCentralMomentInt P_rem m (2 ^ t) f_ch <
        ((m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ) - (P_rem : ℤ) * (B : ℤ)) ^ (2 ^ t) →
      B < N_sel ∧ B < slidingWindowCount P (m * P_sel) f_all a := by
    intro B hBlt hMlt
    have hBN : B < N_sel := by
      by_contra hnot
      have hle : N_sel ≤ B := Nat.le_of_not_gt hnot
      have hle_z : (P_rem : ℤ) * (N_sel : ℤ) ≤ (P_rem : ℤ) * (B : ℤ) := by
        exact_mod_cast Nat.mul_le_mul_left P_rem hle
      have hlt_z : (P_rem : ℤ) * (B : ℤ) < (m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ) := by
        exact_mod_cast hBlt
      have hdiff_nn : (0 : ℤ) ≤ (m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ) - (P_rem : ℤ) * (B : ℤ) := by linarith
      have hdiff_le : (m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ) - (P_rem : ℤ) * (B : ℤ) ≤
          (m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ) - (P_rem : ℤ) * (N_sel : ℤ) := by linarith
      have hpow_le : ((m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ) - (P_rem : ℤ) * (B : ℤ)) ^ (2 ^ t) ≤
          ((m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ) - (P_rem : ℤ) * (N_sel : ℤ)) ^ (2 ^ t) :=
        pow_le_pow_left₀ hdiff_nn hdiff_le (2 ^ t)
      have hneg_eq : ((P_rem : ℤ) * (N_sel : ℤ) - (m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ)) ^ (2 ^ t) =
          ((m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ) - (P_rem : ℤ) * (N_sel : ℤ)) ^ (2 ^ t) := by
        rw [← heven]; congr 1; ring
      linarith
    exact ⟨hBN, lt_of_lt_of_le hBN hN_le_full⟩
  refine ⟨hbound, fun hlt => ?_, hfloor⟩
  -- Specialize hfloor to B = 0!
  have hSc_pos : 0 < S_ch.card := by
    by_contra h0
    have hz : S_ch.card = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, Nat.cast_zero, zero_mul] at hlt
    have hnn : 0 ≤ windowCentralMomentInt P_rem m (2 ^ t) f_ch :=
      Finset.sum_nonneg fun _ _ => pow_two_pow_nonneg _ ht
    linarith
  have hmTw_pos : 0 < m * Tw_rem := by
    by_contra h0
    have hz : m * Tw_rem = 0 := Nat.eq_zero_of_not_pos h0
    have hz_z : (m : ℤ) * (Tw_rem : ℤ) = 0 := by exact_mod_cast hz
    have h2t_ne : 2 ^ t ≠ 0 := pow_ne_zero t (by norm_num)
    rw [hz_z, zero_pow h2t_ne, mul_zero] at hlt
    have hnn : 0 ≤ windowCentralMomentInt P_rem m (2 ^ t) f_ch :=
      Finset.sum_nonneg fun _ _ => pow_two_pow_nonneg _ ht
    linarith
  have h0lt : P_rem * 0 < m * S_ch.card * Tw_rem := by
    rw [mul_zero, show m * S_ch.card * Tw_rem = S_ch.card * (m * Tw_rem) by ring]
    exact Nat.mul_pos hSc_pos hmTw_pos
  have hSc_pow_pos : (0 : ℤ) < (S_ch.card : ℤ) ^ (2 ^ t - 1) :=
    pow_pos (by exact_mod_cast hSc_pos) _
  have hMlt : (S_ch.card : ℤ) ^ (2 ^ t - 1) * windowCentralMomentInt P_rem m (2 ^ t) f_ch <
      ((m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ) - (P_rem : ℤ) * (0 : ℕ)) ^ (2 ^ t) := by
    rw [Nat.cast_zero, mul_zero, sub_zero]
    have hmul := mul_lt_mul_of_pos_left hlt hSc_pow_pos
    have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
    have hpow_rew : (S_ch.card : ℤ) ^ (2 ^ t - 1) * ((S_ch.card : ℤ) * ((m : ℤ) * (Tw_rem : ℤ)) ^ (2 ^ t)) =
        ((m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ)) ^ (2 ^ t) := by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel h1, ← mul_pow]
      congr 1; ring
    linarith
  obtain ⟨h1, h2⟩ := hfloor 0 h0lt hMlt
  exact ⟨Nat.succ_le_of_lt h1, Nat.succ_le_of_lt h2⟩


end

end ExactFlickerTheorem.TwinPrimes.Research.Gate3InterChannelAndHigherMomentsPrelims
