module

public import TwinPrimes.Research.PolignacCubeFloorAndQuadraticCovariance
public import TwinPrimes.Research.Gate3SlackAndGate4Korial3SiegelParity
public import FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Gate3FTDMChannelBankSelection

open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor
open ExactFlickerTheorem.TwinPrimes.Research.PolignacCubeFloorAndQuadraticCovariance
open ExactFlickerTheorem.TwinPrimes.Research.HarmonicAntiSyncFourSpeciesCRT
open ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionAndWindowVariance
open ExactFlickerTheorem.TwinPrimes.Research.Gate23FubiniCancellationAndSubPoissonBounds
open ExactFlickerTheorem.TwinPrimes.Research.HarmonicParsevalAndSubPoissonInheritance
open ExactFlickerTheorem.TwinPrimes.Research.Gate3ModeEnergyAndCRTAutocorr
open ExactFlickerTheorem.TwinPrimes.Research.Gate3CrossRailCovAndOnePrimeStep
open ExactFlickerTheorem.TwinPrimes.Research.Gate3SlackAndGate4Korial3SiegelParity

@[expose] public section

attribute [local instance 10] Classical.propDecidable

-- ============================================================================
-- SECTION 1: EXACT FTDM ORTHOGONAL WAVE ↔ GATE 3 PARSEVAL & FRAME-LOCK BRIDGE
-- ============================================================================

/-- Paired FTDM depth-0 carrier sum `B_{q,0}(step·j + b₁) + B_{q,0}(step·j + b₂)`
    from `FTDM_Orthogonal_WaveModulator.BurauGapRepresentation.depthBand`. -/
def ftdmPairedDepthBand (step b₁ b₂ q j : ℕ) : ℤ :=
  depthBand q 0 ((step * j + b₁ : ℕ) : ℤ) + depthBand q 0 ((step * j + b₂ : ℕ) : ℤ)

/-- Paired FTDM multi-strand carrier tensor `∏_{q ∈ D} (- (B_{q,0}(x₁) + B_{q,0}(x₂)))`. -/
def ftdmPairedMultiStrandTensor (step b₁ b₂ : ℕ) (D : Finset ℕ) (j : ℕ) : ℤ :=
  ∏ q ∈ D, (- ftdmPairedDepthBand step b₁ b₂ q j)

/-- Active live FTDM sub-wheel channels `r ∈ [0, P_sel)` surviving all primes in `Q_sel`. -/
def liveFTDMChannels (Q_sel : Finset ℕ) (step b₁ b₂ : ℕ) : Finset ℕ :=
  (Finset.range (∏ q ∈ Q_sel, q)).filter (fun r => harmonicBothOpenInd Q_sel step b₁ b₂ r = 1)

private theorem depthBand_zero_eq_wOrth_zero (q x : ℕ) :
    depthBand q 0 (x : ℤ) = wOrth q x 0 ∧
    depthBand q 0 (x : ℤ) = if q ∣ x then (q : ℤ) - 1 else -1 := by
  have h0 : ((q : ℤ) ^ 0) ∣ (x : ℤ) := by rw [pow_zero]; exact one_dvd _
  have h1 : ((q : ℤ) ^ 1) ∣ (x : ℤ) ↔ q ∣ x := by
    rw [pow_one]; exact Int.natCast_dvd_natCast
  have hmod : x % q = 0 % q ↔ q ∣ x := by
    rw [Nat.zero_mod, Nat.dvd_iff_mod_eq_zero]
  unfold depthBand depthPulse wOrth
  by_cases hd : q ∣ x
  · have hd1 : ((q : ℤ) ^ 1) ∣ (x : ℤ) := h1.mpr hd
    have hm : x % q = 0 % q := hmod.mpr hd
    simp only [eq_true h0, eq_true hd1, eq_true hm, eq_true hd, ↓reduceIte]
    exact ⟨by ring, by ring⟩
  · have hd1 : ¬ (((q : ℤ) ^ 1) ∣ (x : ℤ)) := fun h => hd (h1.mp h)
    have hm : ¬ (x % q = 0 % q) := fun h => hd (hmod.mp h)
    simp only [eq_true h0, eq_false hd1, eq_false hm, eq_false hd, ↓reduceIte]
    exact ⟨by ring, by ring⟩

/-- **`R11.1`:** Exact FTDM Orthogonal Wave ↔ Gate 3 Centered Twin-Pair Wave Identity & Frame Laws:
    For ANY prime `q ≥ 5` with `Nat.Coprime step q`, `b₁ ≤ b₂`, and `¬ (q ∣ (b₂ - b₁))`:
    1. **Pointwise FTDM Depth-0 Band & `wOrth` Identity:**
       `centeredPairWave step b₁ b₂ q j = -(B_{q,0}(x₁) + B_{q,0}(x₂)) = -(wOrth q x₁ 0 + wOrth q x₂ 0)`;
    2. **Exact Paired FTDM Frame Identities:**
       `∑_{j < q} (B_{q,0}(x₁) + B_{q,0}(x₂)) = 0` and
       `∑_{j < q} (B_{q,0}(x₁) + B_{q,0}(x₂))^2 = 2 * q * (q - 2)`;
    3. **Localized Window Parseval Parabola Bridge (`OrthogonalFrequencyTDMmultiplexor`):**
       `∑_{a < q} (∑_{i < L} ftdmPairedDepthBand((a + i) % q))^2 + q * (q - 2 * (L % q))^2 ≤ q^3`! -/
theorem centeredPairWave_eq_neg_ftdm_depthBand_and_wOrth_frame
    {q step b₁ b₂ : ℕ} (hq_pr : Nat.Prime q) (hq5 : 5 ≤ q)
    (hcop : Nat.Coprime step q) (hb : b₁ ≤ b₂) (hgap : ¬ (q ∣ (b₂ - b₁))) :
    (∀ j : ℕ,
      centeredPairWave step b₁ b₂ q j = - ftdmPairedDepthBand step b₁ b₂ q j ∧
      centeredPairWave step b₁ b₂ q j =
        -(wOrth q (step * j + b₁) 0 + wOrth q (step * j + b₂) 0)) ∧
    (∑ j ∈ Finset.range q, ftdmPairedDepthBand step b₁ b₂ q j) = 0 ∧
    (∑ j ∈ Finset.range q, (ftdmPairedDepthBand step b₁ b₂ q j) ^ 2) =
      2 * (q : ℤ) * ((q : ℤ) - 2) ∧
    (∀ L : ℕ,
      let r := L % q
      (∑ a ∈ Finset.range q,
        (∑ i ∈ Finset.range L, ftdmPairedDepthBand step b₁ b₂ q ((a + i) % q)) ^ 2) +
        (q : ℤ) * ((q : ℤ) - 2 * (r : ℤ)) ^ 2 ≤ (q : ℤ) ^ 3) := by
  have hpt : ∀ j : ℕ,
      centeredPairWave step b₁ b₂ q j = - ftdmPairedDepthBand step b₁ b₂ q j ∧
      centeredPairWave step b₁ b₂ q j =
        -(wOrth q (step * j + b₁) 0 + wOrth q (step * j + b₂) 0) := by
    intro j
    have h1 := depthBand_zero_eq_wOrth_zero q (step * j + b₁)
    have h2 := depthBand_zero_eq_wOrth_zero q (step * j + b₂)
    have hq2 : 2 ≤ q := by linarith
    have hq2_z : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := Nat.cast_sub hq2
    have hnot_both : ¬ (q ∣ (step * j + b₁) ∧ q ∣ (step * j + b₂)) := by
      rintro ⟨hd1, hd2⟩
      have hdsub : q ∣ (step * j + b₂) - (step * j + b₁) := Nat.dvd_sub hd2 hd1
      rw [Nat.add_sub_add_left] at hdsub
      exact hgap hdsub
    have hftdm_eq : ftdmPairedDepthBand step b₁ b₂ q j =
        wOrth q (step * j + b₁) 0 + wOrth q (step * j + b₂) 0 := by
      unfold ftdmPairedDepthBand; rw [h1.1, h2.1]
    have hval : centeredPairWave step b₁ b₂ q j = - ftdmPairedDepthBand step b₁ b₂ q j := by
      unfold centeredPairWave ftdmPairedDepthBand
      rw [h1.2, h2.2, hq2_z]
      by_cases d1 : q ∣ (step * j + b₁)
      · have d2 : ¬ (q ∣ (step * j + b₂)) := fun h => hnot_both ⟨d1, h⟩
        simp only [eq_true d1, eq_false d2, not_true, not_false_eq_true, false_and, ↓reduceIte]; ring
      · by_cases d2 : q ∣ (step * j + b₂)
        · simp only [eq_false d1, eq_true d2, not_true, not_false_eq_true, and_false, ↓reduceIte]; ring
        · simp only [eq_false d1, eq_false d2, not_false_eq_true, and_self, ↓reduceIte]; ring
    exact ⟨hval, by rw [← hftdm_eq]; exact hval⟩
  have hQ_sing : ∀ r ∈ ({q} : Finset ℕ),
      Nat.Prime r ∧ 5 ≤ r ∧ Nat.Coprime step r ∧ ¬ (r ∣ (b₂ - b₁)) := by
    intro r hr; rw [Finset.mem_singleton.mp hr]; exact ⟨hq_pr, hq5, hcop, hgap⟩
  have hzero_c := (centeredPairWave_zero_mean_and_window_powerset_expansion {q} (L := 0) hb hQ_sing).2.1
    q (Finset.mem_singleton_self q)
  have hzero_b : (∑ j ∈ Finset.range q, ftdmPairedDepthBand step b₁ b₂ q j) = 0 := by
    have hneg : (∑ j ∈ Finset.range q, ftdmPairedDepthBand step b₁ b₂ q j) =
        -(∑ j ∈ Finset.range q, centeredPairWave step b₁ b₂ q j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by linarith [(hpt j).1]
    rw [hneg, hzero_c, neg_zero]
  have henergy : (∑ j ∈ Finset.range q, (ftdmPairedDepthBand step b₁ b₂ q j) ^ 2) =
      2 * (q : ℤ) * ((q : ℤ) - 2) := by
    have h0 := (centeredWaveAutocorr_exact_values (d := 0) hb hq_pr hq5 hcop hgap).2.1 (dvd_zero q)
    unfold centeredWaveAutocorr at h0
    have hq2_z : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := Nat.cast_sub (by linarith)
    rw [hq2_z] at h0
    have hsq : (∑ j ∈ Finset.range q, (ftdmPairedDepthBand step b₁ b₂ q j) ^ 2) =
        ∑ j ∈ Finset.range q,
          centeredPairWave step b₁ b₂ q j * centeredPairWave step b₁ b₂ q ((j + 0) % q) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Nat.add_zero, Nat.mod_eq_of_lt (Finset.mem_range.mp hj), (hpt j).1]
      ring
    rw [hsq, h0]
  refine ⟨hpt, hzero_b, henergy, fun L => ?_⟩
  dsimp only
  set r := L % q
  have hR82 := (single_prime_parseval_mode_energy_universal_bound {q} (L := L) hb hQ_sing).1
    q (Finset.mem_singleton_self q)
  dsimp only at hR82
  have hP_sing : (∏ p ∈ ({q} : Finset ℕ), p) = q := Finset.prod_singleton _ _
  have hsdiff_emp : (({q} : Finset ℕ) \ {q}) = ∅ := Finset.sdiff_self {q}
  rw [hP_sing, hsdiff_emp, Finset.prod_empty, one_mul] at hR82
  have hW_eq : (∑ a ∈ Finset.range q,
      (∑ i ∈ Finset.range L, ftdmPairedDepthBand step b₁ b₂ q ((a + i) % q)) ^ 2) =
      ∑ a ∈ Finset.range q, (modeWindowSum q L step b₁ b₂ {q} a) ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold modeWindowSum modeWaveProd
    have hneg_sum : (∑ i ∈ Finset.range L,
        ∏ r' ∈ ({q} : Finset ℕ), centeredPairWave step b₁ b₂ r' ((a + i) % q)) =
        -(∑ i ∈ Finset.range L, ftdmPairedDepthBand step b₁ b₂ q ((a + i) % q)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.prod_singleton, (hpt _).1]
    rw [hneg_sum, neg_sq]
  have hpar := localized_window_parseval_qr_tail_parabola (q : ℤ) (r : ℤ)
  dsimp only at hpar
  have hle : (∑ a ∈ Finset.range q,
      (∑ i ∈ Finset.range L, ftdmPairedDepthBand step b₁ b₂ q ((a + i) % q)) ^ 2) ≤
      4 * (q : ℤ) * (r : ℤ) * ((q : ℤ) - (r : ℤ)) := by
    rw [hW_eq, hR82.1]; exact hR82.2.1
  linarith

/-- **`R11.2`:** Exact `2^{|Q|} - 1` FTDM Multi-Strand Tensor Parseval Identity & Harmonic Frame-Lock Vanishing:
    1. Every harmonic mode `modeWaveProd D` equals `ftdmPairedMultiStrandTensor D`, and
       `Var(L; Q) = ∑_{∅ ≠ D ⊆ Q} (∏_{Q \ D} (q - 2))^2 * ∑_{a < P} (∑_{i < L} ftdmPairedMultiStrandTensor D ((a+i)%P))^2`;
    2. **Exact Harmonic Frame-Lock Cancellation:** for ANY sub-wheel `Q_sel ⊆ Q` with `P_sel = ∏_{Q_sel} q`,
       whenever `P_sel ∣ L`, EVERY nonempty pure-`Q_sel` mode `D ⊆ Q_sel` vanishes **IDENTICALLY** at EVERY shift `a`:
       `modeWindowSum P L step b₁ b₂ D a = 0`! -/
theorem ftdm_multiStrand_parseval_and_frame_lock_mode_vanishing
    (Q : Finset ℕ) {step b₁ b₂ L : ℕ} (hb : b₁ ≤ b₂)
    (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    let P := ∏ q ∈ Q, q
    let f := harmonicBothOpenInd Q step b₁ b₂
    (∀ D : Finset ℕ, D ⊆ Q → ∀ j : ℕ,
      modeWaveProd step b₁ b₂ D j = ftdmPairedMultiStrandTensor step b₁ b₂ D j) ∧
    windowClippingVarianceInt P L f =
      ∑ D ∈ Q.powerset.erase ∅,
        (modeComplementWeight Q D) ^ 2 *
          (∑ a ∈ Finset.range P,
            (∑ i ∈ Finset.range L, ftdmPairedMultiStrandTensor step b₁ b₂ D ((a + i) % P)) ^ 2) ∧
    (∀ Q_sel D : Finset ℕ, Q_sel ⊆ Q → D ⊆ Q_sel → D.Nonempty →
      (∏ q ∈ Q_sel, q) ∣ L → ∀ a : ℕ, modeWindowSum P L step b₁ b₂ D a = 0) := by
  dsimp only
  set P := ∏ q ∈ Q, q
  have hmode_eq : ∀ D : Finset ℕ, D ⊆ Q → ∀ j : ℕ,
      modeWaveProd step b₁ b₂ D j = ftdmPairedMultiStrandTensor step b₁ b₂ D j := by
    intro D hD j
    unfold modeWaveProd ftdmPairedMultiStrandTensor
    refine Finset.prod_congr rfl fun q hq => ?_
    obtain ⟨hq_pr, hq5, hcop, hgap⟩ := hQ q (hD hq)
    exact ((centeredPairWave_eq_neg_ftdm_depthBand_and_wOrth_frame hq_pr hq5 hcop hb hgap).1 j).1
  have hparseval : windowClippingVarianceInt P L (harmonicBothOpenInd Q step b₁ b₂) =
      ∑ D ∈ Q.powerset.erase ∅,
        (modeComplementWeight Q D) ^ 2 *
          (∑ a ∈ Finset.range P,
            (∑ i ∈ Finset.range L, ftdmPairedMultiStrandTensor step b₁ b₂ D ((a + i) % P)) ^ 2) := by
    rw [(exact_pure_int_parseval_window_variance_decomposition Q (L := L) hb hQ).1]
    refine Finset.sum_congr rfl fun D hD => ?_
    have hD_sub : D ⊆ Q := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hD)
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold modeWindowSum
    congr 1
    exact Finset.sum_congr rfl fun i _ => hmode_eq D hD_sub _
  refine ⟨hmode_eq, hparseval, fun Q_sel D hQsel hDQsel hDne hPL a => ?_⟩
  have hDQ : D ⊆ Q := Finset.Subset.trans hDQsel hQsel
  set P_D := ∏ q ∈ D, q
  have hPD_pos : 0 < P_D := Finset.prod_pos fun q hq => (hQ q (hDQ hq)).1.pos
  have hPD_dvd_Psel : P_D ∣ ∏ q ∈ Q_sel, q := Finset.prod_dvd_prod_of_subset D Q_sel (fun x => x) hDQsel
  have hPD_dvd_P : P_D ∣ P := Finset.prod_dvd_prod_of_subset D Q (fun x => x) hDQ
  have hPD_dvd_L : P_D ∣ L := dvd_trans hPD_dvd_Psel hPL
  -- Show modeWaveProd D is periodic modulo P_D:
  have hper_D : ∀ x : ℕ, modeWaveProd step b₁ b₂ D x = modeWaveProd step b₁ b₂ D (x % P_D) := by
    intro x
    unfold modeWaveProd
    refine Finset.prod_congr rfl fun q hq => ?_
    have hqPD : q ∣ P_D := Finset.dvd_prod_of_mem (fun r : ℕ => r) hq
    have hmod_q : (x % P_D) % q = x % q := Nat.mod_mod_of_dvd x hqPD
    unfold centeredPairWave
    have hd1 : (q ∣ (step * x + b₁)) ↔ (q ∣ (step * (x % P_D) + b₁)) := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
        Nat.add_mod (step * x) b₁ q, Nat.mul_mod step x q,
        Nat.add_mod (step * (x % P_D)) b₁ q, Nat.mul_mod step (x % P_D) q, hmod_q]
    have hd2 : (q ∣ (step * x + b₂)) ↔ (q ∣ (step * (x % P_D) + b₂)) := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
        Nat.add_mod (step * x) b₂ q, Nat.mul_mod step x q,
        Nat.add_mod (step * (x % P_D)) b₂ q, Nat.mul_mod step (x % P_D) q, hmod_q]
    by_cases ho : ¬ (q ∣ (step * x + b₁)) ∧ ¬ (q ∣ (step * x + b₂))
    · have ho' : ¬ (q ∣ (step * (x % P_D) + b₁)) ∧ ¬ (q ∣ (step * (x % P_D) + b₂)) :=
        ⟨fun h => ho.1 (hd1.mpr h), fun h => ho.2 (hd2.mpr h)⟩
      simp only [eq_true ho, eq_true ho', ↓reduceIte]
    · have ho' : ¬ (¬ (q ∣ (step * (x % P_D) + b₁)) ∧ ¬ (q ∣ (step * (x % P_D) + b₂))) :=
        fun h => ho ⟨fun d => h.1 (hd1.mp d), fun d => h.2 (hd2.mp d)⟩
      simp only [eq_false ho, eq_false ho', ↓reduceIte]
  -- Full-period sum over range P_D is 0 by R7 crt_mode_orthogonality_over_period D D ∅!
  have hfull_zero : (∑ j ∈ Finset.range P_D, modeWaveProd step b₁ b₂ D j) = 0 := by
    have hD_spec : ∀ q ∈ D, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)) :=
      fun q hq => hQ q (hDQ hq)
    have horth := (crt_mode_orthogonality_over_period D D ∅ (L := 0) hb hD_spec
      (Finset.Subset.refl D) (Finset.empty_subset D) (Finset.nonempty_iff_ne_empty.mp hDne)).1 0 0
    have hcongr : (∑ j ∈ Finset.range P_D, modeWaveProd step b₁ b₂ D j) =
        ∑ j ∈ Finset.range P_D,
          modeWaveProd step b₁ b₂ D ((j + 0) % P_D) * modeWaveProd step b₁ b₂ ∅ ((j + 0) % P_D) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Nat.add_zero, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]
      unfold modeWaveProd; rw [Finset.prod_empty, mul_one]
    rw [hcongr]; exact horth
  -- Induction on k where L = P_D * k:
  clear hPL hparseval hmode_eq
  obtain ⟨k, rfl⟩ := hPD_dvd_L
  unfold modeWindowSum
  induction k with
  | zero => simp
  | succ m ih =>
    have hmul : P_D * (m + 1) = P_D * m + P_D := by ring
    rw [hmul, Finset.sum_range_add, ih, zero_add]
    have hblock : (∑ i ∈ Finset.range P_D, modeWaveProd step b₁ b₂ D ((a + (P_D * m + i)) % P)) =
        ∑ i ∈ Finset.range P_D, modeWaveProd step b₁ b₂ D ((i + (a + P_D * m)) % P_D) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hper_D ((a + (P_D * m + i)) % P), Nat.mod_mod_of_dvd _ hPD_dvd_P,
        show a + (P_D * m + i) = i + (a + P_D * m) by ring]
    rw [hblock, sum_range_cyclic_shift_int hPD_pos (a + P_D * m), hfull_zero]

-- ============================================================================
-- SECTION 2: FTDM SUB-WHEEL CHANNEL BANK, PIGEONHOLE & CAUCHY-SCHWARZ BOUNDS
-- ============================================================================

/-- Pure-`ℕ` modular inverse via `Nat.chineseRemainder` (no `ZMod`, no `ℤ` casts):
    if `Nat.Coprime a m` and `0 < m`, returns `v` with `(a * v) % m = 1 % m`. -/
private theorem exists_nat_mod_inv {a m : ℕ} (hcop : Nat.Coprime a m) :
    ∃ v : ℕ, (a * v) % m = 1 % m := by
  set cr := Nat.chineseRemainder hcop 0 1
  have ha_dvd : a ∣ cr.val := by
    have h0 : cr.val % a = 0 % a := cr.property.1
    rw [Nat.zero_mod] at h0
    exact Nat.dvd_of_mod_eq_zero h0
  refine ⟨cr.val / a, ?_⟩
  rw [Nat.mul_div_cancel' ha_dvd]
  exact cr.property.2

/-- Pure-`ℤ` finite Cauchy–Schwarz inequality `(∑_{x ∈ S} g x)^2 ≤ |S| * ∑_{x ∈ S} (g x)^2`. -/
private theorem finset_sq_sum_le_card_mul_sum_sq {α : Type*} (S : Finset α) (g : α → ℤ) :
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
      have hmul : (∑ y ∈ S, 2 * g x * g y) = 2 * g x * ∑ y ∈ S, g y := by
        rw [Finset.mul_sum]
      rw [hmul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : (∑ x ∈ S, 2 * g x * ∑ y ∈ S, g y) = 2 * (∑ x ∈ S, g x) ^ 2 := by
      have hrew : ∀ x ∈ S, 2 * g x * ∑ y ∈ S, g y = g x * (2 * ∑ y ∈ S, g y) := fun x _ => by ring
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul]; ring
    rw [hmid]; ring
  linarith

/-- **`R11.3`:** Exact FTDM Sub-Wheel Channel-Bank Decomposition & Distinct Phase Shifts:
    For ANY disjoint prime sets `Q_sel, Q_rem` (`∀ q ∈ Q_sel ∪ Q_rem`, `q ≥ 5` prime, `Coprime step q`, `¬ q ∣ g`),
    ANY window start `a : ℕ` (including the exact physical origin `a = 0`!), and ANY frame-locked length `L = m * P_sel`:
    1. `(liveFTDMChannels Q_sel step b₁ b₂).card = ∏_{q ∈ Q_sel} (q - 2) = Tw_sel`;
    2. There exists a modular inverse `v` (`(P_sel * v) % P_rem = 1 % P_rem`) such that defining the
       exact channel phase shift `a_r(a) = ((a + (r + P_sel - a % P_sel) % P_sel) * v) % P_rem`:
       - **Exact Channel-Bank Partition (ALL dead channels vanish, ALL live channels sum to `N_Tw`!):**
         `slidingWindowCount P (m * P_sel) f_all a = ∑ r ∈ liveFTDMChannels Q_sel step b₁ b₂, slidingWindowCount P_rem m f_ch (a_r(a))`;
       - **Exact Phase-Shift Injectivity (`P_sel ≤ P_rem`):**
         for EVERY `a : ℕ`, the map `r ↦ a_r(a)` is **INJECTIVE** on `Finset.range P_sel` into `Finset.range P_rem`! -/
theorem ftdm_channel_bank_exact_decomposition_and_distinct_shifts
    (Q_sel Q_rem : Finset ℕ) {step b₁ b₂ m : ℕ} (hdisj : Disjoint Q_sel Q_rem) (hb : b₁ ≤ b₂)
    (hQsel : ∀ q ∈ Q_sel, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)))
    (hQrem : ∀ q ∈ Q_rem, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    let P_sel := ∏ q ∈ Q_sel, q
    let Tw_sel := ∏ q ∈ Q_sel, (q - 2)
    let P_rem := ∏ q ∈ Q_rem, q
    let Q := Q_sel ∪ Q_rem
    let P := ∏ q ∈ Q, q
    let f_all := harmonicBothOpenInd Q step b₁ b₂
    let f_ch := harmonicBothOpenInd Q_rem (step * P_sel) b₁ b₂
    (liveFTDMChannels Q_sel step b₁ b₂).card = Tw_sel ∧
    ∃ v : ℕ, (P_sel * v) % P_rem = 1 % P_rem ∧
      (∀ a : ℕ,
        slidingWindowCount P (m * P_sel) f_all a =
          ∑ r ∈ liveFTDMChannels Q_sel step b₁ b₂,
            slidingWindowCount P_rem m f_ch (((a + (r + P_sel - a % P_sel) % P_sel) * v) % P_rem)) ∧
      (P_sel ≤ P_rem → ∀ a : ℕ,
        Set.InjOn (fun r => ((a + (r + P_sel - a % P_sel) % P_sel) * v) % P_rem)
          (Finset.range P_sel : Set ℕ)) := by
  dsimp only
  set P_sel := ∏ q ∈ Q_sel, q
  set Tw_sel := ∏ q ∈ Q_sel, (q - 2)
  set P_rem := ∏ q ∈ Q_rem, q
  set Q := Q_sel ∪ Q_rem
  set P := ∏ q ∈ Q, q
  set f_all := harmonicBothOpenInd Q step b₁ b₂
  set f_ch := harmonicBothOpenInd Q_rem (step * P_sel) b₁ b₂
  have hPsel_pos : 0 < P_sel := Finset.prod_pos fun q hq => (hQsel q hq).1.pos
  have hPrem_pos : 0 < P_rem := Finset.prod_pos fun q hq => (hQrem q hq).1.pos
  have hP_eq : P = P_sel * P_rem := Finset.prod_union hdisj
  have hcop_sel_rem : Nat.Coprime P_sel P_rem := by
    refine Nat.Coprime.prod_left fun q1 hq1 => Nat.Coprime.prod_right fun q2 hq2 => ?_
    have hne : q1 ≠ q2 := Finset.disjoint_left.mp hdisj hq1 ∘ (· ▸ hq2)
    exact (Nat.coprime_primes (hQsel q1 hq1).1 (hQrem q2 hq2).1).mpr hne
  -- Part 1: |liveFTDMChannels| = Tw_sel
  have hlive_card : (liveFTDMChannels Q_sel step b₁ b₂).card = Tw_sel := by
    have hfilt : liveFTDMChannels Q_sel step b₁ b₂ = harmonicBothOpen Q_sel step b₁ b₂ := by
      unfold liveFTDMChannels harmonicBothOpen
      ext r
      rw [Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨hr, h1⟩
        refine ⟨hr, ?_⟩
        unfold harmonicBothOpenInd at h1
        by_contra hnot
        simp only [eq_false hnot, ↓reduceIte] at h1
        norm_num at h1
      · rintro ⟨hr, hall⟩
        refine ⟨hr, ?_⟩
        unfold harmonicBothOpenInd
        simp only [eq_true hall, ↓reduceIte]
    rw [hfilt]
    exact (harmonic_crt_exact_counts_and_periodic_non_extinction Q_sel step b₁ b₂ hQsel hb).1
  obtain ⟨v, hv⟩ := exists_nat_mod_inv hcop_sel_rem
  refine ⟨hlive_card, v, hv, ?_, ?_⟩
  · -- Part 2: Exact Channel-Bank Partition for EVERY a : ℕ!
    intro a
    set dOf : ℕ → ℕ := fun r => (r + P_sel - a % P_sel) % P_sel
    have hd_mod : ∀ r < P_sel, (a + dOf r) % P_sel = r := by
      intro r hr
      have ha_lt : a % P_sel < P_sel := Nat.mod_lt a hPsel_pos
      have hsub : r + P_sel - a % P_sel + a % P_sel = r + P_sel := Nat.sub_add_cancel (by linarith)
      dsimp only [dOf]
      calc (a + (r + P_sel - a % P_sel) % P_sel) % P_sel
          = (a % P_sel + (r + P_sel - a % P_sel) % P_sel % P_sel) % P_sel := Nat.add_mod _ _ P_sel
        _ = (a % P_sel % P_sel + (r + P_sel - a % P_sel) % P_sel) % P_sel := by rw [Nat.mod_mod, Nat.mod_mod]
        _ = (a % P_sel + (r + P_sel - a % P_sel)) % P_sel := (Nat.add_mod _ _ P_sel).symm
        _ = (r + P_sel) % P_sel := by rw [add_comm, hsub]
        _ = r % P_sel := Nat.add_mod_right r P_sel
        _ = r := Nat.mod_eq_of_lt hr
    have hd_bij_inj : ∀ r1 ∈ Finset.range P_sel, ∀ r2 ∈ Finset.range P_sel,
        dOf r1 = dOf r2 → r1 = r2 := by
      intro r1 hr1 r2 hr2 heq
      have h1 := hd_mod r1 (Finset.mem_range.mp hr1)
      have h2 := hd_mod r2 (Finset.mem_range.mp hr2)
      rw [heq] at h1; exact h1.symm.trans h2
    -- Biject Finset.range (m * P_sel) with Finset.range P_sel ×ˢ Finset.range m via (r, t) ↦ t * P_sel + dOf r
    have hwin_prod : slidingWindowCount P (m * P_sel) f_all a =
        ∑ r ∈ Finset.range P_sel, ∑ t ∈ Finset.range m,
          f_all ((a + (t * P_sel + dOf r)) % P) := by
      unfold slidingWindowCount
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun p _ => p.2 * P_sel + dOf p.1) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨r, t⟩ hp
        obtain ⟨_, ht⟩ := Finset.mem_product.mp hp
        have ht_lt : t < m := Finset.mem_range.mp ht
        have hd_lt : dOf r < P_sel := Nat.mod_lt _ hPsel_pos
        have h1 : (t + 1) * P_sel ≤ m * P_sel := Nat.mul_le_mul_right P_sel (Nat.succ_le_of_lt ht_lt)
        exact Finset.mem_range.mpr (by nlinarith)
      · rintro ⟨r1, t1⟩ hp1 ⟨r2, t2⟩ hp2 heq
        dsimp only at heq
        obtain ⟨hr1, _⟩ := Finset.mem_product.mp hp1
        obtain ⟨hr2, _⟩ := Finset.mem_product.mp hp2
        have hd1 : dOf r1 < P_sel := Nat.mod_lt _ hPsel_pos
        have hd2 : dOf r2 < P_sel := Nat.mod_lt _ hPsel_pos
        have hdiv : t1 = t2 := by
          have h1 := congrArg (· / P_sel) heq
          rw [mul_comm t1 P_sel, mul_comm t2 P_sel,
            Nat.mul_add_div hPsel_pos, Nat.mul_add_div hPsel_pos,
            Nat.div_eq_of_lt hd1, Nat.div_eq_of_lt hd2, add_zero, add_zero] at h1
          exact h1
        have hrem : dOf r1 = dOf r2 := by subst hdiv; linarith
        exact Prod.ext (hd_bij_inj r1 hr1 r2 hr2 hrem) hdiv
      · intro i hi
        have hi_lt : i < m * P_sel := Finset.mem_range.mp hi
        set t := i / P_sel
        set d := i % P_sel
        have ht_lt : t < m := (Nat.div_lt_iff_lt_mul hPsel_pos).mpr hi_lt
        have hd_lt : d < P_sel := Nat.mod_lt i hPsel_pos
        set r := (a + d) % P_sel
        have hr_lt : r < P_sel := Nat.mod_lt _ hPsel_pos
        have hdr : dOf r = d := by
          have hm1 : (a + dOf r) % P_sel = (a + d) % P_sel := hd_mod r hr_lt
          have hdl1 : dOf r < P_sel := Nat.mod_lt _ hPsel_pos
          -- Cancel `a` mod P_sel
          have hle_eq : ∀ u w : ℕ, u ≤ w → w < P_sel → (a + u) % P_sel = (a + w) % P_sel → u = w := by
            intro u w huw hw hm
            have hsum : (a + u) + (w - u) = a + w := by linarith [Nat.sub_add_cancel huw]
            have h1' : (a + u) % P_sel = ((a + u) + (w - u)) % P_sel := by rw [hsum, hm]
            have h2' : ((a + u) % P_sel + (w - u) % P_sel) % P_sel = (a + u) % P_sel := by
              rw [← Nat.add_mod, ← h1']
            have hlt1 : (a + u) % P_sel < P_sel := Nat.mod_lt _ hPsel_pos
            have hlt2 : (w - u) % P_sel < P_sel := Nat.mod_lt _ hPsel_pos
            have hdvd : P_sel ∣ w - u := by
              by_cases hs : (a + u) % P_sel + (w - u) % P_sel < P_sel
              · rw [Nat.mod_eq_of_lt hs] at h2'; exact Nat.dvd_of_mod_eq_zero (by linarith)
              · have hge := Nat.le_of_not_gt hs
                have hsub_lt : (a + u) % P_sel + (w - u) % P_sel - P_sel < P_sel := by
                  linarith [Nat.sub_add_cancel hge]
                rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at h2'
                linarith [Nat.sub_add_cancel hge]
            have hlt_sub : w - u < P_sel := lt_of_le_of_lt (Nat.sub_le w u) hw
            have h0 : w - u = 0 := by
              rcases eq_or_lt_of_le (Nat.zero_le (w - u)) with hz | hpos
              · exact hz.symm
              · exfalso; linarith [Nat.le_of_dvd hpos hdvd]
            linarith [Nat.sub_add_cancel huw]
          rcases le_total (dOf r) d with hle | hge
          · exact hle_eq _ _ hle hd_lt hm1
          · exact (hle_eq _ _ hge hdl1 hm1.symm).symm
        refine ⟨(r, t), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr_lt, Finset.mem_range.mpr ht_lt⟩, ?_⟩
        dsimp only
        rw [hdr]
        have hdm := Nat.div_add_mod i P_sel
        dsimp only [t, d]; linarith
    -- Factor f_all ((a + (t * P_sel + dOf r)) % P) = f_sel r * f_ch (((a + dOf r) * v % P_rem + t) % P_rem)!
    have hterm_factor : ∀ r ∈ Finset.range P_sel, ∀ t : ℕ,
        f_all ((a + (t * P_sel + dOf r)) % P) =
          harmonicBothOpenInd Q_sel step b₁ b₂ r *
          f_ch ((((a + dOf r) * v) % P_rem + t) % P_rem) := by
      intro r hr t
      have hr_lt : r < P_sel := Finset.mem_range.mp hr
      set x := a + (t * P_sel + dOf r)
      have hx_mod_sel : (x % P) % P_sel = r := by
        have hPsel_dvd_P : P_sel ∣ P := hP_eq ▸ dvd_mul_right P_sel P_rem
        rw [Nat.mod_mod_of_dvd x hPsel_dvd_P]
        have hx_rew : x = (a + dOf r) + t * P_sel := by dsimp only [x]; ring
        rw [hx_rew, Nat.add_mul_mod_self_right, hd_mod r hr_lt]
      -- Congruence mod P_rem: P_sel * (((a + dOf r) * v % P_rem + t) % P_rem) ≡ x [MOD P_rem]
      have hx_mod_rem : (P_sel * ((((a + dOf r) * v) % P_rem + t) % P_rem)) % P_rem = (x % P) % P_rem := by
        have hPrem_dvd_P : P_rem ∣ P := hP_eq ▸ dvd_mul_left P_rem P_sel
        rw [Nat.mod_mod_of_dvd x hPrem_dvd_P]
        have h1 : (P_sel * ((((a + dOf r) * v) % P_rem + t) % P_rem)) % P_rem =
            (P_sel * (((a + dOf r) * v) % P_rem + t)) % P_rem := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have h2 : (P_sel * (((a + dOf r) * v) % P_rem + t)) % P_rem =
            ((P_sel * v) * (a + dOf r) + P_sel * t) % P_rem := by
          rw [mul_add, Nat.add_mod, Nat.mul_mod P_sel (((a + dOf r) * v) % P_rem) P_rem,
            Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
          congr 1; ring
        have h3 : ((P_sel * v) * (a + dOf r) + P_sel * t) % P_rem =
            (1 * (a + dOf r) + P_sel * t) % P_rem := by
          rw [Nat.add_mod, Nat.mul_mod (P_sel * v), hv, ← Nat.mul_mod, ← Nat.add_mod]
        rw [h1, h2, h3]
        congr 1; dsimp only [x]; ring
      -- Now match divisibilities for Q_sel and Q_rem
      have hsel_iff : (∀ q ∈ Q_sel, ¬ (q ∣ (step * (x % P) + b₁)) ∧ ¬ (q ∣ (step * (x % P) + b₂))) ↔
          (∀ q ∈ Q_sel, ¬ (q ∣ (step * r + b₁)) ∧ ¬ (q ∣ (step * r + b₂))) := by
        refine forall₂_congr fun q hq => ?_
        have hqP : q ∣ P_sel := Finset.dvd_prod_of_mem (fun z : ℕ => z) hq
        have hmq : (x % P) % q = r % q := by rw [← Nat.mod_mod_of_dvd (x % P) hqP, hx_mod_sel]
        have hd1 : (q ∣ (step * (x % P) + b₁)) ↔ (q ∣ (step * r + b₁)) := by
          rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
            Nat.add_mod, Nat.mul_mod step (x % P), hmq, ← Nat.mul_mod, ← Nat.add_mod]
        have hd2 : (q ∣ (step * (x % P) + b₂)) ↔ (q ∣ (step * r + b₂)) := by
          rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
            Nat.add_mod, Nat.mul_mod step (x % P), hmq, ← Nat.mul_mod, ← Nat.add_mod]
        exact and_congr (not_congr hd1) (not_congr hd2)
      set y := (((a + dOf r) * v) % P_rem + t) % P_rem
      have hrem_iff : (∀ q ∈ Q_rem, ¬ (q ∣ (step * (x % P) + b₁)) ∧ ¬ (q ∣ (step * (x % P) + b₂))) ↔
          (∀ q ∈ Q_rem, ¬ (q ∣ ((step * P_sel) * y + b₁)) ∧ ¬ (q ∣ ((step * P_sel) * y + b₂))) := by
        refine forall₂_congr fun q hq => ?_
        have hqP : q ∣ P_rem := Finset.dvd_prod_of_mem (fun z : ℕ => z) hq
        have hmq : (P_sel * y) % q = (x % P) % q := by
          rw [← Nat.mod_mod_of_dvd (P_sel * y) hqP, hx_mod_rem, Nat.mod_mod_of_dvd (x % P) hqP]
        have hd1 : (q ∣ (step * (x % P) + b₁)) ↔ (q ∣ ((step * P_sel) * y + b₁)) := by
          rw [mul_assoc, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
            Nat.add_mod, Nat.mul_mod step (x % P), ← hmq, ← Nat.mul_mod, ← Nat.add_mod]
        have hd2 : (q ∣ (step * (x % P) + b₂)) ↔ (q ∣ ((step * P_sel) * y + b₂)) := by
          rw [mul_assoc, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
            Nat.add_mod, Nat.mul_mod step (x % P), ← hmq, ← Nat.mul_mod, ← Nat.add_mod]
        exact and_congr (not_congr hd1) (not_congr hd2)
      have hunion_iff : (∀ q ∈ Q, ¬ (q ∣ (step * (x % P) + b₁)) ∧ ¬ (q ∣ (step * (x % P) + b₂))) ↔
          ((∀ q ∈ Q_sel, ¬ (q ∣ (step * r + b₁)) ∧ ¬ (q ∣ (step * r + b₂))) ∧
           (∀ q ∈ Q_rem, ¬ (q ∣ ((step * P_sel) * y + b₁)) ∧ ¬ (q ∣ ((step * P_sel) * y + b₂)))) := by
        rw [← hsel_iff, ← hrem_iff]
        constructor
        · intro h; exact ⟨fun q hq => h q (Finset.mem_union_left _ hq), fun q hq => h q (Finset.mem_union_right _ hq)⟩
        · rintro ⟨h1, h2⟩ q hq
          rcases Finset.mem_union.mp hq with hq1 | hq2
          · exact h1 q hq1
          · exact h2 q hq2
      unfold f_all f_ch harmonicBothOpenInd
      by_cases hs : ∀ q ∈ Q_sel, ¬ (q ∣ (step * r + b₁)) ∧ ¬ (q ∣ (step * r + b₂))
      · by_cases hr' : ∀ q ∈ Q_rem, ¬ (q ∣ ((step * P_sel) * y + b₁)) ∧ ¬ (q ∣ ((step * P_sel) * y + b₂))
        · have hall : ∀ q ∈ Q, ¬ (q ∣ (step * (x % P) + b₁)) ∧ ¬ (q ∣ (step * (x % P) + b₂)) :=
            hunion_iff.mpr ⟨hs, hr'⟩
          simp only [eq_true hs, eq_true hr', eq_true hall, ↓reduceIte, mul_one]
        · have hnot : ¬ (∀ q ∈ Q, ¬ (q ∣ (step * (x % P) + b₁)) ∧ ¬ (q ∣ (step * (x % P) + b₂))) :=
            fun h => hr' (hunion_iff.mp h).2
          simp only [eq_true hs, eq_false hr', eq_false hnot, ↓reduceIte, mul_zero]
      · have hnot : ¬ (∀ q ∈ Q, ¬ (q ∣ (step * (x % P) + b₁)) ∧ ¬ (q ∣ (step * (x % P) + b₂))) :=
          fun h => hs (hunion_iff.mp h).1
        simp only [eq_false hs, eq_false hnot, ↓reduceIte, zero_mul]
    rw [hwin_prod]
    have hrewrite_sum : (∑ r ∈ Finset.range P_sel, ∑ t ∈ Finset.range m,
        f_all ((a + (t * P_sel + dOf r)) % P)) =
        ∑ r ∈ Finset.range P_sel,
          if harmonicBothOpenInd Q_sel step b₁ b₂ r = 1 then
            slidingWindowCount P_rem m f_ch (((a + dOf r) * v) % P_rem)
          else 0 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.sum_congr rfl fun t _ => hterm_factor r hr t, ← Finset.mul_sum]
      change harmonicBothOpenInd Q_sel step b₁ b₂ r *
        slidingWindowCount P_rem m f_ch (((a + dOf r) * v) % P_rem) = _
      unfold harmonicBothOpenInd
      by_cases ho : ∀ q ∈ Q_sel, ¬ (q ∣ (step * r + b₁)) ∧ ¬ (q ∣ (step * r + b₂))
      · simp only [eq_true ho, ↓reduceIte, one_mul]
      · simp only [eq_false ho, ↓reduceIte, zero_mul, zero_ne_one]
    rw [hrewrite_sum, ← Finset.sum_filter]
    rfl
  · -- Part 3: Injectivity of r ↦ ((a + dOf r) * v) % P_rem on Finset.range P_sel when P_sel ≤ P_rem!
    intro hle a r1 hr1 r2 hr2 heq
    set dOf : ℕ → ℕ := fun r => (r + P_sel - a % P_sel) % P_sel
    have hd_mod : ∀ r < P_sel, (a + dOf r) % P_sel = r := by
      intro r hr
      have ha_lt : a % P_sel < P_sel := Nat.mod_lt a hPsel_pos
      have hsub : r + P_sel - a % P_sel + a % P_sel = r + P_sel := Nat.sub_add_cancel (by linarith)
      dsimp only [dOf]
      calc (a + (r + P_sel - a % P_sel) % P_sel) % P_sel
          = (a % P_sel + (r + P_sel - a % P_sel) % P_sel % P_sel) % P_sel := Nat.add_mod _ _ P_sel
        _ = (a % P_sel % P_sel + (r + P_sel - a % P_sel) % P_sel) % P_sel := by rw [Nat.mod_mod, Nat.mod_mod]
        _ = (a % P_sel + (r + P_sel - a % P_sel)) % P_sel := (Nat.add_mod _ _ P_sel).symm
        _ = (r + P_sel) % P_sel := by rw [add_comm, hsub]
        _ = r % P_sel := Nat.add_mod_right r P_sel
        _ = r := Nat.mod_eq_of_lt hr
    have hmul_eq : (a + dOf r1) % P_rem = (a + dOf r2) % P_rem := by
      have h1 : (P_sel * (((a + dOf r1) * v) % P_rem)) % P_rem = (a + dOf r1) % P_rem := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
          show P_sel * ((a + dOf r1) * v) = (P_sel * v) * (a + dOf r1) by ring,
          Nat.mul_mod (P_sel * v), hv, ← Nat.mul_mod, one_mul]
      have h2 : (P_sel * (((a + dOf r2) * v) % P_rem)) % P_rem = (a + dOf r2) % P_rem := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
          show P_sel * ((a + dOf r2) * v) = (P_sel * v) * (a + dOf r2) by ring,
          Nat.mul_mod (P_sel * v), hv, ← Nat.mul_mod, one_mul]
      rw [← h1, ← h2]; exact congrArg (fun z => (P_sel * z) % P_rem) heq
    have hd1_lt : dOf r1 < P_rem := lt_of_lt_of_le (Nat.mod_lt _ hPsel_pos) hle
    have hd2_lt : dOf r2 < P_rem := lt_of_lt_of_le (Nat.mod_lt _ hPsel_pos) hle
    have hd_eq : dOf r1 = dOf r2 := by
      have hle_eq : ∀ u w : ℕ, u ≤ w → w < P_rem → (a + u) % P_rem = (a + w) % P_rem → u = w := by
        intro u w huw hw hm
        have hsum : (a + u) + (w - u) = a + w := by linarith [Nat.sub_add_cancel huw]
        have h1' : (a + u) % P_rem = ((a + u) + (w - u)) % P_rem := by rw [hsum, hm]
        have h2' : ((a + u) % P_rem + (w - u) % P_rem) % P_rem = (a + u) % P_rem := by
          rw [← Nat.add_mod, ← h1']
        have hlt1 : (a + u) % P_rem < P_rem := Nat.mod_lt _ hPrem_pos
        have hlt2 : (w - u) % P_rem < P_rem := Nat.mod_lt _ hPrem_pos
        have hdvd : P_rem ∣ w - u := by
          by_cases hs : (a + u) % P_rem + (w - u) % P_rem < P_rem
          · rw [Nat.mod_eq_of_lt hs] at h2'; exact Nat.dvd_of_mod_eq_zero (by linarith)
          · have hge := Nat.le_of_not_gt hs
            have hsub_lt : (a + u) % P_rem + (w - u) % P_rem - P_rem < P_rem := by
              linarith [Nat.sub_add_cancel hge]
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at h2'
            linarith [Nat.sub_add_cancel hge]
        have hlt_sub : w - u < P_rem := lt_of_le_of_lt (Nat.sub_le w u) hw
        have h0 : w - u = 0 := by
          rcases eq_or_lt_of_le (Nat.zero_le (w - u)) with hz | hpos
          · exact hz.symm
          · exfalso; linarith [Nat.le_of_dvd hpos hdvd]
        linarith [Nat.sub_add_cancel huw]
      rcases le_total (dOf r1) (dOf r2) with h12 | h21
      · exact hle_eq _ _ h12 hd2_lt hmul_eq
      · exact (hle_eq _ _ h21 hd1_lt hmul_eq.symm).symm
    have h1 := hd_mod r1 (Finset.mem_range.mp (Finset.mem_coe.mp hr1))
    have h2 := hd_mod r2 (Finset.mem_range.mp (Finset.mem_coe.mp hr2))
    rw [hd_eq] at h1; exact h1.symm.trans h2

/-- **`R11.4`:** FTDM Channel-Selection Pigeonhole & Cauchy–Schwarz Pointwise Cardinality Bounds
    (Valid for EVERY Window Shift `a : ℕ`, Including the Exact Physical Origin `a = 0`!):
    For ANY selected subset of live FTDM channels `S_ch ⊆ liveFTDMChannels Q_sel step b₁ b₂` with `P_sel ≤ P_rem`:
    1. **Exact Channel-Selection Monotonicity:** `N_sel(a) ≤ slidingWindowCount P (m * P_sel) f_all a`;
    2. **Channel-Bank Pigeonhole Origin-Window Lower Bound:**
       `S_ch.card ≤ N_sel(a) + |S_zero(m; Q_rem)|` (so `|S_zero(m; Q_rem)| < S_ch.card ⇒ 1 ≤ N_Tw(a)` for EVERY `a`!);
    3. **Channel-Bank Cauchy–Schwarz Two-Sided Pointwise Cardinality Bound:**
       `(P_rem * N_sel(a) - m * S_ch.card * Tw_rem)^2 ≤ S_ch.card * Var(m; Q_rem)`
       (so `Var(m; Q_rem) < S_ch.card * (m * Tw_rem)^2 ⇒ 1 ≤ N_sel(a) ≤ N_Tw(a)` for EVERY `a` —
        sharpening direct `R6.5` Zero-Desert by a factor of `S_ch.card` (`Tw_sel`), up to `77×` in Probe 17B!);
    4. **Sub-Poisson Slack Specialization (`0 ≤ Slack(m; Q_rem)`):**
       `(P_rem * N_sel(a) - m * S_ch.card * Tw_rem)^2 ≤ P_rem^2 * m * S_ch.card * Tw_rem`,
       and `P_rem^2 < m * S_ch.card * Tw_rem ⇒ 1 ≤ N_sel(a) ≤ N_Tw(a)` for EVERY `a`! -/
theorem ftdm_channel_selection_pigeonhole_and_cauchy_schwarz_origin_bounds
    (Q_sel Q_rem S_ch : Finset ℕ) {step b₁ b₂ m v : ℕ}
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
    let S_zero_rem := (Finset.range P_rem).filter (fun u => slidingWindowCount P_rem m f_ch u = 0)
    N_sel ≤ slidingWindowCount P (m * P_sel) f_all a ∧
    S_ch.card ≤ N_sel + S_zero_rem.card ∧
    ((P_rem : ℤ) * (N_sel : ℤ) - (m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ)) ^ 2 ≤
      (S_ch.card : ℤ) * windowClippingVarianceInt P_rem m f_ch ∧
    (windowClippingVarianceInt P_rem m f_ch < (S_ch.card : ℤ) * ((m : ℤ) * (Tw_rem : ℤ)) ^ 2 →
      1 ≤ N_sel ∧ 1 ≤ slidingWindowCount P (m * P_sel) f_all a) ∧
    (0 ≤ subPoissonSlackInt P_rem m Tw_rem f_ch →
      ((P_rem : ℤ) * (N_sel : ℤ) - (m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ)) ^ 2 ≤
        (P_rem : ℤ) ^ 2 * (m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ) ∧
      (P_rem ^ 2 < m * S_ch.card * Tw_rem → 1 ≤ N_sel ∧ 1 ≤ slidingWindowCount P (m * P_sel) f_all a)) := by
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
  set S_zero_rem := (Finset.range P_rem).filter (fun u => slidingWindowCount P_rem m f_ch u = 0)
  have hPsel_pos : 0 < P_sel := Finset.prod_pos fun q hq => (hQsel q hq).1.pos
  have hPrem_pos : 0 < P_rem := Finset.prod_pos fun q hq => (hQrem q hq).1.pos
  -- Step 1: Extract R11.3 decomposition with some v₀, and show shiftOf with ANY v satisfying hv gives identical shifts!
  obtain ⟨_, v₀, hv₀, hdecomp₀, hinj₀⟩ :=
    ftdm_channel_bank_exact_decomposition_and_distinct_shifts Q_sel Q_rem (m := m) hdisj hb hQsel hQrem
  have hv_eq_mod : v % P_rem = v₀ % P_rem := by
    have h1 : (P_sel * v) % P_rem = (P_sel * v₀) % P_rem := hv.trans hv₀.symm
    have h2 : ((P_sel * v₀) * v) % P_rem = ((P_sel * v) * v₀) % P_rem := by
      congr 1; ring
    rw [Nat.mul_mod (P_sel * v₀), hv₀, ← Nat.mul_mod, one_mul,
      Nat.mul_mod (P_sel * v), hv, ← Nat.mul_mod, one_mul] at h2
    exact h2
  have hshift_eq : ∀ r : ℕ, shiftOf r = ((a + (r + P_sel - a % P_sel) % P_sel) * v₀) % P_rem := by
    intro r; dsimp only [shiftOf]
    rw [Nat.mul_mod _ v, hv_eq_mod, ← Nat.mul_mod]
  have hN_full_eq : slidingWindowCount P (m * P_sel) f_all a =
      ∑ r ∈ liveFTDMChannels Q_sel step b₁ b₂, slidingWindowCount P_rem m f_ch (shiftOf r) := by
    rw [hdecomp₀ a]
    exact Finset.sum_congr rfl fun r _ => by rw [hshift_eq r]
  have hN_le_full : N_sel ≤ slidingWindowCount P (m * P_sel) f_all a := by
    rw [hN_full_eq]
    exact Finset.sum_le_sum_of_subset hSch
  -- Step 2: Injectivity of shiftOf on S_ch into Finset.range P_rem
  have hSch_sub_rng : S_ch ⊆ Finset.range P_sel :=
    Finset.Subset.trans hSch (Finset.filter_subset _ _)
  have hshift_inj : Set.InjOn shiftOf (S_ch : Set ℕ) := by
    intro r1 hr1 r2 hr2 heq
    rw [hshift_eq r1, hshift_eq r2] at heq
    exact hinj₀ hPle a (hSch_sub_rng hr1) (hSch_sub_rng hr2) heq
  have himg_sub : S_ch.image shiftOf ⊆ Finset.range P_rem := by
    intro u hu
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_range.mpr (Nat.mod_lt _ hPrem_pos)
  -- Step 3: Pigeonhole lower bound S_ch.card ≤ N_sel + S_zero_rem.card
  have hpig : S_ch.card ≤ N_sel + S_zero_rem.card := by
    set S_pos := S_ch.filter (fun r => 0 < slidingWindowCount P_rem m f_ch (shiftOf r))
    set S_zer := S_ch.filter (fun r => slidingWindowCount P_rem m f_ch (shiftOf r) = 0)
    have hdisj_pz : Disjoint S_pos S_zer :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
    have hunion_pz : S_pos ∪ S_zer = S_ch := by
      ext r; simp only [S_pos, S_zer, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases Nat.eq_zero_or_pos (slidingWindowCount P_rem m f_ch (shiftOf r)) with hz | hp
        · exact Or.inr ⟨h, hz⟩
        · exact Or.inl ⟨h, hp⟩
    have hcard_split : S_ch.card = S_pos.card + S_zer.card := by
      rw [← hunion_pz, Finset.card_union_of_disjoint hdisj_pz]
    have hpos_le : S_pos.card ≤ N_sel := by
      calc S_pos.card = ∑ _r ∈ S_pos, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ r ∈ S_pos, slidingWindowCount P_rem m f_ch (shiftOf r) :=
            Finset.sum_le_sum fun r hr => Nat.succ_le_of_lt (Finset.mem_filter.mp hr).2
        _ ≤ N_sel := Finset.sum_le_sum_of_subset (Finset.filter_subset _ S_ch)
    have hzer_le : S_zer.card ≤ S_zero_rem.card := by
      have himg_z : S_zer.image shiftOf ⊆ S_zero_rem := by
        intro u hu
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hPrem_pos),
          (Finset.mem_filter.mp hr).2⟩
      have hinj_z : Set.InjOn shiftOf (S_zer : Set ℕ) :=
        hshift_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ S_ch))
      rw [← Finset.card_image_of_injOn hinj_z]
      exact Finset.card_le_card himg_z
    linarith
  -- Step 4: Cauchy-Schwarz two-sided pointwise cardinality bound!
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
  have hcs_1 : ((P_rem : ℤ) * (N_sel : ℤ) - (m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ)) ^ 2 ≤
      (S_ch.card : ℤ) * ∑ r ∈ S_ch, (g (shiftOf r)) ^ 2 := by
    rw [← hsum_g]
    exact finset_sq_sum_le_card_mul_sum_sq S_ch (fun r => g (shiftOf r))
  have hsub_var : (∑ r ∈ S_ch, (g (shiftOf r)) ^ 2) ≤ windowClippingVarianceInt P_rem m f_ch := by
    rw [← Finset.sum_image (f := fun u => (g u) ^ 2) hshift_inj]
    unfold windowClippingVarianceInt
    rw [hSf_rem]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun u _ _ => sq_nonneg _
  have hcs : ((P_rem : ℤ) * (N_sel : ℤ) - (m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ)) ^ 2 ≤
      (S_ch.card : ℤ) * windowClippingVarianceInt P_rem m f_ch :=
    le_trans hcs_1 (mul_le_mul_of_nonneg_left hsub_var (Nat.cast_nonneg S_ch.card))
  have hpos_of_var_lt : windowClippingVarianceInt P_rem m f_ch <
      (S_ch.card : ℤ) * ((m : ℤ) * (Tw_rem : ℤ)) ^ 2 →
      1 ≤ N_sel ∧ 1 ≤ slidingWindowCount P (m * P_sel) f_all a := by
    intro hlt
    have hN_pos : 1 ≤ N_sel := by
      by_contra h0
      have hN0 : N_sel = 0 := Nat.eq_zero_of_not_pos h0
      rw [hN0, Nat.cast_zero, mul_zero, zero_sub, neg_sq] at hcs
      have hSc_pos : (0 : ℤ) < (S_ch.card : ℤ) := by
        by_contra hSc0
        have hSc_eq : (S_ch.card : ℤ) = 0 := le_antisymm (not_lt.mp hSc0) (Nat.cast_nonneg _)
        rw [hSc_eq, zero_mul] at hlt
        have hvar_nn : (0 : ℤ) ≤ windowClippingVarianceInt P_rem m f_ch :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      have hsq_eq : ((m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ)) ^ 2 =
          (S_ch.card : ℤ) * ((S_ch.card : ℤ) * ((m : ℤ) * (Tw_rem : ℤ)) ^ 2) := by ring
      rw [hsq_eq] at hcs
      have hlt_mul := mul_lt_mul_of_pos_left hlt hSc_pos
      linarith
    exact ⟨hN_pos, le_trans hN_pos hN_le_full⟩
  refine ⟨hN_le_full, hpig, hcs, hpos_of_var_lt, fun hslack => ?_⟩
  have hvar_le : windowClippingVarianceInt P_rem m f_ch ≤ (P_rem : ℤ) ^ 2 * (m : ℤ) * (Tw_rem : ℤ) := by
    unfold subPoissonSlackInt at hslack; linarith
  have hcs_sp : ((P_rem : ℤ) * (N_sel : ℤ) - (m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ)) ^ 2 ≤
      (P_rem : ℤ) ^ 2 * (m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ) := by
    have h1 := le_trans hcs (mul_le_mul_of_nonneg_left hvar_le (Nat.cast_nonneg S_ch.card))
    have hrew : (S_ch.card : ℤ) * ((P_rem : ℤ) ^ 2 * (m : ℤ) * (Tw_rem : ℤ)) =
        (P_rem : ℤ) ^ 2 * (m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ) := by ring
    linarith
  refine ⟨hcs_sp, fun hPrem_lt => hpos_of_var_lt ?_⟩
  have hm_pos : 0 < m := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_mul, zero_mul] at hPrem_lt
    exact Nat.not_lt_zero _ hPrem_lt
  have hTw_pos : 0 < Tw_rem := Finset.prod_pos fun q hq => by
    have hq5 := (hQrem q hq).2.1
    linarith [Nat.sub_add_cancel (show 2 ≤ q by linarith)]
  have hmTw_pos : (0 : ℤ) < (m : ℤ) * (Tw_rem : ℤ) := by
    exact_mod_cast Nat.mul_pos hm_pos hTw_pos
  have hlt_z : (P_rem : ℤ) ^ 2 < (m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ) := by exact_mod_cast hPrem_lt
  have hmul := mul_lt_mul_of_pos_right hlt_z hmTw_pos
  have hrew1 : (P_rem : ℤ) ^ 2 * ((m : ℤ) * (Tw_rem : ℤ)) =
      (P_rem : ℤ) ^ 2 * (m : ℤ) * (Tw_rem : ℤ) := by ring
  have hrew2 : (m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ) * ((m : ℤ) * (Tw_rem : ℤ)) =
      (S_ch.card : ℤ) * ((m : ℤ) * (Tw_rem : ℤ)) ^ 2 := by ring
  linarith


end

#print axioms centeredPairWave_eq_neg_ftdm_depthBand_and_wOrth_frame
#print axioms ftdm_multiStrand_parseval_and_frame_lock_mode_vanishing
#print axioms ftdm_channel_bank_exact_decomposition_and_distinct_shifts
#print axioms ftdm_channel_selection_pigeonhole_and_cauchy_schwarz_origin_bounds

end ExactFlickerTheorem.TwinPrimes.Research.Gate3FTDMChannelBankSelection
