module

public import TwinPrimes.Research.PolignacCubeFloorAndQuadraticCovariance
public import TwinPrimes.Research.Gate3SlackAndGate4Korial3SiegelParity
public import FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Gate3FTDMChannelSelectionAndGate4CharacterBridge

open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor
open ExactFlickerTheorem.TwinPrimes.Research.PolignacCubeFloorAndQuadraticCovariance
open ExactFlickerTheorem.TwinPrimes.Research.HarmonicAntiSyncFourSpeciesCRT
open ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionAndWindowVariance
open ExactFlickerTheorem.TwinPrimes.Research.Gate23FubiniCancellationAndSubPoissonBounds
open ExactFlickerTheorem.TwinPrimes.Research.HarmonicParsevalAndSubPoissonInheritance
open ExactFlickerTheorem.TwinPrimes.Research.Gate3CrossRailCorrelationAndResonantBounds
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

-- ============================================================================
-- SECTION 3: GATE 4 DEEPENING — JACOBSTHAL 4-CHANNEL CARDINALITY, EXACT
--            KORIAL-3 BILATERAL SPLIT CONSERVATION & GATE 3 × GATE 4 SYNERGY
-- ============================================================================

/-- Discrete odd-prime quadratic Dirichlet character `χ : ℕ → ℤ` (abstracting the Legendre symbol
    `(· / D)` with ZERO `ℝ`/`ℂ` or heavy `ZMod` dependencies). -/
structure IsPrimeQuadChar (D : ℕ) (χ : ℕ → ℤ) : Prop where
  hprime : Nat.Prime D
  hodd : 3 ≤ D
  hone : χ 1 = 1
  hmul : ∀ a b : ℕ, χ (a * b) = χ a * χ b
  hvals : ∀ n : ℕ, χ n = -1 ∨ χ n = 0 ∨ χ n = 1
  hper : ∀ n : ℕ, χ (n % D) = χ n
  hzero_iff : ∀ n : ℕ, D ∣ n ↔ χ n = 0
  hsum_zero : (∑ x ∈ Finset.range D, χ x) = 0

/-- Exact `D`-periodic residue channel selected by `(χ(step·j + b₁), χ(step·j + b₂)) = (ε₁, ε₂)`. -/
def charChannelResidues (D step b₁ b₂ : ℕ) (χ : ℕ → ℤ) (ε₁ ε₂ : ℤ) : Finset ℕ :=
  (Finset.range D).filter (fun j => χ (step * j + b₁) = ε₁ ∧ χ (step * j + b₂) = ε₂)

/-- Helper: `mul_cancel_mod` for `ℕ` when `(a * ainv) % D = 1`. -/
private theorem nat_mul_inv_cancel_mod {D a ainv u : ℕ} (hinv : (a * ainv) % D = 1) :
    (ainv * (a * u)) % D = u % D := by
  rw [show ainv * (a * u) = (a * ainv) * u by ring,
    Nat.mul_mod (a * ainv) u D, hinv, one_mul, Nat.mod_mod]

private theorem jacobsthal_prime_quad_char_sum_aux
    {D g : ℕ} {χ : ℕ → ℤ} (hχ : IsPrimeQuadChar D χ) (hgap : ¬ (D ∣ g)) :
    (∑ x ∈ Finset.range D, χ x * χ (x + g)) = -1 := by
  have hD_pos : 0 < D := hχ.hprime.pos
  have h1_lt_D : 1 < D := by linarith [hχ.hodd]
  have hχ_mod_eq : ∀ u w : ℕ, u % D = w % D → χ u = χ w := by
    intro u w hm; rw [← hχ.hper u, ← hχ.hper w, hm]
  have hcop_nz : ∀ x : ℕ, 0 < x → x < D → Nat.Coprime x D := by
    intro x hx0 hxD
    exact (hχ.hprime.coprime_iff_not_dvd.mpr fun hd => by linarith [Nat.le_of_dvd hx0 hd]).symm
  have hinv_exists : ∀ x : ℕ, 0 < x → x < D → ∃ y : ℕ, y < D ∧ (x * y) % D = 1 := by
    intro x hx0 hxD
    obtain ⟨v, hv⟩ := exists_nat_mod_inv (hcop_nz x hx0 hxD)
    refine ⟨v % D, Nat.mod_lt v hD_pos, ?_⟩
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hv, Nat.mod_eq_of_lt h1_lt_D]
  have hcop_g : Nat.Coprime g D := (hχ.hprime.coprime_iff_not_dvd.mpr hgap).symm
  obtain ⟨ginv, hginv_raw⟩ := exists_nat_mod_inv hcop_g
  have hginv : (g * ginv) % D = 1 := by rw [hginv_raw, Nat.mod_eq_of_lt h1_lt_D]
  have h0_mem : 0 ∈ Finset.range D := Finset.mem_range.mpr hD_pos
  have h1_mem : 1 ∈ Finset.range D := Finset.mem_range.mpr h1_lt_D
  have hχ0 : χ 0 = 0 := (hχ.hzero_iff 0).mp (dvd_zero D)
  rw [← Finset.add_sum_erase _ _ h0_mem, hχ0, zero_mul, zero_add]
  set invF : ℕ → ℕ := fun x =>
    if h : 0 < x ∧ x < D then Classical.choose (hinv_exists x h.1 h.2) else 0
  have hinv_spec : ∀ x ∈ (Finset.range D).erase 0, invF x < D ∧ (x * invF x) % D = 1 := by
    intro x hx
    have hx0 : 0 < x := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hx)
    have hxD : x < D := Finset.mem_range.mp (Finset.mem_of_mem_erase hx)
    dsimp only [invF]
    have hcond : 0 < x ∧ x < D := ⟨hx0, hxD⟩
    simp only [eq_true hcond, ↓reduceDIte]
    exact Classical.choose_spec (hinv_exists x hx0 hxD)
  have hbij : (∑ x ∈ (Finset.range D).erase 0, χ x * χ (x + g)) =
      ∑ y ∈ (Finset.range D).erase 1, χ y := by
    refine Finset.sum_bij (fun x _ => (1 + g * invF x) % D) ?_ ?_ ?_ ?_
    · intro x hx
      have hlt : (1 + g * invF x) % D < D := Nat.mod_lt _ hD_pos
      have hne1 : (1 + g * invF x) % D ≠ 1 := by
        intro heq
        have h1 : (1 + (g * invF x) % D) % D = 1 := by
          rw [Nat.add_mod 1 ((g * invF x) % D), Nat.mod_mod, ← Nat.add_mod]; exact heq
        have hr_lt : (g * invF x) % D < D := Nat.mod_lt _ hD_pos
        have hsub : D ∣ g * invF x := by
          by_cases hs : 1 + (g * invF x) % D < D
          · rw [Nat.mod_eq_of_lt hs] at h1; exact Nat.dvd_of_mod_eq_zero (by linarith)
          · have hge := Nat.le_of_not_gt hs
            have hsub_lt : 1 + (g * invF x) % D - D < D := by linarith [Nat.sub_add_cancel hge]
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at h1
            linarith [Nat.sub_add_cancel hge]
        have hinv_dvd : D ∣ invF x := hcop_g.symm.dvd_of_dvd_mul_left hsub
        have h1mod := (hinv_spec x hx).2
        have h0mod : (x * invF x) % D = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hinv_dvd x)
        linarith
      exact Finset.mem_erase.mpr ⟨hne1, Finset.mem_range.mpr hlt⟩
    · intro x1 hx1 x2 hx2 heq
      have hspec1 := hinv_spec x1 hx1
      have hspec2 := hinv_spec x2 hx2
      have hmul_eq : (g * invF x1) % D = (g * invF x2) % D := by
        have hstep : ∀ u w : ℕ, u < D → w < D → (1 + u) % D = (1 + w) % D → u = w := by
          intro u w hu hw hm
          by_cases h1u : 1 + u < D <;> by_cases h1w : 1 + w < D
          · rw [Nat.mod_eq_of_lt h1u, Nat.mod_eq_of_lt h1w] at hm; linarith
          · have hwD : 1 + w = D := by linarith [Nat.le_of_not_gt h1w]
            rw [Nat.mod_eq_of_lt h1u, hwD, Nat.mod_self] at hm; linarith
          · have huD : 1 + u = D := by linarith [Nat.le_of_not_gt h1u]
            rw [huD, Nat.mod_self, Nat.mod_eq_of_lt h1w] at hm; linarith
          · linarith [Nat.le_of_not_gt h1u, Nat.le_of_not_gt h1w]
        have heq' : (1 + (g * invF x1) % D) % D = (1 + (g * invF x2) % D) % D := by
          rw [Nat.add_mod 1 ((g * invF x1) % D), Nat.mod_mod, ← Nat.add_mod,
            Nat.add_mod 1 ((g * invF x2) % D), Nat.mod_mod, ← Nat.add_mod]
          exact heq
        exact hstep _ _ (Nat.mod_lt _ hD_pos) (Nat.mod_lt _ hD_pos) heq'
      have hinv_eq : invF x1 = invF x2 := by
        have h1 : (ginv * ((g * invF x1) % D)) % D = invF x1 := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, nat_mul_inv_cancel_mod hginv,
            Nat.mod_eq_of_lt hspec1.1]
        have h2 : (ginv * ((g * invF x2) % D)) % D = invF x2 := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, nat_mul_inv_cancel_mod hginv,
            Nat.mod_eq_of_lt hspec2.1]
        rw [← h1, ← h2, hmul_eq]
      have hx1_lt : x1 < D := Finset.mem_range.mp (Finset.mem_of_mem_erase hx1)
      have hx2_lt : x2 < D := Finset.mem_range.mp (Finset.mem_of_mem_erase hx2)
      have h1 : (x1 * (x2 * invF x1)) % D = x1 := by
        rw [hinv_eq, Nat.mul_mod x1, hspec2.2, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hx1_lt]
      have h2 : (x1 * (x2 * invF x1)) % D = x2 := by
        rw [show x1 * (x2 * invF x1) = x2 * (x1 * invF x1) by ring,
          Nat.mul_mod x2, hspec1.2, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hx2_lt]
      exact h1.symm.trans h2
    · intro y hy
      have hy_ne1 : y ≠ 1 := Finset.ne_of_mem_erase hy
      have hy_lt : y < D := Finset.mem_range.mp (Finset.mem_of_mem_erase hy)
      set d := (y + D - 1) % D
      have hd_pos : 0 < d := by
        dsimp only [d]
        rcases Nat.eq_zero_or_pos y with rfl | hypos
        · have hD1_lt : D - 1 < D := Nat.sub_lt hD_pos (by norm_num)
          have hD1_add : D - 1 + 1 = D := Nat.sub_add_cancel (by linarith)
          rw [zero_add, Nat.mod_eq_of_lt hD1_lt]; linarith
        · have hy1_add : y - 1 + 1 = y := Nat.sub_add_cancel hypos
          have hy1_lt : y - 1 < D := lt_of_le_of_lt (Nat.sub_le y 1) hy_lt
          have hsub_eq : y + D - 1 = D + (y - 1) := by
            apply Nat.sub_eq_of_eq_add; linarith
          rw [hsub_eq, Nat.add_mod_left, Nat.mod_eq_of_lt hy1_lt]
          have hy2 : 2 ≤ y := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hypos) with h1 | hgt
            · exact False.elim (hy_ne1 h1.symm)
            · exact Nat.succ_le_of_lt hgt
          linarith
      have hd_lt : d < D := Nat.mod_lt _ hD_pos
      have h1d : (1 + d) % D = y := by
        dsimp only [d]
        rcases Nat.eq_zero_or_pos y with rfl | hypos
        · have hD1_lt : D - 1 < D := Nat.sub_lt hD_pos (by norm_num)
          rw [zero_add, Nat.mod_eq_of_lt hD1_lt, Nat.add_sub_of_le (by linarith : 1 ≤ D), Nat.mod_self]
        · have hy1_add : y - 1 + 1 = y := Nat.sub_add_cancel hypos
          have hy1_lt : y - 1 < D := lt_of_le_of_lt (Nat.sub_le y 1) hy_lt
          have hsub_eq : y + D - 1 = D + (y - 1) := by
            apply Nat.sub_eq_of_eq_add; linarith
          rw [hsub_eq, Nat.add_mod_left, Nat.mod_eq_of_lt hy1_lt,
            show 1 + (y - 1) = y by linarith, Nat.mod_eq_of_lt hy_lt]
      obtain ⟨dinv, _, hdinv_mul⟩ := hinv_exists d hd_pos hd_lt
      set x := (g * dinv) % D
      have hx_lt : x < D := Nat.mod_lt _ hD_pos
      have hx_ne0 : x ≠ 0 := by
        intro h0
        have hdvd : D ∣ g * dinv := Nat.dvd_of_mod_eq_zero h0
        have hdi : D ∣ dinv := hcop_g.symm.dvd_of_dvd_mul_left hdvd
        have h0m : (d * dinv) % D = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdi d)
        linarith
      have hx_mem : x ∈ (Finset.range D).erase 0 :=
        Finset.mem_erase.mpr ⟨hx_ne0, Finset.mem_range.mpr hx_lt⟩
      refine ⟨x, hx_mem, ?_⟩
      have hspec_x := hinv_spec x hx_mem
      have hgx : (g * invF x) % D = d := by
        have h1 : (x * (g * invF x)) % D = g % D := by
          rw [show x * (g * invF x) = g * (x * invF x) by ring,
            Nat.mul_mod g, hspec_x.2, mul_one, Nat.mod_mod]
        have h2 : (d * (x * (g * invF x))) % D = (d * g) % D := by
          rw [Nat.mul_mod d, h1, ← Nat.mul_mod]
        have h3 : (d * x) % D = g % D := by
          dsimp only [x]
          rw [Nat.mul_mod d (g * dinv % D) D, Nat.mod_mod (g * dinv) D, ← Nat.mul_mod d (g * dinv) D,
            show d * (g * dinv) = g * (d * dinv) by ring,
            Nat.mul_mod g (d * dinv) D, hdinv_mul, mul_one, Nat.mod_mod]
        have h4 : (d * (x * (g * invF x))) % D = (g * (g * invF x)) % D := by
          rw [← mul_assoc, Nat.mul_mod (d * x), h3, ← Nat.mul_mod]
        have h5 : (g * (g * invF x)) % D = (g * d) % D := by
          rw [← h4, h2, mul_comm d g]
        have h6 : (ginv * ((g * (g * invF x)) % D)) % D = (g * invF x) % D := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, nat_mul_inv_cancel_mod hginv]
        have h7 : (ginv * ((g * d) % D)) % D = d := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, nat_mul_inv_cancel_mod hginv,
            Nat.mod_eq_of_lt hd_lt]
        rw [← h6, h5, h7]
      have hadd_mod : (1 + g * invF x) % D = (1 + d) % D := by
        rw [Nat.add_mod 1 (g * invF x) D, hgx, ← Nat.mod_eq_of_lt hd_lt, ← Nat.add_mod 1 d D,
          Nat.mod_eq_of_lt hd_lt]
      rw [hadd_mod, h1d]
    · intro x hx
      have hspec := hinv_spec x hx
      have hprod1 : χ x * χ (invF x) = 1 := by
        rw [← hχ.hmul, ← hχ.hper (x * invF x), hspec.2, hχ.hone]
      have hχx_eq : χ x = χ (invF x) := by
        rcases hχ.hvals x with h | h | h <;> rcases hχ.hvals (invF x) with h' | h' | h' <;>
          rw [h, h'] at hprod1 <;> norm_num at hprod1 <;> linarith
      rw [hχx_eq, ← hχ.hmul]
      apply hχ_mod_eq
      rw [mul_add, Nat.add_mod, mul_comm (invF x) x, hspec.2, mul_comm (invF x) g,
        Nat.add_mod 1 (g * invF x), Nat.mod_eq_of_lt h1_lt_D, Nat.mod_mod]
  rw [hbij]
  have hsum1 := hχ.hsum_zero
  rw [← Finset.add_sum_erase _ _ h1_mem, hχ.hone] at hsum1
  linarith

private theorem quad_char_four_channel_card_aux
    {D step b₁ b₂ : ℕ} {χ : ℕ → ℤ} (hχ : IsPrimeQuadChar D χ)
    (hb : b₁ ≤ b₂) (hcop : Nat.Coprime step D) (hgap : ¬ (D ∣ (b₂ - b₁)))
    (hjac : (∑ x ∈ Finset.range D, χ x * χ (x + (b₂ - b₁))) = -1)
    {ε₁ ε₂ : ℤ} (hε1 : ε₁ = 1 ∨ ε₁ = -1) (hε2 : ε₂ = 1 ∨ ε₂ = -1) :
    4 * ((charChannelResidues D step b₁ b₂ χ ε₁ ε₂).card : ℤ) =
      (D : ℤ) - 2 - ε₁ * ε₂ - ε₂ * χ (b₂ - b₁) - ε₁ * χ (D - (b₂ - b₁) % D) := by
  set g := b₂ - b₁
  have hD_pos : 0 < D := hχ.hprime.pos
  have h1_lt_D : 1 < D := by linarith [hχ.hodd]
  have hχ_mod_eq : ∀ u w : ℕ, u % D = w % D → χ u = χ w := by
    intro u w hm; rw [← hχ.hper u, ← hχ.hper w, hm]
  obtain ⟨sinv, hsinv_raw⟩ := exists_nat_mod_inv hcop
  have hsinv : (step * sinv) % D = 1 := by rw [hsinv_raw, Nat.mod_eq_of_lt h1_lt_D]
  have hcard_bij : (charChannelResidues D step b₁ b₂ χ ε₁ ε₂).card =
      ((Finset.range D).filter (fun x => χ x = ε₁ ∧ χ (x + g) = ε₂)).card := by
    unfold charChannelResidues
    refine Finset.card_bij (fun j _ => (step * j + b₁) % D) ?_ ?_ ?_
    · intro j hj
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hD_pos), ?_, ?_⟩
      · rw [hχ.hper]; exact h1
      · have hmod : ((step * j + b₁) % D + g) % D = (step * j + b₂) % D := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, Nat.add_sub_of_le hb]
        rw [hχ_mod_eq _ _ hmod]; exact h2
    · intro j1 hj1 j2 hj2 heq
      have hj1_lt : j1 < D := Finset.mem_range.mp (Finset.mem_filter.mp hj1).1
      have hj2_lt : j2 < D := Finset.mem_range.mp (Finset.mem_filter.mp hj2).1
      have hstep_eq : (step * j1) % D = (step * j2) % D := by
        have hle_eq : ∀ u w : ℕ, u ≤ w → w < D → (u + b₁) % D = (w + b₁) % D → u = w := by
          intro u w huw hw hm
          have hsum : (w - u) + (u + b₁) = w + b₁ := by linarith [Nat.sub_add_cancel huw]
          have h1' : (u + b₁) % D = ((w - u) + (u + b₁)) % D := by rw [hsum, hm]
          have h2' : ((w - u) % D + (u + b₁) % D) % D = (u + b₁) % D := by rw [← Nat.add_mod, ← h1']
          have hlt1 : (u + b₁) % D < D := Nat.mod_lt _ hD_pos
          have hlt2 : (w - u) % D < D := Nat.mod_lt _ hD_pos
          have hdvd : D ∣ w - u := by
            by_cases hs : (w - u) % D + (u + b₁) % D < D
            · rw [Nat.mod_eq_of_lt hs] at h2'; exact Nat.dvd_of_mod_eq_zero (by linarith)
            · have hge := Nat.le_of_not_gt hs
              have hsub_lt : (w - u) % D + (u + b₁) % D - D < D := by linarith [Nat.sub_add_cancel hge]
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at h2'
              linarith [Nat.sub_add_cancel hge]
          have h0 : w - u = 0 := by
            rcases eq_or_lt_of_le (Nat.zero_le (w - u)) with hz | hpos
            · exact hz.symm
            · exfalso; linarith [Nat.le_of_dvd hpos hdvd, Nat.sub_le w u]
          linarith [Nat.sub_add_cancel huw]
        have hm1 : ((step * j1) % D + b₁) % D = ((step * j2) % D + b₁) % D := by
          rw [Nat.add_mod ((step * j1) % D), Nat.mod_mod, ← Nat.add_mod,
            Nat.add_mod ((step * j2) % D), Nat.mod_mod, ← Nat.add_mod]
          exact heq
        rcases le_total ((step * j1) % D) ((step * j2) % D) with hle | hge
        · exact hle_eq _ _ hle (Nat.mod_lt _ hD_pos) hm1
        · exact (hle_eq _ _ hge (Nat.mod_lt _ hD_pos) hm1.symm).symm
      have h1 : (sinv * ((step * j1) % D)) % D = j1 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, nat_mul_inv_cancel_mod hsinv, Nat.mod_eq_of_lt hj1_lt]
      have h2 : (sinv * ((step * j2) % D)) % D = j2 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, nat_mul_inv_cancel_mod hsinv, Nat.mod_eq_of_lt hj2_lt]
      rw [← h1, ← h2, hstep_eq]
    · intro x hx
      obtain ⟨hx_rng, h1, h2⟩ := Finset.mem_filter.mp hx
      have hx_lt : x < D := Finset.mem_range.mp hx_rng
      set diff := (x + D - b₁ % D) % D
      set j := (sinv * diff) % D
      have hstepj : (step * j + b₁) % D = x := by
        have hb1_lt : b₁ % D < D := Nat.mod_lt b₁ hD_pos
        have hsub : x + D - b₁ % D + b₁ % D = x + D := Nat.sub_add_cancel (by linarith)
        have h1' : (step * j) % D = diff := by
          dsimp only [j]
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
            show step * (sinv * diff) = (step * sinv) * diff by ring,
            Nat.mul_mod (step * sinv), hsinv, one_mul, Nat.mod_mod,
            Nat.mod_eq_of_lt (Nat.mod_lt _ hD_pos)]
        calc (step * j + b₁) % D
            = ((step * j) % D + b₁ % D) % D := Nat.add_mod _ _ D
          _ = (diff + b₁ % D) % D := by rw [h1']
          _ = ((x + D - b₁ % D) + b₁ % D) % D := by
              dsimp only [diff]; rw [Nat.add_mod ((x + D - b₁ % D) % D), Nat.mod_mod, ← Nat.add_mod]
          _ = (x + D) % D := by rw [hsub]
          _ = x % D := Nat.add_mod_right x D
          _ = x := Nat.mod_eq_of_lt hx_lt
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hD_pos), ?_, ?_⟩, hstepj⟩
      · rw [← hχ.hper (step * j + b₁), hstepj]; exact h1
      · have hmod : (step * j + b₂) % D = (x + g) % D := by
          rw [show step * j + b₂ = (step * j + b₁) + g by linarith [Nat.sub_add_cancel hb],
            Nat.add_mod, hstepj, ← Nat.mod_eq_of_lt hx_lt, ← Nat.add_mod, Nat.mod_eq_of_lt hx_lt]
        rw [hχ_mod_eq _ _ hmod]; exact h2
  have hsum_rhs : (∑ x ∈ Finset.range D, (1 + ε₁ * χ x) * (1 + ε₂ * χ (x + g))) =
      (D : ℤ) - ε₁ * ε₂ := by
    have hexp : ∀ x ∈ Finset.range D,
        (1 + ε₁ * χ x) * (1 + ε₂ * χ (x + g)) =
          1 + ε₁ * χ x + ε₂ * χ (x + g) + (ε₁ * ε₂) * (χ x * χ (x + g)) := fun _ _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hχ.hsum_zero, hjac]
    have hshift_zero : (∑ x ∈ Finset.range D, χ (x + g)) = 0 := by
      have h1 : (∑ x ∈ Finset.range D, χ (x + g)) = ∑ x ∈ Finset.range D, χ ((x + g) % D) :=
        Finset.sum_congr rfl fun x _ => (hχ.hper _).symm
      rw [h1, sum_range_cyclic_shift_int hD_pos g χ, hχ.hsum_zero]
    rw [hshift_zero]; ring
  set xg := D - g % D
  have hgmod_pos : 0 < g % D := Nat.pos_of_ne_zero fun h0 => hgap (Nat.dvd_of_mod_eq_zero h0)
  have hgmod_lt : g % D < D := Nat.mod_lt g hD_pos
  have hxg_pos : 0 < xg := by dsimp only [xg]; linarith [Nat.sub_add_cancel (le_of_lt hgmod_lt)]
  have hxg_lt : xg < D := Nat.sub_lt hD_pos hgmod_pos
  have h0_mem : 0 ∈ Finset.range D := Finset.mem_range.mpr hD_pos
  have hxg_mem_er : xg ∈ (Finset.range D).erase 0 :=
    Finset.mem_erase.mpr ⟨ne_of_gt hxg_pos, Finset.mem_range.mpr hxg_lt⟩
  have hχ0 : χ 0 = 0 := (hχ.hzero_iff 0).mp (dvd_zero D)
  have hχ_xgg : χ (xg + g) = 0 := by
    apply (hχ.hzero_iff _).mp
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
    dsimp only [xg]
    rw [Nat.mod_eq_of_lt hxg_lt, Nat.sub_add_cancel (le_of_lt hgmod_lt), Nat.mod_self]
  have hsum_lhs : (∑ x ∈ Finset.range D, (1 + ε₁ * χ x) * (1 + ε₂ * χ (x + g))) =
      (1 + ε₂ * χ g) + (1 + ε₁ * χ xg) +
      4 * (((Finset.range D).filter (fun x => χ x = ε₁ ∧ χ (x + g) = ε₂)).card : ℤ) := by
    rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hxg_mem_er,
      hχ0, zero_add, mul_zero, add_zero, one_mul, hχ_xgg, mul_zero, add_zero, mul_one]
    set R := ((Finset.range D).erase 0).erase xg
    have hterm_R : ∀ x ∈ R,
        (1 + ε₁ * χ x) * (1 + ε₂ * χ (x + g)) =
          if χ x = ε₁ ∧ χ (x + g) = ε₂ then (4 : ℤ) else 0 := by
      intro x hx
      have hne_xg : x ≠ xg := Finset.ne_of_mem_erase hx
      have hx_er0 := Finset.mem_of_mem_erase hx
      have hne_0 : x ≠ 0 := Finset.ne_of_mem_erase hx_er0
      have hx_lt : x < D := Finset.mem_range.mp (Finset.mem_of_mem_erase hx_er0)
      have hnd1 : ¬ (D ∣ x) := fun hd => by linarith [Nat.le_of_dvd (Nat.pos_of_ne_zero hne_0) hd]
      have hnd2 : ¬ (D ∣ (x + g)) := by
        intro hd
        have hm0 : (x + g % D) % D = 0 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          exact Nat.mod_eq_zero_of_dvd hd
        have hx_ge : D ≤ x + g % D := by
          by_contra hlt
          rw [Nat.mod_eq_of_lt (lt_of_not_ge hlt)] at hm0
          linarith
        have hsub_lt : x + g % D - D < D := by linarith [Nat.sub_add_cancel hx_ge]
        rw [Nat.mod_eq_sub_mod hx_ge, Nat.mod_eq_of_lt hsub_lt] at hm0
        have heqD : x + g % D = D := by linarith [Nat.sub_add_cancel hx_ge]
        exact hne_xg (Nat.eq_sub_of_add_eq heqD)
      have hv1 : χ x = 1 ∨ χ x = -1 := by
        rcases hχ.hvals x with h | h | h
        · exact Or.inr h
        · exact False.elim (hnd1 ((hχ.hzero_iff x).mpr h))
        · exact Or.inl h
      have hv2 : χ (x + g) = 1 ∨ χ (x + g) = -1 := by
        rcases hχ.hvals (x + g) with h | h | h
        · exact Or.inr h
        · exact False.elim (hnd2 ((hχ.hzero_iff (x + g)).mpr h))
        · exact Or.inl h
      rcases hε1 with rfl | rfl <;> rcases hε2 with rfl | rfl <;>
        rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2 <;>
        simp [h1, h2]
    rw [Finset.sum_congr rfl hterm_R, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt_eq : R.filter (fun x => χ x = ε₁ ∧ χ (x + g) = ε₂) =
        (Finset.range D).filter (fun x => χ x = ε₁ ∧ χ (x + g) = ε₂) := by
      ext x; simp only [R, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, _, hx⟩, hc⟩; exact ⟨hx, hc⟩
      · rintro ⟨hx, h1, h2⟩
        refine ⟨⟨?_, ?_, hx⟩, h1, h2⟩
        · intro hxeq; rw [hxeq, hχ_xgg] at h2; rcases hε2 with rfl | rfl <;> norm_num at h2
        · intro hx0; rw [hx0, hχ0] at h1; rcases hε1 with rfl | rfl <;> norm_num at h1
    rw [hfilt_eq]; ring
  rw [hcard_bij]
  linarith

/-- **`R11.5`:** Exact Discrete Jacobsthal Character-Sum Identity & All-Four Character-Channel Cardinalities:
    For ANY `IsPrimeQuadChar D χ`, ANY affine twin/Polignac shift `(step, b₁, b₂)` (`b₁ ≤ b₂`,
    `Nat.Coprime step D`, `¬ D ∣ (b₂ - b₁)`), and `g = b₂ - b₁`:
    1. **Exact Discrete Jacobsthal Character Sum (Pure `ℕ`/`ℤ`!):**
       `∑_{x < D} χ(x) * χ(x + g) = -1`;
    2. **Exact All-Four Character-Channel Cardinality Formula (`ε₁, ε₂ ∈ {1, -1}`):**
       `4 * |(charChannelResidues D step b₁ b₂ χ ε₁ ε₂)| = D - 2 - ε₁*ε₂ - ε₂*χ(g) - ε₁*χ(D - g % D)`;
    3. **Gate 4 `(-1, -1)` Channel Non-Extinction & `D ≡ 3 (mod 4)` Invariance:**
       - `4 * |N_{--}| = D - 3 + χ(g) + χ(D - g % D)`,
       - If `χ(D - 1) = -1` (e.g., `D ≡ 3 (mod 4)` such as `D = 7, 11, 19, 43, 67, 163`), then
         `4 * |N_{--}| = D - 3` (independent of `g`!),
       - For EVERY prime `D ≥ 7`, `1 ≤ |charChannelResidues D step b₁ b₂ χ (-1) (-1)|`! -/
theorem jacobsthal_prime_quad_char_sum_and_four_channel_card
    {D step b₁ b₂ : ℕ} {χ : ℕ → ℤ} (hχ : IsPrimeQuadChar D χ)
    (hb : b₁ ≤ b₂) (hcop : Nat.Coprime step D) (hgap : ¬ (D ∣ (b₂ - b₁))) :
    let g := b₂ - b₁
    (∑ x ∈ Finset.range D, χ x * χ (x + g)) = -1 ∧
    (∀ ε₁ ε₂ : ℤ, (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) →
      4 * ((charChannelResidues D step b₁ b₂ χ ε₁ ε₂).card : ℤ) =
        (D : ℤ) - 2 - ε₁ * ε₂ - ε₂ * χ g - ε₁ * χ (D - g % D)) ∧
    (4 * ((charChannelResidues D step b₁ b₂ χ (-1) (-1)).card : ℤ) =
      (D : ℤ) - 3 + χ g + χ (D - g % D)) ∧
    (χ (D - 1) = -1 →
      4 * ((charChannelResidues D step b₁ b₂ χ (-1) (-1)).card : ℤ) = (D : ℤ) - 3) ∧
    (7 ≤ D → 1 ≤ (charChannelResidues D step b₁ b₂ χ (-1) (-1)).card) := by
  dsimp only
  set g := b₂ - b₁
  have hD_pos : 0 < D := hχ.hprime.pos
  have hjac := jacobsthal_prime_quad_char_sum_aux hχ hgap
  have hfour : ∀ ε₁ ε₂ : ℤ, (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) →
      4 * ((charChannelResidues D step b₁ b₂ χ ε₁ ε₂).card : ℤ) =
        (D : ℤ) - 2 - ε₁ * ε₂ - ε₂ * χ g - ε₁ * χ (D - g % D) :=
    fun _ _ h1 h2 => quad_char_four_channel_card_aux hχ hb hcop hgap hjac h1 h2
  have hmm := hfour (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  have hmm_simp : 4 * ((charChannelResidues D step b₁ b₂ χ (-1) (-1)).card : ℤ) =
      (D : ℤ) - 3 + χ g + χ (D - g % D) := by linarith
  refine ⟨hjac, hfour, hmm_simp, ?_, ?_⟩
  · intro hD1
    have hmod_neg : ((D - 1) * g) % D = (D - g % D) % D := by
      have hg_lt : g % D < D := Nat.mod_lt g hD_pos
      have hg_pos : 0 < g % D := Nat.pos_of_ne_zero fun h0 => hgap (Nat.dvd_of_mod_eq_zero h0)
      have h1 : (D - 1) * g + g = D * g := by
        have hD1_eq : D - 1 + 1 = D := Nat.sub_add_cancel (by linarith [hχ.hodd])
        calc (D - 1) * g + g = (D - 1 + 1) * g := by ring
          _ = D * g := by rw [hD1_eq]
      have hmod1 : ((D - 1) * g + g) % D = 0 := by rw [h1, Nat.mul_mod_right]
      have hmod2 : ((D - g % D) + g) % D = 0 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (Nat.sub_lt hD_pos hg_pos),
          Nat.sub_add_cancel (le_of_lt hg_lt), Nat.mod_self]
      have hcancel : ∀ u w : ℕ, (u + g) % D = 0 → (w + g) % D = 0 → u % D = w % D := by
        intro u w hu hw
        have hlt_u : u % D < D := Nat.mod_lt u hD_pos
        have hlt_w : w % D < D := Nat.mod_lt w hD_pos
        have hu' : (u % D + g % D) % D = 0 := by rwa [← Nat.add_mod]
        have hw' : (w % D + g % D) % D = 0 := by rwa [← Nat.add_mod]
        have hu_eq : u % D + g % D = D := by
          have hge : D ≤ u % D + g % D := by
            by_contra hlt
            rw [Nat.mod_eq_of_lt (lt_of_not_ge hlt)] at hu'
            linarith [Nat.zero_le (u % D)]
          have hsub_lt : u % D + g % D - D < D := by linarith [Nat.sub_add_cancel hge]
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at hu'
          linarith [Nat.sub_add_cancel hge]
        have hw_eq : w % D + g % D = D := by
          have hge : D ≤ w % D + g % D := by
            by_contra hlt
            rw [Nat.mod_eq_of_lt (lt_of_not_ge hlt)] at hw'
            linarith [Nat.zero_le (w % D)]
          have hsub_lt : w % D + g % D - D < D := by linarith [Nat.sub_add_cancel hge]
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at hw'
          linarith [Nat.sub_add_cancel hge]
        linarith
      exact hcancel _ _ hmod1 hmod2
    have hχ_neg : χ (D - g % D) = - χ g := by
      have h1 : χ ((D - 1) * g) = χ (D - g % D) := by
        rw [← hχ.hper ((D - 1) * g), ← hχ.hper (D - g % D), hmod_neg]
      rw [hχ.hmul, hD1] at h1
      linarith
    linarith
  · intro hD7
    have h1 : -1 ≤ χ g := by rcases hχ.hvals g with h | h | h <;> linarith
    have h2 : -1 ≤ χ (D - g % D) := by rcases hχ.hvals (D - g % D) with h | h | h <;> linarith
    have hpos_z : (0 : ℤ) < ((charChannelResidues D step b₁ b₂ χ (-1) (-1)).card : ℤ) := by linarith
    exact_mod_cast hpos_z

/-- **`R11.6`:** Exact Korial-3 Gate 4 Bilateral Split-Prime Conservation & Quadratic Covariance (ZERO Overcounting!):
    Upgrades `R10.5`'s union-bound inequality on Korial-3 `[q^2, q^3)` to **EXACT EQUALITIES**:
    1. `T_m_split = ∑_{p ∈ P_split} |{n ∈ S_mm : p ∣ n}| = |{n ∈ S_mm : ¬ Prime n}|` (zero overcounting!),
    2. `T_p_split = ∑_{p ∈ P_split} |{n ∈ S_mm : p ∣ (n + gap)}| = |{n ∈ S_mm : ¬ Prime (n + gap)}|` (zero overcounting!),
    3. **Exact Gate 4 Master Conservation:** `|S_mm| + J_both_split = |S_primePair| + T_m_split + T_p_split`,
    4. **Exact Gate 4 Quadratic Covariance Identity (`R1.4` on `S_mm`):**
       `|S_mm| * |S_primePair| = (|S_mm| - T_m_split)(|S_mm| - T_p_split) + (|S_mm| * J_both_split - T_m_split * T_p_split)`,
    5. **Strict Survival Margin (even when `T_m_split + T_p_split ≥ |S_mm|` via `J_both_split`!):**
       `T_m_split + T_p_split < |S_mm| + J_both_split → 1 ≤ |S_primePair|`! -/
theorem korial3_gate4_exact_split_prime_conservation_and_quadratic_cov
    (S_mm : Finset ℕ) {χ : ℕ → ℤ} {q hi gap : ℕ} (hχ : IsDiscreteQuadChar χ)
    (hhi : hi + gap < q ^ 3)
    (hS : ∀ n ∈ S_mm, 2 ≤ n ∧ n ≤ hi ∧ χ n = -1 ∧ χ (n + gap) = -1 ∧
      ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ n) ∧ ¬ (ℓ ∣ (n + gap))) :
    let P_split := (Finset.Icc q ((hi + gap) / q)).filter (fun p => Nat.Prime p ∧ χ p = 1)
    let S_primePair := S_mm.filter (fun n => Nat.Prime n ∧ Nat.Prime (n + gap))
    let S_bothComp := S_mm.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + gap))
    let T_m_split := ∑ p ∈ P_split, (S_mm.filter (fun n => p ∣ n)).card
    let T_p_split := ∑ p ∈ P_split, (S_mm.filter (fun n => p ∣ (n + gap))).card
    T_m_split = (S_mm.filter (fun n => ¬ Nat.Prime n)).card ∧
    T_p_split = (S_mm.filter (fun n => ¬ Nat.Prime (n + gap))).card ∧
    S_mm.card + S_bothComp.card = S_primePair.card + T_m_split + T_p_split ∧
    ((S_mm.card : ℤ) * (S_primePair.card : ℤ) =
      ((S_mm.card : ℤ) - (T_m_split : ℤ)) * ((S_mm.card : ℤ) - (T_p_split : ℤ)) +
      ((S_mm.card : ℤ) * (S_bothComp.card : ℤ) - (T_m_split : ℤ) * (T_p_split : ℤ))) ∧
    (T_m_split + T_p_split < S_mm.card + S_bothComp.card → 1 ≤ S_primePair.card) := by
  dsimp only
  set P_split := (Finset.Icc q ((hi + gap) / q)).filter (fun p => Nat.Prime p ∧ χ p = 1)
  set S_primePair := S_mm.filter (fun n => Nat.Prime n ∧ Nat.Prime (n + gap))
  set S_bothComp := S_mm.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + gap))
  set T_m_split := ∑ p ∈ P_split, (S_mm.filter (fun n => p ∣ n)).card
  set T_p_split := ∑ p ∈ P_split, (S_mm.filter (fun n => p ∣ (n + gap))).card
  -- Helper: exact split-prime fiber partition for any rail map `rail : ℕ → ℕ`
  have hrail_exact : ∀ (rail : ℕ → ℕ),
      (∀ n ∈ S_mm, 2 ≤ rail n ∧ rail n ≤ hi + gap ∧ χ (rail n) = -1 ∧
        ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ rail n)) →
      (∑ p ∈ P_split, (S_mm.filter (fun n => p ∣ rail n)).card) =
        (S_mm.filter (fun n => ¬ Nat.Prime (rail n))).card := by
    intro rail hrail
    have hdisj : Set.PairwiseDisjoint (P_split : Set ℕ) (fun p => S_mm.filter (fun n => p ∣ rail n)) := by
      intro p1 hp1 p2 hp2 hne
      refine Finset.disjoint_left.mpr fun n hn1 hn2 => ?_
      obtain ⟨hnS, hd1⟩ := Finset.mem_filter.mp hn1
      obtain ⟨_, hd2⟩ := Finset.mem_filter.mp hn2
      obtain ⟨hr2, hrhi, hχr, hrough⟩ := hrail n hnS
      obtain ⟨_, hp1_pr, hχ1⟩ := Finset.mem_filter.mp hp1
      obtain ⟨_, hp2_pr, hχ2⟩ := Finset.mem_filter.mp hp2
      have hnp : ¬ Nat.Prime (rail n) := by
        intro hpr
        have heq := (Nat.prime_dvd_prime_iff_eq hp1_pr hpr).mp hd1
        rw [heq, hχr] at hχ1; norm_num at hχ1
      obtain ⟨p0, _, _, _, _, _, huniq⟩ :=
        (completely_multiplicative_char_semiprime_unique_split_factor hχ hr2 (by linarith) hrough).1 hχr hnp
      exact hne ((huniq p1 hp1_pr hd1 hχ1).trans (huniq p2 hp2_pr hd2 hχ2).symm)
    have hunion : P_split.biUnion (fun p => S_mm.filter (fun n => p ∣ rail n)) =
        S_mm.filter (fun n => ¬ Nat.Prime (rail n)) := by
      ext n
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨p, hp, hnS, hd⟩
        obtain ⟨_, hp_pr, hχp⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, _, hχr, _⟩ := hrail n hnS
        refine ⟨hnS, fun hpr => ?_⟩
        have heq := (Nat.prime_dvd_prime_iff_eq hp_pr hpr).mp hd
        rw [heq, hχr] at hχp; norm_num at hχp
      · rintro ⟨hnS, hnp⟩
        obtain ⟨hr2, hrhi, hχr, hrough⟩ := hrail n hnS
        obtain ⟨p, hp_pr, hqp, hp_le, hp_dvd, hχp, _⟩ :=
          (completely_multiplicative_char_semiprime_unique_split_factor hχ hr2 (by linarith) hrough).1 hχr hnp
        have hp_le_hi : p ≤ (hi + gap) / q := le_trans hp_le (Nat.div_le_div_right hrhi)
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp, hp_le_hi⟩, hp_pr, hχp⟩, hnS, hp_dvd⟩
    rw [← Finset.card_biUnion hdisj, hunion]
  have hTm : T_m_split = (S_mm.filter (fun n => ¬ Nat.Prime n)).card :=
    hrail_exact (fun n => n) fun n hn => by
      obtain ⟨hn2, hnhi, hχ1, _, hrough⟩ := hS n hn
      exact ⟨hn2, by linarith, hχ1, fun ℓ hℓ hp => (hrough ℓ hℓ hp).1⟩
  have hTp : T_p_split = (S_mm.filter (fun n => ¬ Nat.Prime (n + gap))).card :=
    hrail_exact (fun n => n + gap) fun n hn => by
      obtain ⟨hn2, hnhi, _, hχ2, hrough⟩ := hS n hn
      exact ⟨by linarith, by linarith, hχ2, fun ℓ hℓ hp => (hrough ℓ hℓ hp).2⟩
  have hbilat := bilateral_m64_conservation_and_quadratic_covariance S_mm
    (fun n => ¬ Nat.Prime n) (fun n => ¬ Nat.Prime (n + gap))
  have hprimePair_eq : S_mm.filter (fun n => ¬ ¬ Nat.Prime n ∧ ¬ ¬ Nat.Prime (n + gap)) = S_primePair :=
    Finset.filter_congr fun _ _ => by simp only [not_not]
  have hcons : S_mm.card + S_bothComp.card = S_primePair.card + T_m_split + T_p_split := by
    have h := hbilat.2.2.1
    rw [hprimePair_eq, ← hTm, ← hTp] at h
    linarith
  have hqcov : (S_mm.card : ℤ) * (S_primePair.card : ℤ) =
      ((S_mm.card : ℤ) - (T_m_split : ℤ)) * ((S_mm.card : ℤ) - (T_p_split : ℤ)) +
      ((S_mm.card : ℤ) * (S_bothComp.card : ℤ) - (T_m_split : ℤ) * (T_p_split : ℤ)) := by
    have hcons_z : (S_mm.card : ℤ) + (S_bothComp.card : ℤ) =
        (S_primePair.card : ℤ) + (T_m_split : ℤ) + (T_p_split : ℤ) := by exact_mod_cast hcons
    have hTw_z : (S_primePair.card : ℤ) =
        (S_mm.card : ℤ) + (S_bothComp.card : ℤ) - (T_m_split : ℤ) - (T_p_split : ℤ) := by linarith
    rw [hTw_z]; ring
  exact ⟨hTm, hTp, hcons, hqcov, fun hlt => by linarith⟩

/-- **`R11.7`:** Gate 3 × Gate 4 Synergy — Exact CRT `(-1, -1)` Character-Channel Supply,
    Strict Non-Zero-Lag Autocorrelation Deficit & Multiplicative CRT Autocorrelation Factorization:
    For ANY harmonic prime set `Q` (`q ≥ 5`, `Coprime step q`, `¬ q ∣ g`) and ANY `IsPrimeQuadChar D χ`
    (`D ∉ Q`, `7 ≤ D`, `Coprime step D`, `¬ D ∣ g`), letting `P_tot = D * ∏ Q`, `f_ch` be the combined
    `0/1` indicator of `Q`-open ∧ `χ = (-1, -1)`, and `f_D` be the `D`-local `χ = (-1, -1)` indicator:
    1. **Exact Full-Period CRT Character-Channel Supply:**
       `periodicTotal P_tot f_ch = |charChannelResidues D step b₁ b₂ χ (-1) (-1)| * ∏_{q ∈ Q} (q - 2)`;
    2. **Strict Non-Extinction & Non-Triviality (`0 < S_ch < P_tot`)** plus **Strict Non-Zero-Lag Deficit (`R10.2`):**
       `P_tot * (∑_{1 ≤ d < P_tot} C_{f_ch}(d)) + S_ch^2 < P_tot * S_ch^2`;
    3. **Exact CRT Autocorrelation Factorization (validating Probe 18C):**
       `periodicAutocorr P_tot f_ch d = periodicAutocorr D f_D d * ∏_{q ∈ Q} (q - twinAutocorrForbiddenCount step g q d)`! -/
theorem gate3_gate4_crt_character_channel_supply_and_nonzero_lag_deficit
    (Q : Finset ℕ) {D step b₁ b₂ : ℕ} {χ : ℕ → ℤ}
    (hχ : IsPrimeQuadChar D χ) (hDnQ : D ∉ Q) (hD7 : 7 ≤ D)
    (hb : b₁ ≤ b₂) (hcopD : Nat.Coprime step D) (hgapD : ¬ (D ∣ (b₂ - b₁)))
    (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    let P := ∏ q ∈ Q, q
    let Tw := ∏ q ∈ Q, (q - 2)
    let P_tot := D * P
    let f_D : ℕ → ℕ := fun j => if χ (step * j + b₁) = -1 ∧ χ (step * j + b₂) = -1 then 1 else 0
    let f_ch : ℕ → ℕ := fun j =>
      if harmonicBothOpenInd Q step b₁ b₂ j = 1 ∧ χ (step * j + b₁) = -1 ∧ χ (step * j + b₂) = -1
      then 1 else 0
    periodicTotal P_tot f_ch = (charChannelResidues D step b₁ b₂ χ (-1) (-1)).card * Tw ∧
    0 < periodicTotal P_tot f_ch ∧
    periodicTotal P_tot f_ch < P_tot ∧
    P_tot * (∑ d ∈ Finset.Ico 1 P_tot, periodicAutocorr P_tot f_ch d) + (periodicTotal P_tot f_ch) ^ 2 <
      P_tot * (periodicTotal P_tot f_ch) ^ 2 ∧
    (∀ d : ℕ, periodicAutocorr P_tot f_ch d =
      periodicAutocorr D f_D d *
        ∏ q ∈ Q, (q - twinAutocorrForbiddenCount step (b₂ - b₁) q d)) := by
  dsimp only
  set P := ∏ q ∈ Q, q
  set Tw := ∏ q ∈ Q, (q - 2)
  set P_tot := D * P
  set f_D : ℕ → ℕ := fun j => if χ (step * j + b₁) = -1 ∧ χ (step * j + b₂) = -1 then 1 else 0
  set f_ch : ℕ → ℕ := fun j =>
    if harmonicBothOpenInd Q step b₁ b₂ j = 1 ∧ χ (step * j + b₁) = -1 ∧ χ (step * j + b₂) = -1
    then 1 else 0
  have hQ_pr : ∀ q ∈ Q, Nat.Prime q := fun q hq => (hQ q hq).1
  have hQ'_pr : ∀ r ∈ insert D Q, Nat.Prime r := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hq
    · exact hχ.hprime
    · exact hQ_pr r hq
  have hP_pos : 0 < P := Finset.prod_pos fun q hq => (hQ_pr q hq).pos
  have hPtot_eq : ∏ r ∈ insert D Q, r = P_tot := Finset.prod_insert hDnQ
  have hPtot_pos : 0 < P_tot := Nat.mul_pos hχ.hprime.pos hP_pos
  have hχ_per_shift : ∀ (b j : ℕ), χ (step * j + b) = χ (step * (j % D) + b) := by
    intro b j
    rw [← hχ.hper (step * j + b), ← hχ.hper (step * (j % D) + b)]
    congr 1
    rw [Nat.add_mod, Nat.mul_mod step j, Nat.add_mod (step * (j % D)), Nat.mul_mod step (j % D), Nat.mod_mod]
  have hdvd_per : ∀ (b r j : ℕ), (r ∣ (step * j + b)) ↔ (r ∣ (step * (j % r) + b)) := by
    intro b r j
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
      Nat.add_mod (step * j) b r, Nat.mul_mod step j r,
      Nat.add_mod (step * (j % r)) b r, Nat.mul_mod step (j % r) r, Nat.mod_mod]
  -- Part 1: Exact periodicTotal P_tot f_ch via R4.2 crt_periodic_filter_card_prod (insert D Q)
  have htot : periodicTotal P_tot f_ch = (charChannelResidues D step b₁ b₂ χ (-1) (-1)).card * Tw := by
    set F : ℕ → ℕ → Prop := fun r j =>
      if r = D then χ (step * j + b₁) = -1 ∧ χ (step * j + b₂) = -1
      else ¬ (r ∣ (step * j + b₁)) ∧ ¬ (r ∣ (step * j + b₂))
    have hF_per : ∀ r ∈ insert D Q, ∀ j : ℕ, F r j ↔ F r (j % r) := by
      intro r _ j
      dsimp only [F]
      by_cases hD : r = D
      · subst hD; simp only [↓reduceIte, ← hχ_per_shift b₁ j, ← hχ_per_shift b₂ j]
      · simp only [eq_false hD, ↓reduceIte]
        exact and_congr (not_congr (hdvd_per b₁ r j)) (not_congr (hdvd_per b₂ r j))
    have hcrt := crt_periodic_filter_card_prod (insert D Q) hQ'_pr F hF_per
    rw [hPtot_eq, Finset.prod_insert hDnQ] at hcrt
    have hlhs : periodicTotal P_tot f_ch =
        ((Finset.range P_tot).filter (fun j => ∀ r ∈ insert D Q, F r j)).card := by
      unfold periodicTotal f_ch
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hiff : (harmonicBothOpenInd Q step b₁ b₂ j = 1 ∧ χ (step * j + b₁) = -1 ∧ χ (step * j + b₂) = -1) ↔
          (∀ r ∈ insert D Q, F r j) := by
        constructor
        · rintro ⟨h1, hχ1, hχ2⟩ r hr
          dsimp only [F]
          rcases Finset.mem_insert.mp hr with rfl | hq
          · simp only [↓reduceIte]; exact ⟨hχ1, hχ2⟩
          · have hne : r ≠ D := fun h => hDnQ (h ▸ hq)
            simp only [eq_false hne, ↓reduceIte]
            unfold harmonicBothOpenInd at h1
            by_contra hnot
            have hall_f : ¬ (∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂))) :=
              fun hall => hnot (hall r hq)
            simp only [eq_false hall_f, ↓reduceIte] at h1; norm_num at h1
        · intro hall
          have hD_part := hall D (Finset.mem_insert_self D Q)
          dsimp only [F] at hD_part; simp only [↓reduceIte] at hD_part
          have hQ_part : ∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)) := by
            intro q hq
            have h := hall q (Finset.mem_insert_of_mem hq)
            have hne : q ≠ D := fun he => hDnQ (he ▸ hq)
            dsimp only [F] at h; simp only [eq_false hne, ↓reduceIte] at h
            exact h
          refine ⟨?_, hD_part.1, hD_part.2⟩
          unfold harmonicBothOpenInd; simp only [eq_true hQ_part, ↓reduceIte]
      by_cases h : harmonicBothOpenInd Q step b₁ b₂ j = 1 ∧ χ (step * j + b₁) = -1 ∧ χ (step * j + b₂) = -1
      · simp only [eq_true h, eq_true (hiff.mp h), ↓reduceIte]
      · simp only [eq_false h, eq_false (mt hiff.mpr h), ↓reduceIte]
    have hD_card : ((Finset.range D).filter (F D)).card = (charChannelResidues D step b₁ b₂ χ (-1) (-1)).card := by
      unfold charChannelResidues; congr 1; ext j; simp only [F, Finset.mem_filter, ↓reduceIte]
    have hQ_prod : (∏ r ∈ Q, ((Finset.range r).filter (F r)).card) = Tw := by
      refine Finset.prod_congr rfl fun r hr => ?_
      have hne : r ≠ D := fun h => hDnQ (h ▸ hr)
      have hfilt : (Finset.range r).filter (F r) =
          (Finset.range r).filter (fun j => ¬ (r ∣ (step * j + b₁)) ∧ ¬ (r ∣ (step * j + b₂))) := by
        ext j; simp only [F, Finset.mem_filter, eq_false hne, ↓reduceIte]
      rw [hfilt]
      obtain ⟨hr_pr, _, hcop_r, hgap_r⟩ := hQ r hr
      exact (affine_single_prime_full_period_counts hr_pr hcop_r hb hgap_r).2.2.2.2
    rw [hlhs, hcrt, hD_card, hQ_prod]
  -- Part 2: 0 < S_ch < P_tot & strict non-zero-lag deficit via R10.2!
  have hNmm_pos : 1 ≤ (charChannelResidues D step b₁ b₂ χ (-1) (-1)).card :=
    (jacobsthal_prime_quad_char_sum_and_four_channel_card hχ hb hcopD hgapD).2.2.2.2 hD7
  have hNmm_lt : (charChannelResidues D step b₁ b₂ χ (-1) (-1)).card < D := by
    have h4 := (jacobsthal_prime_quad_char_sum_and_four_channel_card hχ hb hcopD hgapD).2.2.1
    have h1 : χ (b₂ - b₁) ≤ 1 := by rcases hχ.hvals (b₂ - b₁) with h | h | h <;> linarith
    have h2 : χ (D - (b₂ - b₁) % D) ≤ 1 := by rcases hχ.hvals _ with h | h | h <;> linarith
    have hlt_z : ((charChannelResidues D step b₁ b₂ χ (-1) (-1)).card : ℤ) < (D : ℤ) := by linarith
    exact_mod_cast hlt_z
  have hTw_pos : 0 < Tw := Finset.prod_pos fun q hq => by
    have hq5 := (hQ q hq).2.1
    linarith [Nat.sub_add_cancel (show 2 ≤ q by linarith)]
  have hTw_le : Tw ≤ P := Finset.prod_le_prod fun q _ => Nat.sub_le q 2
  have htot_pos : 0 < periodicTotal P_tot f_ch := by
    rw [htot]; exact Nat.mul_pos (by linarith) hTw_pos
  have htot_lt : periodicTotal P_tot f_ch < P_tot := by
    rw [htot]
    calc (charChannelResidues D step b₁ b₂ χ (-1) (-1)).card * Tw
        ≤ (charChannelResidues D step b₁ b₂ χ (-1) (-1)).card * P := Nat.mul_le_mul_left _ hTw_le
      _ < D * P := Nat.mul_lt_mul_of_pos_right hNmm_lt hP_pos
  have h01 : ∀ j < P_tot, f_ch j = 0 ∨ f_ch j = 1 := by
    intro j _; dsimp only [f_ch]; split_ifs <;> simp
  have hdeficit := (autocorr_full_period_sum_and_strict_nonzero_lag_deficit hPtot_pos f_ch h01).2.2
    htot_pos htot_lt
  refine ⟨htot, htot_pos, htot_lt, hdeficit, fun d => ?_⟩
  -- Part 3: Exact CRT Autocorrelation Factorization on the (-1, -1) character channel!
  set G : ℕ → ℕ → Prop := fun r j =>
    if r = D then
      χ (step * j + b₁) = -1 ∧ χ (step * j + b₂) = -1 ∧
      χ (step * (j + d) + b₁) = -1 ∧ χ (step * (j + d) + b₂) = -1
    else
      ¬ (r ∣ (step * j + b₁)) ∧ ¬ (r ∣ (step * j + b₂)) ∧
      ¬ (r ∣ (step * (j + d) + b₁)) ∧ ¬ (r ∣ (step * (j + d) + b₂))
  have hG_per : ∀ r ∈ insert D Q, ∀ j : ℕ, G r j ↔ G r (j % r) := by
    intro r _ j
    dsimp only [G]
    by_cases hD : r = D
    · subst r
      simp only [↓reduceIte]
      have hs1 : χ (step * (j + d) + b₁) = χ (step * (j % D + d) + b₁) := by
        rw [← hχ.hper (step * (j + d) + b₁), ← hχ.hper (step * (j % D + d) + b₁)]
        congr 1
        rw [Nat.add_mod, Nat.mul_mod step (j + d), Nat.add_mod j d,
          Nat.add_mod (step * (j % D + d)), Nat.mul_mod step (j % D + d), Nat.add_mod (j % D) d, Nat.mod_mod]
      have hs2 : χ (step * (j + d) + b₂) = χ (step * (j % D + d) + b₂) := by
        rw [← hχ.hper (step * (j + d) + b₂), ← hχ.hper (step * (j % D + d) + b₂)]
        congr 1
        rw [Nat.add_mod, Nat.mul_mod step (j + d), Nat.add_mod j d,
          Nat.add_mod (step * (j % D + d)), Nat.mul_mod step (j % D + d), Nat.add_mod (j % D) d, Nat.mod_mod]
      rw [← hχ_per_shift b₁ j, ← hχ_per_shift b₂ j, hs1, hs2]
    · simp only [eq_false hD, ↓reduceIte]
      have hd_shift : ∀ b : ℕ, (r ∣ (step * (j + d) + b)) ↔ (r ∣ (step * (j % r + d) + b)) := by
        intro b
        rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
          Nat.add_mod, Nat.mul_mod step (j + d), Nat.add_mod j d,
          Nat.add_mod (step * (j % r + d)), Nat.mul_mod step (j % r + d), Nat.add_mod (j % r) d, Nat.mod_mod]
      exact and_congr (not_congr (hdvd_per b₁ r j))
        (and_congr (not_congr (hdvd_per b₂ r j))
          (and_congr (not_congr (hd_shift b₁)) (not_congr (hd_shift b₂))))
  have hcrt_ac := crt_periodic_filter_card_prod (insert D Q) hQ'_pr G hG_per
  rw [hPtot_eq, Finset.prod_insert hDnQ] at hcrt_ac
  have hlhs_ac : periodicAutocorr P_tot f_ch d =
      ((Finset.range P_tot).filter (fun j => ∀ r ∈ insert D Q, G r j)).card := by
    unfold periodicAutocorr
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hPtot_D : D ∣ P_tot := dvd_mul_right D P
    have hPtot_Q : ∀ q ∈ Q, q ∣ P_tot := fun q hq =>
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x : ℕ => x) hq) D
    have hiff : (f_ch j = 1 ∧ f_ch ((j + d) % P_tot) = 1) ↔ (∀ r ∈ insert D Q, G r j) := by
      have hmod_D : ((j + d) % P_tot) % D = (j + d) % D := Nat.mod_mod_of_dvd _ hPtot_D
      have hχ_s1 : χ (step * ((j + d) % P_tot) + b₁) = χ (step * (j + d) + b₁) := by
        rw [hχ_per_shift b₁ ((j + d) % P_tot), hmod_D, ← hχ_per_shift b₁ (j + d)]
      have hχ_s2 : χ (step * ((j + d) % P_tot) + b₂) = χ (step * (j + d) + b₂) := by
        rw [hχ_per_shift b₂ ((j + d) % P_tot), hmod_D, ← hχ_per_shift b₂ (j + d)]
      have hd_q : ∀ q ∈ Q, ∀ b : ℕ,
          (q ∣ (step * ((j + d) % P_tot) + b)) ↔ (q ∣ (step * (j + d) + b)) := by
        intro q hq b
        rw [hdvd_per b q ((j + d) % P_tot), Nat.mod_mod_of_dvd _ (hPtot_Q q hq), ← hdvd_per b q (j + d)]
      have hf1 : ∀ x : ℕ, f_ch x = 1 ↔
          ((∀ q ∈ Q, ¬ (q ∣ (step * x + b₁)) ∧ ¬ (q ∣ (step * x + b₂))) ∧
           χ (step * x + b₁) = -1 ∧ χ (step * x + b₂) = -1) := by
        intro x; dsimp only [f_ch]; unfold harmonicBothOpenInd
        by_cases h1 : ∀ q ∈ Q, ¬ (q ∣ (step * x + b₁)) ∧ ¬ (q ∣ (step * x + b₂))
        · by_cases h2 : χ (step * x + b₁) = -1 ∧ χ (step * x + b₂) = -1
          · simp only [eq_true h1, eq_true h2, ↓reduceIte, and_self]
          · simp only [eq_true h1, eq_false h2, ↓reduceIte, and_false, zero_ne_one]
        · simp only [eq_false h1, ↓reduceIte, zero_ne_one, false_and]
      rw [hf1 j, hf1 ((j + d) % P_tot), hχ_s1, hχ_s2]
      constructor
      · rintro ⟨⟨hq1, hc1, hc2⟩, ⟨hq2, hc3, hc4⟩⟩ r hr
        dsimp only [G]
        rcases Finset.mem_insert.mp hr with rfl | hq
        · simp only [↓reduceIte]; exact ⟨hc1, hc2, hc3, hc4⟩
        · have hne : r ≠ D := fun h => hDnQ (h ▸ hq)
          simp only [eq_false hne, ↓reduceIte]
          exact ⟨(hq1 r hq).1, (hq1 r hq).2,
            fun h => (hq2 r hq).1 ((hd_q r hq b₁).mpr h),
            fun h => (hq2 r hq).2 ((hd_q r hq b₂).mpr h)⟩
      · intro hall
        have hD_p := hall D (Finset.mem_insert_self D Q)
        dsimp only [G] at hD_p; simp only [↓reduceIte] at hD_p
        refine ⟨⟨fun q hq => ?_, hD_p.1, hD_p.2.1⟩, ⟨fun q hq => ?_, hD_p.2.2.1, hD_p.2.2.2⟩⟩
        · have hq_p := hall q (Finset.mem_insert_of_mem hq)
          have hne : q ≠ D := fun h => hDnQ (h ▸ hq)
          dsimp only [G] at hq_p; simp only [eq_false hne, ↓reduceIte] at hq_p
          exact ⟨hq_p.1, hq_p.2.1⟩
        · have hq_p := hall q (Finset.mem_insert_of_mem hq)
          have hne : q ≠ D := fun h => hDnQ (h ▸ hq)
          dsimp only [G] at hq_p; simp only [eq_false hne, ↓reduceIte] at hq_p
          exact ⟨fun h => hq_p.2.2.1 ((hd_q q hq b₁).mp h), fun h => hq_p.2.2.2 ((hd_q q hq b₂).mp h)⟩
    have hf01 : f_ch j * f_ch ((j + d) % P_tot) =
        if f_ch j = 1 ∧ f_ch ((j + d) % P_tot) = 1 then 1 else 0 := by
      rcases h01 j (Finset.mem_range.mp hj) with h1 | h1 <;>
        rcases h01 ((j + d) % P_tot) (Nat.mod_lt _ hPtot_pos) with h2 | h2 <;>
        simp [h1, h2]
    rw [hf01]
    by_cases h : f_ch j = 1 ∧ f_ch ((j + d) % P_tot) = 1
    · simp only [eq_true h, eq_true (hiff.mp h), ↓reduceIte]
    · simp only [eq_false h, eq_false (mt hiff.mpr h), ↓reduceIte]
  have hD_ac : ((Finset.range D).filter (G D)).card = periodicAutocorr D f_D d := by
    unfold periodicAutocorr
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hχ_s1 : χ (step * ((j + d) % D) + b₁) = χ (step * (j + d) + b₁) := by
      rw [hχ_per_shift b₁ ((j + d) % D), Nat.mod_mod, ← hχ_per_shift b₁ (j + d)]
    have hχ_s2 : χ (step * ((j + d) % D) + b₂) = χ (step * (j + d) + b₂) := by
      rw [hχ_per_shift b₂ ((j + d) % D), Nat.mod_mod, ← hχ_per_shift b₂ (j + d)]
    dsimp only [G, f_D]
    simp only [↓reduceIte, hχ_s1, hχ_s2]
    by_cases ha : χ (step * j + b₁) = -1 <;> by_cases hb' : χ (step * j + b₂) = -1 <;>
      by_cases hc : χ (step * (j + d) + b₁) = -1 <;> by_cases hd' : χ (step * (j + d) + b₂) = -1 <;>
      simp [ha, hb', hc, hd']
  have hQ_ac : (∏ r ∈ Q, ((Finset.range r).filter (G r)).card) =
      ∏ q ∈ Q, (q - twinAutocorrForbiddenCount step (b₂ - b₁) q d) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    have hne : r ≠ D := fun h => hDnQ (h ▸ hr)
    obtain ⟨hr_pr, hr5, hcop_r, hgap_r⟩ := hQ r hr
    have hsing_ac := closed_form_crt_twin_autocorrelation {r} (step := step) (b₁ := b₁) (b₂ := b₂)
      (d := d) hb (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact ⟨hr_pr, hr5, hcop_r, hgap_r⟩)
    rw [Finset.prod_singleton, Finset.prod_singleton] at hsing_ac
    rw [← hsing_ac]
    unfold periodicAutocorr harmonicBothOpenInd
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [eq_false hne, ↓reduceIte, Finset.mem_singleton, forall_eq]
    have hd1 : (r ∣ (step * ((j + d) % r) + b₁)) ↔ (r ∣ (step * (j + d) + b₁)) := by
      rw [hdvd_per b₁ r ((j + d) % r), Nat.mod_mod, ← hdvd_per b₁ r (j + d)]
    have hd2 : (r ∣ (step * ((j + d) % r) + b₂)) ↔ (r ∣ (step * (j + d) + b₂)) := by
      rw [hdvd_per b₂ r ((j + d) % r), Nat.mod_mod, ← hdvd_per b₂ r (j + d)]
    simp only [hd1, hd2]
    by_cases ha : r ∣ (step * j + b₁) <;> by_cases hb' : r ∣ (step * j + b₂) <;>
      by_cases hc : r ∣ (step * (j + d) + b₁) <;> by_cases hd' : r ∣ (step * (j + d) + b₂) <;>
      simp [ha, hb', hc, hd']
  rw [hlhs_ac, hcrt_ac, hD_ac, hQ_ac]

end

#print axioms centeredPairWave_eq_neg_ftdm_depthBand_and_wOrth_frame
#print axioms ftdm_multiStrand_parseval_and_frame_lock_mode_vanishing
#print axioms ftdm_channel_bank_exact_decomposition_and_distinct_shifts
#print axioms ftdm_channel_selection_pigeonhole_and_cauchy_schwarz_origin_bounds
#print axioms jacobsthal_prime_quad_char_sum_and_four_channel_card
#print axioms korial3_gate4_exact_split_prime_conservation_and_quadratic_cov
#print axioms gate3_gate4_crt_character_channel_supply_and_nonzero_lag_deficit

end ExactFlickerTheorem.TwinPrimes.Research.Gate3FTDMChannelSelectionAndGate4CharacterBridge
