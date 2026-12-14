module

public import FlickerWaveform.PrimeFlicker_Definitions
public import PrimePulseGenerator.FTDMPrimeSourceGenerator

set_option autoImplicit false

namespace ExactFlickerTheorem.FlickerWaveform.PrimeWavePulseFlickerBridge

@[expose] public section

/-- Total proper P-ven clock hit sum across active primes `p ≤ isqrtExec X_hi` on slot `(A, t_0, J, r)`. -/
def windowPrimeWaveHitMass (A t_0 J r X_hi : ℕ) : ℕ :=
  ∑ p ∈ (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec X_hi)).filter Nat.Prime,
    PrimeFlicker_Definitions.shiftedClockCountNat A p t_0 J (r : ℤ)

/-- Finite square-onset Flicker prime indicator `Π(n) = ∏_{p ≤ cut prime} (1 - [p^2 ≤ n] * D_{p,1}(A, t, r))`
    (`5UP_Generalized_Goldbach_Pair_Selector` §3 eq. 78 & `Step230.tdmEndpointPulse`). -/
def squareOnsetPrimePulse (A cut t r : ℕ) : ℤ :=
  ∏ p ∈ (Finset.Icc 2 cut).filter Nat.Prime,
    (1 - (if p * p ≤ A * t + r then PrimeFlicker_Definitions.wavesetDepthPulse A p 1 t r else 0))

/-- **`P(n+1)` Version 11 (`S1ML-EQ-158`): Positive-Wave Strike Phase `ρ_q^+(u) ∈ {1, ..., q}` & Bivariate Survivor GF `W_{A, W, q, J}(x, y)`:** -/
def positiveStrikePhaseOneToQ (A q u : ℕ) : ℕ :=
  let rho := PrimeFlicker_Definitions.clockPhaseNat A q (u : ℤ)
  if rho == 0 then q else rho

noncomputable def positiveWaveSurvivorPoly (A W q j : ℕ) : Polynomial ℤ :=
  ∑ u ∈ (Finset.range A).filter (fun u => Nat.Coprime u W ∧ ¬ (q ∣ j * A + u)),
    (Polynomial.X : Polynomial ℤ) ^ u

noncomputable def positiveWaveSurvivorBivariateTrunc (A W q J : ℕ) :
    Polynomial (Polynomial ℤ) :=
  ∑ j ∈ Finset.Icc 1 J,
    Polynomial.monomial j (positiveWaveSurvivorPoly A W q j)

theorem single_step_shiftedClockCount_eq_bPulse {A m t r : ℕ}
    (hm : 1 ≤ m) (hpos : 1 ≤ A * t + r) :
    PrimeFlicker_Definitions.shiftedClockCountNat A m t 1 (r : ℤ) =
      PrimePulseGenerator.PrimePulseGeneratorSource.bPulse m (A * t) r := by
  rw [(PrimeFlicker_Definitions.shiftedClockCountNat_eq_intFloor_and_card (r : ℤ) hm).2]
  have hIco : Finset.Ico t (t + 1) = {t} := Nat.Ico_succ_singleton t
  rw [hIco]
  unfold PrimePulseGenerator.PrimePulseGeneratorSource.bPulse
  set X := A * t + r
  by_cases hdvd : m ∣ X
  · have hdvdZ : (m : ℤ) ∣ (A : ℤ) * (t : ℤ) + (r : ℤ) := by exact_mod_cast hdvd
    rw [Finset.filter_singleton, ite_eq_left_iff.mpr (fun h => absurd hdvdZ h), Finset.card_singleton]
    obtain ⟨k, hk⟩ := hdvd
    rcases k with _ | k'
    · rw [mul_zero] at hk; linarith
    · have hdecomp : X - 1 = (m - 1) + k' * m := by
        apply Nat.sub_eq_of_eq_add
        have h1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
        have h2 : m * (k' + 1) = m + k' * m := by ring
        linarith
      rw [hdecomp, hk, mul_comm m (k' + 1), Nat.mul_div_cancel _ hm,
        Nat.add_mul_div_right _ _ hm,
        Nat.div_eq_zero_iff.mpr (Or.inr (Nat.sub_lt hm zero_lt_one)), zero_add,
        Nat.add_sub_cancel_left]
  · have hnotZ : ¬ ((m : ℤ) ∣ (A : ℤ) * (t : ℤ) + (r : ℤ)) :=
      fun h => hdvd (by exact_mod_cast h)
    rw [Finset.filter_singleton, ite_eq_right_iff.mpr (fun h => absurd h hnotZ), Finset.card_empty]
    have hrem_pos : 1 ≤ X % m := by
      rcases eq_or_lt_of_le (Nat.zero_le (X % m)) with h0 | hp
      · exact absurd (Nat.dvd_of_mod_eq_zero h0.symm) hdvd
      · exact hp
    have hdm : m * (X / m) + X % m = X := Nat.div_add_mod X m
    have hX1 : X - 1 = (X % m - 1) + (X / m) * m := by
      apply Nat.sub_eq_of_eq_add
      have hsub : X % m - 1 + 1 = X % m := Nat.sub_add_cancel hrem_pos
      linarith [mul_comm m (X / m)]
    have hlt_rem : X % m - 1 < m :=
      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt X hm)
    rw [hX1, Nat.add_mul_div_right _ _ hm,
      Nat.div_eq_zero_iff.mpr (Or.inr hlt_rem), zero_add, Nat.sub_self]

open Classical in
theorem squareOnsetPrimePulse_eq_prime_indicator {A cut t r : ℕ}
    (_hA : 1 ≤ A) (hn2 : 2 ≤ A * t + r)
    (hcut : Topologies.Domains.NaturalNumbers.isqrtExec (A * t + r) ≤ cut) :
    squareOnsetPrimePulse A cut t r =
      if (A * t + r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier then 1 else 0 := by
  unfold squareOnsetPrimePulse
  set n := A * t + r
  have hmem_iff : (n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier) ↔ Nat.Prime n := Iff.rfl
  by_cases hn_pr : Nat.Prime n
  · rw [ite_eq_left_iff.mpr (fun h => absurd (hmem_iff.mpr hn_pr) h)]
    apply Finset.prod_eq_one
    intro p hp_mem
    obtain ⟨_, hp_pr⟩ := Finset.mem_filter.mp hp_mem
    rw [PrimeFlicker_Definitions.wavesetDepthPulse_eq_dvd_indicator hp_pr.pos, pow_one]
    by_cases hsq : p * p ≤ A * t + r
    · have hp_lt_n : p < n := by
        have hsq_n : p * p ≤ n := hsq
        nlinarith [hp_pr.two_le]
      have hnot_dvd : ¬ (p ∣ A * t + r) := fun hdvd => by
        rcases hn_pr.eq_one_or_self_of_dvd p hdvd with rfl | hpn
        · linarith [hp_pr.two_le]
        · linarith
      rw [ite_eq_left_iff.mpr (fun h => absurd hsq h),
        ite_eq_right_iff.mpr (fun h => absurd h hnot_dvd), sub_zero]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hsq), sub_zero]
  · rw [ite_eq_right_iff.mpr (fun hm => absurd (hmem_iff.mp hm) hn_pr)]
    let q := n.minFac
    have hq_pr : Nat.Prime q := Nat.minFac_prime (by linarith)
    have hq_sq : q * q ≤ A * t + r := by
      simpa [sq, n] using Nat.minFac_sq_le_self (by linarith : 0 < n) hn_pr
    have hq_le_sqrt : q ≤ Topologies.Domains.NaturalNumbers.isqrtExec n := by
      by_contra hgt
      have hle_succ := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
      have hgt_n := lt_of_lt_of_le (Topologies.Domains.NaturalNumbers.isqrtExec_spec n).2
        (Nat.mul_le_mul hle_succ hle_succ)
      linarith [show q * q ≤ n from hq_sq]
    have hq_mem : q ∈ (Finset.Icc 2 cut).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.two_le, le_trans hq_le_sqrt hcut⟩, hq_pr⟩
    apply Finset.prod_eq_zero hq_mem
    rw [PrimeFlicker_Definitions.wavesetDepthPulse_eq_dvd_indicator hq_pr.pos, pow_one]
    have hqd : q ∣ A * t + r := Nat.minFac_dvd n
    rw [ite_eq_left_iff.mpr (fun h => absurd hq_sq h),
      ite_eq_left_iff.mpr (fun h => absurd hqd h), sub_self]

/-- **`P(n+1)` Version 11 (`S1ML-EQ-158`) Positive-Wave Bivariate Survivor Coefficient & Period-`q` Recurrence:** -/
theorem positiveWaveSurvivorBivariate_coeff_and_period {A W q j J : ℕ}
    (hq : 0 < q) (hcop : Nat.Coprime A q) (hj1 : 1 ≤ j) (hjJ : j ≤ J) :
    (positiveWaveSurvivorBivariateTrunc A W q J).coeff j =
      (∑ u ∈ (Finset.range A).filter (fun u => Nat.Coprime u W),
        (if (j - positiveStrikePhaseOneToQ A q u) % q == 0 ∧ positiveStrikePhaseOneToQ A q u ≤ j
         then 0 else (Polynomial.X : Polynomial ℤ) ^ u)) ∧
    positiveWaveSurvivorPoly A W q (j + q) = positiveWaveSurvivorPoly A W q j := by
  have hT : PrimeFlicker_Definitions.clockPeriod A q = q := by
    unfold PrimeFlicker_Definitions.clockPeriod
    rw [hcop.gcd_eq_one, Nat.div_one]
  refine ⟨?_, ?_⟩
  · unfold positiveWaveSurvivorBivariateTrunc
    have hcoeff_sum : ∀ (S : Finset ℕ),
        (∑ k ∈ S, Polynomial.monomial k (positiveWaveSurvivorPoly A W q k)).coeff j =
          ∑ k ∈ S, (Polynomial.monomial k (positiveWaveSurvivorPoly A W q k)).coeff j := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s has ih => rw [Finset.sum_insert has, Polynomial.coeff_add, ih, Finset.sum_insert has]
    rw [hcoeff_sum]
    have hj_mem : j ∈ Finset.Icc 1 J := Finset.mem_Icc.mpr ⟨hj1, hjJ⟩
    rw [Finset.sum_eq_single j
      (fun k _ hkj => by
        rw [Polynomial.coeff_monomial, Finsupp.single_apply,
          ite_eq_right_iff.mpr (fun h => absurd h hkj)])
      (fun hnot => absurd hj_mem hnot),
      Polynomial.coeff_monomial, Finsupp.single_eq_same]
    unfold positiveWaveSurvivorPoly
    rw [← Finset.filter_filter]
    have h_sum_filt :
        (∑ u ∈ ((Finset.range A).filter (fun u => Nat.Coprime u W)).filter (fun u => ¬ (q ∣ j * A + u)),
          (Polynomial.X : Polynomial ℤ) ^ u) =
        ∑ u ∈ (Finset.range A).filter (fun u => Nat.Coprime u W),
          if ¬ (q ∣ j * A + u) then (Polynomial.X : Polynomial ℤ) ^ u else 0 :=
      Finset.sum_filter _ _
    rw [h_sum_filt]
    refine Finset.sum_congr rfl fun u _ => ?_
    set rho := PrimeFlicker_Definitions.clockPhaseNat A q (u : ℤ)
    have hrho_lt : rho < q := hT ▸ PrimeFlicker_Definitions.clockPhaseNat_lt_period (u : ℤ) hq
    obtain ⟨hb_lo, hb_hi⟩ := PrimeFlicker_Definitions.clockPhaseInt_bounds (A := A) (u : ℤ) hq
    have hrho_cast : (rho : ℤ) = PrimeFlicker_Definitions.clockPhaseInt A q (u : ℤ) :=
      Int.toNat_of_nonneg hb_lo
    have hdvd_iff_mod : q ∣ j * A + u ↔ j % q = rho := by
      rw [mul_comm j A, ← Int.natCast_dvd_natCast]
      push_cast
      rw [PrimeFlicker_Definitions.dvd_wave_iff_clock (j : ℤ) (u : ℤ) hq,
        hcop.gcd_eq_one, hT]
      simp only [Nat.cast_one, one_dvd, true_and]
      rw [hT] at hb_hi
      change (j : ℤ) % (q : ℤ) = PrimeFlicker_Definitions.clockPhaseInt A q (u : ℤ) % (q : ℤ) ↔ _
      rw [Int.emod_eq_of_lt hb_lo hb_hi, ← hrho_cast]
      exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
    set rplus := positiveStrikePhaseOneToQ A q u
    have hmod_iff : j % q = rho ↔ ((j - rplus) % q == 0 ∧ rplus ≤ j) := by
      change j % q = rho ↔ ((j - (if rho == 0 then q else rho)) % q == 0 ∧ (if rho == 0 then q else rho) ≤ j)
      by_cases hr0 : rho = 0
      · rw [hr0]
        simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq]
        constructor
        · intro hj0
          obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hj0
          have hk_pos : 1 ≤ k := by
            rcases k with _ | k'
            · rw [mul_zero] at hk; linarith
            · exact Nat.succ_pos k'
          have hq_le : q ≤ j := hk ▸ Nat.le_mul_of_pos_right q hk_pos
          have hj_sub : j - q = (k - 1) * q := by
            apply Nat.sub_eq_of_eq_add
            have : (k - 1) + 1 = k := Nat.sub_add_cancel hk_pos
            calc
              j = k * q := by rw [hk, mul_comm]
              _ = ((k - 1) + 1) * q := by rw [this]
              _ = (k - 1) * q + q := by ring
          rw [hj_sub, Nat.mul_mod_left]
          exact ⟨rfl, hq_le⟩
        · rintro ⟨hsub0, hq_le⟩
          obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsub0
          have hj_eq : j = (k + 1) * q := by
            have := Nat.sub_add_cancel hq_le
            linarith [mul_comm q k]
          rw [hj_eq, Nat.mul_mod_left]
      · have hr_f : (rho == 0) = false := beq_false_of_ne hr0
        rw [hr_f]
        simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
        constructor
        · intro hj_mod
          have hdm := Nat.div_add_mod j q
          rw [hj_mod] at hdm
          have hr_le : rho ≤ j := hdm ▸ Nat.le_add_left rho (q * (j / q))
          have hj_sub : j - rho = (j / q) * q :=
            Nat.sub_eq_of_eq_add (by rw [mul_comm (j / q) q, hdm])
          rw [hj_sub, Nat.mul_mod_left]
          exact ⟨rfl, hr_le⟩
        · rintro ⟨hsub0, hr_le⟩
          obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsub0
          have hj_eq : j = rho + k * q := by
            rw [← Nat.sub_add_cancel hr_le, hk, mul_comm q k, add_comm]
          rw [hj_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrho_lt]
    by_cases hdvd : q ∣ j * A + u
    · have hcond : (j - rplus) % q == 0 ∧ rplus ≤ j := hmod_iff.mp (hdvd_iff_mod.mp hdvd)
      rw [ite_eq_right_iff.mpr (fun h => absurd hdvd h),
        ite_eq_left_iff.mpr (fun h => absurd hcond h)]
    · have hnot_cond : ¬ ((j - rplus) % q == 0 ∧ rplus ≤ j) :=
        fun h => hdvd (hdvd_iff_mod.mpr (hmod_iff.mpr h))
      rw [ite_eq_left_iff.mpr (fun h => absurd hdvd h),
        ite_eq_right_iff.mpr (fun h => absurd h hnot_cond)]
  · unfold positiveWaveSurvivorPoly
    congr 1
    ext u
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => and_congr_right fun _ => not_congr ?_
    have hexp : (j + q) * A + u = (j * A + u) + q * A := by ring
    rw [hexp]
    exact Nat.dvd_add_left (dvd_mul_right q A)

theorem zero_windowPrimeWaveHitMass_imp_all_prime
    {A t_0 J r : ℕ} (hA : 2 ≤ A) (ht : 1 ≤ t_0) (_hr : r < A)
    (h_zero : windowPrimeWaveHitMass A t_0 J r (A * (t_0 + J) + r) = 0) :
    ∀ t ∈ Finset.Ico t_0 (t_0 + J),
      A * t + r ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier := by
  intro t ht_mem
  obtain ⟨ht_lo, ht_hi⟩ := Finset.mem_Ico.mp ht_mem
  set n := A * t + r
  set X_hi := A * (t_0 + J) + r
  have hn2 : 2 ≤ n := by
    have h1 : 2 ≤ A * t_0 := Nat.le_trans hA (Nat.le_mul_of_pos_right A ht)
    have h2 : A * t_0 ≤ A * t := Nat.mul_le_mul_left A ht_lo
    exact (h1.trans h2).trans (Nat.le_add_right _ _)
  have hn_le_hi : n ≤ X_hi := Nat.add_le_add_right (Nat.mul_le_mul_left A (le_of_lt ht_hi)) r
  change Nat.Prime n
  by_contra hnp
  let p := n.minFac
  have hp_pr : Nat.Prime p := Nat.minFac_prime (by linarith)
  have hp_sq : p * p ≤ X_hi := le_trans
    (by simpa [sq] using Nat.minFac_sq_le_self (by linarith : 0 < n) hnp) hn_le_hi
  have hp_le_sqrt : p ≤ Topologies.Domains.NaturalNumbers.isqrtExec X_hi := by
    by_contra hgt
    have hle_succ := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    have hgt_hi := lt_of_lt_of_le (Topologies.Domains.NaturalNumbers.isqrtExec_spec X_hi).2
      (Nat.mul_le_mul hle_succ hle_succ)
    linarith
  have hp_in : p ∈ (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec X_hi)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, hp_le_sqrt⟩, hp_pr⟩
  unfold windowPrimeWaveHitMass at h_zero
  have hall0 := Finset.sum_eq_zero_iff.mp h_zero
  have hp_cnt0 := hall0 p hp_in
  rw [(PrimeFlicker_Definitions.shiftedClockCountNat_eq_intFloor_and_card (r : ℤ) hp_pr.pos).2] at hp_cnt0
  have hdvd_Z : (p : ℤ) ∣ (A : ℤ) * (t : ℤ) + (r : ℤ) := by
    have hrew : (A : ℤ) * (t : ℤ) + (r : ℤ) = ((n : ℕ) : ℤ) := by
      dsimp only [n]; push_cast; rfl
    rw [hrew]
    exact Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd n)
  have ht_in : t ∈ (Finset.Ico t_0 (t_0 + J)).filter
      (fun (k : ℕ) => (p : ℤ) ∣ (A : ℤ) * (k : ℤ) + (r : ℤ)) :=
    Finset.mem_filter.mpr ⟨ht_mem, hdvd_Z⟩
  exact absurd (Finset.card_pos.mpr ⟨t, ht_in⟩) (by linarith)

end

end ExactFlickerTheorem.FlickerWaveform.PrimeWavePulseFlickerBridge
