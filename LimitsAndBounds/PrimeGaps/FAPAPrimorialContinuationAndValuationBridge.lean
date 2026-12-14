module

public import LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker
public import LimitsAndBounds.PrimorialProgressionPnPlusOneRules
public import FlickerWaveform.PrimeWavePulseFlickerBridge
public import FlickerWaveform.VariableAnchor
public import PrimePulseGenerator.PrimeWavePulseGeneratorSource
public import Topologies.SignedCoordinateGridTopology
public import Topologies.ModularSignatures
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
@[expose] public section
open PhysicalSupportAndPointwiseFlicker Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard Topologies.Domains.NaturalNumbers
open Topologies.CoordinateGridTopology Topologies.SignedCoordinateGridTopology Topologies.ModularSignatures
open PrimePulseGenerator.PrimeWavePulseGeneratorSource FlickerWaveform.PrimeFlicker_Definitions FlickerWaveform.VariableAnchor FlickerWaveform.PrimeWavePulseFlickerBridge
/-! # FAPA Primorial Continuation, Valuation Shells & 4th-Power Conservation (`#166`, Pillar 32)
    ## Section 1: Saito `P_{n+1}#` Hardening Priorities 1–6 -/
instance instDecidableProperFlicker (p x : ℕ) : Decidable (ProperFlicker p x) := decidable_of_iff (p.Prime ∧ p ∣ x ∧ p * p ≤ x) Iff.rfl
end
public section
open PhysicalSupportAndPointwiseFlicker Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard Topologies.Domains.NaturalNumbers
open Topologies.CoordinateGridTopology Topologies.SignedCoordinateGridTopology Topologies.ModularSignatures
open PrimePulseGenerator.PrimeWavePulseGeneratorSource FlickerWaveform.PrimeFlicker_Definitions FlickerWaveform.VariableAnchor FlickerWaveform.PrimeWavePulseFlickerBridge

/-- Physically bound `P_{n+1}#` continuance certificate uniting prefix slot, phase, `WaveShearQuotientWitness`, `ProperFlicker`, gap-merge energy `2*d_a*d_b`, and `Finset` turnover. -/
abbrev StrictPnPlusOneContinuanceCertificate (A W q : ℕ) : Type :=
  { p : (ℕ × ℕ × WaveShearQuotientWitness × ℕ × ℕ) × (Finset ℕ × Finset ℕ × Finset ℕ × Finset ℕ × Finset ℕ) //
    (p.1.1 < A ∧ Nat.Coprime p.1.1 W) ∧ p.1.2.1 < q ∧
    (p.1.2.2.1.A = A ∧ p.1.2.2.1.r_slot = p.1.1 ∧ p.1.2.2.1.d = q) ∧ p.1.2.2.1.isZeroFiberHit ∧
    ProperFlicker q (A * p.1.2.2.1.t_wave + p.1.1) ∧
    p.2.2.1.card + p.2.2.2.1.card = p.2.1.card + p.2.2.2.2.1.card + p.2.2.2.2.2.card }
noncomputable def StrictPnPlusOneContinuanceCertificate.toLegacy {A W q : ℕ} (C : StrictPnPlusOneContinuanceCertificate A W q) :
    PrimorialProgressionPnPlusOneRules.PnPlusOneContinuanceCertificate A W q :=
  ⟨C.1.1.1, C.1.1.2.1, C.1.1.2.2.1.d, (2 : ℤ) * (C.1.1.2.2.2.1 : ℤ) * (C.1.1.2.2.2.2 : ℤ),
   C.1.2.1.card, C.1.2.2.1.card, C.1.2.2.2.1.card, C.1.2.2.2.2.1.card, C.1.2.2.2.2.2.card,
   C.2.1, C.2.2.1, C.2.2.2.1.2.2, C.2.2.2.2.2.2⟩
theorem StrictPnPlusOneContinuanceCertificate.physical_strike_and_margin {A W q : ℕ} (C : StrictPnPlusOneContinuanceCertificate A W q) :
    A * C.1.1.2.2.1.t_wave + C.1.1.1 = q * C.1.1.2.2.1.u_cof ∧ q ≤ C.1.1.2.2.1.u_cof ∧
    (C.1.2.2.2.1.card < C.1.2.1.card + C.1.2.2.2.2.1.card + C.1.2.2.2.2.2.card → 1 ≤ C.1.2.2.1.card) := by
  have hbind := C.2.2.2.1; have hzf := C.2.2.2.2.1; have hpf := C.2.2.2.2.2.1; have hturn := C.2.2.2.2.2.2
  have hcard : C.1.1.2.2.1.cardinal = A * C.1.1.2.2.1.t_wave + C.1.1.1 := by unfold WaveShearQuotientWitness.cardinal; rw [hbind.1, hbind.2.1]
  have hp_d : C.1.1.2.2.1.d.Prime := by rw [hbind.2.2]; exact hpf.1
  have hpf_w : ProperFlicker C.1.1.2.2.1.d C.1.1.2.2.1.cardinal := by rw [hcard, hbind.2.2]; exact hpf
  have hq_le : q ≤ C.1.1.2.2.1.u_cof := le_trans (Nat.le_of_eq hbind.2.2.symm) ((properFlicker_witness_iff C.1.1.2.2.1 hp_d).mp hpf_w).2
  refine ⟨by rw [← hcard, hzf.2, hbind.2.2], hq_le, fun hlt => (Nat.eq_zero_or_pos C.1.2.2.1.card).elim
    (fun h0 => False.elim (by rw [h0, Nat.zero_add] at hturn; exact Nat.ne_of_lt hlt hturn)) id⟩
private noncomputable def ceilDivNat (n d : ℕ) : ℕ := if n = 0 then 0 else (n - 1) / d + 1
private noncomputable def squareOnsetWave (A r p : ℕ) : ℕ := ceilDivNat (p * p - r) A
private noncomputable def goldbachExitBound (A E r p : ℕ) : ℕ := if r + p * p ≤ E then (E - (r + p * p)) / A + 1 else 0
noncomputable def properPrimeWaveHitCount (A p t_0 J r : ℕ) : ℕ := let t_s := max t_0 (squareOnsetWave A r p); shiftedClockCountNat A p t_s (t_0 + J - t_s) (r : ℤ)
noncomputable def properUpperGoldbachHitCount (A p t_0 J r E : ℕ) : ℕ := let hi := min (t_0 + J) (goldbachExitBound A E r p); shiftedClockCountNat A p t_0 (hi - t_0) ((r : ℤ) - (E : ℤ))
noncomputable def properWindowPrimeWaveHitMass (A t_0 J r X_hi : ℕ) : ℕ := ∑ p ∈ (Finset.Icc 2 (isqrtExec X_hi)).filter Nat.Prime, properPrimeWaveHitCount A p t_0 J r
private theorem squareOnsetWave_le_iff {A r p t : ℕ} (hA : 0 < A) : squareOnsetWave A r p ≤ t ↔ p * p ≤ A * t + r := by
  have hc : ∀ n, ceilDivNat n A ≤ t ↔ n ≤ A * t := fun n => by
    unfold ceilDivNat; rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [↓reduceIte]; exact ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
    · rw [ite_eq_right (fun h => False.elim (Nat.ne_of_gt hn h)), Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hA, Nat.mul_comm t A]
      exact ⟨fun h => Nat.sub_add_cancel hn ▸ Nat.succ_le_of_lt h, fun h => lt_of_lt_of_le (Nat.sub_add_cancel hn ▸ Nat.lt_succ_self (n - 1)) h⟩
  unfold squareOnsetWave; rw [hc]
  exact ⟨fun h => (le_total (p * p) r).elim (fun hl => hl.trans (Nat.le_add_left r _)) (fun hg => Nat.sub_add_cancel hg ▸ Nat.add_le_add_right h r), Nat.sub_le_of_le_add⟩
private theorem ico_add_sub (a b : ℕ) : Finset.Ico a (a + (b - a)) = Finset.Ico a b :=
  (le_total a b).elim (fun h => by rw [Nat.add_sub_of_le h]) fun h => by
    rw [Nat.sub_eq_zero_of_le h, Nat.add_zero]; ext t; simp only [Finset.mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ => False.elim (Nat.not_le_of_gt h2 h1), fun ⟨h1, h2⟩ => False.elim (Nat.not_le_of_gt (lt_of_lt_of_le h2 h) h1)⟩
theorem properPrimeWaveHitCount_eq_card {A p t_0 J r : ℕ} (hA : 0 < A) (hp : p.Prime) :
    properPrimeWaveHitCount A p t_0 J r = ((Finset.Ico t_0 (t_0 + J)).filter (fun t => ProperFlicker p (A * t + r))).card := by
  unfold properPrimeWaveHitCount; dsimp only; rw [(shiftedClockCountNat_eq_intFloor_and_card (r : ℤ) hp.pos).2, ico_add_sub]; congr 1; ext t
  simp only [Finset.mem_filter, Finset.mem_Ico, max_le_iff]
  rw [show ((p : ℤ) ∣ (A : ℤ) * (t : ℤ) + (r : ℤ)) ↔ p ∣ A * t + r by rw [show (A : ℤ) * (t : ℤ) + (r : ℤ) = ((A * t + r : ℕ) : ℤ) by rw [Nat.cast_add, Nat.cast_mul], Int.natCast_dvd_natCast], squareOnsetWave_le_iff hA]
  exact ⟨fun h => ⟨⟨h.1.1.1, h.1.2⟩, hp, h.2, h.1.1.2⟩, fun h => ⟨⟨⟨h.1.1, h.2.2.2⟩, h.1.2⟩, h.2.2.1⟩⟩
theorem properUpperGoldbachHitCount_eq_card {A p t_0 J r E : ℕ} (hA : 0 < A) (hp : p.Prime) :
    properUpperGoldbachHitCount A p t_0 J r E = ((Finset.Ico t_0 (t_0 + J)).filter (fun t => A * t + r ≤ E ∧ ProperFlicker p (E - (A * t + r)))).card := by
  have hex : ∀ t, t < goldbachExitBound A E r p ↔ A * t + r ≤ E ∧ p * p ≤ E - (A * t + r) := fun t => by
    have hsum : ∀ h1 : A * t + r ≤ E, p * p ≤ E - (A * t + r) → A * t + r + p * p ≤ E := fun h1 h2 =>
      le_trans (Nat.le_of_eq (show A * t + r + p * p = p * p + (A * t + r) by ring)) (Nat.sub_add_cancel h1 ▸ Nat.add_le_add_right h2 (A * t + r))
    unfold goldbachExitBound; rcases Nat.lt_or_ge E (r + p * p) with hE | hE
    · rw [ite_eq_right (fun h => False.elim (Nat.not_le_of_gt hE h))]
      exact ⟨fun h => False.elim (Nat.not_lt_zero t h), fun h => False.elim (Nat.not_le_of_gt hE (le_trans (Nat.add_le_add_right (Nat.le_add_left r (A * t)) (p * p)) (hsum h.1 h.2)))⟩
    · simp only [hE, ↓reduceIte, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hA]
      refine ⟨fun h => ?_, fun h => Nat.le_sub_of_add_le (le_trans (Nat.le_of_eq (show t * A + (r + p * p) = A * t + r + p * p by ring)) (hsum h.1 h.2))⟩
      have hs : A * t + r + p * p ≤ E := le_trans (Nat.le_of_eq (show A * t + r + p * p = t * A + (r + p * p) by ring)) (Nat.sub_add_cancel hE ▸ Nat.add_le_add_right h (r + p * p))
      exact ⟨le_trans (Nat.le_add_right _ _) hs, Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hs)⟩
  unfold properUpperGoldbachHitCount; dsimp only; rw [(shiftedClockCountNat_eq_intFloor_and_card ((r : ℤ) - (E : ℤ)) hp.pos).2, ico_add_sub]; congr 1; ext t
  simp only [Finset.mem_filter, Finset.mem_Ico, lt_min_iff, hex]
  have hc : ∀ hle : A * t + r ≤ E, ((p : ℤ) ∣ (A : ℤ) * (t : ℤ) + ((r : ℤ) - (E : ℤ))) ↔ p ∣ E - (A * t + r) := fun hle => by
    rw [show (A : ℤ) * (t : ℤ) + ((r : ℤ) - (E : ℤ)) = -((E - (A * t + r) : ℕ) : ℤ) by rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul]; ring, Int.dvd_neg, Int.natCast_dvd_natCast]
  exact ⟨fun h => ⟨⟨h.1.1, h.1.2.1⟩, h.1.2.2.1, hp, (hc h.1.2.2.1).mp h.2, h.1.2.2.2⟩,
    fun h => ⟨⟨h.1.1, h.1.2, h.2.1, h.2.2.2.2⟩, (hc h.2.1).mpr h.2.2.2.1⟩⟩
theorem properWindowPrimeWaveHitMass_le_windowPrimeWaveHitMass (A t_0 J r X_hi : ℕ) :
    properWindowPrimeWaveHitMass A t_0 J r X_hi ≤ windowPrimeWaveHitMass A t_0 J r X_hi := by
  unfold properWindowPrimeWaveHitMass windowPrimeWaveHitMass; refine Finset.sum_le_sum fun p hp_mem => ?_
  have hp : p.Prime := (Finset.mem_filter.mp hp_mem).2; unfold properPrimeWaveHitCount; dsimp only
  rw [(shiftedClockCountNat_eq_intFloor_and_card (r : ℤ) hp.pos).2, (shiftedClockCountNat_eq_intFloor_and_card (r : ℤ) hp.pos).2, ico_add_sub]
  refine Finset.card_le_card fun t ht => ?_
  have h1 := Finset.mem_filter.mp ht; have h2 := Finset.mem_Ico.mp h1.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_trans (le_max_left t_0 _) h2.1, h2.2⟩, h1.2⟩
theorem zero_properWindowPrimeWaveHitMass_imp_all_prime {A t_0 J r : ℕ} (hA : 1 ≤ A) (h2 : 2 ≤ A * t_0 + r)
    (h_zero : properWindowPrimeWaveHitMass A t_0 J r (A * (t_0 + J) + r) = 0) :
    ∀ t ∈ Finset.Ico t_0 (t_0 + J), A * t + r ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier := by
  unfold properWindowPrimeWaveHitMass at h_zero; intro t ht_mem; obtain ⟨ht_lo, ht_hi⟩ := Finset.mem_Ico.mp ht_mem
  set n := A * t + r; set X_hi := A * (t_0 + J) + r; have hn2 := le_trans h2 (Nat.add_le_add_right (Nat.mul_le_mul_left A ht_lo) r)
  have hn_le := Nat.add_le_add_right (Nat.mul_le_mul_left A (Nat.le_of_lt ht_hi)) r
  change Nat.Prime n; match Nat.decidablePrime n with
  | Decidable.isTrue hnp => exact hnp
  | Decidable.isFalse hnc =>
    exfalso; set p := n.minFac; have hp : p.Prime := Nat.minFac_prime (Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self 1) hn2))
    have hp_sq : p * p ≤ n := by have h := Nat.minFac_sq_le_self (lt_of_lt_of_le (Nat.succ_pos 1) hn2) hnc; rwa [pow_two] at h
    have hp_sqrt : p ≤ isqrtExec X_hi := (Nat.lt_or_ge _ p).elim (fun hlt => False.elim (Nat.not_le_of_gt (isqrtExec_spec X_hi).2
      (le_trans (Nat.mul_le_mul (Nat.succ_le_of_lt hlt) (Nat.succ_le_of_lt hlt)) (le_trans hp_sq hn_le)))) id
    have hcnt0 := Finset.sum_eq_zero_iff.mp h_zero p (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_sqrt⟩, hp⟩)
    rw [properPrimeWaveHitCount_eq_card hA hp] at hcnt0; exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht_mem, hp, Nat.minFac_dvd n, hp_sq⟩⟩) hcnt0

noncomputable def Z_proper_poly (W q : ℕ) : Polynomial ℤ := Z_poly W q - (Polynomial.X : Polynomial ℤ) ^ q
noncomputable def P_proper_poly (W q : ℕ) : Polynomial ℤ := P_poly (q * W) + (Polynomial.X : Polynomial ℤ) ^ q
theorem P_proper_poly_eq_recurrence {W q : ℕ} (hW : 0 < W) (hq : Nat.Prime q) (hqW : ¬ (q ∣ W)) :
    P_proper_poly W q = P_poly W * R_poly W q - Z_proper_poly W q := by unfold P_proper_poly Z_proper_poly; rw [(prefix_wave_next_prime_recurrence hW hq hqW).2.1]; ring
theorem Z_proper_poly_eval_one {W q : ℕ} (hW : 0 < W) (hq : Nat.Prime q) (hqW : ¬ (q ∣ W)) : (Z_proper_poly W q).eval 1 = (Nat.totient W : ℤ) - 1 := by
  have hev : ∀ (S : Finset ℕ) (e : ℕ → ℕ), (∑ a ∈ S, (Polynomial.X : Polynomial ℤ) ^ (e a)).eval 1 = (S.card : ℤ) := fun S e =>
    Finset.induction_on S (by simp) fun a s ha ih => by rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, one_pow, ih, Nat.cast_add, Nat.cast_one]; ring
  have hZ : (Z_poly W q).eval 1 = (P_poly W).eval 1 := by unfold Z_poly P_poly; rw [hev _ (fun a => q * a), hev _ (fun a => a)]
  unfold Z_proper_poly; rw [Polynomial.eval_sub, hZ, (prefix_wave_next_prime_recurrence hW hq hqW).2.2.2, Polynomial.eval_pow, Polynomial.eval_X, one_pow]
theorem primorial_proper_strike_is_properFlicker {W q a : ℕ} (hq : q.Prime) (h_base : ∀ r : ℕ, r.Prime → r < q → r ∣ W) (ha1 : 1 < a) (ha_cop : Nat.Coprime a W) :
    q ≤ a ∧ ProperFlicker q (q * a) ∧ ¬ (q * a).Prime := by
  have hp_min := Nat.minFac_prime (Nat.ne_of_gt ha1)
  have hqa : q ≤ a := le_trans ((Nat.lt_or_ge a.minFac q).elim (fun hlt => False.elim (hp_min.not_dvd_one (ha_cop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.minFac_dvd a) (h_base _ hp_min hlt)))) id) (Nat.minFac_le (lt_trans (Nat.succ_pos 0) ha1))
  exact ⟨hqa, ⟨hq, dvd_mul_right q a, Nat.mul_le_mul_left q hqa⟩, fun hpr => (hpr.eq_one_or_self_of_dvd q (dvd_mul_right q a)).elim hq.ne_one (fun hqq => Nat.ne_of_lt ha1 (Nat.eq_of_mul_eq_mul_left hq.pos ((Nat.mul_one q).trans hqq)))⟩
theorem variableAnchor_positional_transport_and_depth {A₁ A₂ : ℕ} (R : AnchorRefinement A₁ A₂) (t r p e : ℕ) (M : Finset ℕ) (hr : r < A₁) (hp : 1 ≤ p) :
    let t' := t / R.kappa; let r' := A₁ * (t % R.kappa) + r
    r' < A₂ ∧ A₂ * t' + r' = A₁ * t + r ∧ (A₁ * t + r) / A₁ = R.kappa * t' + r' / A₁ ∧
    (A₂ * t' + r' ∈ M ↔ A₁ * t + r ∈ M) ∧ wavesetExactSelector A₂ p e t' r' = wavesetExactSelector A₁ p e t r := by
  dsimp only; set t' := t / R.kappa; set r' := A₁ * (t % R.kappa) + r; have hA₂ : 0 < A₂ := R.h_mul ▸ Nat.mul_pos R.h_kappa R.hA₁
  have hr' : r' < A₂ := lt_of_lt_of_le (Nat.add_lt_add_left hr (A₁ * (t % R.kappa))) (le_trans (Nat.le_of_eq (show A₁ * (t % R.kappa) + A₁ = A₁ * (t % R.kappa + 1) by ring))
    (le_trans (Nat.mul_le_mul_left A₁ (Nat.succ_le_of_lt (Nat.mod_lt t R.h_kappa))) (Nat.le_of_eq (by rw [Nat.mul_comm, R.h_mul]))))
  have hcard : A₂ * t' + r' = A₁ * t + r := by
    calc A₂ * t' + r' = (R.kappa * A₁) * (t / R.kappa) + (A₁ * (t % R.kappa) + r) := by
            exact congrArg (fun z => z * t' + r') R.h_mul.symm
      _ = A₁ * (R.kappa * (t / R.kappa) + t % R.kappa) + r := by ring
      _ = A₁ * t + r := by rw [Nat.div_add_mod t R.kappa]
  have htr := (variableAnchor_grid_transport R (A₁ * t + r)).1
  rw [show (A₁ * t + r) / A₂ = t' by rw [← hcard, Nat.mul_add_div hA₂, Nat.div_eq_of_lt hr', Nat.add_zero], show (A₁ * t + r) % A₂ = r' by rw [← hcard, Nat.mul_add_mod, Nat.mod_eq_of_lt hr']] at htr
  refine ⟨hr', hcard, htr, by rw [hcard], ?_⟩
  unfold wavesetExactSelector; rw [wavesetDepthPulse_eq_dvd_indicator hp, wavesetDepthPulse_eq_dvd_indicator hp, wavesetDepthPulse_eq_dvd_indicator hp, wavesetDepthPulse_eq_dvd_indicator hp, hcard]

/-! ## Section 2: Track `44-VAL` — Disjoint `p`-ven Valuation Shells & `PrimeEX` Parity Sandwich -/
private noncomputable def waveBlock (t W : ℕ) : Finset ℕ := Finset.Icc (t * W + 1) ((t + 1) * W)
noncomputable def pvenPowWaveSet (p k M W t : ℕ) : Finset ℕ := (waveBlock t W).filter (fun x => p ^ k ∣ x ∧ Nat.Coprime x M)
noncomputable def pvenWaveSet (p M W t : ℕ) : Finset ℕ := pvenPowWaveSet p 1 M W t
noncomputable def pvenExactShell (p k M W t : ℕ) : Finset ℕ := (waveBlock t W).filter (fun x => p ^ k ∣ x ∧ ¬ (p ^ (k + 1) ∣ x) ∧ Nat.Coprime x M)
private theorem div_lt_of_ge2 {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) (hdiv : m % p = 0) : m / p < m := by
  have hmul := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)
  have hq1 : 1 ≤ m / p := (Nat.eq_zero_or_pos (m / p)).elim (fun h0 => False.elim (Nat.ne_of_gt hm (by rw [← hmul, h0, Nat.mul_zero]))) id
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right hq1) (le_trans (Nat.le_of_eq (show m / p + m / p = 2 * (m / p) by ring)) (le_trans (Nat.mul_le_mul_right (m / p) hp) (Nat.le_of_eq hmul)))
private noncomputable def vpNatAux (p : ℕ) : ℕ → ℕ → ℕ | 0, _ => 0 | f + 1, x => if 2 ≤ p ∧ 1 ≤ x ∧ x % p = 0 then 1 + vpNatAux p f (x / p) else 0
noncomputable def vpNat (p x : ℕ) : ℕ := vpNatAux p x x
private theorem vpNatAux_ge {p : ℕ} : ∀ f x : ℕ, x ≤ f → vpNatAux p f x = vpNatAux p x x
  | 0, x, h => by rw [Nat.eq_zero_of_le_zero h]
  | _ + 1, 0, _ => by simp [vpNatAux]
  | f + 1, m + 1, h => by
    simp only [vpNatAux]
    rcases Nat.lt_or_ge p 2 with hp | hp
    · simp only [Nat.not_le_of_gt hp, false_and, ↓reduceIte]
    · rcases Nat.eq_zero_or_pos ((m + 1) % p) with hd | hpos
      · have hlt := div_lt_of_ge2 hp (Nat.succ_pos m) hd
        have hc : 2 ≤ p ∧ 1 ≤ m + 1 ∧ (m + 1) % p = 0 := ⟨hp, Nat.succ_pos m, hd⟩
        simp only [hc, vpNatAux_ge f _ (Nat.le_of_lt_succ (lt_of_lt_of_le hlt h)), vpNatAux_ge m _ (Nat.le_of_lt_succ hlt)]
      · have hne : ¬ (2 ≤ p ∧ 1 ≤ m + 1 ∧ (m + 1) % p = 0) := fun hc => Nat.ne_of_gt hpos hc.2.2
        simp only [hne, ↓reduceIte]
theorem vpNat_spec {p x : ℕ} (hp : 2 ≤ p) (hx : 1 ≤ x) : p ^ vpNat p x ∣ x ∧ ¬ (p ^ (vpNat p x + 1) ∣ x) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases x with _ | m; · exact False.elim (Nat.not_le_of_gt (Nat.succ_pos 0) hx)
    unfold vpNat; simp only [vpNatAux]; rcases Nat.eq_zero_or_pos ((m + 1) % p) with hdiv | hpos
    · have hlt := div_lt_of_ge2 hp hx hdiv; simp only [hp, hx, hdiv, and_self, ↓reduceIte, vpNatAux_ge m _ (Nat.le_of_lt_succ hlt)]
      have hmul : p * ((m + 1) / p) = m + 1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)
      have hq1 : 1 ≤ (m + 1) / p := (Nat.eq_zero_or_pos _).elim (fun h0 => False.elim (Nat.ne_of_gt hx (by rw [← hmul, h0, Nat.mul_zero]))) id
      obtain ⟨hd1, hd2⟩ := ih _ hlt hq1; change p ^ (1 + vpNat p ((m + 1) / p)) ∣ m + 1 ∧ ¬ p ^ (1 + vpNat p ((m + 1) / p) + 1) ∣ m + 1
      refine ⟨by rw [Nat.add_comm 1 _, pow_succ']; have h1 := mul_dvd_mul_left p hd1; rwa [hmul] at h1, fun hb => ?_⟩
      have hb' : p * p ^ (vpNat p ((m + 1) / p) + 1) ∣ p * ((m + 1) / p) := by rw [hmul]; rwa [show p ^ (1 + vpNat p ((m + 1) / p) + 1) = p * p ^ (vpNat p ((m + 1) / p) + 1) by ring] at hb
      exact hd2 ((mul_dvd_mul_iff_left (Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos 1) hp))).mp hb')
    · rw [ite_eq_right (fun h => False.elim (Nat.ne_of_gt hpos h.2.2))]; exact ⟨by rw [pow_zero]; exact one_dvd _, by rw [Nat.zero_add, pow_one]; exact fun hd => Nat.ne_of_gt hpos (Nat.mod_eq_zero_of_dvd hd)⟩
theorem vpNat_eq_iff {p x k : ℕ} (hp : 2 ≤ p) (hx : 1 ≤ x) : vpNat p x = k ↔ p ^ k ∣ x ∧ ¬ (p ^ (k + 1) ∣ x) := by
  obtain ⟨hd, hnd⟩ := vpNat_spec hp hx
  exact ⟨fun h => h ▸ ⟨hd, hnd⟩, fun h => (lt_trichotomy (vpNat p x) k).elim (fun hlt => False.elim (hnd (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt hlt)) h.1)))
    (fun hge => hge.elim id (fun h' => False.elim (h.2 (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt h')) hd))))⟩
private theorem coprime_add_mul_iff (x k B : ℕ) : Nat.Coprime (x + k * B) B ↔ Nat.Coprime x B := by
  rw [Nat.Coprime, Nat.Coprime, Nat.gcd_comm (x + k * B) B, Nat.gcd_rec B (x + k * B), Nat.add_mul_mod_self_right, ← Nat.gcd_rec B x, Nat.gcd_comm]
private theorem card_coprime_ico_mul (a K M : ℕ) : ((Finset.Ico a (a + K * M)).filter (fun x => Nat.Coprime x M)).card = K * Nat.totient M := by
  have hblk : ∀ b, ((Finset.Ico b (b + M)).filter (fun x => Nat.Coprime x M)).card = Nat.totient M := fun b => by
    have hcop : ∀ x, Nat.Coprime x M ↔ Nat.Coprime (x % M) M := fun x => by rw [Nat.Coprime, Nat.Coprime, Nat.gcd_comm x M, Nat.gcd_rec M x]
    have himg : ((Finset.Ico b (b + M)).filter (fun x => Nat.Coprime x M)).image (· % M) = (Finset.range M).filter (fun r => Nat.Coprime r M) := by
      ext r; simp only [Finset.mem_image, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, ⟨hx, hc⟩, e⟩; exact e ▸ ⟨Nat.image_Ico_mod b M ▸ Finset.mem_image_of_mem _ hx, (hcop x).mp hc⟩
      · rintro ⟨hr, hc⟩; obtain ⟨x, hx, e⟩ := Finset.mem_image.mp ((Nat.image_Ico_mod b M).symm ▸ hr)
        exact ⟨x, ⟨hx, (hcop x).mpr (by rw [e]; exact hc)⟩, e⟩
    have hinj : Set.InjOn (· % M) ↑((Finset.Ico b (b + M)).filter (fun x => Nat.Coprime x M)) := fun x hx y hy hxy =>
      Nat.mod_injOn_Ico b M (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1) (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1) hxy
    rw [← Finset.card_image_of_injOn hinj, himg]; unfold Nat.totient; congr 1; ext r; simp only [Finset.mem_filter, Nat.coprime_comm]
  induction K with
  | zero => simp
  | succ K ih =>
    have hsp : Finset.Ico a (a + (K + 1) * M) = Finset.Ico a (a + K * M) ∪ Finset.Ico (a + K * M) (a + K * M + M) := by
      rw [show a + (K + 1) * M = a + K * M + M by ring]; exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right a _) (Nat.le_add_right _ M)).symm
    have hd : Disjoint ((Finset.Ico a (a + K * M)).filter (fun x => Nat.Coprime x M)) ((Finset.Ico (a + K * M) (a + K * M + M)).filter (fun x => Nat.Coprime x M)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => Nat.not_le_of_gt (Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
    rw [hsp, Finset.filter_union, Finset.card_union_of_disjoint hd, ih, hblk]; ring
private theorem card_mul_coprime_waveBlock {d K M : ℕ} (hd : 1 ≤ d) (hcop : Nat.Coprime d M) (t : ℕ) :
    ((waveBlock t (d * K * M)).filter (fun x => d ∣ x ∧ Nat.Coprime x M)).card = K * Nat.totient M := by
  have hwb : waveBlock t (K * M) = Finset.Ico (t * (K * M) + 1) (t * (K * M) + 1 + K * M) := by
    ext x; simp only [waveBlock, Finset.mem_Icc, Finset.mem_Ico]; rw [show t * (K * M) + 1 + K * M = (t + 1) * (K * M) + 1 by ring, Nat.lt_succ_iff]
  rw [← card_coprime_ico_mul (t * (K * M) + 1) K M, ← hwb]; symm
  refine Finset.card_bij (fun y _ => d * y) ?_ (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h) ?_
  · intro y hy; obtain ⟨hi, hc⟩ := Finset.mem_filter.mp hy; obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_trans (Nat.add_le_add_left hd (t * (d * K * M)))
      (le_trans (Nat.le_of_eq (show t * (d * K * M) + d = d * (t * (K * M) + 1) by ring)) (Nat.mul_le_mul_left d hl)),
      le_trans (Nat.mul_le_mul_left d hh) (Nat.le_of_eq (show d * ((t + 1) * (K * M)) = (t + 1) * (d * K * M) by ring))⟩, dvd_mul_right d y, hcop.mul_left hc⟩
  · intro x hx; obtain ⟨hi, ⟨y, rfl⟩, hc⟩ := Finset.mem_filter.mp hx; obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hi
    have hlt : d * (t * (K * M)) < d * y := lt_of_lt_of_le (show d * (t * (K * M)) < t * (d * K * M) + 1 by rw [show d * (t * (K * M)) = t * (d * K * M) by ring]; exact Nat.lt_succ_self _) hl
    have hle : d * y ≤ d * ((t + 1) * (K * M)) := by rw [show d * ((t + 1) * (K * M)) = (t + 1) * (d * K * M) by ring]; exact hh
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (lt_of_mul_lt_mul_left hlt (Nat.zero_le d)), le_of_mul_le_mul_left hle hd⟩, (Nat.coprime_mul_iff_left.mp hc).2⟩, rfl⟩
theorem card_pvenPowWaveSet_of_le {p j k M : ℕ} (hp : p.Prime) (hjk : j ≤ k) (hcop : Nat.Coprime p M) (t : ℕ) :
    (pvenPowWaveSet p j M (p ^ k * M) t).card = p ^ (k - j) * Nat.totient M := by
  rw [pvenPowWaveSet, show p ^ k * M = p ^ j * p ^ (k - j) * M by rw [← pow_add, Nat.add_sub_of_le hjk]]; exact card_mul_coprime_waveBlock (Nat.one_le_pow j p hp.pos) (hcop.pow_left j) t
theorem card_pvenWaveSet {p k M : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hcop : Nat.Coprime p M) (t : ℕ) :
    (pvenWaveSet p M (p ^ k * M) t).card = p ^ (k - 1) * Nat.totient M := card_pvenPowWaveSet_of_le hp hk hcop t
theorem card_pvenPowWaveSet {p k M : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p M) (t : ℕ) :
    (pvenPowWaveSet p k M (p ^ k * M) t).card = Nat.totient M := by rw [card_pvenPowWaveSet_of_le hp le_rfl hcop t, Nat.sub_self, pow_zero, Nat.one_mul]
theorem pven_power_ratio_exact {p k M : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hcop : Nat.Coprime p M) (t : ℕ) :
    p ^ (k - 1) * (pvenPowWaveSet p k M (p ^ k * M) t).card = (pvenWaveSet p M (p ^ k * M) t).card := by rw [card_pvenPowWaveSet hp hcop t, card_pvenWaveSet hp hk hcop t]
theorem card_pvenExactShell_of_lt {p j k M : ℕ} (hp : p.Prime) (hjk : j < k) (hcop : Nat.Coprime p M) (t : ℕ) :
    (pvenExactShell p j M (p ^ k * M) t).card = (p - 1) * p ^ (k - (j + 1)) * Nat.totient M := by
  have hsub : pvenPowWaveSet p (j + 1) M (p ^ k * M) t ⊆ pvenPowWaveSet p j M (p ^ k * M) t := fun x hx => by
    have h := Finset.mem_filter.mp hx; exact Finset.mem_filter.mpr ⟨h.1, dvd_trans (pow_dvd_pow p (Nat.le_succ j)) h.2.1, h.2.2⟩
  have heq : pvenExactShell p j M (p ^ k * M) t = pvenPowWaveSet p j M (p ^ k * M) t \ pvenPowWaveSet p (j + 1) M (p ^ k * M) t := by
    ext x; simp only [pvenExactShell, pvenPowWaveSet, Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.2⟩, fun h2 => h.2.2.1 h2.2.1⟩, fun h => ⟨h.1.1, h.1.2.1, fun hd2 => h.2 ⟨h.1.1, hd2, h.1.2.2⟩, h.1.2.2⟩⟩
  rw [heq, Finset.card_sdiff_of_subset hsub, card_pvenPowWaveSet_of_le hp (Nat.le_of_lt hjk) hcop t, card_pvenPowWaveSet_of_le hp (Nat.succ_le_of_lt hjk) hcop t]
  apply Nat.sub_eq_of_eq_add
  have hk_eq : k - j = k - (j + 1) + 1 := Nat.sub_eq_of_eq_add (by
    calc k = k - (j + 1) + (j + 1) := (Nat.sub_add_cancel (Nat.succ_le_of_lt hjk)).symm
      _ = k - (j + 1) + 1 + j := by ring)
  rw [hk_eq, pow_succ',
    show p * p ^ (k - (j + 1)) * Nat.totient M = (p - 1 + 1) * p ^ (k - (j + 1)) * Nat.totient M by rw [Nat.sub_add_cancel hp.pos]]; ring
theorem card_pvenExactShell_indep_k {p k M : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p M) (t : ℕ) :
    (pvenExactShell p k M (p ^ (k + 1) * M) t).card = (p - 1) * Nat.totient M ∧ (p - 1) * Nat.totient M = Nat.totient (p * M) :=
  ⟨by rw [card_pvenExactShell_of_lt hp (Nat.lt_succ_self k) hcop t, Nat.sub_self, pow_zero, Nat.mul_one], by rw [Nat.totient_mul hcop, Nat.totient_prime hp]⟩
theorem pvenWaveSet_shifted_properFlicker {p M W t x : ℕ} (hp : p.Prime) (ht : 1 ≤ t) (hsq : p * p ≤ W) (hx : x ∈ pvenWaveSet p M W t) : ProperFlicker p x := by
  have h := Finset.mem_filter.mp hx; have hd : p ∣ x := by simpa only [pow_one] using h.2.1
  exact ⟨hp, hd, le_trans hsq (le_trans (le_trans (le_trans (Nat.le_of_eq (Nat.one_mul W).symm) (Nat.mul_le_mul_right W ht)) (Nat.le_succ _)) (Finset.mem_Icc.mp h.1).1)⟩
noncomputable def evenValStrict (p m M W t : ℕ) : ℕ := ∑ j ∈ Finset.Icc 1 (m - 1), (pvenExactShell p (2 * j) M W t).card
noncomputable def evenValIncl (p m M W t : ℕ) : ℕ := evenValStrict p m M W t + (pvenPowWaveSet p (2 * m) M W t).card
noncomputable def evenValActual (p M W t : ℕ) : ℕ := ((pvenWaveSet p M W t).filter (fun x => vpNat p x % 2 = 0)).card
private theorem sum_even_shell_geom (p k : ℕ) (hp : 1 ≤ p) :
    (p + 1) * (∑ j ∈ Finset.Icc 1 k, (p - 1) * p ^ (2 * k + 1 - 2 * j)) + p = p ^ (2 * k + 1) := by
  induction k with
  | zero => rw [show Finset.Icc 1 0 = ∅ by ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; exact fun ⟨h1, h0⟩ => Nat.not_le_of_gt h1 h0, Finset.sum_empty]; ring
  | succ k ih =>
    have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]
      exact ⟨fun h => (eq_or_lt_of_le h.2).elim Or.inl (fun hlt => Or.inr ⟨h.1, Nat.le_of_lt_succ hlt⟩),
        fun h => h.elim (fun e => e.symm ▸ ⟨Nat.succ_pos k, le_rfl⟩) (fun h2 => ⟨h2.1, Nat.le_succ_of_le h2.2⟩)⟩
    have hsh : ∑ j ∈ Finset.Icc 1 k, (p - 1) * p ^ (2 * (k + 1) + 1 - 2 * j) = p ^ 2 * ∑ j ∈ Finset.Icc 1 k, (p - 1) * p ^ (2 * k + 1 - 2 * j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, Nat.sub_add_comm (le_trans (Nat.mul_le_mul_left 2 (Finset.mem_Icc.mp hj).2) (Nat.le_succ _)), pow_add]; ring
    have hsq : (p + 1) * (p - 1) + 1 = p ^ 2 := by
      rcases p with _ | q
      · exact False.elim (Nat.not_le_of_gt (Nat.succ_pos 0) hp)
      · simp only [Nat.add_sub_cancel]; ring
    rw [hins, Finset.sum_insert (fun h => Nat.not_le_of_gt (Nat.lt_succ_self k) (Finset.mem_Icc.mp h).2), Nat.add_sub_cancel_left, pow_one, hsh]
    calc _ = p ^ 2 * ((p + 1) * ∑ j ∈ Finset.Icc 1 k, (p - 1) * p ^ (2 * k + 1 - 2 * j) + p) := by rw [← hsq]; ring
      _ = p ^ 2 * p ^ (2 * k + 1) := by rw [ih]
      _ = p ^ (2 + (2 * k + 1)) := (pow_add p 2 (2 * k + 1)).symm
      _ = p ^ (2 * (k + 1) + 1) := by congr 1; ring
theorem primeEX_even_valuation_parity_sandwich {p m M : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hcop : Nat.Coprime p M) (t : ℕ) :
    let W := p ^ (2 * m) * M
    (p + 1) * evenValStrict p m M W t + p * Nat.totient M = (pvenWaveSet p M W t).card ∧
    (p + 1) * evenValIncl p m M W t = (pvenWaveSet p M W t).card + Nat.totient M ∧
    evenValStrict p m M W t ≤ evenValActual p M W t ∧ evenValActual p M W t ≤ evenValIncl p m M W t := by
  dsimp only; rcases m with _ | k; · exact False.elim (Nat.not_le_of_gt (Nat.succ_pos 0) hm)
  set W := p ^ (2 * (k + 1)) * M; have hsub1 : 2 * (k + 1) - 1 = 2 * k + 1 := by rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.add_sub_cancel]
  have heven : evenValStrict p (k + 1) M W t = (∑ j ∈ Finset.Icc 1 k, (p - 1) * p ^ (2 * k + 1 - 2 * j)) * Nat.totient M := by
    unfold evenValStrict; rw [Nat.add_sub_cancel, Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj => ?_
    rw [card_pvenExactShell_of_lt hp (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2) (Nat.succ_pos 1)) hcop t, Nat.add_comm (2 * j) 1, ← Nat.sub_sub, hsub1]
  have hstrict : (p + 1) * evenValStrict p (k + 1) M W t + p * Nat.totient M = (pvenWaveSet p M W t).card := by
    rw [heven, show (p + 1) * ((∑ j ∈ Finset.Icc 1 k, (p - 1) * p ^ (2 * k + 1 - 2 * j)) * Nat.totient M) + p * Nat.totient M =
      ((p + 1) * (∑ j ∈ Finset.Icc 1 k, (p - 1) * p ^ (2 * k + 1 - 2 * j)) + p) * Nat.totient M by ring, sum_even_shell_geom p k hp.pos, ← hsub1]
    exact (card_pvenWaveSet hp (Nat.mul_pos (Nat.succ_pos 1) (Nat.succ_pos k)) hcop t).symm
  have hincl : (p + 1) * evenValIncl p (k + 1) M W t = (pvenWaveSet p M W t).card + Nat.totient M := by unfold evenValIncl; rw [card_pvenPowWaveSet hp hcop t, ← hstrict]; ring
  set U := (Finset.Icc 1 k).biUnion (fun j => pvenExactShell p (2 * j) M W t)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 k) : Set ℕ) (fun j => pvenExactShell p (2 * j) M W t) := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    obtain ⟨hw, hd1, hnd1, _⟩ := Finset.mem_filter.mp hx₁; obtain ⟨_, hd2, hnd2, _⟩ := Finset.mem_filter.mp hx₂
    have hx1 := le_trans (Nat.le_add_left 1 _) (Finset.mem_Icc.mp hw).1
    exact hne (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 1) (((vpNat_eq_iff hp.two_le hx1).mpr ⟨hd1, hnd1⟩).symm.trans ((vpNat_eq_iff hp.two_le hx1).mpr ⟨hd2, hnd2⟩)))
  have hU : U.card = evenValStrict p (k + 1) M W t := by
    unfold evenValStrict; rw [Nat.add_sub_cancel]; exact Finset.card_biUnion hdisj
  have hlo : U ⊆ (pvenWaveSet p M W t).filter (fun x => vpNat p x % 2 = 0) := fun x hx => by
    obtain ⟨j, hj, hxs⟩ := Finset.mem_biUnion.mp hx; obtain ⟨hw, hd, hnd, hc⟩ := Finset.mem_filter.mp hxs
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hw, by rw [pow_one]; exact dvd_trans (dvd_pow_self p (Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos 1) (Finset.mem_Icc.mp hj).1))) hd, hc⟩,
      by rw [(vpNat_eq_iff hp.two_le (le_trans (Nat.le_add_left 1 _) (Finset.mem_Icc.mp hw).1)).mpr ⟨hd, hnd⟩, Nat.mul_mod_right]⟩
  have hhi : (pvenWaveSet p M W t).filter (fun x => vpNat p x % 2 = 0) ⊆ U ∪ pvenPowWaveSet p (2 * (k + 1)) M W t := fun x hx => by
    obtain ⟨hxw, hev⟩ := Finset.mem_filter.mp hx; obtain ⟨hw, hpd, hc⟩ := Finset.mem_filter.mp hxw; rw [pow_one] at hpd
    obtain ⟨hd, hnd⟩ := vpNat_spec hp.two_le (le_trans (Nat.le_add_left 1 _) (Finset.mem_Icc.mp hw).1); set e := vpNat p x; set j := e / 2
    have he_eq : 2 * j = e := by have h := Nat.div_add_mod e 2; rwa [hev, Nat.add_zero] at h
    have hj1 : 1 ≤ j := (Nat.eq_zero_or_pos j).elim (fun h0 => False.elim (by rw [h0, Nat.mul_zero] at he_eq; rw [← he_eq, Nat.zero_add, pow_one] at hnd; exact hnd hpd)) id
    exact Finset.mem_union.mpr ((Nat.lt_or_ge j (k + 1)).elim
      (fun hlt => Or.inl (Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, Nat.le_of_lt_succ hlt⟩, Finset.mem_filter.mpr ⟨hw, he_eq.symm ▸ hd, he_eq.symm ▸ hnd, hc⟩⟩))
      (fun hge => Or.inr (Finset.mem_filter.mpr ⟨hw, dvd_trans (pow_dvd_pow p (he_eq ▸ Nat.mul_le_mul_left 2 hge)) hd, hc⟩)))
  exact ⟨hstrict, hincl, by rw [← hU]; exact Finset.card_le_card hlo,
    le_trans (Finset.card_le_card hhi) (by unfold evenValIncl; rw [← hU]; exact Finset.card_union_le U _)⟩

/-! ## Section 3: Joint Tensor `V_{p,k,r}`, Birth Horizons, Shadow Clock & 4th-Power Law -/
private noncomputable def bigOmegaAux : ℕ → ℕ → ℕ | 0, _ => 0 | f + 1, n => if 2 ≤ n then 1 + bigOmegaAux f (n / n.minFac) else 0
noncomputable def bigOmegaNat (n : ℕ) : ℕ := bigOmegaAux n n
private theorem bigOmegaAux_ge : ∀ f n : ℕ, n ≤ f → bigOmegaAux f n = bigOmegaAux n n
  | 0, n, h => by rw [Nat.eq_zero_of_le_zero h]
  | _ + 1, 0, _ => by simp [bigOmegaAux]
  | f + 1, m + 1, h => by
    simp only [bigOmegaAux]; rcases Nat.lt_or_ge (m + 1) 2 with hlt | hge
    · simp only [Nat.not_le_of_gt hlt, ↓reduceIte]
    · have hdiv := div_lt_of_ge2 (Nat.minFac_prime (Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self 1) hge))).two_le (le_trans (Nat.le_succ 1) hge) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd (m + 1)))
      simp only [hge, ↓reduceIte, bigOmegaAux_ge f _ (Nat.le_of_lt_succ (lt_of_lt_of_le hdiv h)), bigOmegaAux_ge m _ (Nat.le_of_lt_succ hdiv)]
theorem bigOmegaNat_step {n : ℕ} (hn : 2 ≤ n) : bigOmegaNat n = 1 + bigOmegaNat (n / n.minFac) := by
  rcases n with _ | m; · exact False.elim (Nat.not_le_of_gt (Nat.succ_pos 1) hn)
  have hdiv := div_lt_of_ge2 (Nat.minFac_prime (Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self 1) hn))).two_le (le_trans (Nat.le_succ 1) hn) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd (m + 1)))
  unfold bigOmegaNat; simp only [bigOmegaAux, hn, ↓reduceIte, bigOmegaAux_ge m _ (Nat.le_of_lt_succ hdiv)]
private theorem bigOmegaNat_lt2 {n : ℕ} (h : n < 2) : bigOmegaNat n = 0 := by
  rcases n with _ | m; · rfl
  · unfold bigOmegaNat; simp only [bigOmegaAux, Nat.not_le_of_gt h, ↓reduceIte]
theorem bigOmegaNat_prime {p : ℕ} (hp : p.Prime) : bigOmegaNat p = 1 := by rw [bigOmegaNat_step hp.two_le, hp.minFac_eq, Nat.div_self hp.pos, bigOmegaNat_lt2 (Nat.lt_succ_self 1)]
private theorem two_le_of_bigOmegaNat_pos {n : ℕ} (h : 1 ≤ bigOmegaNat n) : 2 ≤ n :=
  (Nat.lt_or_ge n 2).elim (fun hlt => False.elim (by rw [bigOmegaNat_lt2 hlt] at h; exact Nat.not_le_of_gt (Nat.succ_pos 0) h)) id
private theorem peel_minFac {n k : ℕ} (h : bigOmegaNat n = k + 1) :
    2 ≤ n ∧ n.minFac.Prime ∧ n.minFac * (n / n.minFac) = n ∧ bigOmegaNat (n / n.minFac) = k := by
  have hn2 := two_le_of_bigOmegaNat_pos (by rw [h]; exact Nat.succ_pos k); have hs := bigOmegaNat_step hn2; rw [h, Nat.add_comm k 1] at hs
  exact ⟨hn2, Nat.minFac_prime (Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self 1) hn2)), Nat.mul_div_cancel' (Nat.minFac_dvd n), Nat.add_left_cancel hs.symm⟩
private theorem nat_tri_123 {n : ℕ} (h1 : 1 ≤ n) (h3 : n ≤ 3) : n = 1 ∨ n = 2 ∨ n = 3 :=
  (eq_or_lt_of_le h1).elim (fun h => Or.inl h.symm) (fun hg1 => (eq_or_lt_of_le (Nat.succ_le_of_lt hg1)).elim (fun h => Or.inr (Or.inl h.symm)) (fun hg2 => Or.inr (Or.inr (le_antisymm h3 (Nat.succ_le_of_lt hg2)))))
theorem bigOmegaNat_eq_one_iff {n : ℕ} (hn : 2 ≤ n) : bigOmegaNat n = 1 ↔ n.Prime := by
  refine ⟨fun h1 => ?_, bigOmegaNat_prime⟩; obtain ⟨_, hp, hmul, h0⟩ := peel_minFac h1
  have hq1 : n / n.minFac = 1 := (Nat.lt_or_ge _ 2).elim (fun hlt => (Nat.eq_zero_or_pos _).elim
    (fun h0' => False.elim (Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos 1) hn) (by rw [← hmul, h0', Nat.mul_zero]))) (fun hpos => le_antisymm (Nat.le_of_lt_succ hlt) hpos))
    (fun hge => False.elim (by rw [bigOmegaNat_step hge] at h0; exact Nat.succ_ne_zero _ (Nat.add_comm 1 _ ▸ h0)))
  rw [hq1, Nat.mul_one] at hmul; exact hmul ▸ hp
theorem rough_pow_bigOmegaNat_le {B m : ℕ} (hm : 1 ≤ m) (hB : HeadRough B m) : B ^ bigOmegaNat m ≤ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_lt_of_le hm with rfl | hm2
    · rw [bigOmegaNat_lt2 (Nat.lt_succ_self 1), pow_zero]
    · have hp := Nat.minFac_prime (Nat.ne_of_gt hm2); have hmul := Nat.mul_div_cancel' (Nat.minFac_dvd m)
      have hu1 : 1 ≤ m / m.minFac := (Nat.eq_zero_or_pos _).elim (fun h0 => False.elim (Nat.ne_of_gt hm (by rw [← hmul, h0, Nat.mul_zero]))) id
      rw [bigOmegaNat_step (Nat.succ_le_of_lt hm2), Nat.add_comm 1 _, pow_succ']
      exact (Nat.mul_le_mul (hB _ hp (Nat.minFac_dvd m)) (ih _ (div_lt_of_ge2 hp.two_le hm (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))) hu1
        (fun t ht hd => hB t ht (hmul ▸ dvd_mul_of_dvd_right hd _)))).trans (Nat.le_of_eq hmul)
private theorem bigOmegaNat_pow_mul {p k u : ℕ} (hp : p.Prime) (hu : 1 ≤ u) (hr : HeadRough p u) : bigOmegaNat (p ^ k * u) = k + bigOmegaNat u := by
  induction k with
  | zero => rw [pow_zero, Nat.one_mul, Nat.zero_add]
  | succ k ih =>
    have hrk : HeadRough p (p ^ k * u) := fun t ht hd => (ht.dvd_mul.mp hd).elim (fun h => Nat.le_of_eq ((Nat.prime_dvd_prime_iff_eq ht hp).mp (ht.dvd_of_dvd_pow h)).symm) (hr t ht)
    have h2 : 2 ≤ p * (p ^ k * u) := le_trans hp.two_le (Nat.le_mul_of_pos_right p (Nat.mul_pos (Nat.one_le_pow k p hp.pos) hu))
    have hmp := Nat.minFac_prime (Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self 1) h2))
    have hmin : (p * (p ^ k * u)).minFac = p := le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p _))
      ((hmp.dvd_mul.mp (Nat.minFac_dvd _)).elim (fun h => Nat.le_of_eq ((Nat.prime_dvd_prime_iff_eq hmp hp).mp h).symm) (hrk _ hmp))
    rw [pow_succ', Nat.mul_assoc, bigOmegaNat_step h2, hmin, Nat.mul_div_right _ hp.pos, ih]; ring

noncomputable def V_pkr (I : Finset ℕ) (p k r : ℕ) : Finset ℕ := I.filter (fun x => 2 ≤ x ∧ x.minFac = p ∧ vpNat p x = k ∧ bigOmegaNat x = r)
theorem V_pkr_pairwise_disjoint (I : Finset ℕ) {p1 k1 r1 p2 k2 r2 : ℕ} (hne : (p1, k1, r1) ≠ (p2, k2, r2)) :
    Disjoint (V_pkr I p1 k1 r1) (V_pkr I p2 k2 r2) := by
  rw [Finset.disjoint_left]; intro x hx1 hx2; obtain ⟨_, _, hp1, hk1, hr1⟩ := Finset.mem_filter.mp hx1; obtain ⟨_, _, hp2, hk2, hr2⟩ := Finset.mem_filter.mp hx2
  have hp : p1 = p2 := hp1.symm.trans hp2; subst hp; exact hne (Prod.ext rfl (Prod.ext (hk1.symm.trans hk2) (hr1.symm.trans hr2)))
theorem V_pkr_birth_horizon_le {I : Finset ℕ} {p k r p_next x : ℕ} (hx : x ∈ V_pkr I p k r) (hnext : ∀ q : ℕ, q.Prime → p < q → p_next ≤ q) : k ≤ r ∧ p ^ k * p_next ^ (r - k) ≤ x := by
  obtain ⟨_, hx2, hmin, hvp, hOm⟩ := Finset.mem_filter.mp hx; have hx1 := le_trans (Nat.le_succ 1) hx2
  have hp : p.Prime := hmin ▸ Nat.minFac_prime (Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self 1) hx2))
  obtain ⟨hpk, hpk1⟩ := (vpNat_eq_iff hp.two_le hx1).mp hvp; set u := x / p ^ k; have hmul : p ^ k * u = x := Nat.mul_div_cancel' hpk
  have hu1 : 1 ≤ u := (Nat.eq_zero_or_pos u).elim (fun h0 => False.elim (Nat.ne_of_gt hx1 (by rw [← hmul, h0, Nat.mul_zero]))) id
  have hu_gt : ∀ q : ℕ, q.Prime → q ∣ u → p < q := fun q hq hqu =>
    lt_of_le_of_ne (hmin ▸ Nat.minFac_le_of_dvd hq.two_le (hmul ▸ dvd_mul_of_dvd_right hqu _)) (fun heq => hpk1 (by rw [pow_succ, ← hmul]; exact mul_dvd_mul_left (p ^ k) (heq ▸ hqu)))
  have hOm_eq : r = k + bigOmegaNat u := by rw [← hOm, ← hmul, bigOmegaNat_pow_mul hp hu1 (fun q hq hd => Nat.le_of_lt (hu_gt q hq hd))]
  refine ⟨hOm_eq ▸ Nat.le_add_right k _, ?_⟩; rw [show r - k = bigOmegaNat u by rw [hOm_eq, Nat.add_sub_cancel_left], ← hmul]
  exact Nat.mul_le_mul_left (p ^ k) (rough_pow_bigOmegaNat_le hu1 (fun q hq hd => hnext q hq (hu_gt q hq hd)))
theorem V_pkr_empty_below_birth_horizon {I : Finset ℕ} {p k r p_next U : ℕ}
    (hnext : ∀ q : ℕ, q.Prime → p < q → p_next ≤ q) (hzero : active U (p ^ k * p_next ^ (r - k)) = 0) : ∀ x ∈ V_pkr I p k r, U < x :=
  fun x hx => (Nat.lt_or_ge U _).elim (fun hlt => lt_of_lt_of_le hlt (V_pkr_birth_horizon_le hx hnext).2) (fun hge => False.elim (by rw [active_after hge] at hzero; exact Nat.one_ne_zero hzero))
theorem distinct_three_prime_horizon_le {p p1 p2 x : ℕ} (hp : p.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime)
    (h01 : p < p1) (h12 : p1 < p2) (hx : 1 ≤ x) (hd : p ∣ x) (hd1 : p1 ∣ x) (hd2 : p2 ∣ x) : p * p1 * p2 ≤ x := by
  have cop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → Nat.Coprime a b := fun ha hb hab => ha.coprime_iff_not_dvd.mpr fun h => Nat.ne_of_lt hab ((Nat.prime_dvd_prime_iff_eq ha hb).mp h)
  exact Nat.le_of_dvd hx (((cop hp hp2 (lt_trans h01 h12)).mul_left (cop hp1 hp2 h12)).mul_dvd_of_dvd_of_dvd ((cop hp hp1 h01).mul_dvd_of_dvd_of_dvd hd hd1) hd2)
theorem cubic_to_square_collapse {p x U : ℕ} (hx2 : 2 ≤ x) (hxU : x ≤ U) (hcub : U < p ^ 3) (hmin : x.minFac = p) (hcomp : ¬ x.Prime) :
    bigOmegaNat x = 2 ∧ ∃ q : ℕ, q.Prime ∧ p ≤ q ∧ x = p * q := by
  have hp : p.Prime := hmin ▸ Nat.minFac_prime (Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self 1) hx2))
  set q := x / p; have hmul : p * q = x := Nat.mul_div_cancel' (hmin ▸ Nat.minFac_dvd x)
  have hq2 : 2 ≤ q := (Nat.lt_or_ge q 2).elim (fun hlt => False.elim ((Nat.eq_zero_or_pos q).elim
    (fun h0 => Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos 1) hx2) (by rw [← hmul, h0, Nat.mul_zero])) (fun hpos => hcomp (by rw [← hmul, le_antisymm (Nat.le_of_lt_succ hlt) hpos, Nat.mul_one]; exact hp)))) id
  have hrough : HeadRough p q := fun t ht hd => hmin ▸ Nat.minFac_le_of_dvd ht.two_le (hmul ▸ dvd_mul_of_dvd_right hd p)
  have hq_pr : q.Prime := match Nat.decidablePrime q with
    | Decidable.isTrue h => h
    | Decidable.isFalse hnq =>
      have hm := Nat.minFac_prime (Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self 1) hq2))
      False.elim (Nat.not_le_of_gt hcub (le_trans (le_trans (Nat.le_of_eq (show p ^ 3 = p * p ^ 2 by ring))
        (le_trans (Nat.mul_le_mul_left p (Nat.pow_le_pow_left (hrough _ hm (Nat.minFac_dvd q)) 2)) (le_trans (Nat.mul_le_mul_left p (Nat.minFac_sq_le_self (lt_of_lt_of_le (Nat.succ_pos 1) hq2) hnq)) (Nat.le_of_eq hmul)))) hxU))
  exact ⟨by rw [bigOmegaNat_step hx2, hmin, bigOmegaNat_prime hq_pr], q, hq_pr, hrough q hq_pr (dvd_refl q), hmul.symm⟩

noncomputable def shadowPeriodicInd (B p x : ℕ) : ℤ := if p ∣ x ∧ Nat.Coprime x B then 1 else 0
noncomputable def shadowProperOwner (B p x : ℕ) : ℤ := (active x (p * p) : ℤ) * shadowPeriodicInd B p x
noncomputable def shadowShellInd (B p k x : ℕ) : ℤ := if p ^ k ∣ x ∧ ¬ (p ^ (k + 1) ∣ x) ∧ Nat.Coprime x B then 1 else 0
noncomputable def shadowShellOwner (B p k x : ℕ) : ℤ := (active x (p * p) : ℤ) * shadowShellInd B p k x
private theorem active_diff_birth_step (x h b : ℕ) (u : ℤ) : (active (x + h) b : ℤ) * u - (active x b : ℤ) * u = if x < b ∧ b ≤ x + h then u else 0 := by
  rcases Nat.lt_or_ge x b with hlt | hge
  · rw [active_before hlt]; rcases Nat.lt_or_ge (x + h) b with hlt2 | hge2
    · rw [active_before hlt2, ite_eq_right (fun h' => False.elim (Nat.not_le_of_gt hlt2 h'.2))]; ring
    · rw [active_after hge2]; simp only [hlt, hge2, and_self, ↓reduceIte, Nat.cast_one, Nat.cast_zero]; ring
  · rw [active_after hge, active_after (le_trans hge (Nat.le_add_right x h)), ite_eq_right (fun h' => False.elim (Nat.not_le_of_gt h'.1 hge))]; ring
theorem newtons_shadow_clock_stride_cancel {B p x h : ℕ} (hdvd : p * B ∣ h) :
    shadowProperOwner B p (x + h) - shadowProperOwner B p x = if x < p * p ∧ p * p ≤ x + h then shadowPeriodicInd B p x else 0 := by
  obtain ⟨c, rfl⟩ := hdvd; have h1 : (p ∣ x + p * B * c) ↔ p ∣ x := Nat.dvd_add_left ⟨B * c, by ring⟩
  have h2 : Nat.Coprime (x + p * B * c) B ↔ Nat.Coprime x B := by rw [show x + p * B * c = x + (p * c) * B by ring]; exact coprime_add_mul_iff x _ B
  unfold shadowProperOwner; rw [show shadowPeriodicInd B p (x + p * B * c) = shadowPeriodicInd B p x by unfold shadowPeriodicInd; simp only [h1, h2]]; exact active_diff_birth_step x (p * B * c) (p * p) _
theorem newtons_shadow_clock_kshell_cancel {B p k x h : ℕ} (hdvd : p ^ k * (p * B) ∣ h) :
    shadowShellOwner B p k (x + h) - shadowShellOwner B p k x = if x < p * p ∧ p * p ≤ x + h then shadowShellInd B p k x else 0 := by
  obtain ⟨c, rfl⟩ := hdvd; have h1 : (p ^ k ∣ x + p ^ k * (p * B) * c) ↔ p ^ k ∣ x := Nat.dvd_add_left ⟨p * B * c, by ring⟩
  have h2 : (p ^ (k + 1) ∣ x + p ^ k * (p * B) * c) ↔ p ^ (k + 1) ∣ x := Nat.dvd_add_left ⟨B * c, by rw [pow_succ]; ring⟩
  have h3 : Nat.Coprime (x + p ^ k * (p * B) * c) B ↔ Nat.Coprime x B := by rw [show x + p ^ k * (p * B) * c = x + (p ^ k * p * c) * B by ring]; exact coprime_add_mul_iff x _ B
  unfold shadowShellOwner; rw [show shadowShellInd B p k (x + p ^ k * (p * B) * c) = shadowShellInd B p k x by unfold shadowShellInd; simp only [h1, h2, h3]]; exact active_diff_birth_step x (p ^ k * (p * B) * c) (p * p) _
theorem conserved_xaxis_triple_reconstruction (w : WaveShearQuotientWitness) :
    ofGridCoord (toGridCoord w.A w.hA w.cardinal) = w.cardinal ∧ (toGridCoord w.A w.hA w.cardinal).t_wave = w.t_wave ∧
    (toGridCoord w.A w.hA w.cardinal).r_slot = w.r_slot ∧ w.A * w.t_wave + w.r_slot = w.d * w.u_cof + w.rem ∧
    ofSignedGridCoord (toSignedGridCoord w.A (w.cardinal : ℤ)) = (w.cardinal : ℤ) :=
  ⟨ofGridCoord_toGridCoord w.hA w.cardinal,
   by unfold toGridCoord WaveShearQuotientWitness.cardinal; dsimp only; rw [Nat.mul_add_div w.hA, Nat.div_eq_of_lt w.hr_lt, Nat.add_zero],
   by unfold toGridCoord WaveShearQuotientWitness.cardinal; dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt w.hr_lt], w.h_grid_eq, ofSignedGridCoord_toSignedGridCoord w.hA (w.cardinal : ℤ)⟩
theorem target_reflection_grid_borrow (A T R t r : ℕ) (hr : r < A) (hR : R < A) (hle : A * t + r ≤ A * T + R) :
    let b := if R < r then 1 else 0; R + A * b - r < A ∧ (A * T + R) - (A * t + r) = A * (T - t - b) + (R + A * b - r) := by
  dsimp only; rcases Nat.lt_or_ge R r with hbr | hbr
  · simp only [hbr, ↓reduceIte, Nat.mul_one]
    have htT : t + 1 ≤ T := (Nat.lt_or_ge t T).elim Nat.succ_le_of_lt (fun hge => False.elim (Nat.not_le_of_gt (lt_of_lt_of_le (Nat.add_lt_add_left hbr (A * T)) (Nat.add_le_add_right (Nat.mul_le_mul_left A hge) r)) hle))
    have hr_le : r ≤ R + A := le_trans (Nat.le_of_lt hr) (Nat.le_add_left A R)
    refine ⟨Nat.lt_of_add_lt_add_right (by rw [Nat.sub_add_cancel hr_le, Nat.add_comm A r]; exact Nat.add_lt_add_right hbr A), Nat.sub_eq_of_eq_add ?_⟩
    calc A * T + R = A * (T - t - 1 + (t + 1)) + R := by rw [Nat.sub_sub, Nat.sub_add_cancel htT]
      _ = A * (T - t - 1) + A * t + (R + A - r + r) := by rw [Nat.sub_add_cancel hr_le]; ring
      _ = A * (T - t - 1) + (R + A - r) + (A * t + r) := by ring
  · rw [ite_eq_right (fun h => False.elim (Nat.not_le_of_gt h hbr)), Nat.mul_zero, Nat.add_zero, Nat.sub_zero]
    have htT : t ≤ T := (Nat.lt_or_ge T t).elim (fun hlt => False.elim (Nat.not_le_of_gt (lt_of_lt_of_le (Nat.add_lt_add_left hR (A * T))
      (le_trans (Nat.le_of_eq (show A * T + A = A * (T + 1) by ring)) (le_trans (Nat.mul_le_mul_left A (Nat.succ_le_of_lt hlt)) (Nat.le_add_right _ _)))) hle)) id
    refine ⟨lt_of_le_of_lt (Nat.sub_le R r) hR, Nat.sub_eq_of_eq_add ?_⟩
    rw [show A * T + R = A * (T - t + t) + (R - r + r) by rw [Nat.sub_add_cancel htT, Nat.sub_add_cancel hbr]]; ring
theorem mod6_quotient_chiral_flip (t r : ℕ) : chi4Nat (6 * t + r) = ((-1 : ℤ) ^ t) * chi4Nat r := by
  have h6 : ∀ n, chi4Nat (n + 6) = -chi4Nat n := fun n => by
    unfold chi4Nat; have hlt := Nat.mod_lt n (Nat.succ_pos 3)
    rw [show (n + 6) % 2 = n % 2 by rw [show n + 6 = n + 3 * 2 by ring, Nat.add_mul_mod_self_right],
      show (n + 6) % 4 = (n % 4 + 2) % 4 by rw [Nat.add_mod, show 6 % 4 = 2 from rfl], (Nat.mod_mod_of_dvd n (show 2 ∣ 4 from ⟨2, rfl⟩)).symm]
    match h : n % 4 with
    | 0 | 1 | 2 | 3 => rfl
    | r' + 4 => exact False.elim (Nat.not_le_of_gt (lt_of_eq_of_lt h.symm hlt) (Nat.le_add_left 4 r'))
  induction t with
  | zero => rw [Nat.mul_zero, Nat.zero_add, pow_zero, one_mul]
  | succ t ih => rw [show 6 * (t + 1) + r = (6 * t + r) + 6 by ring, h6, ih, pow_succ]; ring
theorem parity_locked_primorial_promotion (q W : ℕ) : 4 * (q * W) = q * (4 * W) ∧ (6 ∣ W → 24 ∣ 4 * W) := ⟨by ring, fun ⟨c, hc⟩ => ⟨c, by rw [hc]; ring⟩⟩

private noncomputable def properSourceFinset (x : ℕ) : Finset ℕ := (Finset.Icc 2 x).filter (fun p => p.Prime ∧ p ∣ x ∧ p * p ≤ x)
noncomputable def r_src (x : ℕ) : ℕ := (properSourceFinset x).card
private noncomputable def primeDivisorsNat (x : ℕ) : Finset ℕ := (Finset.Icc 2 x).filter (fun p => p.Prime ∧ p ∣ x)
noncomputable def smallOmegaNat (x : ℕ) : ℕ := (primeDivisorsNat x).card
theorem fourth_power_pointwise_r_src {q0 U x : ℕ} (hx2 : 2 ≤ x) (hxU : x ≤ U) (hrough : HeadRough q0 x) (hwall : U < q0 ^ 4) :
    (r_src x : ℤ) - (if ¬ x.Prime then (1 : ℤ) else 0) =
      (if bigOmegaNat x = 3 ∧ smallOmegaNat x = 2 then (1 : ℤ) else 0) + 2 * (if bigOmegaNat x = 3 ∧ smallOmegaNat x = 3 then (1 : ℤ) else 0) := by
  have hx1 := le_trans (Nat.le_succ 1) hx2
  have hq0_pos : 0 < q0 := (Nat.lt_or_ge q0 2).elim (fun hlt => False.elim (Nat.not_le_of_gt (lt_of_le_of_lt (le_trans hx2 hxU) hwall)
    (le_trans (Nat.pow_le_pow_left (Nat.le_of_lt_succ hlt) 4) (by rw [one_pow]; exact Nat.le_succ 1)))) (lt_of_lt_of_le (Nat.succ_pos 1))
  have hOm1 : 1 ≤ bigOmegaNat x := by rw [bigOmegaNat_step hx2]; exact Nat.le_add_right 1 _
  have hOm3 : bigOmegaNat x ≤ 3 := (Nat.lt_or_ge _ 4).elim Nat.le_of_lt_succ (fun hge => False.elim (Nat.not_le_of_gt hwall (le_trans (le_trans (Nat.pow_le_pow_right hq0_pos hge) (rough_pow_bigOmegaNat_le hx1 hrough)) hxU)))
  rcases nat_tri_123 hOm1 hOm3 with h1 | h2 | h3
  · have hpr := (bigOmegaNat_eq_one_iff hx2).mp h1
    have hemp : properSourceFinset x = ∅ := by
      ext p; simp only [properSourceFinset, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, hp, hpx, hsq⟩; rw [(Nat.prime_dvd_prime_iff_eq hp hpr).mp hpx] at hsq
      exact Nat.not_le_of_gt (lt_of_le_of_lt (Nat.le_of_eq (Nat.mul_one x).symm) (Nat.mul_lt_mul_of_pos_left hpr.one_lt hpr.pos)) hsq
    rw [r_src, hemp, Finset.card_empty, h1, ite_eq_right (fun h => False.elim (h hpr)),
      ite_eq_right (fun h => False.elim (Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) h.1)),
      ite_eq_right (fun h => False.elim (Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) h.1))]; simp only [Nat.cast_zero]; ring
  · have hnp : ¬ x.Prime := fun hp => Nat.ne_of_lt (Nat.lt_succ_self 1) ((bigOmegaNat_prime hp).symm.trans h2)
    obtain ⟨_, ha, hmul, hOb⟩ := peel_minFac h2
    set a := x.minFac; set b := x / a
    have hmul' : a * b = x := hmul
    have hb := (bigOmegaNat_eq_one_iff (two_le_of_bigOmegaNat_pos (hOb ▸ le_rfl))).mp hOb
    have hab : a ≤ b := Nat.minFac_le_of_dvd hb.two_le ⟨a, hmul'.symm.trans (Nat.mul_comm a b)⟩
    have hsing : properSourceFinset x = {a} := by
      ext p; simp only [properSourceFinset, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      exact ⟨fun h => (h.2.1.dvd_mul.mp (hmul'.symm ▸ h.2.2.1)).elim (fun h1 => (Nat.prime_dvd_prime_iff_eq h.2.1 ha).mp h1)
        (fun h2 => by have he := (Nat.prime_dvd_prime_iff_eq h.2.1 hb).mp h2; have hsq := h.2.2.2; rw [he, ← hmul'] at hsq; exact he.trans (le_antisymm (le_of_mul_le_mul_right hsq hb.pos) hab)),
        fun he => by subst he; exact ⟨⟨ha.two_le, Nat.le_of_dvd hx1 (Nat.minFac_dvd x)⟩, ha, Nat.minFac_dvd x, hmul' ▸ Nat.mul_le_mul_left a hab⟩⟩
    rw [r_src, hsing, Finset.card_singleton, h2]; simp only [hnp, Nat.cast_one]; norm_num
  · have hnp : ¬ x.Prime := fun hp => Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) ((bigOmegaNat_prime hp).symm.trans h3)
    obtain ⟨_, ha, hau, hOu⟩ := peel_minFac h3; obtain ⟨_, hb, hbc, hOc⟩ := peel_minFac hOu; set a := x.minFac; set u := x / a; set b := u.minFac; set c := u / b
    have hc := (bigOmegaNat_eq_one_iff (two_le_of_bigOmegaNat_pos (hOc ▸ le_rfl))).mp hOc; have habc : a * (b * c) = x := by rw [hbc, hau]
    have hda : a ∣ x := ⟨b * c, habc.symm⟩; have hdb : b ∣ x := ⟨a * c, by rw [← habc]; ring⟩; have hdc : c ∣ x := ⟨a * b, by rw [← habc]; ring⟩
    have hsupp : primeDivisorsNat x = {a, b, c} := by
      ext p; simp only [primeDivisorsNat, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => (h.2.1.dvd_mul.mp (habc.symm ▸ h.2.2)).elim (fun h1 => Or.inl ((Nat.prime_dvd_prime_iff_eq h.2.1 ha).mp h1))
        (fun h2 => (h.2.1.dvd_mul.mp h2).elim (fun h' => Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq h.2.1 hb).mp h'))) (fun h' => Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq h.2.1 hc).mp h')))),
        fun h => h.elim (fun e => e.symm ▸ ⟨⟨ha.two_le, Nat.le_of_dvd hx1 hda⟩, ha, hda⟩)
          (fun h' => h'.elim (fun e => e.symm ▸ ⟨⟨hb.two_le, Nat.le_of_dvd hx1 hdb⟩, hb, hdb⟩) (fun e => e.symm ▸ ⟨⟨hc.two_le, Nat.le_of_dvd hx1 hdc⟩, hc, hdc⟩))⟩
    have hsq_of : ∀ p m, p * m = x → q0 * q0 ≤ m → p * p ≤ x := fun p m hpm hqm =>
      hpm ▸ Nat.mul_le_mul_left p (le_trans (Nat.le_of_lt ((Nat.lt_or_ge p (q0 * q0)).elim id fun hge => False.elim
        (Nat.not_le_of_gt hwall (le_trans (le_trans (by rw [show q0 ^ 4 = (q0 * q0) * (q0 * q0) by ring]; exact Nat.mul_le_mul hge hqm) (Nat.le_of_eq hpm)) hxU)))) hqm)
    have hsrc : properSourceFinset x = primeDivisorsNat x := by
      ext p; simp only [properSourceFinset, primeDivisorsNat, Finset.mem_filter]
      refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, ?_⟩⟩
      have hp_mem : p ∈ ({a, b, c} : Finset ℕ) := by rw [← hsupp]; exact Finset.mem_filter.mpr ⟨h.1, h.2.1, h.2.2⟩
      rcases Finset.mem_insert.mp hp_mem with rfl | hbc'
      · exact hsq_of a (b * c) habc (Nat.mul_le_mul (hrough b hb hdb) (hrough c hc hdc))
      · rcases Finset.mem_insert.mp hbc' with rfl | hc'
        · exact hsq_of b (a * c) (by rw [← habc]; ring) (Nat.mul_le_mul (hrough a ha hda) (hrough c hc hdc))
        · rw [Finset.mem_singleton.mp hc']; exact hsq_of c (a * b) (by rw [← habc]; ring) (Nat.mul_le_mul (hrough a ha hda) (hrough b hb hdb))
    have hom1 : 1 ≤ smallOmegaNat x := by rw [smallOmegaNat, hsupp]; exact Finset.card_pos.mpr ⟨a, Finset.mem_insert_self a _⟩
    have hom3 : smallOmegaNat x ≤ 3 := by rw [smallOmegaNat, hsupp]; exact le_trans (Finset.card_insert_le a {b, c}) (Nat.add_le_add_right (le_trans (Finset.card_insert_le b {c}) (by rw [Finset.card_singleton])) 1)
    rw [r_src, hsrc, ← smallOmegaNat, h3]
    simp only [hnp]
    rcases nat_tri_123 hom1 hom3 with h | h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
    · rw [h]; norm_num
theorem fourth_power_M1_minus_Amiss_eq_Q_plus_two_T (R : Finset ℕ) (q0 U : ℕ) (hwall : U < q0 ^ 4) (hR : ∀ x ∈ R, 2 ≤ x ∧ x ≤ U ∧ HeadRough q0 x) :
    let M_1 := ∑ x ∈ R, r_src x; let A_miss := R.filter (fun x => ¬ x.Prime)
    let Q_set := R.filter (fun x => bigOmegaNat x = 3 ∧ smallOmegaNat x = 2); let T_set := R.filter (fun x => bigOmegaNat x = 3 ∧ smallOmegaNat x = 3)
    ((M_1 : ℤ) - (A_miss.card : ℤ) = (Q_set.card : ℤ) + 2 * (T_set.card : ℤ)) ∧
    (((R.filter Nat.Prime).card : ℤ) = (R.card : ℤ) - (M_1 : ℤ) + (Q_set.card : ℤ) + 2 * (T_set.card : ℤ)) := by
  have hite : ∀ (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P], (∑ x ∈ S, if P x then (1 : ℤ) else 0) = ((S.filter P).card : ℤ) := fun S P _ => by
    rw [Finset.sum_ite]; simp only [Finset.sum_const_zero, add_zero, Finset.sum_const]; ring
  dsimp only; set M_1 := ∑ x ∈ R, r_src x; set A_miss := R.filter (fun x => ¬ x.Prime)
  set Q_set := R.filter (fun x => bigOmegaNat x = 3 ∧ smallOmegaNat x = 2); set T_set := R.filter (fun x => bigOmegaNat x = 3 ∧ smallOmegaNat x = 3)
  have h1 : (M_1 : ℤ) - (A_miss.card : ℤ) = (Q_set.card : ℤ) + 2 * (T_set.card : ℤ) := by
    have hsum := Finset.sum_congr (rfl : R = R) fun x hx => fourth_power_pointwise_r_src (hR x hx).1 (hR x hx).2.1 (hR x hx).2.2 hwall
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, hite, Finset.sum_add_distrib, ← Finset.mul_sum, hite, hite] at hsum; exact hsum
  have hpart : ((R.filter Nat.Prime).card : ℤ) + (A_miss.card : ℤ) = (R.card : ℤ) := by
    rw [← Nat.cast_add]; congr 1; rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp)]
    congr 1; ext x
    match Nat.decidablePrime x with
    | Decidable.isTrue hx => simp [hx]
    | Decidable.isFalse hx => simp [hx]
  exact ⟨h1, by rw [add_assoc ((R.card : ℤ) - (M_1 : ℤ)), ← h1, ← hpart]; ring⟩

/-! ## Section 4: Saito `v29` Hardened `P_{n+1}#` Certificate, Native First-Owner & Loophole Exclusions -/

/-- Physically hardened `P_{n+1}#` continuance certificate enforcing exact witness-phase equality,
    `W ∣ A`, complete preceding-prime prefix, native LPF first-ownership, and actual set-difference turnover. -/
abbrev HardenedPnPlusOneContinuanceCertificate (A W q : ℕ) : Type :=
  { C : StrictPnPlusOneContinuanceCertificate A W q //
    C.1.1.2.1 = C.1.1.2.2.1.t_wave % q ∧
    W ∣ A ∧
    (∀ p : ℕ, p.Prime → p < q → p ∣ W) ∧
    (A * C.1.1.2.2.1.t_wave + C.1.1.1).minFac = q ∧
    C.1.2.2.2.1 ⊆ C.1.2.1 ∧
    Disjoint (C.1.2.1 \ C.1.2.2.2.1) C.1.2.2.2.2.1 ∧
    Disjoint ((C.1.2.1 \ C.1.2.2.2.1) ∪ C.1.2.2.2.2.1) C.1.2.2.2.2.2 ∧
    C.1.2.2.1 = (C.1.2.1 \ C.1.2.2.2.1) ∪ C.1.2.2.2.2.1 ∪ C.1.2.2.2.2.2 }

/-- Forgetful projection from the hardened `P_{n+1}#` certificate to `StrictPnPlusOneContinuanceCertificate`. -/
def HardenedPnPlusOneContinuanceCertificate.toStrict {A W q : ℕ}
    (H : HardenedPnPlusOneContinuanceCertificate A W q) :
    StrictPnPlusOneContinuanceCertificate A W q := H.1

/-- Forgetful projection from the hardened `P_{n+1}#` certificate to the legacy `PnPlusOneContinuanceCertificate`. -/
noncomputable def HardenedPnPlusOneContinuanceCertificate.toLegacy {A W q : ℕ}
    (H : HardenedPnPlusOneContinuanceCertificate A W q) :
    PrimorialProgressionPnPlusOneRules.PnPlusOneContinuanceCertificate A W q :=
  StrictPnPlusOneContinuanceCertificate.toLegacy H.1

/-- Derived physical witness-phase, native LPF first-ownership, and turnover cardinality identity
    proved directly from the set-difference transition `next = (curr \ loss) ∪ gain ∪ diag`. -/
theorem hardened_phase_lpf_and_turnover_exact {A W q : ℕ}
    (H : HardenedPnPlusOneContinuanceCertificate A W q) :
    H.1.1.1.2.1 = H.1.1.1.2.2.1.t_wave % q ∧
    (A * H.1.1.1.2.2.1.t_wave + H.1.1.1.1).minFac = q ∧
    H.1.1.2.2.1.card + H.1.1.2.2.2.1.card =
      H.1.1.2.1.card + H.1.1.2.2.2.2.1.card + H.1.1.2.2.2.2.2.card := by
  obtain ⟨hphase, _, _, hmin, hsub, hd1, hd2, hnext⟩ := H.2
  refine ⟨hphase, hmin, ?_⟩
  rw [hnext, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_sdiff_of_subset hsub]
  calc _ = (H.1.1.2.1.card - H.1.1.2.2.2.1.card + H.1.1.2.2.2.1.card) + H.1.1.2.2.2.2.1.card + H.1.1.2.2.2.2.2.card := by ring
    _ = H.1.1.2.1.card + H.1.1.2.2.2.2.1.card + H.1.1.2.2.2.2.2.card := by rw [Nat.sub_add_cancel (Finset.card_le_card hsub)]

/-- Native constructive LPF first-ownership theorem: when `W ∣ A`, `W` absorbs every prime `< q`,
    and `Nat.Coprime r W`, any prime `q ∣ A * t + r` (with `2 ≤ A * t + r`) is the exact least prime factor. -/
theorem primorial_first_owner_minFac_eq {A W q t r : ℕ}
    (hWA : W ∣ A) (hpref : ∀ p : ℕ, p.Prime → p < q → p ∣ W)
    (hcop : Nat.Coprime r W) (hq : q.Prime) (hdvd : q ∣ A * t + r) (h2 : 2 ≤ A * t + r) :
    (A * t + r).minFac = q := by
  have hp := Nat.minFac_prime (Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self 1) h2))
  refine le_antisymm (Nat.minFac_le_of_dvd hq.two_le hdvd)
    ((Nat.lt_or_ge (A * t + r).minFac q).elim (fun hlt => ?_) id)
  have hpW : (A * t + r).minFac ∣ W := hpref _ hp hlt
  have hpr : (A * t + r).minFac ∣ r :=
    (Nat.dvd_add_right (dvd_trans hpW (dvd_trans hWA (dvd_mul_right A t)))).mp
      (Nat.minFac_dvd (A * t + r))
  exact False.elim (hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpr hpW))

/-- Concrete Saito `v29` loophole-exclusion witness separating phase mismatch (`A = 120, t = 6, r = 1, q = 7`)
    and non-`W ∣ A` smaller-LPF capture (`A = 8, t = 13, r = 1, x = 105, minFac = 3 ≠ 7`). -/
theorem hardened_loophole_exclusions :
    120 * 6 + 1 = 721 ∧ 721 = 7 * 103 ∧ 6 % 7 ≠ 0 ∧
    8 * 13 + 1 = 105 ∧ (105 : ℕ).minFac = 3 ∧ (105 : ℕ).minFac ≠ 7 := by
  have h105 : (105 : ℕ).minFac = 3 := by
    have hp : (105 : ℕ).minFac.Prime := Nat.minFac_prime (show (105 : ℕ) ≠ 1 by norm_num)
    refine le_antisymm (Nat.minFac_le_of_dvd (Nat.le_succ 2) ⟨35, rfl⟩)
      ((eq_or_lt_of_le hp.two_le).elim (fun h2 => False.elim ?_) Nat.succ_le_of_lt)
    have h2d : (2 : ℕ) ∣ 105 := by rw [h2]; exact Nat.minFac_dvd 105
    exact Nat.one_ne_zero ((show (105 : ℕ) % 2 = 1 from rfl).symm.trans (Nat.mod_eq_zero_of_dvd h2d))
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, h105, by rw [h105]; norm_num⟩

end

public section

/-! ## Section 5: `LS-G06` Disjoint Turnover Hardening, Native Carrier Binding & Typed Transitions (`Pillar 35`) -/

def DerivedTurnover (curr next : Finset ℕ) : Finset ℕ × Finset ℕ × Finset ℕ := (curr ∩ next, curr \ next, next \ curr)

theorem derivedTurnover_laws (curr next : Finset ℕ) :
    Disjoint (curr \ next) (next \ curr) ∧ next = (curr ∩ next) ∪ (next \ curr) ∧
    curr = (curr ∩ next) ∪ (curr \ next) ∧ curr.card + (next \ curr).card = next.card + (curr \ next).card ∧
    ((next.card : ℤ) - (curr.card : ℤ)) = ((next \ curr).card : ℤ) - ((curr \ next).card : ℤ) := by
  have hdisj_lf : Disjoint (curr \ next) (next \ curr) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hdisj_rf : Disjoint (curr ∩ next) (next \ curr) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hdisj_rl : Disjoint (curr ∩ next) (curr \ next) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hnext : next = (curr ∩ next) ∪ (next \ curr) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun hx => if hc : x ∈ curr then Or.inl ⟨hc, hx⟩ else Or.inr ⟨hx, hc⟩, fun h => h.elim And.right And.left⟩
  have hcurr : curr = (curr ∩ next) ∪ (curr \ next) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun hx => if hn : x ∈ next then Or.inl ⟨hx, hn⟩ else Or.inr ⟨hx, hn⟩, fun h => h.elim And.left And.left⟩
  have hcard_next : next.card = (curr ∩ next).card + (next \ curr).card := by
    conv_lhs => rw [hnext]; exact Finset.card_union_of_disjoint hdisj_rf
  have hcard_curr : curr.card = (curr ∩ next).card + (curr \ next).card := by
    conv_lhs => rw [hcurr]; exact Finset.card_union_of_disjoint hdisj_rl
  have hnat : curr.card + (next \ curr).card = next.card + (curr \ next).card := by rw [hcard_curr, hcard_next]; ring
  have hint : ((next.card : ℤ) - (curr.card : ℤ)) = ((next \ curr).card : ℤ) - ((curr \ next).card : ℤ) := by
    have hz : ((curr.card : ℤ) + ((next \ curr).card : ℤ)) = (next.card : ℤ) + ((curr \ next).card : ℤ) := by exact_mod_cast hnat
    linarith
  exact ⟨hdisj_lf, hnext, hcurr, hnat, hint⟩

abbrev StrictlyDisjointTurnoverCertificate (A W q : ℕ) : Type :=
  { H : HardenedPnPlusOneContinuanceCertificate A W q //
    Disjoint H.1.1.2.2.2.1 (H.1.1.2.2.2.2.1 ∪ H.1.1.2.2.2.2.2) }

def StrictlyDisjointTurnoverCertificate.toHardened {A W q : ℕ}
    (S : StrictlyDisjointTurnoverCertificate A W q) : HardenedPnPlusOneContinuanceCertificate A W q := S.1

noncomputable def hardenedTurnoverTuple {A W q : ℕ} (H : HardenedPnPlusOneContinuanceCertificate A W q) :
    Finset ℕ × Finset ℕ × Finset ℕ × Finset ℕ × Finset ℕ × ℕ :=
  (H.1.1.2.1, H.1.1.2.2.1, H.1.1.2.2.2.1, H.1.1.2.2.2.2.1, H.1.1.2.2.2.2.2, A * H.1.1.1.2.2.1.t_wave + H.1.1.1.1)

theorem strictlyDisjointTurnover_exact_sdiff {A W q : ℕ} (S : StrictlyDisjointTurnoverCertificate A W q) :
    let t := hardenedTurnoverTuple S.toHardened
    t.2.2.1 = t.1 \ t.2.1 ∧ t.2.2.2.1 ∪ t.2.2.2.2.1 = t.2.1 \ t.1 ∧ t.1 \ t.2.2.1 = t.1 ∩ t.2.1 := by
  dsimp only [StrictlyDisjointTurnoverCertificate.toHardened, hardenedTurnoverTuple]
  obtain ⟨_, _, _, _, hsub, hd1, hd2, hnext⟩ := S.1.2
  have hdisj := S.2
  set curr := S.1.1.1.2.1; set next := S.1.1.1.2.2.1
  set loss := S.1.1.1.2.2.2.1; set gain := S.1.1.1.2.2.2.2.1; set diag := S.1.1.1.2.2.2.2.2
  have hloss : loss = curr \ next := by
    ext x; simp only [Finset.mem_sdiff]
    refine ⟨fun hx => ⟨hsub hx, fun hxn => ?_⟩, fun ⟨hxc, hxnn⟩ => ?_⟩
    · rw [hnext] at hxn
      rcases Finset.mem_union.mp hxn with h1 | hd
      · rcases Finset.mem_union.mp h1 with hcl | hg
        · exact (Finset.mem_sdiff.mp hcl).2 hx
        · exact Finset.disjoint_left.mp hdisj hx (Finset.mem_union_left diag hg)
      · exact Finset.disjoint_left.mp hdisj hx (Finset.mem_union_right gain hd)
    · exact if hxl : x ∈ loss then hxl else False.elim (hxnn (by
        rw [hnext]; exact Finset.mem_union_left diag (Finset.mem_union_left gain (Finset.mem_sdiff.mpr ⟨hxc, hxl⟩))))
  have hfresh : gain ∪ diag = next \ curr := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
    refine ⟨fun hgd => ⟨?_, fun hxc => ?_⟩, fun ⟨hxn, hxnc⟩ => ?_⟩
    · rw [hnext]; exact hgd.elim (fun hg => Finset.mem_union_left diag (Finset.mem_union_right _ hg)) (Finset.mem_union_right _)
    · exact if hxl : x ∈ loss then Finset.disjoint_left.mp hdisj hxl (Finset.mem_union.mpr hgd)
      else hgd.elim (fun hg => Finset.disjoint_left.mp hd1 (Finset.mem_sdiff.mpr ⟨hxc, hxl⟩) hg)
        (fun hd => Finset.disjoint_left.mp hd2 (Finset.mem_union_left gain (Finset.mem_sdiff.mpr ⟨hxc, hxl⟩)) hd)
    · rw [hnext] at hxn
      rcases Finset.mem_union.mp hxn with h1 | hd
      · rcases Finset.mem_union.mp h1 with hcl | hg
        · exact False.elim (hxnc (Finset.mem_sdiff.mp hcl).1)
        · exact Or.inl hg
      · exact Or.inr hd
  have hret : curr \ loss = curr ∩ next := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]
    refine ⟨fun ⟨hxc, hxnl⟩ => ⟨hxc, by rw [hnext]; exact Finset.mem_union_left diag (Finset.mem_union_left gain (Finset.mem_sdiff.mpr ⟨hxc, hxnl⟩))⟩,
      fun ⟨hxc, hxn⟩ => ⟨hxc, fun hxl => (Finset.mem_sdiff.mp (hloss ▸ hxl)).2 hxn⟩⟩
  exact ⟨hloss, hfresh, hret⟩

abbrev NativeBoundTurnoverCertificate (A W q : ℕ) (nativeBefore nativeAfter : Finset ℕ) : Type :=
  { S : StrictlyDisjointTurnoverCertificate A W q //
    let t := hardenedTurnoverTuple S.toHardened
    t.1 = nativeBefore ∧ t.2.1 = nativeAfter ∧ t.2.2.2.2.2 ∈ nativeBefore ∪ nativeAfter ∧
    Disjoint t.2.2.2.1 t.2.2.2.2.1 ∧ t.2.2.2.1 ∪ t.2.2.2.2.1 = nativeAfter \ nativeBefore }

theorem nativeBoundTurnover_conservation {A W q : ℕ} {nativeBefore nativeAfter : Finset ℕ}
    (N : NativeBoundTurnoverCertificate A W q nativeBefore nativeAfter) :
    let t := hardenedTurnoverTuple N.1.toHardened
    t.2.2.1 = nativeBefore \ nativeAfter ∧ t.2.2.2.1 ∪ t.2.2.2.2.1 = nativeAfter \ nativeBefore ∧
    nativeBefore.card + (nativeAfter \ nativeBefore).card = nativeAfter.card + (nativeBefore \ nativeAfter).card := by
  obtain ⟨hloss, _, _⟩ := strictlyDisjointTurnover_exact_sdiff N.1
  obtain ⟨hCurr, hNext, _, _, hGDU⟩ := N.2
  exact ⟨by rw [hloss, hCurr, hNext], hGDU, (derivedTurnover_laws nativeBefore nativeAfter).2.2.2.1⟩

def FixedCarrierPrefixPromotion (curr next : Finset ℕ) : Prop := next ⊆ curr
def PrimorialFrameExpansion (curr next : Finset ℕ) : Prop := curr ⊆ next
def MirroredTargetStep (E nextE : ℕ) (curr next : Finset ℕ) : Prop :=
  nextE = E + 2 ∧ (∀ x ∈ curr, x ≤ E) ∧ (∀ x ∈ next, x ≤ nextE)

theorem typed_turnover_transitions_conservation {E nextE : ℕ} {curr next : Finset ℕ} :
    (FixedCarrierPrefixPromotion curr next → next \ curr = ∅ ∧ curr.card = next.card + (curr \ next).card) ∧
    (PrimorialFrameExpansion curr next → curr \ next = ∅ ∧ next.card = curr.card + (next \ curr).card) ∧
    (MirroredTargetStep E nextE curr next →
      ((next.card : ℤ) - (curr.card : ℤ)) = ((next \ curr).card : ℤ) - ((curr \ next).card : ℤ)) := by
  have hcons := (derivedTurnover_laws curr next).2.2.2
  refine ⟨fun hT => ?_, fun hT => ?_, fun _ => hcons.2⟩
  · have hemp : next \ curr = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hT
    exact ⟨hemp, by have h := hcons.1; rw [hemp, Finset.card_empty, Nat.add_zero] at h; exact h⟩
  · have hemp : curr \ next = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hT
    exact ⟨hemp, by have h := hcons.1; rw [hemp, Finset.card_empty, Nat.add_zero] at h; exact h.symm⟩

theorem ls_g06_reentry_negative_control_721 :
    let s : Finset ℕ := {721}; let d : Finset ℕ := ∅
    (s ⊆ s) ∧ Disjoint (s \ s) s ∧ Disjoint ((s \ s) ∪ s) d ∧
    (s = (s \ s) ∪ s ∪ d) ∧ (s \ s = ∅) ∧ (s \ s = ∅) ∧ ¬ Disjoint s (s ∪ d) := by
  dsimp only
  refine ⟨Finset.Subset.refl _, ?_, Finset.disjoint_empty_right _, ?_, Finset.sdiff_self _, Finset.sdiff_self _, ?_⟩
  · rw [Finset.sdiff_self]; exact Finset.disjoint_empty_left _
  · rw [Finset.sdiff_self, Finset.empty_union, Finset.union_empty]
  · intro hdisj; exact Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self 721)
      (Finset.mem_union_left ∅ (Finset.mem_singleton_self 721))

end
end ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
