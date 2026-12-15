import AnalyticInternalCost
import AnalyticPowerCarry
import AnalyticLogSlot
import AnalyticPivotRates
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open PrimePulseGenerator.FactorialPrimorialGeneratorSource

theorem tilted_rim_bound {F N e d H L : ℕ} (hf : 2 ≤ F)
    (he : 2840 ≤ e) (hs : F^e ≤ N)
    (hd : 1 ≤ d) (hd' : d ≤ F) (hh : H+L ≤ 2*N) :
    let S := (Ioc (N/F^3) N).filter Nat.Prime
    (F:ℝ)^2 * |∑ p ∈ S, liftSwing N H L d 1 p| ≤
      152*((Nat.log 2 N:ℝ)+2)*N*sourceRate N := by
  intro S
  have h : (∑ p ∈ S, liftSwing N H L d 1 p) =
      (∑ p ∈ S, slotCharge (N*N) H L d p * Real.log p) -
      ∑ p ∈ S, slotCharge (N*N) H L 1 p * Real.log p := by
    rw [←sum_sub_distrib]
    exact sum_congr rfl fun p _ => by simp [liftSwing,slotCharge]; ring
  rw [h]
  apply (mul_le_mul_of_nonneg_left (abs_sub ..) (sq_nonneg _)).trans
  rw [mul_add]
  exact (add_le_add (internal_source_error hf he hs hd hd' hh)
    (internal_source_error hf he hs (le_refl 1) (by linarith) hh)).trans_eq (by ring)

theorem lift_swing_first {N b d H L : ℕ} (hd : 0 < d) (hb : b ≤ N) :
    |∑ p ∈ derivedGeneratorFinset N, liftSwing N H L d 1 p| ≤
      2*b*(d:ℝ)*L*Real.log N + |∑ p ∈ (Ioc b N).filter Nat.Prime, liftSwing N H L d 1 p| := by
  have hs : (derivedGeneratorFinset b).card ≤ b := by
    have hh : derivedGeneratorFinset b ⊆ Ioc 0 b := fun p hp => by
      obtain ⟨h1,h2⟩ := mem_derivedGeneratorFinset_iff_prime.mp hp
      exact mem_Ioc.mpr ⟨h2.pos,h1⟩
    simpa using card_le_card hh
  have hh : derivedGeneratorFinset b ⊆ derivedGeneratorFinset N := by
    intro p hp
    simp only [mem_derivedGeneratorFinset_iff_prime] at hp ⊢
    exact ⟨hp.1.trans hb,hp.2⟩
  have hx : 0 ≤ Real.log (N:ℝ) := by
    rcases Nat.eq_zero_or_pos N with hz|hz
    · simp [hz]
    exact Real.log_nonneg (by exact_mod_cast hz)
  rw [prime_window_split _ hb]
  refine (abs_add_le ..).trans (add_le_add ?_ le_rfl)
  refine (lift_swing_cap hd H L 1 hh).trans ?_
  have hq : ((derivedGeneratorFinset b).card:ℝ) ≤ 2*b := by
    exact_mod_cast hs.trans (Nat.le_mul_of_pos_left b (by norm_num : 0 < 2))
  gcongr

noncomputable def towerDrift (N H L d k : ℕ) :=
  ∑ e ∈ Ico 1 (k+1), ∑ p ∈ derivedGeneratorFinset N, liftSwing N H L d e p

theorem tower_drift_parts {N b d H L k : ℕ} (hd : 0 < d)
    (hb : b ≤ N) (hc : N*N+2*N < (b+1)^3) (hl : H+L ≤ 2*N) :
    |towerDrift N H L d k| ≤
      k*(2*b*(d:ℝ)*L*Real.log N) +
        |∑ p ∈ (Ioc b N).filter Nat.Prime, liftSwing N H L d 1 p| := by
  apply (abs_sum_le_sum_abs ..).trans
  let r := |∑ p ∈ (Ioc b N).filter Nat.Prime, liftSwing N H L d 1 p|
  trans ∑ i ∈ Ico 1 (k+1), (2*b*(d:ℝ)*L*Real.log N + if i=1 then r else 0)
  · refine sum_le_sum fun i hi => ?_
    split_ifs with hi'
    · subst i
      exact lift_swing_first hd hb
    rw [add_zero]
    have ht := (mem_Ico.mp hi).1
    exact lift_swing_deep hd (lt_of_le_of_ne ht (Ne.symm hi')) hb hc hl
  rw [sum_add_distrib,sum_const,Nat.card_Ico,Nat.add_sub_cancel,nsmul_eq_mul,sum_ite_eq']
  split
  · exact le_rfl
  rw [add_zero]
  exact le_add_of_nonneg_right (abs_nonneg _)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
