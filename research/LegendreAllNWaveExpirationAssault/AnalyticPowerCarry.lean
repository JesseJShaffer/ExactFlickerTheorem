import PowerLiftCarry
import MovingSquareFootprint
import ExactCarryArea
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import Mathlib.Analysis.SpecialFunctions.Log.Basic
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open PrimePulseGenerator.FactorialPrimorialGeneratorSource

theorem prime_window_split {G : Type} [AddCommMonoid G] (f : ℕ → G)
    {b N : ℕ} (hb : b ≤ N) :
    ∑ p ∈ derivedGeneratorFinset N, f p =
      (∑ p ∈ derivedGeneratorFinset b, f p) + ∑ p ∈ (Ioc b N).filter Nat.Prime, f p := by
  have h : derivedGeneratorFinset N = derivedGeneratorFinset b ∪ (Ioc b N).filter Nat.Prime := by
    ext p
    simp only [mem_union,mem_derivedGeneratorFinset_iff_prime,mem_filter,mem_Ioc]
    rcases le_or_gt p b with h|h
    · simp [h,h.trans hb,not_lt.mpr h]
    simp [h,h.not_ge]
  rw [h,sum_union]
  exact disjoint_left.mpr fun _ h1 h2 =>
    (mem_Ioc.mp (mem_filter.mp h2).1).1.not_ge (mem_derivedGeneratorFinset_iff_prime.mp h1).1

noncomputable def liftSwing (N H L d e p : ℕ) : ℝ :=
  ((d:ℝ)*phaseArea (N*N) H L (d*p^e) - phaseArea (N*N) H L (p^e))*Real.log p

theorem lift_swing_cap {N d : ℕ} (hd : 0 < d) (H L e : ℕ) {S : Finset ℕ}
    (hs : S ⊆ derivedGeneratorFinset N) :
    |∑ p ∈ S, liftSwing N H L d e p| ≤ S.card*(d:ℝ)*L*Real.log N := by
  apply (abs_sum_le_sum_abs ..).trans
  rw [mul_assoc,mul_assoc,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hu,hp'⟩ := mem_derivedGeneratorFinset_iff_prime.mp (hs hp)
  have h0 := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp'.pos)
  rw [liftSwing,abs_mul,abs_of_nonneg h0,←mul_assoc]
  refine mul_le_mul ?_ (Real.log_le_log (by exact_mod_cast hp'.pos)
    (by exact_mod_cast hu)) h0 (by positivity)
  have ht := (power_lift_carry hd (pow_pos hp'.pos e) (N*N) H L).2
  exact_mod_cast ht.trans (Int.ofNat_le.mpr (Nat.mul_le_mul_right L (Nat.sub_le d 1)))

theorem lift_swing_deep {N b d H L e : ℕ} (hd : 0 < d) (he : 2 ≤ e)
    (hb : b ≤ N) (hc : N*N+2*N < (b+1)^3) (hl : H+L ≤ 2*N) :
    |∑ p ∈ derivedGeneratorFinset N, liftSwing N H L d e p| ≤
      2*b*(d:ℝ)*L*Real.log N := by
  have hs : (derivedGeneratorFinset b).card ≤ b := by
    have hh : derivedGeneratorFinset b ⊆ Ioc 0 b := fun p hp => by
      obtain ⟨h1,h2⟩ := mem_derivedGeneratorFinset_iff_prime.mp hp
      exact mem_Ioc.mpr ⟨h2.pos,h1⟩
    simpa using card_le_card hh
  have hh : derivedGeneratorFinset b ⊆ derivedGeneratorFinset N := by
    intro p hp
    simp only [mem_derivedGeneratorFinset_iff_prime] at hp ⊢
    exact ⟨hp.1.trans hb,hp.2⟩
  have ht : movingSquareSet N b ⊆ derivedGeneratorFinset N := by
    intro p hp
    obtain ⟨hg,hp'⟩ := mem_filter.mp (mem_filter.mp hp).1
    exact mem_derivedGeneratorFinset_iff_prime.mpr ⟨(mem_Ioc.mp hg).2,hp'⟩
  have hq : (∑ p ∈ (Ioc b N).filter Nat.Prime, liftSwing N H L d e p) =
      ∑ p ∈ movingSquareSet N b, liftSwing N H L d e p := by
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp hm
    have hu := unchanged_square_slot hp hm he (by norm_num : 0 < 1) hl
    rw [one_mul] at hu
    simp [liftSwing,unchanged_square_slot hp hm he hd hl,hu]
  rw [prime_window_split _ hb,hq]
  refine (abs_add_le ..).trans ((add_le_add (lift_swing_cap hd H L e hh)
    (lift_swing_cap hd H L e ht)).trans ?_)
  have hx : 0 ≤ Real.log (N:ℝ) := by
    rcases Nat.eq_zero_or_pos N with hz|hz
    · simp [hz]
    exact Real.log_nonneg (by exact_mod_cast hz)
  rw [←add_mul,←add_mul,←add_mul]
  gcongr
  exact_mod_cast (show (derivedGeneratorFinset b).card+(movingSquareSet N b).card ≤ 2*b
    by linarith only [hs,moving_square_support hc])

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
