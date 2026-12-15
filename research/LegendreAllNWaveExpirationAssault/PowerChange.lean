import VerticalCrest
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
import SignedCrest

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset PrimePulseGenerator.FactorialPrimorialGeneratorSource
open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

theorem shell_top_eval (N : ℕ) : shellTop N = N*N + 2*N := by
  unfold shellTop
  rw [show (N+1)*(N+1) = N*N+2*N+1 by ring,Nat.add_sub_cancel]

theorem shell_top_root (N : ℕ) : (shellTop N).sqrt = N := by
  rw [shell_top_eval]
  exact le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by nlinarith)))
    (Nat.le_sqrt.mpr (Nat.le_add_right _ _))

theorem high_rung_price {x y p : ℕ} (hp : Nat.Prime p) (hx : x ≤ y) (hy : 0 < y) :
    p ^ aboveMark x p ≤ y := by
  have ha : aboveMark x p ≤ Nat.log p y := (Nat.sub_le _ _).trans
    ((crest_height_cap x hp).trans (Nat.log_mono_right hx))
  exact (Nat.pow_le_pow_right hp.pos ha).trans (Nat.pow_log_le_self _ hy.ne')

/-- A large source moves at most one higher rung in either direction. -/
theorem change_at_source {N b p x y : ℕ} (hn : 0 < N)
    (hcut : shellTop N < (b+1)^3) (hs : p ∈ derivedGeneratorFinset N)
    (hx : (x = N*N ∧ y = shellTop N) ∨ (x = shellTop N ∧ y = N*N)) :
    p ^ aboveMark y p ≤ p ^ aboveMark x p *
      ((if p ≤ b then shellTop N else 1) * (if p ∈ largeSquareSources N b then N else 1)) := by
  obtain ⟨hle,hp⟩ := mem_derivedGeneratorFinset_iff_prime.mp hs
  have hy : y ≤ shellTop N := by rcases hx with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rw [shell_top_eval]; simp
  have ht : x ≤ shellTop N := by rcases hx with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rw [shell_top_eval]; simp
  have he : 0 < shellTop N := by rw [shell_top_eval]; positivity
  have hv : 1 ≤ p ^ aboveMark x p := pow_pos hp.pos _
  rcases le_or_gt p b with h|h
  · rw [ite_eq_left h]
    have hu : 1 ≤ if p ∈ largeSquareSources N b then N else 1 := by split <;> exact Nat.succ_le_iff.mpr (by positivity)
    refine (high_rung_price hp hy he).trans ?_
    simpa only [one_mul,mul_one] using Nat.mul_le_mul hv (Nat.mul_le_mul_left (shellTop N) hu)
  have hl := hcut.trans_le (Nat.pow_le_pow_left (Nat.succ_le_of_lt h) 3)
  have h1 := above_below_cube hp (ht.trans_lt hl)
  have h2 := above_below_cube hp (hy.trans_lt hl)
  rw [ite_eq_right (not_le_of_gt h),one_mul]
  by_cases hc : p ∈ largeSquareSources N b
  · rw [ite_eq_left hc]
    have hm : aboveMark y p ≤ 1 := by
      rcases crest_values (y/(p*p)) with hh|hh <;> linarith
    exact (Nat.pow_le_pow_right hp.pos hm).trans (by simpa using Nat.mul_le_mul hv hle)
  · rw [ite_eq_right hc,mul_one]
    have heq : crest30 (shellTop N / (p*p)) = crest30 ((N*N)/(p*p)) :=
      by_contra fun hh => hc (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,hle⟩,hp,hh⟩)
    have ha : aboveMark y p = aboveMark x p := by
      rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith
    rw [ha]

theorem power_change_bound {N b x y : ℕ} (hn : 0 < N)
    (hcut : shellTop N < (b+1)^3)
    (hx : (x = N*N ∧ y = shellTop N) ∨ (x = shellTop N ∧ y = N*N)) :
    depthProduct N (aboveMark y) ≤ depthProduct N (aboveMark x) * (shellTop N * N)^b := by
  let S := derivedGeneratorFinset N
  have ha : (S.filter (fun p => p ≤ b)).card ≤ b := by
    have hh : S.filter (fun p => p ≤ b) ⊆ Ioc 0 b := by
      intro p hp
      obtain ⟨hs,hl⟩ := mem_filter.mp hp
      exact mem_Ioc.mpr ⟨(mem_derivedGeneratorFinset_iff_prime.mp hs).2.pos,hl⟩
    simpa using card_le_card hh
  have hb : (S.filter (fun p => p ∈ largeSquareSources N b)).card ≤ b :=
    (card_le_card (show S.filter (fun p => p ∈ largeSquareSources N b) ⊆ largeSquareSources N b
      from fun _ hp => (mem_filter.mp hp).2)).trans (large_square_phase_count hcut)
  have ht : 0 < shellTop N := by rw [shell_top_eval]; positivity
  have h := prod_le_prod (s := S) (fun p hp => change_at_source hn hcut hp hx)
  rw [prod_mul_distrib,prod_mul_distrib,← prod_filter,← prod_filter,prod_const,prod_const] at h
  rw [mul_pow]
  exact h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right ht ha) (Nat.pow_le_pow_right hn hb)))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
