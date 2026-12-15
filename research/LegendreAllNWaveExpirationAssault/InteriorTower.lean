import PowerChange
import SignedCrest
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset PrimePulseGenerator.FactorialPrimorialGeneratorSource
open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

/-- Above the cube cut every interior powered phase coincides with one
of the two shell endpoints. This holds before taking any differences. -/
theorem tower_endpoint {p N x : ℕ} (hn : 10 ≤ N) (hp : p.Prime)
    (hc : shellTop N < p^3) (hl : N*N ≤ x) (hu : x ≤ shellTop N) :
    aboveMark x p = aboveMark (N*N) p ∨ aboveMark x p = aboveMark (shellTop N) p := by
  have h : 2*N < p*p := by
    have hh := hc
    rw [shell_top_eval] at hh
    have hf : 4 ≤ p := by
      by_contra! h
      nlinarith only [hn,hh,Nat.pow_le_pow_left (show p ≤ 3 by linarith) 3]
    apply (Nat.pow_lt_pow_iff_left (by norm_num : 2 ≠ 0)).mp
    nlinarith only [hh,Nat.mul_le_mul_right (p^3) hf]
  have hh := Nat.mul_pos hp.pos hp.pos
  have he : shellTop N / (p*p) ≤ N*N / (p*p)+1 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hh).mpr
    have he := (Nat.div_lt_iff_lt_mul hh).mp (Nat.lt_succ_self (N*N/(p*p)))
    rw [shell_top_eval]
    nlinarith only [h,he]
  have a : N*N/(p*p) ≤ x/(p*p) := Nat.div_le_div_right hl
  have b : x/(p*p) ≤ shellTop N/(p*p) := Nat.div_le_div_right hu
  have hall : x/(p*p) = N*N/(p*p) ∨ x/(p*p) = shellTop N/(p*p) := by
    rcases a.eq_or_lt with h1|h1
    · exact .inl h1.symm
    · exact .inr (by linarith)
  have hx := above_below_cube hp (hu.trans_lt hc)
  have ht := above_below_cube hp (hl.trans_lt (hu.trans_lt hc))
  have hy := above_below_cube hp hc
  rcases hall with e|e
  · rw [e] at hx; exact .inl (by linarith)
  · rw [e] at hx; exact .inr (by linarith)

/-- A single powered-source bill works on every ordered pair of addresses. -/
theorem interior_tower {N b x y : ℕ} (hn : 10 ≤ N) (hc : shellTop N < (b+1)^3)
    (hx : N*N ≤ x) (hy : y ≤ shellTop N) (he : x ≤ y) :
    depthProduct N (aboveMark y) ≤ depthProduct N (aboveMark x) * (shellTop N*N)^b := by
  let S := derivedGeneratorFinset N
  let w := fun p => (if p ≤ b then shellTop N else 1) *
    (if p ∈ largeSquareSources N b then N else 1)
  have hn' : 0 < N := by linarith
  have ht : 0 < shellTop N := by rw [shell_top_eval]; positivity
  have hpw (p : ℕ) : 0 < w p := by unfold w; split_ifs <;> positivity
  have h := prod_le_prod (s := S) (f := fun p => p^aboveMark y p)
    (g := fun p => p^aboveMark x p * w p) (by
      intro p hp
      have hpr := (mem_derivedGeneratorFinset_iff_prime.mp hp).2
      rcases le_or_gt p b with hl|hl
      · have hb : shellTop N ≤ w p := by
          unfold w
          rw [ite_eq_left hl]
          exact Nat.le_mul_of_pos_right _ (by split <;> positivity)
        exact (high_rung_price hpr hy ht).trans
          (hb.trans (Nat.le_mul_of_pos_left _ (pow_pos hpr.pos _)))
      have hh := hc.trans_le (Nat.pow_le_pow_left (Nat.succ_le_of_lt hl) 3)
      rcases tower_endpoint hn hpr hh hx (he.trans hy) with a|a <;>
        rcases tower_endpoint hn hpr hh (hx.trans he) hy with c|c <;> rw [a,c]
      · exact Nat.le_mul_of_pos_right _ (hpw p)
      · exact change_at_source hn' hc hp (.inl ⟨rfl,rfl⟩)
      · exact change_at_source hn' hc hp (.inr ⟨rfl,rfl⟩)
      · exact Nat.le_mul_of_pos_right _ (hpw p))
  have ha : (S.filter (fun p => p ≤ b)).card ≤ b := by
    have hu : S.filter (fun p => p ≤ b) ⊆ Ioc 0 b := by
      intro p h
      obtain ⟨hs,hl⟩ := mem_filter.mp h
      exact mem_Ioc.mpr ⟨(mem_derivedGeneratorFinset_iff_prime.mp hs).2.pos,hl⟩
    simpa using card_le_card hu
  have hb : (S.filter (fun p => p ∈ largeSquareSources N b)).card ≤ b :=
    (card_le_card (show S.filter (fun p => p ∈ largeSquareSources N b) ⊆ largeSquareSources N b
      from fun _ hp => (mem_filter.mp hp).2)).trans (large_square_phase_count hc)
  unfold w at h
  rw [prod_mul_distrib,prod_mul_distrib,← prod_filter,← prod_filter,prod_const,prod_const] at h
  rw [mul_pow]
  exact h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right ht ha) (Nat.pow_le_pow_right hn' hb)))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
