import AnalyticBankTower
import AnalyticSignedHead

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar

noncomputable section
variable {B b : ℕ} {a : ℝ}

theorem tower_price_nonneg (b : ℕ) : 0 ≤ towerPrice b := by
  apply sum_nonneg
  intro p hp
  exact div_nonneg (Real.log_natCast_nonneg _) (sub_nonneg.mpr
    (by exact_mod_cast (mem_filter.mp hp).2.one_le))

theorem tower_scalar {P G A C L : ℝ} (hp : 1 < P) :
    P/(P-1)*G*(A-(L/(P-1)+C)) = G*(A-C) +
      (P/(P-1)*G*(A-L-(L/(P-1)+C)))/P := by
  have h1 : 0 < P := by linarith
  have h2 : 0 < P-1 := by linarith
  field_simp
  ring

theorem tower_charge (ha : a ≤ Real.log ((B:ℝ)+1)) (b : ℕ) :
    headGain b*(a-towerPrice b) ≤ towerMass B b a := by
  induction b generalizing B a with
  | zero =>
    have he : pulseBank 0 = ∅ := by simp [pulseBank]
    simp only [headGain,towerPrice,he,sum_empty,prod_empty,sub_zero,one_mul]
    by_cases h : B = 0
    · subst B
      simpa [towerMass,towerCells] using ha
    exact tower_one (Nat.pos_of_ne_zero h) _ _
  | succ b ih =>
    by_cases hp : (b+1).Prime
    · induction B using Nat.strong_induction_on generalizing a with
      | ind B inner =>
        by_cases hz : B = 0
        · subst B
          have h0 : a ≤ 0 := by simpa using ha
          exact (mul_nonpos_of_nonneg_of_nonpos (gain_pos _).le
            (sub_nonpos.mpr (h0.trans (tower_price_nonneg _)))).trans (by
              simp [towerMass,towerCells])
        have h1 : (1:ℝ) < (↑(b+1:ℕ):ℝ) := by exact_mod_cast hp.one_lt
        have hnext : a - Real.log (b+1:ℕ) ≤ Real.log (↑(B/(b+1):ℕ)+1:ℝ) := by
          have h : (B:ℝ)+1 ≤ (↑(B/(b+1):ℕ)+1:ℝ)*↑(b+1:ℕ) := by
            exact_mod_cast (show B+1 ≤ (B/(b+1)+1)*(b+1) by
              rw [mul_comm]; exact Nat.lt_mul_div_succ _ hp.pos)
          have ht := Real.log_le_log (by positivity) h
          rw [Real.log_mul (by positivity) (by positivity)] at ht
          linarith only [ha,ht]
        have hrec := inner (B/(b+1)) (Nat.div_lt_self (Nat.pos_of_ne_zero hz) hp.one_lt) hnext
        refine le_trans (le_of_eq ?_) ((add_le_add (ih ha)
          (div_le_div_of_nonneg_right hrec (Nat.cast_nonneg _))).trans (tower_lift hp B a))
        have hn : b+1 ∉ pulseBank b := fun h =>
          (Nat.lt_succ_self b).not_ge (mem_Icc.mp (mem_filter.mp h).1).2
        unfold headGain towerPrice
        rw [head_step,ite_eq_left hp,prod_insert hn,sum_insert hn]
        exact tower_scalar h1
    have he := (head_step b).trans (ite_eq_right hp)
    unfold headGain towerPrice towerMass towerCells
    rw [he]
    exact ih ha

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
