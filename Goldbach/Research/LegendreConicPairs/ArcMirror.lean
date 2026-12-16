import Goldbach.Research.LegendreConicPairs.ArcPhase
import Goldbach.Research.LegendreGammaSigns.AffineSlope
import Goldbach.Research.LegendreGammaCrossing.RailCells
import Goldbach.Research.LegendreGammaSigns.RailContent
import Goldbach.Research.LegendreGammaCrossing.RoundSingleton
import Goldbach.Research.LegendreGammaCrossing.InertSingleton

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
variable {x a b c d : ℕ} {t : ℤ}

theorem rail_sum_strict (ha : railCell x a b) (hc : railCell x c d) : a*d+b*c < x := by
  unfold railCell at ha hc
  split at ha
  · rename_i h
    rw [ite_eq_left h] at hc
    have h1 := Nat.mul_lt_mul_of_pos_left hc.2.1 (ha.1.trans ha.2.1)
    have h2 := Nat.mul_lt_mul_of_pos_right ha.2.1 (hc.1.trans hc.2.1)
    have m : 2*b*d ≤ b^2+d^2 := by
      zify
      nlinarith [sq_nonneg ((b:ℤ)-d)]
    nlinarith only [h1,h2,m,(inert_square_span ha).1,(inert_square_span hc).1]
  rename_i h
  rw [ite_eq_right h] at hc
  exact round_sum_strict (by split <;> norm_num) ha hc

theorem rail_direction_lock (hx : 0 < x) (ha : railCell x a b) (hc : railCell x c d)
    (hm : (x:ℤ) ∣ (a:ℤ)*d-b*c) : a = c ∧ b = d := by
  have ht := rail_sum_strict ha hc
  have he : b*c ≡ a*d [MOD x] := Nat.modEq_iff_dvd.mpr (by push_cast; exact hm)
  have hr := he.eq_of_lt_of_lt ((Nat.le_add_left ..).trans_lt ht)
    ((Nat.le_add_right ..).trans_lt ht)
  have hf : b^2*x = d^2*x := by
    have h1 := congrArg (· * (d:ℤ)^2) (cell_signed_value ha)
    have h2 := congrArg (· * (b:ℤ)^2) (cell_signed_value hc)
    have h3 : ((b:ℤ)*c)^2 = (a*(d:ℤ))^2 := by exact_mod_cast congrArg (· ^ 2) hr
    zify
    split at h1 <;> rename_i h
    · rw [ite_eq_left h] at h2
      nlinarith only [h1,h2,h3]
    rw [ite_eq_right h] at h2
    nlinarith only [h1,h2,h3]
  have hb := Nat.pow_left_injective (by norm_num : (2:ℕ) ≠ 0)
    (Nat.eq_of_mul_eq_mul_right hx hf)
  subst d
  rw [mul_comm b] at hr
  exact ⟨(Nat.eq_of_mul_eq_mul_right (rail_cell_positive ha).2 hr).symm,rfl⟩

def railOrient (i : Bool) : ℤ := if i then -1 else 1

theorem rail_two_path_lock {i j : Bool} (hx : 0 < x)
    (ht : (x:ℤ) ∣ t^2+railShift x) (ha : railCell x a b) (hc : railCell x c d)
    (hu : x.Coprime (2*a*b)) (hv : x.Coprime (2*c*d))
    (hm : railSigns x (railOrient i*t) a b = railSigns x (railOrient j*t) c d) :
    i = j ∧ a = c ∧ b = d := by
  have hz (k : Bool) : (railOrient k)^2 = 1 := by cases k <;> norm_num [railOrient]
  have h := matched_sign_lift (hz i) (hz j) hx ht ha hc hu hv hm
  have hn : ¬(x:ℤ) ∣ (a:ℤ)*d+b*c := by
    intro h'
    have hg := Nat.mul_pos (rail_cell_positive ha).1 (rail_cell_positive hc).2
    exact Nat.not_dvd_of_pos_of_lt (Nat.add_pos_left hg _) (rail_sum_strict ha hc)
      (by exact_mod_cast h')
  cases i <;> cases j <;> norm_num [railOrient] at h
  · exact ⟨rfl,rail_direction_lock hx ha hc h⟩
  · exact False.elim (hn (by rw [←dvd_neg]; convert h using 1; ring))
  · exact False.elim (hn h)
  exact ⟨rfl,rail_direction_lock hx ha hc (by rw [←dvd_neg]; convert h using 1; ring)⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
