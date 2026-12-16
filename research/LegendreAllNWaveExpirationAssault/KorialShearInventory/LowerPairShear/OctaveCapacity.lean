import RungSummation
import KeyOctaves
import MiddleKeyRate

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {i j a d : ℕ}

def octaveCap (i : ℕ) : ℚ :=
  (2*(i:ℚ)+1)/(2*i*(i+1)) + 1/5000

theorem octave_cap_pos (i : ℕ) : 0 < octaveCap i := by
  unfold octaveCap
  positivity

theorem octave_cap_small (hi : 6 ≤ i) : octaveCap i ≤ 1 := by
  have hi' : (6:ℚ) ≤ i := by exact_mod_cast hi
  unfold octaveCap
  rw [←le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  nlinarith

theorem depth_secant (ha : 0 < a) (hd : 1 ≤ d) :
    2*(a:ℚ)*octaveRate a d ≤ d+5+(d:ℚ)*a/(a+d) := by
  have h0 : 0 < (a:ℚ)+d := by positivity
  apply le_of_mul_le_mul_right _ h0
  rw [add_mul,div_mul_cancel₀ _ h0.ne']
  linarith only [octave_secant ha hd,Nat.cast_nonneg (α:=ℚ) a]

theorem octave_cap_slack (hi : 6 ≤ i) (hj : 100000 ≤ j) :
    octaveRate (i*j) (j+18) + 1/10000 ≤ octaveCap i := by
  have hi' : (6:ℚ) ≤ i := by exact_mod_cast hi
  have hj' : (100000:ℚ) ≤ j := by exact_mod_cast hj
  have he := depth_secant (by positivity : 0 < i*j) (by linarith : 1 ≤ j+18)
  push_cast at he
  have hs : ((j:ℚ)+18)*(i*j)/(i*j+(j+18)) ≤ ((j:ℚ)+18)*i/(i+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [show 0 ≤ ((j:ℚ)+18)*i by positivity]
  unfold octaveCap
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < 2*(i*j)*(i+1) by positivity)
  have he' := mul_le_mul_of_nonneg_right he (show 0 ≤ (i:ℚ)+1 by positivity)
  have hh := (le_div_iff₀ (by positivity : (0:ℚ)< i+1)).mp hs
  have hr : 2*((i:ℚ)*j)*(i+1)*((2*i+1)/(2*i*(i+1))) = j*(2*i+1) := by
    field_simp
  rw [mul_add (2*((i:ℚ)*j)*(i+1)) _ (1/5000),hr]
  nlinarith only [he',hh,hi',mul_le_mul_of_nonneg_left hj'
    (show (0:ℚ) ≤ i*(i+1) by positivity),sq_nonneg ((i:ℚ)-6)]

theorem slice_rate_cap (hi : 6 ≤ i) (hj : 100000 ≤ j) {S : Finset ℕ}
    (hp : ∀ p ∈ S, p.Prime)
    (hr : ∀ p ∈ S, 2^(i*j) < p ∧ p ≤ 2^((i+1)*j+18)) :
    ∑ p ∈ S, (1:ℚ)/p ≤ octaveCap i := by
  let u := 2^(i*j)
  let T := S.image (·-1)
  have he : T ⊆ Ico u (2^(j+18)*u) := by
    intro t ht
    obtain ⟨p,h,rfl⟩ := mem_image.mp ht
    obtain ⟨hl,hu⟩ := hr p h
    have h' : 2^((i+1)*j+18) = 2^(j+18)*u := by
      rw [show (i+1)*j+18 = j+18+i*j by ring,pow_add]
    rw [h'] at hu
    exact mem_Ico.mpr ⟨Nat.le_sub_one_of_lt hl,lt_of_lt_of_le
      (Nat.sub_one_lt (hp p h).ne_zero) hu⟩
  have ht : ∀ t ∈ T, (t+1).Prime := by
    intro t h
    obtain ⟨p,hp',rfl⟩ := mem_image.mp h
    rw [Nat.sub_add_cancel (hp p hp').pos]
    exact hp p hp'
  have hq : ∑ p ∈ S, (1:ℚ)/p ≤ ∑ t ∈ T, (1:ℚ)/t := by
    apply sum_le_sum_of_injOn (fun p => p-1)
    · intro p h q g heq
      simpa [Nat.sub_add_cancel (hp p h).pos,Nat.sub_add_cancel (hp q g).pos]
        using congrArg Nat.succ heq
    · intro t h
      exact h
    · intro p h
      apply one_div_le_one_div_of_le
      · exact_mod_cast (Nat.sub_pos_of_lt (hp p h).one_lt)
      exact_mod_cast Nat.sub_le p 1
    exact fun _ _ _ => by positivity
  have h := (octave_key_budget (by positivity : 0 < i*j) (le_refl u) he ht).1
  have hu : 100000 ≤ u := by
    have hh := Nat.le_mul_of_pos_left j (by positivity : 0 < i)
    exact hj.trans (hh.trans ((Nat.le_add_right (i*j) 10).trans
      (rung_slack (show 4 ≤ i*j by linarith))))
  have hu' : (100000:ℚ) ≤ u := by exact_mod_cast hu
  apply hq.trans
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < u by positivity)
  have hs := octave_cap_slack hi hj
  linarith only [h,hu',octave_cap_small hi, mul_le_mul_of_nonneg_left hs
    (show (0:ℚ) ≤ u+1 by positivity)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
