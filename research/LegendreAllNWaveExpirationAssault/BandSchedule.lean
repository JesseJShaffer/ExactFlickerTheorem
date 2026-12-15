import LayeredBank
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

def layerDegree (i : ℕ) := 80+20*i

def layerRoom (i : ℕ) := 200+40*i

def layerWeight (i : ℕ) := 2^(10*(i+1))

theorem layer_weight_pos (i : ℕ) : 1 ≤ layerWeight i := by
  unfold layerWeight
  exact Nat.one_le_pow _ _ (by norm_num)

theorem shift_layer_weight (i : ℕ) : layerWeight (i+1) = 1024*layerWeight i := by
  rw [layerWeight,layerWeight,show 10*(i+1+1) = 10 + 10*(i+1) by ring,pow_add]
  rfl

theorem degree_square_ratio (i : ℕ) :
    2^layerDegree i = 2^60*layerWeight i*layerWeight i := by
  rw [layerWeight,←pow_add,←pow_add,show layerDegree i = 60+10*(i+1)+10*(i+1) by
    unfold layerDegree;ring]

theorem room_axis {i b d F : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d)
    (h : d*(2^b)^layerRoom i ≤ F) : layerWeight i ≤ F ∧ 2^b ≤ F ∧ d*2^b ≤ F := by
  have hr : 1 ≤ layerRoom i := by unfold layerRoom;linarith
  have he := Nat.le_self_pow (Nat.ne_of_gt hr) (2^b)
  have hx := (Nat.le_mul_of_pos_left _ hd).trans h
  refine ⟨?_,he.trans hx,(Nat.mul_le_mul_left d he).trans h⟩
  apply le_trans _ hx
  rw [layerWeight,←pow_mul]
  apply Nat.pow_le_pow_right (by norm_num)
  exact le_trans (by unfold layerRoom;linarith : 10*(i+1) ≤ layerRoom i)
    (Nat.le_mul_of_pos_left _ hb)

theorem room_step {i b d m F : ℕ} (hm : m ≤ (2^(b+b))^layerDegree i)
    (h : d*(2^(b+b))^layerRoom i ≤ F) :
    d*m*(2^b)^layerRoom (i+1) ≤ F := by
  apply le_trans _ h
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  apply le_trans (Nat.mul_le_mul_right _ hm)
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_add,show
    (b+b)*layerDegree i + b*layerRoom (i+1) = (b+b)*layerRoom i by
      unfold layerDegree layerRoom;ring]

theorem room_subproduct {i b d k F : ℕ} (hk : k ≤ layerDegree i)
    (h : d*(2^(b+b))^layerRoom i ≤ F) {S : Finset ℕ}
    (hs : S ∈ powersetCard k (bankBetween (2^b) (2^(b+b)))) :
    d*bandProduct S*(2^b)^layerRoom (i+1) ≤ F :=
  room_step ((band_product_bounds (mem_powersetCard.mp hs).1).2.trans
    (Nat.pow_le_pow_right (by positivity) ((mem_powersetCard.mp hs).2.le.trans hk))) h

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
