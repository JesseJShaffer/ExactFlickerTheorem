module

public import NearSourcePhaseEnvelope
public import CubeCutChoice
public import Mathlib.Data.Rat.Floor

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def turnBin (J : ℕ) (x : ℚ) := ⌊(J:ℚ)*Int.fract x⌋₊

theorem turn_bin_range {J : ℕ} (hJ : 0 < J) (x : ℚ) : turnBin J x < J := by
  have hn := Int.fract_nonneg x
  exact (Nat.floor_lt (by positivity)).mpr (mul_lt_of_lt_one_right
    (by positivity) (Int.fract_lt_one x))

theorem turn_bin_diff {x y : ℚ} {J : ℕ} (h : turnBin J x = turnBin J y) :
    (J:ℚ)*Int.fract x < (J:ℚ)*Int.fract y + 1 := by
  have he : (J:ℚ)*Int.fract x < ↑(turnBin J x) + 1 := Nat.lt_floor_add_one _
  have hy := Int.fract_nonneg y
  rw [h] at he
  exact he.trans_le (add_le_add_left (Nat.floor_le (by positivity)) 1)

theorem turn_small_return {J : ℕ} (hJ : 0 < J) (s : ℚ) :
    ∃ a : ℤ, ∃ b : ℕ, 0 < b ∧ b ≤ J ∧ |b*s-a| * (J:ℚ) ≤ 1 := by
  let g (i : ℕ) := turnBin J (i*s)
  have hs : (Finset.range J).card < (Finset.range (J+1)).card := by simp
  have hm : Set.MapsTo g ↑(Finset.range (J+1)) ↑(Finset.range J) :=
    fun i _ => Finset.mem_range.mpr (turn_bin_range hJ (i*s))
  obtain ⟨i,hi,j,hj,hij,hg⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hs hm
  have hh : ∃ u v : ℕ, u < v ∧ v ≤ J ∧ g u = g v := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact ⟨i,j,h,Nat.le_of_lt_succ (Finset.mem_range.mp hj),hg⟩
    · exact ⟨j,i,h,Nat.le_of_lt_succ (Finset.mem_range.mp hi),hg.symm⟩
  obtain ⟨u,v,hl,hv,he⟩ := hh
  have hh1 := turn_bin_diff he
  have hh2 := turn_bin_diff he.symm
  refine ⟨⌊v*s⌋-⌊u*s⌋,v-u,Nat.sub_pos_of_lt hl,(Nat.sub_le _ _).trans hv,?_⟩
  rw [Nat.cast_sub hl.le,Int.cast_sub,← abs_of_nonneg (Nat.cast_nonneg J : (0:ℚ) ≤ J),
    ← abs_mul,abs_le]
  unfold Int.fract at hh1 hh2
  constructor <;> linarith only [hh1,hh2]

theorem turn_reduced_return {J : ℕ} (hJ : 0 < J) (s : ℚ) :
    ∃ u : ℚ, u.den ≤ J ∧ |u.den*s-u.num| ≤ 1/(J:ℚ) := by
  obtain ⟨a,b,hb,hbJ,h⟩ := turn_small_return hJ s
  let u := Rat.divInt a b
  have hd : u.den ∣ b := Int.natCast_dvd_natCast.mp (Rat.den_dvd a b)
  have hdb := Nat.le_of_dvd hb hd
  have hu : (u.den:ℚ)*u = u.num := by
    rw [← mul_div_cancel₀ (u.num:ℚ) (show (u.den:ℚ) ≠ 0 by exact_mod_cast u.den_ne_zero),
      Rat.num_div_den]
  have ha : (b:ℚ)*u = a := by
    unfold u
    rw [Rat.divInt_eq_div,Int.cast_natCast,mul_div_cancel₀ _ (by positivity)]
  refine ⟨u,hdb.trans hbJ,(le_div_iff₀ (by positivity)).mpr ?_⟩
  rw [← hu,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  rw [← ha,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hdb : (u.den:ℚ) ≤ b)
      (abs_nonneg _)) (Nat.cast_nonneg _)).trans h


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
