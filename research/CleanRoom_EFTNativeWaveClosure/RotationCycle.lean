module

public import RotationReturn

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem turn_bin_lift (y u : ℚ) (i : ℕ) :
    (u.den:ℚ) * Int.fract (y+i*u) =
      ↑(turnBin u.den (y+i*u)) + Int.fract (u.den*y) := by
  let v := y+i*u
  let d := u.den
  have hpos := Int.fract_nonneg v
  have h : (d:ℚ)*u = u.num := by
    rw [← mul_div_cancel₀ (u.num:ℚ) (show (u.den:ℚ) ≠ 0 by exact_mod_cast u.den_ne_zero),
      Rat.num_div_den]
  have he : (d:ℚ) * Int.fract v = d*y+↑((i:ℤ)*u.num-(d:ℤ)*⌊v⌋) := by
    rw [Int.fract,Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_natCast,
      Int.cast_natCast,← h]
    unfold v
    ring
  have hh := Int.fract_add_floor ((d:ℚ)*Int.fract v)
  rw [show Int.fract ((d:ℚ)*Int.fract v) = Int.fract (d*y) by
        rw [he,Int.fract_add_intCast], add_comm] at hh
  have hc : (⌊(d:ℚ)*Int.fract v⌋₊:ℤ) = ⌊(d:ℚ)*Int.fract v⌋ := by
    rw [← Int.floor_toNat,Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))]
  rw [← hc,Int.cast_natCast] at hh
  exact hh.symm

theorem turn_bin_unique (y u : ℚ) {i j : ℕ} (hlt : i < j) (hj : j < u.den)
    (he : turnBin u.den (y+i*u) = turnBin u.den (y+j*u)) : False := by
  have hi := turn_bin_lift y u i
  rw [he,← turn_bin_lift] at hi
  have hh := mul_left_cancel₀ (by exact_mod_cast u.den_ne_zero : (u.den:ℚ) ≠ 0) hi
  unfold Int.fract at hh
  let m := ⌊y+j*u⌋-⌊y+i*u⌋
  have hn := Nat.sub_pos_of_lt hlt
  have hr : u = Rat.divInt m (j-i : ℕ) := by
    rw [Rat.divInt_eq_div,Int.cast_natCast,eq_div_iff (by positivity)]
    unfold m
    rw [Int.cast_sub,Nat.cast_sub hlt.le]
    linarith only [hh]
  have hd : u.den ∣ j-i := by rw [hr]; exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  exact hj.not_ge ((Nat.le_of_dvd hn hd).trans (Nat.sub_le j i))

theorem turn_complete_cycle (y u : ℚ) :
    |∑ i ∈ Finset.range u.den, (Int.fract (y+i*u) - 1/2)| ≤ 1/2 := by
  let g (i : ℕ) := turnBin u.den (y+i*u)
  let T := Finset.range u.den
  have ht := u.den_pos
  have h0 : (0:ℚ)<u.den := by exact_mod_cast ht
  have hm : Set.MapsTo g ↑T ↑T :=
    fun i _ => Finset.mem_range.mpr (turn_bin_range ht _)
  have hi : Set.InjOn g ↑T := by
    intro i h j k he
    rcases lt_trichotomy i j with hl|hl|hl
    · exact False.elim (turn_bin_unique y u hl (Finset.mem_range.mp k) he)
    · exact hl
    · exact False.elim (turn_bin_unique y u hl (Finset.mem_range.mp h) he.symm)
  have hsum : (∑ i ∈ T,(g i:ℚ)) = ∑ i ∈ T,(i:ℚ) :=
    Finset.sum_nbij g (fun _ h => hm h) hi
      (Finset.surjOn_of_injOn_of_card_le g hm hi le_rfl) (fun _ _ => rfl)
  have hval : (∑ i ∈ T,(i:ℚ))*2 = u.den*((u.den:ℚ)-1) := by
    have h : (↑((∑ i ∈ T,i)*2):ℚ) = ↑(u.den*(u.den-1)) :=
      congrArg Nat.cast (Finset.sum_range_id_mul_two u.den)
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,Nat.cast_mul,Nat.cast_sub ht,Nat.cast_one] at h
    exact h
  have h := Finset.sum_congr (s₁:=T) (s₂:=T) rfl (fun i _ => turn_bin_lift y u i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,hsum,Finset.sum_const,nsmul_eq_mul] at h
  unfold T at h hval
  rw [Finset.card_range] at h
  have e : (∑ i ∈ Finset.range u.den, (Int.fract (y+i*u)-1/2)) = Int.fract (u.den*y)-1/2 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_range]
    apply mul_left_cancel₀ h0.ne'
    linarith only [h,hval]
  rw [e,abs_le]
  constructor <;> linarith only [Int.fract_nonneg (u.den*y), Int.fract_lt_one (u.den*y)]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
