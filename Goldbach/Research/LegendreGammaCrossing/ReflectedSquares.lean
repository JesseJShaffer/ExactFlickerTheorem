import Goldbach.Research.LegendreGammaCrossing.NormReturn
import Goldbach.Research.LegendreGammaCrossing.NormWindow
import Goldbach.Research.ShiftedGammaPrimeRails.ShiftedGammaPrimeRails

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset ShiftedGammaPrimeRailsAndGoldbachBridge
variable {p a b : ℕ}

def halfSquares (p : ℕ) := (Icc 1 (p/2)).image fun a => a^2%p

theorem half_square_unique (hp : p.Prime) (ho : p%2 = 1) (ha : a ∈ Icc 1 (p/2))
    (hb : b ∈ Icc 1 (p/2)) (he : a^2%p = b^2%p) : a = b := by
  obtain ⟨ha1,ha2⟩ := mem_Icc.mp ha
  obtain ⟨hb1,hb2⟩ := mem_Icc.mp hb
  have hs : b+a < p := by linarith [Nat.mod_add_div p 2]
  have hd := (Nat.modEq_iff_dvd.mp (show Nat.ModEq p (a^2) (b^2) from he))
  rw [Nat.cast_pow,Nat.cast_pow,sq_sub_sq,Int.natCast_dvd,Int.natAbs_mul,
    ←Nat.cast_add,Int.natAbs_natCast] at hd
  have ht := (hp.dvd_mul.mp hd).resolve_left (Nat.not_dvd_of_pos_of_lt (by linarith) hs)
  have hl : ((b:ℤ)-a).natAbs < p := by
    rw [←Int.ofNat_lt,Int.natCast_natAbs,abs_lt]
    constructor <;> linarith
  have hz := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt ht hl)
  exact_mod_cast (sub_eq_zero.mp hz).symm

theorem reflected_disjoint (hp : p.Prime) (hr : p%12 = 11) :
    Disjoint (halfSquares p) ((halfSquares p).image fun y => p-y) := by
  apply disjoint_left.mpr
  intro t ht hh
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hh
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
  obtain ⟨a,_,he⟩ := mem_image.mp ht
  have hd : p ∣ a^2+b^2 := Nat.dvd_of_mod_eq_zero (by
    rw [Nat.add_mod,he,Nat.sub_add_cancel (Nat.mod_lt _ hp.pos).le,Nat.mod_self])
  have hb0 : ¬(p:ℤ) ∣ (b:ℤ) := by
    rw [Int.natCast_dvd_natCast]
    exact Nat.not_dvd_of_pos_of_lt (mem_Icc.mp hb).1
      ((mem_Icc.mp hb).2.trans_lt (Nat.div_lt_self hp.pos (by norm_num)))
  have hz : (p:ℤ) ∣ normEntry 0 a b := by
    simp only [normEntry,Nat.cast_zero,zero_mul,add_zero]
    exact_mod_cast hd
  have hg := norm_affine_return hp hb0 hz
  rw [affine_gaussian] at hg
  exact hp.coprime_iff_not_dvd.mp (r11_prime_coprime_gammaProds hp hr _).1 hg

/-- The Gaussian path rejects a repeated phase on the two signs.
The cardinality exhausts the nonzero slots of the p-wave. -/
theorem reflected_squares_fill (hp : p.Prime) (hr : p%12 = 11) :
    halfSquares p ∪ ((halfSquares p).image fun y => p-y) = Ico 1 p := by
  have h11 : 11 ≤ p := hr ▸ Nat.mod_le p 12
  have ho := hp.mod_two_eq_one_iff_ne_two.mpr (by linarith)
  have hrange {x : ℕ} (hx : x ∈ halfSquares p) : 1 ≤ x ∧ x < p := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    refine ⟨Nat.pos_of_ne_zero fun h => ?_,Nat.mod_lt _ hp.pos⟩
    exact Nat.not_dvd_of_pos_of_lt (mem_Icc.mp ha).1
      ((mem_Icc.mp ha).2.trans_lt (Nat.div_lt_self hp.pos (by norm_num)))
      (hp.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h))
  apply eq_of_subset_of_card_le
  · intro x hx
    rcases mem_union.mp hx with h|h
    · exact mem_Ico.mpr (hrange h)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨hy1,hy2⟩ := hrange hy
    exact mem_Ico.mpr ⟨Nat.sub_pos_of_lt hy2,Nat.sub_lt hp.pos hy1⟩
  have hc : (halfSquares p).card = p/2 := by
    rw [halfSquares,card_image_iff.mpr (fun _ ha _ hb => half_square_unique hp ho ha hb),
      Nat.card_Icc,Nat.add_sub_cancel]
  have hi : Set.InjOn (fun y => p-y) (halfSquares p) := by
    intro x hx y hy h
    change p-x = p-y at h
    linarith [Nat.sub_add_cancel (hrange hx).2.le,Nat.sub_add_cancel (hrange hy).2.le]
  rw [card_union_of_disjoint (reflected_disjoint hp hr),card_image_iff.mpr hi,hc,Nat.card_Ico]
  linarith [Nat.mod_add_div p 2,Nat.sub_add_cancel hp.pos]

/-- The other path forbids the minus sign for 3, since
(a-1)^2 + 2(a-1) + 4 = a^2 + 3. -/
theorem inert_three_root (hp : p.Prime) (hr : p%12 = 11) :
    ∃ a : ℕ, a^2%p = 3 := by
  have h11 : 11 ≤ p := hr ▸ Nat.mod_le p 12
  have hm : 3 ∈ halfSquares p ∪ ((halfSquares p).image fun y => p-y) :=
    (reflected_squares_fill hp hr).symm ▸ mem_Ico.mpr ⟨by norm_num,by linarith⟩
  rcases mem_union.mp hm with h | h
  · obtain ⟨a,_,ha⟩ := mem_image.mp h
    exact ⟨a,ha⟩
  obtain ⟨u,hu,he⟩ := mem_image.mp h
  obtain ⟨a,_,rfl⟩ := mem_image.mp hu
  have hd : p ∣ a^2+3 := Nat.dvd_of_mod_eq_zero (by
    rw [Nat.add_mod,Nat.mod_eq_of_lt (show 3 < p by linarith),←he,
      Nat.add_sub_of_le (Nat.mod_lt _ hp.pos).le,Nat.mod_self])
  have hz : (p:ℤ) ∣ normEntry 1 ((a:ℤ)-1) 2 := by
    rw [show normEntry 1 ((a:ℤ)-1) 2 = a^2+3 by unfold normEntry; ring]
    exact_mod_cast hd
  have hb : ¬(p:ℤ) ∣ 2 := by
    exact_mod_cast Nat.not_dvd_of_pos_of_lt (by norm_num : 0 < 2) (show 2 < p by linarith)
  have he' := norm_affine_return hp hb hz
  rw [affine_eisenstein] at he'
  exact False.elim (hp.coprime_iff_not_dvd.mp (r11_prime_coprime_gammaProds hp hr _).2 he')

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
