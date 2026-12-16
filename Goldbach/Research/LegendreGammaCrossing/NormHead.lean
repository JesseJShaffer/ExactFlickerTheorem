import Goldbach.Research.LegendreGammaCrossing.NormWindow
import Goldbach.Research.LegendreGammaCrossing.NormRails
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
variable {s p x c : ℕ}

theorem axial_norm_dvd (hp : p.Prime) (hs : p ≤ s) (c : ℕ) :
    p ∣ normRuler c s := by
  have h (t : ℕ) (ht : t ≤ s) : (t:ℤ) ∈ normLine s :=
    mem_image.mpr ⟨(t,0),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr ht),
      mem_range.mpr (Nat.succ_pos s)⟩,by simp⟩
  have hz : (0:ℤ) ∈ normLine s := by simpa using h 0 (Nat.zero_le s)
  refine (norm_hit hp).mpr ⟨(p,0),mem_erase.mpr ⟨?_,mem_product.mpr ⟨h _ hs,hz⟩⟩,?_⟩
  · simp [hp.ne_zero]
  · simp [normEntry,sq]

theorem norm_head_clear (hx : x.Coprime (normRuler c s)) : isZRough s x :=
  above_bank_iff.mpr fun _ hp hd => lt_of_not_ge fun h =>
    hp.coprime_iff_not_dvd.mp (hx.of_dvd_left hd) (axial_norm_dvd hp h c)

theorem norm_head_inert (hs : 4 ≤ s) (hx : x.Coprime (bothNorms s))
    (hp : p.Prime) (hd : p ∣ x) (hu : p < (s+1)^2) : s < p ∧ p%12 = 11 := by
  have hl := above_bank_iff.mp (norm_head_clear (Nat.coprime_mul_iff_right.mp hx).1) p hp hd
  exact ⟨hl,(norm_rail_read hp hs hl hu).2.2.mp (hx.of_dvd_left hd)⟩

theorem norm_cell_size {v : ℤ × ℤ} (hv : v ∈ normCells s) (hc : c ≤ 1) :
    0 < (normEntry c v.1 v.2).natAbs ∧ (normEntry c v.1 v.2).natAbs ≤ 3*s^2 := by
  obtain ⟨hn,hm⟩ := mem_erase.mp hv
  obtain ⟨hu,hw⟩ := mem_product.mp hm
  have h0 : 0 < v.1^2+v.2^2 := by
    by_cases h : v.1 = 0
    · have h2 : v.2 ≠ 0 := fun hh => hn (Prod.ext h hh)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  have hsq (t : ℤ) (ht : t ∈ normLine s) : t^2 ≤ (s:ℤ)^2 := by
    rw [←sq_abs, ← Int.natCast_natAbs]
    exact_mod_cast Nat.pow_le_pow_left (norm_line_bound ht) 2
  have h1 := hsq _ hu
  have h2 := hsq _ hw
  have hb : 0 < normEntry c v.1 v.2 ∧ normEntry c v.1 v.2 ≤ 3*(s:ℤ)^2 := by
    unfold normEntry
    interval_cases c <;> norm_num <;> constructor <;>
      nlinarith [sq_nonneg (v.1+v.2),sq_nonneg (v.1-v.2)]
  rw [← Int.ofNat_lt,← Int.ofNat_le,Int.natCast_natAbs,abs_of_pos hb.1]
  exact_mod_cast hb

theorem prime_escapes_norm (hp : p.Prime) (hs : 3*s^2 < p) (hc : c ≤ 1) :
    p.Coprime (normRuler c s) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  obtain ⟨v,hv,hd⟩ := (norm_hit hp).mp h
  obtain ⟨hl,hu⟩ := norm_cell_size hv hc
  exact hs.not_ge ((Nat.le_of_dvd hl (Int.natCast_dvd.mp hd)).trans hu)

theorem prime_escapes_both (hp : p.Prime) (hs : 3*s^2 < p) : p.Coprime (bothNorms s) :=
  (prime_escapes_norm hp hs (Nat.zero_le 1)).mul_right (prime_escapes_norm hp hs le_rfl)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
