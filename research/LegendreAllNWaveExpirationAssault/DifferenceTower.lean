import VerticalPowerTail
import ExactSpecies.SignedRSC_CarrierBridge
import Goldbach.Research.PowerBitmapClock.StaticValuationBitmap
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open ExactSpecies.SignedRSC_CarrierBridge PowerBitmapAndBackfillClock

/-- On the difference axis the prefix starts at zero. -/
def differenceTower (M B r : ℕ) :=
  (range M).biUnion fun i => powerStrikeInterval 0 M ((B+1+i)^(r+1))

theorem gap_tower_budget {B : ℕ} (hb : 0 < B) (M r : ℕ) :
    r*B^r*(differenceTower M B r).card ≤ 3*M := by
  have hc (L b : ℕ) (h : 0 < b) : r*b^r*(∑ i ∈ range L,
      (powerStrikeInterval 0 M ((b+1+i)^(r+1))).card) ≤ 3*M := by
    induction L generalizing b with
    | zero => simp
    | succ l ih =>
      rw [sum_range_succ',add_comm _ (powerStrikeInterval _ _ _).card,Nat.add_zero]
      simp_rw [←add_assoc,add_right_comm (b+1) _ 1]
      refine power_fold_step h ?_ (ih (b+1) (Nat.succ_pos b))
      rw [powerStrikeInterval_card_eq_floor_diff (Nat.zero_le M) (by positivity),
        Nat.zero_div,Nat.sub_zero]
      exact (Nat.mul_div_le _ _).trans (by linarith)
  exact (Nat.mul_le_mul_left _ card_biUnion_le).trans (hc M B hb)

theorem gap_tower_iff {M B r t : ℕ} :
    t ∈ differenceTower M B r ↔ 0 < t ∧ t ≤ M ∧ ∃ d > B, d^(r+1) ∣ t := by
  constructor
  · intro h
    obtain ⟨i,_,he⟩ := mem_biUnion.mp h
    obtain ⟨hi,hd⟩ := mem_filter.mp he
    exact ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2,_,Nat.lt_add_right _ (Nat.lt_succ_self _),hd⟩
  · rintro ⟨ht,hm,d,hb,hd⟩
    have hu := (Nat.le_self_pow (Nat.succ_ne_zero r) d).trans ((Nat.le_of_dvd ht hd).trans hm)
    obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le hb
    exact mem_biUnion.mpr ⟨i,mem_range.mpr (by linarith),
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨ht,hm⟩,by rwa [←e]⟩⟩

/-- A power on the displacement freezes the corresponding power bit on every later translate. -/
theorem gap_tower_freeze {M B r t : ℕ} (ht : t ∈ differenceTower M B r) (j : ℕ) :
    ∃ d > B, ∀ x a : ℕ, d^(r+1) ∣ a*(t*j)+x ↔ d^(r+1) ∣ x := by
  obtain ⟨_,_,d,hb,hd⟩ := gap_tower_iff.mp ht
  exact ⟨d,hb,fun x a => wave_power_iff (dvd_mul_of_dvd_left hd j) a x⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
