import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerPeel
import Goldbach.Research.LegendreReciprocalBands.ReciprocalBandBalance
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

/-- Fixed late labels. Advancing the early bank does not move either endpoint. -/
def innerBand (N x : ℕ) :=
  (lowerBand (icbrtNat (N*N+2*N)) x).filter (N.sqrt < ·)

def outerBand (N x : ℕ) := upperBand (icbrtNat (N*N+2*N)) x

def lateValue (N x : ℕ) : ℤ :=
  (1 - ((innerBand N x).card : ℤ)) * (1 - ((outerBand N x).card : ℤ))

/-- Remove precisely the rows where the full short power bank absorbs x. -/
def tileValue (N x : ℕ) : ℤ := if bankPart N.sqrt x ≤ N then lateValue N x else 0

variable {N x p : ℕ}

theorem outer_cut_ge (N : ℕ) : N.sqrt ≤ icbrtNat (N*N+2*N) := by
  apply le_icbrtNat_of_cube_le
  rw [pow_succ,sq]
  exact (Nat.mul_le_mul (Nat.sqrt_le N) (Nat.sqrt_le_self N)).trans (Nat.le_add_right _ _)

theorem late_labels (hx : x ∈ shellSet N) :
    p ∈ innerBand N x ∨ p ∈ outerBand N x ↔ p.Prime ∧ N.sqrt < p ∧ p ≤ N ∧ p ∣ x := by
  have hm := outer_cut_ge N
  simp only [innerBand,outerBand,lowerBand,upperBand,mem_filter,proper_read_on_shell hx]
  constructor
  · rintro (⟨⟨⟨a,b,c⟩,_⟩,h⟩ | ⟨⟨a,b,c⟩,h⟩)
    · exact ⟨a,h,b,c⟩
    exact ⟨a,hm.trans_lt h,b,c⟩
  rintro ⟨a,h,b,c⟩
  rcases le_or_gt p (icbrtNat (N*N+2*N)) with e | e
  · exact Or.inl ⟨⟨⟨a,b,c⟩,e⟩,h⟩
  exact Or.inr ⟨⟨a,b,c⟩,e⟩

theorem sole_late_zero
    (h : ∀ r, r ∈ innerBand N x ∨ r ∈ outerBand N x ↔ r = p) :
    lateValue N x = 0 := by
  unfold lateValue
  rcases (h p).mpr rfl with hp|hp
  · have ht : innerBand N x = {p} := by
      ext r
      rw [mem_singleton]
      exact ⟨fun hr => (h r).mp (.inl hr),fun hr => hr.symm ▸ hp⟩
    simp [ht]
  have ht : outerBand N x = {p} := by
    ext r
    rw [mem_singleton]
    exact ⟨fun hr => (h r).mp (.inr hr),fun hr => hr.symm ▸ hp⟩
  simp [ht]

theorem absorbed_value (hx : x ∈ shellSet N) (he : bankPart N.sqrt x = x) :
    lateValue N x = 1 := by
  have h (p : ℕ) (hp : p ∈ innerBand N x ∨ p ∈ outerBand N x) : False := by
    obtain ⟨pp,hl,_,hd⟩ := (late_labels hx).mp hp
    exact hl.not_ge (((bank_support (Nat.one_le_of_lt (mem_Ioc.mp hx).1) pp).mp
      (show p ∣ bankPart N.sqrt x by rwa [he])).2)
  have ha := eq_empty_iff_forall_notMem.mpr (fun p hp => h p (.inl hp))
  have hb := eq_empty_iff_forall_notMem.mpr (fun p hp => h p (.inr hp))
  simp [lateValue,ha,hb]

/-- After the short product crosses the square cut, the remaining column
    either terminates at one or contains a single late prime. -/
theorem crossed_bank_zero (hx : x ∈ shellSet N) (hd : N < bankPart N.sqrt x)
    (hne : bankPart N.sqrt x ≠ x) : lateValue N x = 0 := by
  let D := bankPart N.sqrt x
  let v := x / D
  have hx1 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have he : D*v = x := Nat.mul_div_cancel' (bank_dvd N.sqrt hx1)
  have hl := (reciprocal_shell_cut (show v*D ∈ shellSet N by rwa [mul_comm,he])).mpr hd
  have hu : x < D * (N.sqrt+1)^2 := by
    rw [sq]
    exact he ▸ Nat.mul_lt_mul_of_pos_left (hl.trans_lt (Nat.lt_succ_sqrt _))
      (Nat.zero_lt_of_lt hd)
  have hp : v.Prime := (bank_residual_prime hx1 hu).resolve_left
    (fun h => hne (by change v = 1 at h; rwa [h,mul_one] at he))
  refine sole_late_zero (p := v) fun r => ?_
  rw [late_labels hx]
  constructor
  · rintro ⟨pr,hr,_,dr⟩
    have hD : ¬ r ∣ D := fun h => hr.not_ge ((bank_support hx1 pr).mp h).2
    exact (Nat.prime_dvd_prime_iff_eq pr hp).mp
      ((pr.dvd_mul.mp (he.symm ▸ dr)).resolve_left hD)
  rintro rfl
  exact ⟨hp,above_bank_iff.mp (bank_residual_clear N.sqrt hx1) v hp (dvd_refl _),hl,
    he ▸ dvd_mul_left _ _⟩

theorem signed_bank_partition (hx : x ∈ shellSet N) :
    lateValue N x = tileValue N x + if bankPart N.sqrt x = x then 1 else 0 := by
  unfold tileValue
  by_cases he : bankPart N.sqrt x = x
  · have h : N < x := lt_of_le_of_lt (by nlinarith) (mem_Ioc.mp hx).1
    rw [absorbed_value hx he, ite_eq_right (by rwa [he,not_le]),ite_eq_left he,zero_add]
  rw [ite_eq_right he,add_zero]
  split
  · rfl
  · rename_i hn
    exact crossed_bank_zero hx (lt_of_not_ge hn) he

theorem terminal_read (hx : x ∈ shellSet N) (ho : Odd x) (hr : isZRough N.sqrt x) :
    lateValue N x = if x.Prime then 1 else 0 := by
  let z := icbrtNat (N*N+2*N)
  have hl : innerBand N x = lowerBand z x := by
    apply filter_true_of_mem
    intro p hp
    obtain ⟨pp,_,hd⟩ := (proper_read_on_shell hx).mp (mem_filter.mp hp).1
    exact above_bank_iff.mp hr p pp hd
  have he : ((if x.Prime then 1 else 0):ℤ) + (lowerBand z x).card +
      (outerBand N x).card = 1 + ((lowerBand z x).card:ℤ)*(outerBand N x).card := by
    exact_mod_cast reciprocal_band_exact hx ho hr
  rw [lateValue,hl]
  linarith

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
