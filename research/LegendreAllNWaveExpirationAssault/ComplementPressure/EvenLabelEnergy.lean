import EvenComplementWindows
import LiftedSupply
import LiftedColumns
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock

abbrev Contact := (_t : ℕ) × ℕ

def contacts (N b : ℕ) : Finset Contact :=
  (Ico N.sqrt (gridRoot N)).sigma fun t => earlyColumn N b (t+1)

def evenLabel (i : Contact) := i.1+1 + i.2/(i.1+1)

variable {N b : ℕ} {i j : Contact}

theorem contact_coordinates (h2 : 2 ≤ b) (hi : i ∈ contacts N b) :
    let p := i.1+1
    let u := i.2/p
    N.sqrt < p ∧ p ≤ gridRoot N ∧ Odd p ∧ Odd u ∧ p*u = i.2 ∧ p*u ∈ shellSet N := by
  obtain ⟨ht,hx⟩ := mem_sigma.mp hi
  obtain ⟨hx,hd⟩ := mem_filter.mp hx
  obtain ⟨ha,hr⟩ := mem_filter.mp hx
  have ho : Odd i.2 := Nat.not_even_iff_odd.mp fun h =>
    (above_bank_iff.mp hr _ Nat.prime_two (even_iff_two_dvd.mp h)).not_ge h2
  have he := Nat.mul_div_cancel' hd
  obtain ⟨hp,hu⟩ := Nat.odd_mul.mp (he.symm ▸ ho : Odd ((i.1+1)*(i.2/(i.1+1))))
  exact ⟨Nat.lt_succ_of_le (mem_Ico.mp ht).1,(mem_Ico.mp ht).2,hp,hu,he,by rwa [he]⟩

theorem contact_neighborhood (hn : 64 ≤ N) (h2 : 2 ≤ b)
    (hi : i ∈ contacts N b) (hj : j ∈ contacts N b) :
    i.1 = j.1 ↔ evenLabel i ≤ evenLabel j + 2*N.sqrt ∧ evenLabel j ≤ evenLabel i + 2*N.sqrt := by
  obtain ⟨hs,hz,hp,hu,_,hx⟩ := contact_coordinates h2 hi
  obtain ⟨_,hz',hq,hv,_,hy⟩ := contact_coordinates h2 hj
  exact (Nat.succ_inj).symm.trans (even_label_same_column hn hp hq hu hv hs hz hz' hx hy)

theorem contact_injection (hn : 64 ≤ N) (h2 : 2 ≤ b) :
    Set.InjOn evenLabel (contacts N b) := by
  rintro ⟨t,x⟩ hi ⟨u,y⟩ hj he
  have h := (contact_neighborhood hn h2 hi hj).mpr (by rw [he]; exact ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩)
  change t = u at h
  subst u
  have ex : t+1 ∣ x := (mem_filter.mp (mem_sigma.mp hi).2).2
  have ey : t+1 ∣ y := (mem_filter.mp (mem_sigma.mp hj).2).2
  have e : x/(t+1) = y/(t+1) := Nat.add_left_cancel he
  have hxy := (Nat.mul_div_cancel' ex).symm.trans
    ((congrArg (fun d => (t+1)*d) e).trans (Nat.mul_div_cancel' ey))
  rw [hxy]

def labelEnergy (N b : ℕ) : ℤ :=
  ∑ i ∈ contacts N b, ∑ j ∈ contacts N b,
    if evenLabel i ≤ evenLabel j + 2*N.sqrt ∧ evenLabel j ≤ evenLabel i + 2*N.sqrt
    then (i.1:ℤ)*upperSign N i.2*upperSign N j.2 else 0

/-- The deciding condition in the double sum reads only the even labels. -/
theorem label_energy_exact (hn : 64 ≤ N) (h2 : 2 ≤ b) :
    labelEnergy N b = earlyMoment N b := by
  have he (i : Contact) (hi : i ∈ contacts N b) :
      (∑ j ∈ contacts N b,
        if evenLabel i ≤ evenLabel j + 2*N.sqrt ∧ evenLabel j ≤ evenLabel i + 2*N.sqrt
        then (i.1:ℤ)*upperSign N i.2*upperSign N j.2 else 0) =
      (i.1:ℤ)*upperSign N i.2 * earlyCharge N b (i.1+1) := by
    have hf := (mem_sigma.mp hi).1
    rw [sum_congr rfl (fun j hj => if_congr (contact_neighborhood hn h2 hi hj).symm rfl rfl)]
    rw [contacts,sum_sigma]
    rw [sum_eq_single_of_mem _ hf]
    · simp [earlyCharge,mul_sum]
    intro u _ hu
    simp [Ne.symm hu]
  rw [labelEnergy,sum_congr rfl he,contacts,sum_sigma,earlyMoment]
  apply sum_congr rfl
  intro t _
  simp only [earlyCharge,sq,←sum_mul,←mul_sum,mul_assoc]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
