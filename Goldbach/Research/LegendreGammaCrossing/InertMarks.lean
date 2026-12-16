import Goldbach.Research.LegendreGammaCrossing.NormRails
import Goldbach.Research.LegendreGammaCrossing.NormHead
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPlacedPairs
import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import PrimePulseGenerator.PrimePulseGeneratorSource

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
open PrimePulseGenerator.PrimePulseGeneratorSource

def normSlots (N s : ℕ) := (shellSet N).filter fun x => x.Coprime (bothNorms s)

def inertMarks (N s x : ℕ) :=
  (Ioc s N).filter fun d => d%12 = 11 ∧ bPulse d 0 x = 1

variable {N s x p q : ℕ}

theorem norm_slot_head (hx : x ∈ normSlots N s) : isZRough s x :=
  norm_head_clear (Nat.coprime_mul_iff_right.mp (mem_filter.mp hx).2).1

theorem inert_read (hx : x ∈ normSlots N s) (hs : 4 ≤ s) (hn : N < (s+1)^2) :
    inertMarks N s x = actualProperSources x := by
  obtain ⟨hi,he⟩ := mem_filter.mp hx
  have hle : N.sqrt ≤ s := Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr hn)
  have hclear : isZRough N.sqrt x := above_bank_iff.mpr fun p hp hd =>
    hle.trans_lt (above_bank_iff.mp (norm_slot_head hx) _ hp hd)
  ext p
  rw [inertMarks,mem_filter,mem_Ioc]
  constructor
  · rintro ⟨⟨hl,hu⟩,_,hb⟩
    exact (short_pulse_proper hi hclear).mpr ⟨by linarith,hu,hb⟩
  · intro h
    obtain ⟨hp,hu,hd⟩ := (proper_read_on_shell hi).mp h
    obtain ⟨hl,hr⟩ := norm_head_inert hs he hp hd (hu.trans_lt hn)
    exact ⟨⟨hl,hu⟩,hr,((short_pulse_proper hi hclear).mp h).2.2⟩

theorem inert_absence (hx : x ∈ normSlots N s) (hs : 4 ≤ s) (hn : N < (s+1)^2) :
    inertMarks N s x = ∅ ↔ x.Prime := by
  rw [inert_read hx hs hn,actualProperSources_empty_iff_prime (shell_bounds (mem_filter.mp hx).1).1]

/-- Two distinct short sources leave a third short prime. It can equal
one of the first two. All three must be inert on both paths. -/
theorem inert_collision (hx : x ∈ normSlots N s) (hs : 4 ≤ s) (hn : N < (s+1)^2)
    (hp : p ∈ inertMarks N s x) (hq : q ∈ inertMarks N s x) (hne : p ≠ q) :
    ∃ r : ℕ, r.Prime ∧ s < r ∧ r ≤ N ∧ r%12 = 11 ∧ x = p*q*r ∧
      x%12 = 11 ∧ inertMarks N s x = {p,q,r} := by
  have hi := (mem_filter.mp hx).1
  have loc {d : ℕ} (h : d ∈ inertMarks N s x) :
      d.Prime ∧ s < d ∧ d ≤ N ∧ d%12 = 11 ∧ d ∣ x := by
    obtain ⟨hd,hu,he⟩ := (proper_read_on_shell hi).mp ((inert_read hx hs hn) ▸ h)
    exact ⟨hd,(mem_Ioc.mp (mem_filter.mp h).1).1,hu,(mem_filter.mp h).2.1,he⟩
  obtain ⟨pp,pl,pu,pa,pd⟩ := loc hp
  obtain ⟨qp,ql,qu,qa,qd⟩ := loc hq
  obtain ⟨r,hr⟩ := ((Nat.coprime_primes pp qp).mpr hne).mul_dvd_of_dvd_of_dvd pd qd
  obtain ⟨lo,hi'⟩ := mem_Ioc.mp hi
  have hprod : N < p*q := hn.trans_le (by rw [sq]; exact Nat.mul_le_mul pl ql)
  have h1 : 1 < r := lt_of_not_ge fun h =>
    lo.not_ge (hr.trans_le ((Nat.mul_le_mul (Nat.mul_le_mul pu qu) h).trans (by simp)))
  have h2 : r ≤ N := le_of_not_gt fun h =>
    (show N*N+2*N < (N+1)*(N+1) by nlinarith).not_ge
      ((Nat.mul_le_mul hprod h).trans (hr.symm.trans_le hi'))
  have hd : r ∣ x := ⟨p*q,hr.trans (mul_comm ..)⟩
  have hpulse : bPulse r 0 x = 1 := (bPulse_eq_one_iff_dvd (Nat.one_le_of_lt h1)
      (by simpa using Nat.one_le_of_lt lo : 1 ≤ 0+x)).mpr (by simpa)
  have hclear : isZRough N.sqrt x := above_bank_iff.mpr fun _ h e =>
    (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr hn)).trans_lt
      (above_bank_iff.mp (norm_slot_head hx) _ h e)
  have rp := ((proper_read_on_shell hi).mp
    ((short_pulse_proper hi hclear).mpr ⟨h1,h2,hpulse⟩)).1
  obtain ⟨rl,ra⟩ := norm_head_inert hs (mem_filter.mp hx).2 rp hd (h2.trans_lt hn)
  refine ⟨r,rp,rl,h2,ra,hr,?_,?_⟩
  · rw [hr,Nat.mul_mod,Nat.mul_mod p,pa,qa,ra]
  rw [inert_read hx hs hn,hr]
  apply actualProperSources_three_factors (Nat.succ_pos s) pp qp rp pl ql rl
  have hpow := Nat.pow_le_pow_left (show N+1 ≤ (s+1)^2 from hn) 2
  rw [←pow_mul] at hpow
  exact lt_of_lt_of_le (by nlinarith) hpow

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
