import ReciprocalRootWindows
import ReciprocalColumnLimit
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Mathlib.Data.Nat.Squarefree

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock

def localMark (D x : ℕ) := x.primeFactors.filter (· ≤ D)

def shortMarkedRows (N r D j : ℕ) := (shellSet N).filter
  (fun x => isZRough r x ∧ Squarefree x ∧ (localMark D x).card = j)

variable {N D x r j : ℕ} {T : Finset ℕ}

theorem short_mark_bank (h : x ∈ shortMarkedRows N r D j) :
    localMark D x ∈ powersetCard j (gapPrimes r D) := by
  obtain ⟨_,hc,_,hk⟩ := mem_filter.mp h
  apply mem_powersetCard.mpr
  refine ⟨fun p hp => ?_,hk⟩
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  have h1 := Nat.prime_of_mem_primeFactors hp
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨above_bank_iff.mp hc p h1
    (Nat.dvd_of_mem_primeFactors hp),hd⟩,h1⟩

theorem short_mark_read (hx : Squarefree x) (h : localMark D x = T) :
    (∏ p ∈ T, p) ∣ x ∧ isZRough D (x / ∏ p ∈ T, p) := by
  subst T
  let m := ∏ p ∈ localMark D x, p
  have hm : m ∣ x := (prod_dvd_prod_of_subset _ _ (fun p => p)
    (filter_subset (· ≤ D) x.primeFactors)).trans (Nat.prod_primeFactors_dvd _)
  refine ⟨hm,fun p hp hd => ?_⟩
  obtain ⟨hi,hp'⟩ := mem_filter.mp hp
  have he : m*(x/m) = x := Nat.mul_div_cancel' hm
  have hs : p ∣ x := (hd.trans (dvd_mul_left _ m)).trans (dvd_of_eq he)
  have hb : p ∈ localMark D x := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hp',hs,hx.ne_zero⟩,(mem_Icc.mp hi).2⟩
  have hh : p ∣ m := dvd_prod_of_mem (fun p => p) hb
  exact Nat.squarefree_iff_prime_squarefree.mp hx p hp' ((Nat.mul_dvd_mul hh hd).trans (dvd_of_eq he))

theorem short_mark_column (hd : 1 ≤ D) (ht : T ∈ powersetCard j (gapPrimes r D)) :
    let m := ∏ p ∈ T, p
    (((shortMarkedRows N r D j).filter (fun x => localMark D x = T)).card:ℚ) ≤
      clipBill (N*N/m) ((N*N+2*N)/m) D := by
  let m := ∏ p ∈ T, p
  have hp : 0 < m := prod_pos fun p h => (mem_filter.mp ((mem_powersetCard.mp ht).1 h)).2.pos
  have hb := column_gram_limit
    (show N*N/m ≤ (N*N+2*N)/m from Nat.div_le_div_right (Nat.le_add_right ..))
    (by norm_num : 0 < 1) hd le_rfl
  rw [Nat.div_one,Nat.div_one] at hb
  refine le_trans (Nat.cast_le.mpr ?_) hb
  let S := (shortMarkedRows N r D j).filter (fun x => localMark D x = T)
  have he (x : ℕ) (h : x ∈ S) : m*(x/m) = x :=
    Nat.mul_div_cancel' (short_mark_read (mem_filter.mp (mem_filter.mp h).1).2.2.1
      (mem_filter.mp h).2).1
  apply card_le_card_of_injOn (fun x => x/m)
  · intro x h
    obtain ⟨hx,hm⟩ := mem_filter.mp h
    obtain ⟨hw,_,hs,_⟩ := mem_filter.mp hx
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hw
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp).mpr ?_,
      Nat.div_le_div_right hu⟩,one_dvd _,(short_mark_read hs hm).2⟩
    exact hl.trans_eq ((he x h).symm.trans (mul_comm _ _))
  intro x h y g e
  exact (he x h).symm.trans ((congrArg (m*·) e).trans (he y g))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
