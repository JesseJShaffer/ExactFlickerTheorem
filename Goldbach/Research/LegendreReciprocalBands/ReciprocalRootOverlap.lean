import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

variable {N b y c v d e x : ℕ}

theorem prime_in_window (hx : x ∈ shellSet N) (hp : x.Prime)
    (hb : b ≤ N) (y : ℕ) : x ∈ rootWindow N b y := by
  have he := (actualProperSources_empty_iff_prime (shell_bounds hx).1).mpr hp
  refine mem_filter.mpr ⟨hx,?_,by simp [upperBand,he]⟩
  intro p hh hd
  have hv := (proper_read_on_shell hx).mpr ⟨(mem_filter.mp hh).2,
    (mem_Icc.mp (mem_filter.mp hh).1).2.trans hb,hd⟩
  rw [he] at hv
  exact notMem_empty _ hv

theorem root_window_inter (hb : b ≤ N) (hc : c ≤ N) (hs : v ≤ b) :
    rootWindow N b y ∩ rootWindow N c v = (shellSet N).filter Nat.Prime := by
  ext x
  rw [mem_inter,mem_filter]
  constructor
  · rintro ⟨h,h'⟩
    obtain ⟨hx,hb',_⟩ := mem_filter.mp h
    refine ⟨hx,(actualProperSources_empty_iff_prime (shell_bounds hx).1).mp
      (eq_empty_of_forall_notMem fun p hp => ?_)⟩
    obtain ⟨hp,hn,hd⟩ := (proper_read_on_shell hx).mp hp
    exact hb' p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,
      (window_source h' hp hd hn).2.trans hs⟩,hp⟩) hd
  rintro ⟨hx,hp⟩
  exact ⟨prime_in_window hx hp hb _,prime_in_window hx hp hc _⟩

/-- Distinct integer orders give disjoint exceptional supports, including
    the equality case when two rounded endpoints agree. -/
theorem order_separation (hb : N < (b+1)^(d+1)) (hv : v^(2*e+1) ≤ N*N)
    (he : d < e) : v ≤ b := by
  by_contra! ht
  have h1 : 1 ≤ v := Nat.one_le_of_lt ht
  have h : N*N < ((b+1)^(d+1))^2 := by
    rw [←sq]
    exact Nat.pow_lt_pow_left hb (by norm_num)
  rw [←pow_mul] at h
  exact h.not_ge (((Nat.pow_le_pow_left ht _).trans
    (Nat.pow_le_pow_right h1 (show (d+1)*2 ≤ 2*e+1 by linarith))).trans hv)

theorem distinct_order_inter (hb : b ≤ N) (hc : c ≤ N)
    (ho : N < (b+1)^(d+1)) (hv : v^(2*e+1) ≤ N*N) (he : d < e) :
    rootWindow N b y ∩ rootWindow N c v = (shellSet N).filter Nat.Prime :=
  root_window_inter hb hc (order_separation ho hv he)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
