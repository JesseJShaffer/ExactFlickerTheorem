import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.CubicRSC.OperationalBlockSums

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar

variable {N d u δ y : ℕ}

/-- Inclusive interval sum after shifting both endpoints inwards by δ.
The removed pairs have sum u, the long side of the factor rectangle. -/
theorem trapezoid_restored (hd : d + y = N + δ) (hu : u = N + δ + y) (h : δ ≤ y) :
    2*(∑ m ∈ Icc y (N+δ),m) = d*u+u ∧
    d*u + 2*δ*u + (y-δ)^2 = (N+2*δ)^2 := by
  have hy : y ≤ N+δ := by linarith
  have ht := trapezoidSum_eq_sq_diff (Nat.le_succ_of_le hy)
  rw [trapezoidSum,Nat.succ_eq_add_one,Ico_add_one_right_eq_Icc] at ht
  rw [hu]
  have h0 : d*u+y*y = (N+δ)*(N+δ) := by rw [hu,← hd]; ring
  rw [hu] at h0
  constructor
  · nlinarith only [ht,h0,Nat.sub_add_cancel (show y ≤ N+δ+1 by linarith)]
  have h1 : (y-δ+δ)^2 = y^2 := by rw [Nat.sub_add_cancel h]
  nlinarith only [h0,h1,congrArg (fun k : ℕ => k*δ) (Nat.sub_add_cancel h)]

theorem return_sides (ha : (d,u) ∈ factorPairs 2 N)
    (he : encode N (d,u) = (δ,y)) :
    1 ≤ δ ∧ d + y = N + δ ∧ u = N + δ + y ∧ d*u + y*y = (N+δ)*(N+δ) := by
  obtain ⟨hs,_,hh,_⟩ := encode_read (dvd_refl 2) ha
  rw [he,sides,Prod.mk.injEq] at hs
  rw [he] at hh
  obtain ⟨h1,h2⟩ := hs
  change N + δ - y = d at h1
  have hh1 : 1 < d := (mem_factorPairs.mp ha).2.1
  have h3 : d + y = N + δ := by
    rw [←h1]; exact Nat.sub_add_cancel (Nat.lt_of_sub_pos (by linarith)).le
  refine ⟨hh,h3,h2.symm,?_⟩
  change N+δ+y = u at h2
  rw [←h2,←h3]
  ring

/-- A return along the odd u-column is possible only at the last y
of its midpoint. The square-root input excludes the lower shell endpoint. -/
theorem return_top (ha : (d,u) ∈ factorPairs 2 N)
    (he : encode N (d,u) = (δ,y)) (hr : d*u + 2*d ≤ N*N + 2*N) :
    y = Nat.sqrt (δ*(2*N+δ)-1) ∧ 2*d*δ < (N-d+1)^2 := by
  have hl := (mem_Ioc.mp (mem_filter.mp (mem_factorPairs.mp ha).1).1).1
  change N*N < d*u at hl
  obtain ⟨_,hs,_,hx⟩ := return_sides ha he
  have hy : y*y+1 ≤ δ*(2*N+δ) := by nlinarith only [hl,hx]
  have hw : δ*(2*N+δ) < (y+1)*(y+1) := by nlinarith only [hr,hx,hs]
  have hj := Nat.sub_add_cancel (show 1 ≤ δ*(2*N+δ) by nlinarith only [hy])
  refine ⟨le_antisymm (Nat.le_sqrt.mpr (by linarith only [hy,hj]))
    (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by linarith only [hj,hw]))),?_⟩
  have hd : d ≤ N := by
    have ht : d < u := (mem_factorPairs.mp ha).2.2
    by_contra! h
    exact (show d*u < (N+1)*(N+1) by nlinarith only [hr]).not_ge (Nat.mul_le_mul h ((h.trans ht)))
  have hg : u = d+2*(N-d)+2*δ := by linarith [Nat.sub_add_cancel hd, (return_sides ha he).2.2.1]
  rw [hg] at hr
  have hl' : (N-d+d)^2 = N^2 := by rw [Nat.sub_add_cancel hd]
  nlinarith only [hr,hl',Nat.sub_add_cancel hd]


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
