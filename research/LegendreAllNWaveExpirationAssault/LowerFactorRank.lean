import ReciprocalRankCenter
import ReciprocalRankVariance
import Topologies.Domains.ExactExponentDomains_PrimeEx
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open Topologies.Domains.ExactExponentDomains_PrimeEx

def shortDivisors (N x : ℕ) := x.divisors.filter (· ≤ N)

theorem below_reciprocal {N x d : ℕ} (hl : N*N < x) (hu : x ≤ N*N+2*N)
    (hd : d ∈ x.divisors) : x/d ≤ N ↔ ¬ d ≤ N := by
  have hv := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
  constructor
  · intro h he
    exact hl.not_ge (hv ▸ Nat.mul_le_mul h he)
  intro h
  by_contra! h1
  have hs : (N+1)*(N+1) ≤ x/d*d := Nat.mul_le_mul h1 (lt_of_not_ge h)
  linarith only [hv,hs,hu]

theorem short_mirror_sum {N x : ℕ} (hl : N*N < x) (hu : x ≤ N*N+2*N)
    {f : ℕ → ℤ} (hf : ∀ d ∈ x.divisors, f (x/d) = f d) :
    ∑ d ∈ x.divisors, f d = 2*∑ d ∈ shortDivisors N x, f d := by
  let g := fun d => if d ≤ N then f d else 0
  have he : ∑ d ∈ x.divisors, g (x/d) = ∑ d ∈ x.divisors, g d :=
    Nat.sum_div_divisors x g
  have hs : ∑ d ∈ x.divisors, g d = ∑ d ∈ shortDivisors N x, f d := by
    rw [shortDivisors,sum_filter]
  rw [←hs,two_mul,←he]
  nth_rw 2 [he]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  unfold g
  rw [hf d hd]
  by_cases h : d ≤ N
  · rw [ite_eq_right (mt (below_reciprocal hl hu hd).mp (not_not.mpr h)),ite_eq_left h,zero_add]
  rw [ite_eq_left ((below_reciprocal hl hu hd).mpr h),ite_eq_right h,add_zero]

theorem short_card {N x : ℕ} (hl : N*N < x) (hu : x ≤ N*N+2*N) :
    x.divisors.card = 2*(shortDivisors N x).card := by
  have h := short_mirror_sum hl hu (f:=fun _ => (1:ℤ)) (fun _ _ => rfl)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h

theorem short_variance {N x : ℕ} (hl : N*N < x) (hu : x ≤ N*N+2*N) :
    3*∑ d ∈ shortDivisors N x, (divisorSkew x d)^2 ≤
      ((shortDivisors N x).card:ℤ)*bigOmega x*(bigOmega x+2) := by
  have h := rank_variance x
  rw [pairVariance,short_mirror_sum hl hu (f:=fun d => divisorSkew x d^2)
    (fun d hd => by rw [divisor_mirror hd,neg_sq]),short_card hl hu] at h
  push_cast at h
  linarith only [h]

theorem short_rank_supply {N x : ℕ} (hl : N*N < x) (hu : x ≤ N*N+2*N) :
    (19*(bigOmega x:ℤ)-25)*(shortDivisors N x).card ≤
    90*∑ d ∈ shortDivisors N x, (bigOmega d:ℤ) := by
  let S := shortDivisors N x
  let K := (bigOmega x:ℤ)
  have h : 0 ≤ ∑ d ∈ S, (25*(divisorSkew x d)^2 + 60*K*bigOmega d - 21*K^2) := by
    refine sum_nonneg fun d _ => ?_
    unfold divisorSkew K
    linarith only [sq_nonneg (10*(bigOmega d:ℤ)-2*bigOmega x)]
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_const,nsmul_eq_mul] at h
  change (19*K-25)*S.card ≤ 90*∑ d ∈ S, (bigOmega d:ℤ)
  have hs := short_variance hl hu
  change 3*∑ d ∈ S, divisorSkew x d^2 ≤ (S.card:ℤ)*K*(K+2) at hs
  by_cases hk : K=0
  · rw [hk]
    have hm : 0 ≤ ∑ d ∈ S, (bigOmega d:ℤ) := sum_nonneg fun _ _ => by positivity
    linarith only [hm,Int.natCast_nonneg S.card]
  have hp : 0 < K := lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm hk)
  apply le_of_mul_le_mul_left _ hp
  linarith only [h,hs]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
