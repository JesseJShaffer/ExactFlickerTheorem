import LowerFactorRank
import RankStepPrice
import CofactorRankHarmonic
import VerticalPowerTail
import Topologies.Domains.ExactExponentDomains_PrimeEx
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open Topologies.Domains.ExactExponentDomains_PrimeEx

theorem short_grid_exchange (N : ℕ) :
    (∑ x ∈ Ioc (N*N) (N*N+2*N), ∑ d ∈ shortDivisors N x, 2^bigOmega d) =
      ∑ d ∈ Icc 1 N, (priorTower N d 1).card * 2^bigOmega d := by
  have he (x : ℕ) (hx : x ∈ Ioc (N*N) (N*N+2*N)) :
      shortDivisors N x = (Icc 1 N).filter (· ∣ x) := by
    have h : 0 < x := (Nat.zero_le _).trans_lt (mem_Ioc.mp hx).1
    ext d
    rw [shortDivisors,mem_filter,Nat.mem_divisors,mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨hd,_⟩,hu⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd h,hu⟩,hd⟩
    exact fun hd => ⟨⟨hd.2,h.ne'⟩,hd.1.2⟩
  have hx (x : ℕ) (h : x ∈ Ioc (N*N) (N*N+2*N)) :
      (∑ d ∈ shortDivisors N x, 2^bigOmega d) =
      ∑ d ∈ Icc 1 N, if d ∣ x then 2^bigOmega d else 0 := by rw [he x h,sum_filter]
  rw [sum_congr rfl hx,sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [←sum_filter,sum_const,smul_eq_mul,priorTower,pow_one,ite_eq_left (mem_Icc.mp hd).2]
  rfl

theorem shell_rank_total {N k : ℕ} (hn : N < 2^k) :
    (∑ x ∈ Ioc (N*N) (N*N+2*N), 2^rankStep x*(shortDivisors N x).card) ≤ 18*N*k^3 := by
  refine (sum_le_sum (fun x hx => short_step_charge (mem_Ioc.mp hx).1 (mem_Ioc.mp hx).2)).trans ?_
  rw [short_grid_exchange]
  apply (Nat.cast_le (α:=ℚ)).mp
  push_cast
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (harmonic_grid_rank hn)
    (show (0:ℚ) ≤ 3*N by positivity)).trans (le_of_eq (by ring)))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have h := (mem_Icc.mp hd).1
  have hh : (d:ℚ)*(priorTower N d 1).card ≤ 3*(N:ℚ) := by
    have h1 := priorTower_cap (N:=N) (e:=1) (q:=d) h
    rw [pow_one] at h1
    exact_mod_cast h1
  have hh' : (0:ℚ) < d := by exact_mod_cast h
  field_simp
  linarith only [hh]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
