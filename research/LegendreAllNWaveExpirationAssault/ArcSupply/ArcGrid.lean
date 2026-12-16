import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N H K t i b : ℕ}

def arcRoot (N b : ℕ) := (N*N-b*b).sqrt

def arcStart (N b : ℕ) := arcRoot N b + (arcRoot N b+b)%2 + 1

def arcPoint (N t i : ℕ) : ℕ × ℕ := (arcStart N (N-t)+2*i,N-t)

def arcValue (N t i : ℕ) : ℕ :=
  (arcPoint N t i).1^2 + (arcPoint N t i).2^2

def arcLive (N t K : ℕ) := (range K).filter fun i =>
  (arcPoint N t i).1.Coprime (arcPoint N t i).2

theorem arc_step_odd (i : ℕ) : (arcStart N b + 2*i + b)%2 = 1 := by
  unfold arcStart
  have he : arcRoot N b + (arcRoot N b+b)%2 + 1 + 2*i + b =
      2*((arcRoot N b+b)/2+(arcRoot N b+b)%2+i)+1 := by
    linarith [Nat.mod_add_div (arcRoot N b+b) 2]
  rw [he,Nat.mul_add_mod]

theorem arc_top_margin (hk : 0 < K) (ht : t < H)
    (hn : 8*K^2*H ≤ N) :
    t < N ∧ 2*K*(arcRoot N (N-t)+K) ≤ N := by
  have hk1 : 1 ≤ K^2 := by exact Nat.one_le_pow _ _ hk
  have hh := Nat.mul_le_mul_right H hk1
  have ht1 : t < N := by nlinarith
  have ht2 : 8*K^2*(t+1) ≤ N := (Nat.mul_le_mul_left _ ht).trans hn
  have hk2 : 2*K^2 ≤ N := by nlinarith only [ht2,Nat.zero_le (K^2*t)]
  let r := arcRoot N (N-t)
  have hh2 : r^2 ≤ 2*N*t := by
    have he : r^2+(N-t)*(N-t) ≤ N*N :=
      (Nat.add_le_add_right (Nat.sqrt_le' _) _).trans_eq
        (Nat.sub_add_cancel (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..)))
    nlinarith [Nat.sub_add_cancel ht1.le]
  have ht3 : (2*K*r)^2 ≤ (N-2*K^2)^2 := by
    have hi := Nat.mul_le_mul_left (4*K^2) hh2
    have hj := Nat.mul_le_mul_left N ht2
    have hq := congrArg (· ^ 2) (Nat.sub_add_cancel hk2)
    nlinarith only [hi,hj,hq,congrArg (· * K^2) (Nat.sub_add_cancel hk2), Nat.zero_le (N*K^2),
      Nat.zero_le (K^4)]
  have ht4 : 2*K*r ≤ N-2*K^2 := le_of_not_gt fun h =>
    ht3.not_gt (Nat.pow_lt_pow_left h (by norm_num))
  change _ ∧ 2*K*(r+K) ≤ N
  exact ⟨ht1,by nlinarith only [ht4,Nat.sub_add_cancel hk2]⟩

theorem arc_grid (ht : t < H) (hi : i < K) (hn : 8*K^2*H ≤ N) :
    arcValue N t i ∈ shellSet N ∧ 0 < (arcPoint N t i).1 ∧
      (arcPoint N t i).1 < (arcPoint N t i).2 ∧ 2*K*(arcPoint N t i).1 ≤ N+2*K^2 := by
  have hk := Nat.zero_lt_of_lt hi
  obtain ⟨h,hr⟩ := arc_top_margin hk ht hn
  let b := N-t
  let r := arcRoot N b
  let a := arcStart N b+2*i
  have hv : b*b ≤ N*N := Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..)
  have hm : r+1 ≤ a ∧ a ≤ r+2*K := by
    change r+1 ≤ r+(r+b)%2+1+2*i ∧ r+(r+b)%2+1+2*i ≤ r+2*K
    constructor <;> linarith [Nat.zero_le ((r+b)%2),Nat.zero_le i,Nat.mod_lt (r+b) (by norm_num : 0 < (2:ℕ))]
  have hi1 : N*N < a^2+b^2 := by
    have h1 : N*N-b*b < (r+1)^2 := Nat.lt_succ_sqrt' _
    nlinarith [Nat.sub_add_cancel hv, Nat.pow_le_pow_left hm.1 2]
  have hi2 : a^2+b^2 ≤ N*N+2*N := by
    have h1 : r^2 ≤ N*N-b*b := Nat.sqrt_le' _
    change 2*K*(r+K) ≤ N at hr
    nlinarith only [Nat.pow_le_pow_left hm.2 2,hr,Nat.sub_add_cancel hv,h1]
  have hf : 2*K*a ≤ N+2*K^2 := by
    change 2*K*(r+K) ≤ N at hr
    nlinarith only [Nat.mul_le_mul_left (2*K) hm.2,hr]
  have hj := Nat.mul_le_mul_left (8*K^2) ht
  have hb : 8*K^2*(t+1) ≤ N := hj.trans hn
  have hl : t ≤ K^2*t := Nat.le_mul_of_pos_left _ (by positivity)
  have hw : a < b := by
    change a < N-t
    nlinarith only [hf,hb,hl,Nat.sub_add_cancel h.le,Nat.le_mul_of_pos_left a hk,
      Nat.zero_le (K^2*t), show 0 < K^2 by positivity]
  exact ⟨mem_Ioc.mpr ⟨hi1,hi2⟩,by change 0 < a; linarith [hm.1],hw,hf⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
