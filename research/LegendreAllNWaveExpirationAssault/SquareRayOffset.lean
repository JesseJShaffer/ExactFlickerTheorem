import SquareRayWidth
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

/-- Clear the square slope against its true denominator at the block entrance. -/
theorem turn_cleared {N T J u : ℕ} {v : ℤ}
    (hj : 0 < J) (hj' : J ≤ N) (ht : N ≤ T*J)
    (hu : 0 < u) (hu' : u ≤ 2*T^13)
    (he : (T:ℚ)^2*|(u:ℚ)*squareSlope N J-v| < 1) :
    ∃ d : ℕ, (d:ℤ) = v ∧ 0 < d ∧ d ≤ 3*T^15 ∧ T^2*(u*(N*N)) ≤ T^2*(d*(J*J))+J*J ∧
      T^2*(d*(J*J)) ≤ T^2*(u*(N*N))+J*J := by
  have hp : 0 < T := Nat.pos_of_mul_pos_right (hj.trans_le (hj'.trans ht))
  obtain ⟨hs,hb⟩ := slope_interval hj hj' ht
  have h1 : 1 ≤ (u:ℚ)*squareSlope N J :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hu) hs
  have h2 : (u:ℚ)*squareSlope N J ≤ 2*(T:ℚ)^13*T^2 :=
    mul_le_mul (by exact_mod_cast hu') hb (by linarith) (by positivity)
  have h3 := (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ (T:ℚ)^2 by
    exact_mod_cast (show 1 ≤ T^2 from pow_pos hp _))).trans_lt he
  have hv : (0:ℤ) < v := by
    exact_mod_cast (show 0 < (v:ℚ) by linarith [(abs_lt.mp h3).2])
  have ev : (v.toNat:ℚ) = v := by exact_mod_cast Int.toNat_of_nonneg hv.le
  refine ⟨v.toNat,Int.toNat_of_nonneg hv.le,by exact_mod_cast (show (0:ℤ) < (v.toNat:ℤ) by rwa [Int.toNat_of_nonneg hv.le]),?_,?_⟩
  · have hT : (1:ℚ) ≤ (T:ℚ)^15 := by exact_mod_cast (show 1 ≤ T^15 from pow_pos hp _)
    exact_mod_cast (show (v.toNat:ℚ) ≤ 3*(T:ℚ)^15 by
      linarith only [h2,hT,(abs_lt.mp h3).1,ev])
  have hh := mul_lt_mul_of_pos_right he (show 0 < (J:ℚ)^2 by positivity)
  rw [mul_assoc,←abs_of_nonneg (sq_nonneg (J:ℚ)),←abs_mul] at hh
  have ee : ((u:ℚ)*squareSlope N J-v)*J^2 = u*(N:ℚ)^2-v.toNat*(J:ℚ)^2 := by
    rw [ev,squareSlope,sub_mul,mul_assoc,div_mul_cancel₀ _ (by positivity)]
  rw [ee,abs_of_nonneg (sq_nonneg (J:ℚ)),←abs_of_nonneg (sq_nonneg (T:ℚ)),←abs_mul,
    abs_lt] at hh
  have hq : (T:ℚ)^2*(u*(N*N:ℚ)) ≤ (T:ℚ)^2*(v.toNat*(J*J:ℚ))+J*J ∧
      (T:ℚ)^2*(v.toNat*(J*J:ℚ)) ≤ (T:ℚ)^2*(u*(N*N:ℚ))+J*J := by
    constructor <;> linarith only [hh]
  exact_mod_cast hq
theorem square_turn_cost {N T J u d j : ℕ} (ht : 0 < T) (hn : 16*T^33 ≤ N)
    (hJ : N ≤ T*J) (hj : J ≤ j) (hb : j ≤ J+T^15) (hk : j ≤ N)
    (hu : u ≤ 2*T^13) (hd : d ≤ 3*T^15) :
    T^2*(u*(2*N)+d*(j*(j+u)-J*J)) ≤ N*j := by
  have he : j*(j+u)-J*J ≤ 4*N*T^15 := by
    apply Nat.sub_le_iff_le_add.mpr
    linarith only [Nat.mul_le_mul_right (J+j) hb,Nat.mul_le_mul hk hu,
      Nat.mul_le_mul_right (T^15) (hj.trans hk),Nat.mul_le_mul_right (T^15) hk,
      Nat.mul_le_mul_left N (Nat.pow_le_pow_right ht (by norm_num : 13 ≤ 15))]
  have h : T*(T^2*(u*(2*N)+d*(j*(j+u)-J*J))) ≤ T*(N*j) := by
    have hv : N ≤ T*j := hJ.trans (Nat.mul_le_mul_left T hj)
    linarith only [Nat.mul_le_mul_left N hn,Nat.mul_le_mul_left N hv,
      Nat.mul_le_mul_left (T^3) (Nat.mul_le_mul hd he),
      Nat.mul_le_mul_left (T^3) (Nat.mul_le_mul_right (2*N) hu),
      Nat.mul_le_mul_left N (Nat.pow_le_pow_right ht (by norm_num : 16 ≤ 33))]
  exact Nat.le_of_mul_le_mul_left h ht

def turnSlack (N T : ℕ) := 2*N/(T^2)+1

theorem turn_covers {N T J u d j : ℕ} (ht : 0 < T)
    (hj : J ≤ j) (hk : j ≤ N)
    (hc : T^2*(u*(2*N)+d*(j*(j+u)-J*J)) ≤ N*j)
    (he : T^2*(u*(N*N)) ≤ T^2*(d*(J*J))+J*J)
    (hf : T^2*(d*(J*J)) ≤ T^2*(u*(N*N))+J*J)
    {x : ℕ} (hx : N*N ≤ x) (hy : x ≤ N*N+2*N) :
    x*u ≤ d*(j*(j+u)) + turnSlack N T*j ∧
    d*(j*(j+u)) ≤ x*u + turnSlack N T*j := by
  have hg := Nat.mul_le_mul hj (hj.trans (Nat.le_add_right j u))
  have hr : 2*N ≤ T^2*turnSlack N T := by
    rw [turnSlack,mul_comm (T^2)]
    exact ((Nat.div_lt_iff_lt_mul (show 0 < T^2 by positivity)).mp (Nat.lt_succ_self _)).le
  have hs := Nat.mul_le_mul_right j hr
  have hm := Nat.mul_le_mul (hj.trans hk) hj
  have h1 := Nat.mul_le_mul_left (T^2*d) hg
  have h2 := congrArg (fun b => T^2*d*b) (Nat.sub_add_cancel hg)
  constructor <;> apply Nat.le_of_mul_le_mul_left _ (show 0 < T^2 by positivity)
  · linarith only [hc,he,hs,hm,h1,h2,Nat.mul_le_mul_left (T^2*u) hy]
  linarith only [hc,hf,hs,hm,h2,Nat.mul_le_mul_left (T^2*u) hx,
    Nat.zero_le (T^2*(u*(2*N)))]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
