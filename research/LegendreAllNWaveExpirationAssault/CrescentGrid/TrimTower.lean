import Goldbach.Research.CubicRSC.OperationalBlockSums

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N x B A M y : ℕ}

/-- Both coordinates are polynomials with nonnegative coefficients.
    The input is a triangular number. -/
def trimRec (t : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | k+1 =>
    let (u,v) := trimRec t k
    ((1+2*t)*u+2*t*v, u+2*t*v)

theorem trim_rec_invariant (m k : ℕ) :
    let r := trimRec (x2HalfSum (m+1)) k
    (m+1)^(2*k) = r.1 + m*r.2 ∧ m^(2*k)+(m+1)*r.2 = r.1 := by
  have ht : 2*x2HalfSum (m+1) = m*(m+1) := by
    nlinarith only [two_mul_x2HalfSum_add_self (m+1)]
  induction k with
  | zero => simp [trimRec]
  | succ k ih =>
    dsimp only at ih
    rw [Nat.mul_succ,pow_add,pow_add]
    simp only [trimRec,ht]
    exact ⟨by rw [ih.1]; ring,by rw [←ih.2]; ring⟩

def trimOdd (k m : ℕ) : ℕ :=
  let t := x2HalfSum (m+1)
  let r := trimRec t k
  r.1+4*t*r.2

def trimEven (k m : ℕ) : ℕ := (2*m+1)*(trimRec (x2HalfSum (m+1)) k).2

theorem trim_power_steps (k m : ℕ) :
    trimOdd k m + m^(2*k+1) = (m+1)^(2*k+1) ∧
    trimEven k m + m^(2*k) = (m+1)^(2*k) := by
  obtain ⟨hl,hr⟩ := trim_rec_invariant m k
  have ht : 4*x2HalfSum (m+1) = 2*m*(m+1) := by
    nlinarith only [two_mul_x2HalfSum_add_self (m+1)]
  unfold trimEven trimOdd
  dsimp only
  rw [ht,pow_succ,pow_succ,hl,←hr]
  constructor <;> ring

theorem trim_power_layers (k : ℕ) (h : B ≤ A) :
    (∑ m ∈ Ico B A, trimOdd k m) + B^(2*k+1) = A^(2*k+1) ∧
    (∑ m ∈ Ico B A, trimEven k m) + B^(2*k) = A^(2*k) := by
  induction A, h using Nat.le_induction with
  | base => simp
  | succ A h ih =>
    rw [sum_Ico_succ_top h,sum_Ico_succ_top h]
    obtain ⟨ho,he⟩ := trim_power_steps k A
    constructor <;> linarith only [ih.1,ih.2,ho,he]

theorem trim_three_five (m : ℕ) :
    trimOdd 1 m = 6*x2HalfSum (m+1)+1 ∧
    trimOdd 2 m = 20*x2HalfSum (m+1)^2+10*x2HalfSum (m+1)+1 := by
  simp only [trimOdd,trimRec]
  constructor <;> ring

/-- Eliminate the first moment using the cubic layer. -/
theorem trim_sixty (h : B ≤ A) :
    3*A^5+5*B^3+2*A =
      60*(∑ m ∈ Ico B A, x2HalfSum (m+1)^2)+3*B^5+5*A^3+2*B := by
  have he (m : ℕ) (_ : m ∈ Ico B A) :
      3*trimOdd 2 m+2 = 60*x2HalfSum (m+1)^2+5*trimOdd 1 m := by
    rw [(trim_three_five m).1,(trim_three_five m).2]
    ring
  have hs := sum_congr rfl he
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,sum_const,
      nsmul_eq_mul,Nat.card_Ico] at hs
  have hc := (trim_power_layers 1 h).1
  have hf := (trim_power_layers 2 h).1
  norm_num at hc hf
  linarith only [hs,hc,hf,Nat.sub_add_cancel h]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
