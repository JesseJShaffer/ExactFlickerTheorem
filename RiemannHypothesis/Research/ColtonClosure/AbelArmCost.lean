module

public import RiemannHypothesis.Research.ColtonClosure.AbelArmMass

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoard
@[expose] public section
noncomputable section
open Finset Real Chebyshev LimitsAndBounds.GPFownershipRules

def armCount (s : Band) (e : Entry) := 1470000*armJ s e / armL s e + 1

def armCost (s : Band) (e : Entry) :=
  let a := armCount s e
  a*(a+1)*s.h*1000000/(2*s.a)+1

theorem triangular_prime_count (j : ℕ) :
    2*(∑ p ∈ j.primesLE, p.primeCounting) = j.primeCounting*(j.primeCounting+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.primesLE_card_eq_primeCounting (j+1),Nat.primesLE_succ]
    split
    · have ne : j+1 ∉ j.primesLE := by simp [Nat.mem_primesLE]
      have e : (j+1).primeCounting = j.primeCounting+1 := by
        rw [← Nat.primesLE_card_eq_primeCounting (j+1),Nat.primesLE_succ,
            ite_eq_left (by assumption),card_insert_of_notMem ne,Nat.primesLE_card_eq_primeCounting]
      rw [sum_insert ne,e,card_insert_of_notMem ne,Nat.primesLE_card_eq_primeCounting]
      nlinarith
    · rwa [Nat.primesLE_card_eq_primeCounting]

theorem arm_count_bound {s : Band} {e : Entry} (he : GoodEntry 4 e)
    (onB : armOn s e = true) : (armJ s e).primeCounting ≤ armCount s e := by
  simp only [armOn,Bool.and_eq_true,bleV] at onB
  have p : 0 < armL s e := lt_of_le_of_lt (Nat.zero_le e.w) onB.1.1.2
  have h : 17 ≤ armJ s e := le_trans (he.base rfl).1 (Nat.le_of_lt onB.1.2)
  have l := le_trans (mul_le_mul_of_nonneg_left (arm_logs s e).1
    (Nat.cast_nonneg (α := ℝ) (armJ s e).primeCounting)) (prime_counting_upper _ h)
  unfold gridScale at l
  apply Nat.cast_le (α := ℝ) |>.mp
  refine le_trans ?_ (round_up p)
  rw [le_div_iff₀ (by exact_mod_cast p : 0 < (armL s e:ℝ))]
  push_cast
  linarith

theorem arm_cost_bound {s : Band} {n : ℕ} {e : Entry} (o : OnBand s n)
    (he : GoodEntry 4 e) (onB : armOn s e = true) :
    (∑ p ∈ armPrimes s e, pay n (gpfOf (e.d*p)).primeCounting) ≤ scaled (armCost s e) := by
  have t : (∑ p ∈ armPrimes s e, pay n (gpfOf (e.d*p)).primeCounting) ≤
      pay n (∑ p ∈ (armJ s e).primesLE,p.primeCounting) := by
    rw [pay_sum]
    apply le_trans (b := ∑ p ∈ armPrimes s e, pay n p.primeCounting)
    · apply le_of_eq
      exact sum_congr rfl fun p hp => by rw [(fresh_read he.size (arm_fresh he hp).2.1).1]
    · exact sum_le_sum_of_subset_of_nonneg (by
        rw [armPrimes,ite_eq_left onB]; exact sdiff_subset) (fun p _ _ => pay_pos o _)
  have v := arm_count_bound he onB
  have u := (triangular_prime_count (armJ s e)).le.trans (Nat.mul_le_mul v (Nat.add_le_add_right v 1))
  have x : ((∑ p ∈ (armJ s e).primesLE,p.primeCounting:ℕ):ℝ) ≤
      (armCount s e:ℝ)*(armCount s e+1)/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm _ 2]
    exact_mod_cast u
  refine t.trans ((mul_le_mul x o.loss (div_nonneg o.lp.le o.np.le) (by positivity)).trans ?_)
  unfold armCost scaled
  dsimp only
  have a := o.pos
  refine le_trans ?_ (div_le_div_of_nonneg_right (round_up (by
    exact_mod_cast (show 0 < (2:ℝ)*s.a by positivity))) (by norm_num))
  unfold gridScale
  push_cast
  apply le_of_eq
  field_simp
  ring

end
end
end ExactFlickerTheorem.Research.PegBoard
