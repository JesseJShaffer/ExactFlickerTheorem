module

public import RiemannHypothesis.Research.ColtonClosure.AbelArmCost

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoard
@[expose] public section
noncomputable section
open Finset Real Chebyshev LimitsAndBounds.GPFownershipRules

def armGross (s : Band) (e : Entry) :=
  if s.b.beq 0 then 957000*armMass s e/e.d else
    957000*armMass s e*s.u/((s.u-10800000)*e.d)

def armPaid (s : Band) (e : Entry) :=
  if armOn s e then armGross s e - armCost s e else 0

def armFactor (s : Band) : ℝ :=
  if s.b = 0 then 0.957 else 0.957*(gridScale s.u/(gridScale s.u-10.8))

theorem room_arm {s : Band} {n : ℕ} (o : OnBand s n) (hb : s.b ≠ 0) :
    10.8 < gridScale s.u := by
  have h := log65536.1.trans_le (log_le_log (by norm_num) (show (65536:ℝ) ≤ n by
    exact_mod_cast o.large))
  linarith [o.upper hb]

theorem arm_scale {s : Band} {n : ℕ} {e : Entry} (o : OnBand s n)
    (he : GoodEntry 4 e) :
    scaled (armGross s e) ≤ armFactor s / e.d * gridScale (armMass s e) := by
  have hd : 0 < (e.d:ℝ) := by exact_mod_cast (show 0 < e.d by linarith [he.size])
  unfold armGross armFactor
  simp only [Nat.beq_eq]
  split
  · refine le_trans (scaled_div _ _) ?_
    unfold gridScale
    push_cast; apply le_of_eq; field_simp
    ring
  · rename_i hb
    have u := room_arm o hb
    unfold gridScale at u
    have h : (10800000:ℝ) < s.u := by linarith
    have d : 10800000 ≤ s.u := by exact_mod_cast h.le
    have t := sub_pos.mpr h
    have t' := sub_pos.mpr u
    refine le_trans (scaled_div _ _) ?_
    unfold gridScale
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub d]
    push_cast
    rw [show (s.u:ℝ)/1000000 - 10.8 = (s.u-10800000 : ℝ) / 1000000 by ring]
    apply le_of_eq
    field_simp
    ring

theorem per_arm_bound {s : Band} {n : ℕ} {e : Entry} (o : OnBand s n)
    (he : GoodEntry 4 e) {p : ℕ} (hp : p ∈ armPrimes s e) :
    armFactor s / e.d * (1/(p:ℝ)) ≤ pay n (n/(e.d*p)).primeCounting := by
  have lg := (arm_fresh he hp).2.2
  have hd : (50000:ℝ) < (↑(e.d*p:ℕ):ℝ) := by exact_mod_cast lg
  have g : 10.8 ≤ log (↑(e.d*p:ℕ):ℝ) := by
    have t : logRead 50000 7992 10819591 10820961 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
    have u := (logRead_sound t).1
    unfold gridScale at u
    push_cast at u
    linarith [log_le_log (by norm_num) hd.le]
  have ha : 17*(e.d*p) ≤ n := by
    unfold armPrimes at hp
    split at hp
    · rename_i h
      simp only [armOn,Bool.and_eq_true,bleV] at h
      rw [mem_sdiff,Nat.mem_primesLE] at hp
      nlinarith [o.left,h.2,Nat.mul_le_mul_left e.d hp.1.1]
    · simp at hp
  have t : 17 ≤ (n:ℝ)/↑(e.d*p:ℕ) :=
    (le_div_iff₀ (by linarith : 0 < (↑(e.d*p:ℕ):ℝ))).mpr (by exact_mod_cast ha)
  rw [show armFactor s / e.d * (1/(p:ℝ)) = armFactor s / ↑(e.d*p:ℕ) by
    rw [Nat.cast_mul]; ring]
  unfold armFactor
  split
  · exact endless_floor o (by linarith) t
  · rename_i ne
    have h := prime_counting_lower _ t
    have hy := log_pos (show 1 < (n:ℝ)/↑(e.d*p:ℕ) by linarith)
    have l : PrimeLower ((n:ℝ)/↑(e.d*p:ℕ)) 0 := by
      unfold PrimeLower
      nlinarith [mul_le_mul_of_nonneg_right h hy.le]
    simpa only [zero_div,add_zero] using
      (column_floor o (by linarith) t l le_rfl (by norm_num) g ne).2

theorem arm_paid {s : Band} {n : ℕ} {e : Entry} (o : OnBand s n)
    (he : GoodEntry 4 e) :
    scaled (armPaid s e) ≤ pay n (∑ p ∈ armPrimes s e, (ends n (e.d*p)).card) := by
  unfold armPaid
  split
  · rename_i onB
    have p : 0 ≤ armFactor s := by
      unfold armFactor
      split
      · norm_num
      · rename_i ne
        have a := room_arm o ne
        exact mul_nonneg (by norm_num) (div_nonneg (by linarith) (by linarith))
    refine clipped_floor (pay_pos o _) ?_
    apply le_trans (arm_scale o he)
    apply le_trans (mul_le_mul_of_nonneg_left (arm_mass_floor he onB)
        (div_nonneg p (Nat.cast_nonneg e.d)))
    rw [mul_sum,pay_sum]
    apply le_trans _ (add_le_add_right (arm_cost_bound o he onB) _)
    rw [← sum_add_distrib]
    exact sum_le_sum fun q hq =>
      (per_arm_bound o he hq).trans (pay_ends (g := gpfOf (e.d*q)) o le_rfl)
  · simpa [scaled] using pay_pos o (∑ p ∈ armPrimes s e, (ends n (e.d*p)).card)

end
end
end ExactFlickerTheorem.Research.PegBoard
