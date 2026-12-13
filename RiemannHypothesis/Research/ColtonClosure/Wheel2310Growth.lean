module

public import RiemannHypothesis.Research.ColtonClosure.Wheel2310Cuts

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoard
@[expose] public section
noncomputable section
open Finset Real Chebyshev LimitsAndBounds.GPFownershipRules

def rate14 : ℝ :=
  (792*log 2 + 318*log 3 + 385*log 5 + 175*log 7 + 220*log 11)/2310

def rateWitness : ℕ :=
  (((2^99)^8 * (3^159)^2 * (5^77)^5 * 7^175 * 11^220)^8)

theorem bit_bracket {n l u : ℕ} (h : (1 <<< l : ℕ).ble n = true ∧ n.ble (1 <<< u) = true) :
    (l:ℝ) * log 2 ≤ log n ∧ log n ≤ u * log 2 := by
  rw [Nat.ble_eq,Nat.ble_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul] at h
  have hl : (2:ℝ)^l ≤ n := by exact_mod_cast h.1
  have hu : (n:ℝ) ≤ 2^u := by exact_mod_cast h.2
  have hp := lt_of_lt_of_le (by positivity) hl
  have a := log_le_log (by positivity) hl
  have b := log_le_log hp hu
  rw [log_pow] at a b
  exact ⟨a,b⟩

theorem rate14_bounds : 1.03289 ≤ rate14 ∧ rate14 ≤ 1.03294 := by
  have e : (1 <<< 27538 : ℕ).ble rateWitness = true ∧
      rateWitness.ble (1 <<< 27539) = true := by constructor <;> run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
  obtain ⟨a,b⟩ := bit_bracket e
  have eq : log (rateWitness:ℝ) = 18480 * rate14 := by
    unfold rateWitness rate14
    simp (disch := positivity) only [Nat.cast_mul,Nat.cast_pow,log_pow,log_mul]
    push_cast
    ring
  rw [eq] at a b
  push_cast at a b
  constructor <;> linarith [log_two_lt_d9,log_two_gt_d9]

def approxSheet (n : ℕ) (ds : List ℕ) := (ds.map (expected n)).sum

theorem logSheet_error {n : ℕ} (hn : 1 ≤ n) (ds : List ℕ) (hd : ∀ d ∈ ds, 1 ≤ d) :
    |logSheet n ds - approxSheet n ds| ≤ ds.length*(log n + 1) := by
  induction ds with
  | nil => simp [logSheet,approxSheet]
  | cons d ds ih =>
    have ht := ih (fun d' hd' => hd d' (by simp [hd']))
    have hu := fact_error hn d (hd d (by simp))
    change |(fact n d + logSheet n ds) - (expected n d + approxSheet n ds)| ≤ _
    rw [List.length_cons, Nat.cast_add,Nat.cast_one]
    rw [abs_le] at ht hu ⊢
    constructor <;> linarith

theorem rate14_exact (n : ℕ) :
    approxSheet n pos14 - approxSheet n neg14 = rate14*n := by
  simp only [approxSheet,pos14,neg14,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    expected,rate14]
  push_cast
  have h (a b c : ℕ) (e : a*b=c) (ha : 0<a) (hb : 0<b) :
      log (c:ℝ) = log a + log b := by rw [← e,Nat.cast_mul,log_mul (by positivity) (by positivity)]
  have h6 := h 2 3 6 rfl (by norm_num) (by norm_num)
  have h14 := h 2 7 14 rfl (by norm_num) (by norm_num)
  have h15 := h 3 5 15 rfl (by norm_num) (by norm_num)
  have h21 := h 3 7 21 rfl (by norm_num) (by norm_num)
  have h30 := h 2 15 30 rfl (by norm_num) (by norm_num)
  have h42 := h 2 21 42 rfl (by norm_num) (by norm_num)
  have h231 := h 11 21 231 rfl (by norm_num) (by norm_num)
  push_cast at h6 h14 h15 h21 h30 h42 h231
  rw [log_one,h30,h42,h231,h6,h14,h15,h21]
  ring

theorem wheel2310_balance {n : ℕ} (hn : 1 ≤ n) :
    1.03289*n - 14*(log n+1) ≤ balance14 n ∧
    balance14 n ≤ 1.03294*n + 14*(log n+1) := by
  have pos (l : List ℕ) (h : l.all (Nat.ble 1) = true) : ∀ d ∈ l, 1 ≤ d :=
    fun d hd => Nat.ble_eq.mp (List.all_eq_true.mp h d hd)
  have a := abs_le.mp (logSheet_error hn pos14 (pos pos14 (by rfl)))
  have b := abs_le.mp (logSheet_error hn neg14 (pos neg14 (by rfl)))
  rw [show pos14.length = 5 by rfl] at a
  rw [show neg14.length = 9 by rfl] at b
  push_cast at a b
  unfold balance14
  have x := mul_le_mul_of_nonneg_right rate14_bounds.1 (Nat.cast_nonneg (α := ℝ) n)
  have y := mul_le_mul_of_nonneg_right rate14_bounds.2 (Nat.cast_nonneg (α := ℝ) n)
  constructor <;> linarith [rate14_exact n]

def debit14 : List ℕ → ℕ
  | [] => 0
  | d::ds => 1043500000/d + 1 + debit14 ds
def credit14 : List ℕ → ℕ
  | [] => 0
  | d::ds => 957000000/d + credit14 ds

def NatPsi (n : ℕ) := 0.957*n - 4 ≤ ψ (n:ℝ) ∧ ψ (n:ℝ) ≤ 1.0435*n

theorem axis14 (n : ℕ) (hn : 0 < n) (ih : ∀ m < n, NatPsi m) (d : ℕ) (hd : 2 ≤ d) :
    (↑(957000000/d:ℕ):ℝ)*n / 1000000000 - 5 ≤ axis n d ∧
    axis n d ≤ ((↑(1043500000/d:ℕ):ℝ)+1)*n / 1000000000 := by
  have h := ih (n/d) (Nat.div_lt_self hn hd)
  have pd : 0 < d := by linarith
  have dp : (0:ℝ) < d := by positivity
  have sub (m : ℕ) : (m:ℝ)/d < (↑(m/d:ℕ):ℝ)+1 := by
    rw [div_lt_iff₀ dp]; exact_mod_cast (Nat.div_lt_iff_lt_mul pd).mp (Nat.lt_succ_self _)
  have add (m : ℕ) : (↑(m/d:ℕ):ℝ) ≤ (m:ℝ)/d := Nat.cast_div_le
  have l := mul_le_mul_of_nonneg_right (add 957000000) (Nat.cast_nonneg (α := ℝ) n)
  have u := mul_le_mul_of_nonneg_right (sub 1043500000).le (Nat.cast_nonneg (α := ℝ) n)
  rw [div_mul_eq_mul_div, mul_div_assoc] at l u
  push_cast at l u
  unfold axis NatPsi at *
  constructor <;> linarith [add n,sub n]

theorem jumps14 (n : ℕ) (hn : 0 < n) (ih : ∀ m < n, NatPsi m)
    (ds : List ℕ) (hd : ds.all (Nat.ble 2) = true) :
    (credit14 ds:ℝ)*n / 1000000000 - 5*ds.length ≤ psiSheet n ds ∧
    psiSheet n ds ≤ (debit14 ds:ℝ)*n / 1000000000 := by
  induction ds with
  | nil => simp [credit14,debit14,psiSheet]
  | cons d ds h =>
    rw [List.all_cons,Bool.and_eq_true,Nat.ble_eq] at hd
    rw [credit14,debit14,List.length_cons,show psiSheet n (d::ds) = axis n d + psiSheet n ds by rfl]
    push_cast
    constructor <;> linarith [axis14 n hn ih d hd.1,h hd.2]

open FlickerWaveform.EuclideanAnchorBridge
open RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge

theorem jump_anchor (n d : ℕ) : axis n d = log (lcmAnchorNat (n/d) : ℝ) :=
  chebyshev_psi_eq_log_lcmAnchor _

end
end
end ExactFlickerTheorem.Research.PegBoard
