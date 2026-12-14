module

public import RiemannHypothesis.Research.PegBoard.Wheel210ChebyshevAndPartialSum
public import Topologies.EuclideanFractionSignatures

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoard
@[expose] public section
noncomputable section
open Finset Real Chebyshev Topologies.EuclideanFractionSignatures
open ArithmeticFunction hiding log

def weighted (n : ℕ) := ∑ p ∈ n.primesLE, log p / p
def wheelProd (n : ℕ) := ∏ p ∈ n.primesLE, (1 - 1/(p:ℝ))

theorem log_factor_lower {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    -x - x^2 ≤ log (1-x) := by
  let f (t : ℝ) := log (1-t) + t + t^2
  let g (t : ℝ) := t*(1-2*t)/(1-t)
  have hf (t : ℝ) (ht : t ∈ Set.Icc 0 x) : HasDerivAt f (g t) t := by
    have ht' : 0 < 1-t := by linarith [ht.2]
    have hi := hasDerivAt_id' t
    convert (((hi.const_sub 1).log ht'.ne').add hi).add (hi.pow 2) using 1
    unfold g; norm_num; field_simp; ring
  have h : MonotoneOn f (Set.Icc 0 x) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    obtain ⟨htl,htu⟩ := Set.mem_Icc.mp (interior_subset ht)
    exact div_nonneg (mul_nonneg htl (by linarith)) (by linarith)
  have hh := h ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx
  simp [f] at hh; linarith

theorem weighted_charge (n : ℕ) :
    (n:ℝ)*weighted n ≤ log (n.factorial:ℝ) + θ n := by
  have h := ledger_fact n 1
  simp only [Nat.div_one, ledger] at h
  rw [← h, theta_eq_sum_primesLE_log, weighted, mul_sum]
  have hs : n.primesLE ⊆ Icc 1 n := fun p hp =>
    mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos, (Nat.mem_primesLE.mp hp).1⟩
  refine le_trans ?_ (add_le_add_left (sum_le_sum_of_subset_of_nonneg hs
    (f := fun m => Λ m * (↑(n/m : ℕ):ℝ)) (fun _ _ _ =>
      mul_nonneg vonMangoldt_nonneg (by positivity))) _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have pp := (Nat.mem_primesLE.mp hp).2
  have pp' : 1 < (p:ℝ) := by exact_mod_cast pp.one_lt
  rw [vonMangoldt_apply_prime pp, ← mul_div_assoc, mul_comm, mul_div_assoc]
  have ht : (n:ℝ)/p ≤ (↑(n/p : ℕ):ℝ)+1 := by
    apply le_of_lt; rw [div_lt_iff₀ (by linarith : (0:ℝ)<p)]
    exact_mod_cast (Nat.div_lt_iff_lt_mul pp.pos).mp (Nat.lt_succ_self (n/p))
  linarith [mul_le_mul_of_nonneg_left ht (log_pos pp').le]

theorem weighted_le (n : ℕ) (hn : 64 ≤ n) : weighted n ≤ log n + 1/2 := by
  have h : 64 ≤ (n:ℝ) := by exact_mod_cast hn
  have hb := theta_le_log4_mul_x (Nat.cast_nonneg n)
  rw [log_four_eq] at hb
  have ht := log_tangent (show (0:ℝ)<2^6 by norm_num) (show (0:ℝ)<n by linarith)
  rw [log_pow] at ht; push_cast at ht
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<n by linarith)
  nlinarith [log_two_lt_d9, weighted_charge n,(factorial_edges n (by linarith)).2]

theorem factor_pos {p : ℕ} (hp : p.Prime) : (0:ℝ) < 1 - 1/(p:ℝ) :=
  by
    have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
    rw [sub_pos, div_lt_iff₀ (by linarith : (0:ℝ)<p), one_mul]; exact h

theorem wheelProd_pos (n : ℕ) : 0 < wheelProd n :=
  prod_pos fun _ hp => factor_pos (Nat.mem_primesLE.mp hp).2

theorem wheelProd_anti : Antitone wheelProd :=
  fun _ _ h => prod_le_prod_of_subset_of_le_one₀ (Nat.primesLE_mono h)
    (fun _ hp => (factor_pos (Nat.mem_primesLE.mp hp).2).le)
    (fun _ _ _ => sub_le_self _ (by positivity))

def depth (p : ℕ) : ℕ := if p < 4 then 1 else if p < 8 then 2 else
  if p < 16 then 3 else if p < 32 then 4 else 5

def lowerWeight (p : ℕ) : ℝ :=
  ((depth p:ℝ)*0.693+1 - ((radixAnchor 2 (by norm_num)).prod (depth p) : ℝ)/p)/p

theorem lowerWeight_le {p : ℕ} (hp : p.Prime) : lowerWeight p ≤ log p / p := by
  have h : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  unfold lowerWeight; rw [radixAnchor_prod]; push_cast
  apply div_le_div_of_nonneg_right _ h.le
  have ht := log_tangent h (show (0:ℝ)<2^(depth p) by positivity)
  rw [log_pow] at ht
  have hl : (depth p:ℝ) * 0.693 ≤ depth p * log 2 :=
    mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9]) (by positivity)
  field_simp; nlinarith [mul_le_mul_of_nonneg_left hl h.le]

theorem prime_list (n : ℕ) :
    n.primesLE = ((List.range (n+1)).filter fun p => Nat.Prime p).toFinset := by
  ext; simp [Nat.mem_primesLE]

theorem prime_table : Nat.primesLE 64 = {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61} := by
  rw [prime_list]; rfl

theorem product_anchor : 0.13 ≤ wheelProd 64 := by
  rw [wheelProd,prime_table]; norm_num

theorem sum_anchor : 2.88 ≤ weighted 64 := by
  refine le_trans ?_ (sum_le_sum (s := Nat.primesLE 64) (fun p hp =>
    lowerWeight_le (Nat.mem_primesLE.mp hp).2))
  rw [prime_table]
  norm_num [lowerWeight,radixAnchor_prod,depth]

theorem product_small {n : ℕ} (hl : 3 ≤ n) (hu : n ≤ 64) :
    1 ≤ 3*log n * wheelProd n := by
  have h (a b : ℕ) (la : a ≤ n) (ub : n ≤ b) (ha : 1 < (a:ℝ)) (t : ℝ)
      (hb : t ≤ wheelProd b) (ht : 1 ≤ 3*log a*t) : 1 ≤ 3*log n * wheelProd n := by
    have l := log_le_log (show (0:ℝ)<a by linarith) (show (a:ℝ) ≤ n by exact_mod_cast la)
    have ht' := log_pos ha
    exact ht.trans ((mul_le_mul_of_nonneg_left (hb.trans (wheelProd_anti ub))
      (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith) (wheelProd_pos n).le))
  by_cases hs : n ≤ 4
  · refine h 3 4 hl hs (by norm_num) (1/3) ?_ ?_
    · rw [wheelProd, prime_list, show ((List.range (4+1)).filter fun p => Nat.Prime p).toFinset =
        {2,3} by rfl]; norm_num
    · push_cast; linarith [log_three_gt_d9]
  by_cases hm : n ≤ 10
  · refine h 5 10 (by linarith) hm (by norm_num) 0.22 ?_ ?_
    · rw [wheelProd, prime_list, show ((List.range (10+1)).filter fun p => Nat.Prime p).toFinset =
        {2,3,5,7} by rfl]; norm_num
    · push_cast; linarith [log_five_gt_d9]
  by_cases hb : n ≤ 32
  · refine h 10 32 (by linarith) hb (by norm_num) 0.15 ?_ ?_
    · rw [wheelProd, prime_list, show ((List.range (32+1)).filter fun p => Nat.Prime p).toFinset =
        {2,3,5,7,11,13,17,19,23,29,31} by rfl]; norm_num
    · push_cast; rw [show (10:ℝ)=2*5 by norm_num, log_mul (by norm_num) (by norm_num)]
      linarith [log_two_gt_d9, log_five_gt_d9]
  refine h 32 64 (by linarith) hu (by norm_num) _ product_anchor ?_
  push_cast; rw [show (32:ℝ)=2^5 by norm_num, log_pow]; push_cast; linarith [log_two_gt_d9]

def abelBound (n : ℕ) : ℝ :=
  log 3 + log (log n) + log (wheelProd 64) - (mass n - mass 64) + (weighted n - 1/2)/log n - 1 - 1/64

theorem abel_start : 0 ≤ abelBound 64 := by
  have hl : log 64 = 6*log 2 := by rw [show (64:ℝ) = 2^6 by norm_num, log_pow]; norm_num
  have hp := log_pos (by norm_num : (1:ℝ)<64)
  have ht : (8:ℝ)/5 ≤ 3*log 64*wheelProd 64 := by
    nlinarith [log_two_gt_d9,product_anchor]
  have hm := log_le_log (by norm_num) ht
  rw [log_mul (by positivity) (wheelProd_pos 64).ne', log_mul (by norm_num) hp.ne',
    log_div (by norm_num) (by norm_num),show (8:ℝ)=2^3 by norm_num,log_pow] at hm
  push_cast at hm
  have ht' : 0.56 ≤ (weighted 64-1/2)/log 64 := by
    rw [le_div_iff₀ hp]; linarith [log_two_lt_d9,sum_anchor]
  unfold abelBound; push_cast; linarith [log_two_gt_d9,log_five_lt_d9]

theorem abel_between {a b c : ℝ} (h : 0 < a) (hb : a ≤ b) (hc : c ≤ a) :
    log a + c/a ≤ log b + c/b := by
  have h' := h.trans_le hb
  have ht := log_tangent h' h
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left ht h.le, mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hb)]

theorem abel_rise (n : ℕ) (hn : 64 ≤ n) : abelBound n ≤ abelBound (n+1) := by
  have h : 64 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := by linarith
  have hp := log_pos (show 1 < (n:ℝ) by linarith)
  have hj := log_pos (show 1 < (n:ℝ)+1 by linarith)
  have hb := abel_between hp (log_le_log hn' (show (n:ℝ) ≤ n+1 by linarith))
    (show weighted n - 1/2 ≤ log n by linarith [weighted_le n hn])
  have he : n+1 ∉ n.primesLE := by simp [Nat.mem_primesLE]
  unfold abelBound mass weighted
  unfold weighted at hb
  rw [Nat.primesLE_succ n]
  split
  next pp =>
    rw [sum_insert he,sum_insert he]
    push_cast
    rw [add_sub_assoc (log ((n:ℝ)+1)/((n:ℝ)+1)), add_div (log ((n:ℝ)+1)/((n:ℝ)+1)),
        div_right_comm (log ((n:ℝ)+1)),div_self hj.ne']
    linarith
  · push_cast; linarith

theorem abel_reciprocal_tail (n : ℕ) (h : 64 ≤ n) :
    mass n - mass 64 + 1/64 ≤ log 3 + log (log n) + log (wheelProd 64) := by
  have hi : 0 ≤ abelBound n := by
    induction n, h using Nat.le_induction with
    | base => exact abel_start
    | succ m hm ih => exact ih.trans (abel_rise m hm)
  have hp := log_pos (show 1 < (n:ℝ) by exact_mod_cast (by linarith : 1 < n))
  have hw : (weighted n - 1/2)/log n ≤ 1 := by
    rw [div_le_iff₀ hp]; linarith [weighted_le n h]
  unfold abelBound at hi; linarith

theorem log_product_tail (n : ℕ) (h : 64 ≤ n) :
    log (wheelProd 64) - (mass n - mass 64) - (1/64 - 1/n) ≤ log (wheelProd n) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (by linarith : 0 < n)
    have he : n+1 ∉ n.primesLE := by simp [Nat.mem_primesLE]
    have hpw := wheelProd_pos n
    unfold wheelProd mass at *
    rw [Nat.primesLE_succ n]
    split
    next pp =>
      rw [prod_insert he,sum_insert he, log_mul (factor_pos pp).ne' hpw.ne']
      push_cast
      have h₂ := log_factor_lower (x := 1/((n:ℝ)+1)) (by positivity)
        (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [show 64 ≤ (n:ℝ) by exact_mod_cast hn])
      have h₃ : 1/((n:ℝ)+1) + (1/((n:ℝ)+1))^2 ≤ 1/n := by field_simp; nlinarith
      linarith
    · push_cast
      linarith [one_div_le_one_div_of_le hn' (show (n:ℝ) ≤ n+1 by linarith)]

theorem erdos_1141_mertens_third (n : ℕ) (hn : 3 ≤ n) :
    1 / (3 * Real.log n) ≤ ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
  have hp := log_pos (show 1 < (n:ℝ) by exact_mod_cast (by linarith : 1 < n))
  rw [div_le_iff₀ (by positivity : 0 < 3 * log n), mul_comm]
  rcases le_total n 64 with h|h
  · exact product_small hn h
  have hi := abel_reciprocal_tail n h
  have hk := log_product_tail n h
  have ha := wheelProd_pos n
  have ht := log_le_sub_one_of_pos (show 0 < 3*log n*wheelProd n by positivity)
  rw [log_mul (by positivity) ha.ne', log_mul (by norm_num) hp.ne'] at ht
  change 1 ≤ 3 * log n * wheelProd n
  linarith [show 0 ≤ 1/(n:ℝ) by positivity]

theorem elementary_recip_prime_sum_upper (n : ℕ) (hn : 3 ≤ n) :
    mass n ≤ log 3 + log (log n) := by
  have hp := log_pos (show 1 < (n:ℝ) by exact_mod_cast (by linarith : 1 < n))
  have hl := log_le_log (by positivity) (erdos_1141_mertens_third n hn)
  change log _ ≤ log (wheelProd n) at hl
  rw [log_div one_ne_zero (by positivity), log_one, log_mul (by norm_num) hp.ne',
    wheelProd, log_prod (fun p h => (factor_pos (Nat.mem_primesLE.mp h).2).ne')] at hl
  have hs : ∑ p ∈ n.primesLE, log (1 - 1/(p:ℝ)) ≤ -mass n := by
    rw [mass, ← sum_neg_distrib]
    exact sum_le_sum fun p h => by
      linarith [log_le_sub_one_of_pos (factor_pos (Nat.mem_primesLE.mp h).2)]
  linarith

end
end
end ExactFlickerTheorem.Research.PegBoard
