module

public import RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge
public import FlickerWaveform.EuclideanAnchorBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoard
@[expose] public section
noncomputable section
open Finset Real Chebyshev
open ArithmeticFunction hiding log
open RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge FlickerWaveform.EuclideanAnchorBridge

def crest (m : ℕ) : ℤ :=
  (m : ℤ) + ↑(m/6) + ↑(m/70) - ↑(m/2) - ↑(m/3) - ↑(m/5) - ↑(m/7) - ↑(m/210 : ℕ)

def cut (d t : ℕ) : ℤ := if d ≤ t then 1 else 0
def leftRun (t : ℕ) : ℤ :=
  cut 1 t - cut 10 t + cut 11 t - cut 15 t + cut 17 t - cut 21 t + cut 23 t - cut 28 t
def rightRun (t : ℕ) : ℤ :=
  cut 1 t + cut 13 t - cut 14 t - cut 15 t + cut 17 t + cut 19 t - cut 20 t + cut 73 t

def runTest (t : ℕ) : Bool :=
  ((leftRun t - crest t).toNat == 0) && ((crest t - rightRun t).toNat == 0) &&
  ((-crest t).toNat == 0) && ((crest t - 2).toNat == 0)

theorem run_split (t : ℕ) :
    (leftRun t ≤ crest t ∧ crest t ≤ rightRun t) ∧ 0 ≤ crest t ∧ crest t ≤ 2 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases h : t < 210
    · have ht : (List.range 14).all (fun a => (List.range 15).all (fun b => runTest (b+15*a))) = true := by rfl
      have hh := List.all_eq_true.mp (List.all_eq_true.mp ht (t/15)
        (List.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by norm_num)).mpr h))) (t%15)
          (List.mem_range.mpr (Nat.mod_lt t (by norm_num)))
      rw [Nat.mod_add_div] at hh
      simp only [runTest, Bool.and_eq_true, beq_iff_eq, Int.toNat_eq_zero, sub_nonpos,
        neg_nonpos] at hh
      exact ⟨hh.1.1, hh.1.2, hh.2⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    have hc : crest (210+k) = crest k := by
      have d (a b : ℕ) (h : a*b = 210) (ha : 0 < a) : (210+k)/a = k/a+b := by
        rw [add_comm, ← h, Nat.add_mul_div_left _ _ ha]
      unfold crest
      rw [d 6 35 rfl (by norm_num), d 70 3 rfl (by norm_num), d 2 105 rfl (by norm_num), d 3 70 rfl (by norm_num), d 5 42 rfl (by norm_num), d 7 30 rfl (by norm_num), d 210 1 rfl (by norm_num)]
      push_cast; ring
    rw [hc]
    have h0 := (ih k (by linarith)).2
    have h1 : leftRun (210+k) = 0 ∧ rightRun (210+k) = 2 := by
      unfold leftRun rightRun cut
      norm_num [show ∀ d : ℕ, d ≤ 73 → d ≤ 210+k from fun _ _ => by linarith]
    rw [h1.1,h1.2]; exact ⟨h0,h0⟩

def ledger (n : ℕ) (f : ℕ → ℝ) : ℝ := ∑ m ∈ Icc 1 n, Λ m * f (n/m)

theorem ledger_cut (n d : ℕ) (hd : 0 < d) :
    ledger n (fun t => (cut d t : ℝ)) = ψ (↑(n/d) : ℝ) := by
  rw [chebyshev_psi_eq_log_lcmAnchor, log_lcmAnchor_eq_sum_vonMangoldt]
  unfold ledger
  have H : (Icc 1 n).filter (fun m => d ≤ n/m) = Icc 1 (n/d) := by
    ext m; simp only [mem_filter, mem_Icc, Nat.le_div_iff_mul_le hd]
    constructor
    · rintro ⟨⟨a,_⟩,h⟩; exact ⟨a, mul_comm d m ▸ (Nat.le_div_iff_mul_le a).mp h⟩
    · rintro ⟨a,h⟩; rw [mul_comm] at h
      exact ⟨⟨a, by nlinarith⟩, (Nat.le_div_iff_mul_le a).mpr h⟩
  rw [← H, sum_filter]; simp [cut, mul_ite]

theorem ledger_fact (n d : ℕ) :
    ledger n (fun t => (↑(t/d : ℕ) : ℝ)) = log ((n/d).factorial : ℝ) := by
  have hsum (u : ℕ) : log (u.factorial : ℝ) = ∑ i ∈ Icc 1 u, log (i : ℝ) := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos u).ne'), ih,
        show Icc 1 (u+1) = insert (u+1) (Icc 1 u) from by
          ext x; simp only [mem_insert, mem_Icc]
          exact ⟨fun ⟨h1, h2⟩ => (Nat.eq_or_lt_of_le h2).elim Or.inl fun hlt => Or.inr ⟨h1, Nat.lt_succ_iff.mp hlt⟩,
            fun h => h.elim (fun he => ⟨by linarith, he.le⟩) fun ⟨h1, h2⟩ => ⟨h1, h2.trans (Nat.le_succ u)⟩⟩,
        sum_insert (by simp)]
  rw [hsum]
  have hdiv : ∀ j ∈ Icc 1 (n/d), log (j : ℝ) = ∑ m ∈ Icc 1 n, if m ∣ j then Λ m else 0 := by
    intro j hj
    obtain ⟨hp,hu⟩ := mem_Icc.mp hj
    rw [← vonMangoldt_sum, ← sum_filter]
    refine sum_congr (by ext m; simp only [Nat.mem_divisors, mem_filter, mem_Icc]; exact
      ⟨fun ⟨h,_⟩ => ⟨⟨Nat.pos_of_dvd_of_pos h hp,(Nat.le_of_dvd hp h).trans (hu.trans (Nat.div_le_self n d))⟩,h⟩,fun ⟨_,h⟩ => ⟨h,by linarith⟩⟩) fun _ _ => rfl
  rw [sum_congr rfl hdiv, sum_comm]
  refine sum_congr rfl fun m hm => ?_
  have h := (mem_Icc.mp hm).1
  have hc : ((Icc 1 (n/d)).filter (fun j => m ∣ j)).card = n/d/m := by
    rw [show n/d/m = (Icc 1 (n/d/m)).card by simp]
    exact card_bij (fun j _ => j/m)
      (fun j hj => mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp (mem_filter.mp hj).1).1 (mem_filter.mp hj).2) h, Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hj).1).2⟩)
      (fun a ha b hb hab => by rw [← Nat.mul_div_cancel' (mem_filter.mp ha).2, ← Nat.mul_div_cancel' (mem_filter.mp hb).2, hab])
      (fun t ht => ⟨m*t, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos h (mem_Icc.mp ht).1, mul_comm m t ▸ (Nat.le_div_iff_mul_le h).mp (mem_Icc.mp ht).2⟩,dvd_mul_right m t⟩, Nat.mul_div_right t h⟩)
  dsimp only
  rw [← sum_filter, sum_const, nsmul_eq_mul, hc, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm m d, mul_comm]

def fact (n d : ℕ) := log ((n/d).factorial : ℝ)
def balance (n : ℕ) := fact n 1 + fact n 6 + fact n 70 - fact n 2 - fact n 3 - fact n 5 - fact n 7 - fact n 210

theorem wheel210_identity (n : ℕ) : balance n = ledger n (fun t => (crest t : ℝ)) := by
  simp only [balance, fact, ← ledger_fact, ledger, crest, Int.cast_add, Int.cast_sub,
    Int.cast_natCast, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  simp only [Nat.div_one]

def axis (n d : ℕ) := ψ ((n/d : ℕ) : ℝ)
theorem split_mass (n : ℕ) :
    axis n 1 - axis n 10 + axis n 11 - axis n 15 + axis n 17 - axis n 21 + axis n 23 - axis n 28 ≤ balance n ∧
    balance n ≤ axis n 1 + axis n 13 - axis n 14 - axis n 15 + axis n 17 + axis n 19 - axis n 20 + axis n 73 := by
  have aux : ledger n (fun t => (leftRun t : ℝ)) ≤ balance n ∧ balance n ≤ ledger n (fun t => (rightRun t : ℝ)) := by
    rw [wheel210_identity]
    exact ⟨sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Int.cast_le.mpr (run_split (n/i)).1.1) vonMangoldt_nonneg,
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Int.cast_le.mpr (run_split (n/i)).1.2) vonMangoldt_nonneg⟩
  unfold axis
  simp (disch := norm_num) only [← ledger_cut, ledger]
  simpa only [ledger, leftRun, rightRun, Int.cast_add, Int.cast_sub, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib] using aux

theorem log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (log y - log x) ≤ y-x := by
  rw [← log_div hy.ne' hx.ne']
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rwa [mul_sub, mul_div_cancel₀ _ hx.ne', mul_one] at h

theorem factorial_edges (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ)*log n - n + 1 ≤ log (n.factorial : ℝ) ∧ log (n.factorial : ℝ) ≤ (n:ℝ)*log n - n + log n + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h : 0 < (k:ℝ) := by exact_mod_cast hk
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos k).ne')]
    push_cast
    constructor <;> linarith [log_tangent h (show (0:ℝ) < k+1 by positivity), log_tangent (show (0:ℝ) < k+1 by positivity) h]

def expected (n d : ℕ) := (n:ℝ) / d * (log n - log d - 1)

theorem fact_error {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (hd : 1 ≤ d) :
    |fact n d - expected n d| ≤ log n + 1 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have g : (1:ℝ) ≤ d := by exact_mod_cast hd
  let x := (n:ℝ)/d
  let m := n/d
  have hx : 0 < x := by unfold x; positivity
  have he : (m:ℝ) ≤ x := Nat.cast_div_le
  have hf : x < (m:ℝ)+1 := by
    unfold x; rw [div_lt_iff₀ (by positivity : (0:ℝ)<d)]
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self m)
  unfold fact expected
  rw [← log_div (by positivity : (n:ℝ) ≠ 0) (by positivity : (d:ℝ) ≠ 0), abs_le]
  have hl := log_nonneg h
  change -(log n+1) ≤ log (m.factorial : ℝ) - x * (log x - 1) ∧ log (m.factorial : ℝ) - x * (log x - 1) ≤ log n+1
  rcases Nat.eq_zero_or_pos m with hm | hm
  · simp only [hm, Nat.factorial_zero, Nat.cast_one, log_one, Nat.cast_zero, zero_add] at *
    have h0 := log_tangent hx zero_lt_one; rw [log_one] at h0
    constructor <;> nlinarith [log_nonpos hx.le hf.le]
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hy := log_le_log hx (show x ≤ n by exact div_le_self (by positivity) g)
  have hg := log_le_log (show (0:ℝ)<m by linarith) he
  constructor <;> nlinarith [factorial_edges m hm,log_nonneg hm',log_tangent (show (0:ℝ)<m by linarith) hx,
    log_tangent hx (show (0:ℝ)<m by linarith),mul_le_mul_of_nonneg_right hf.le (log_nonneg (hm'.trans he))]

def slope := (1/2+1/210-1/6-1/70 : ℝ)*log 2 + (1/3+1/210-1/6 : ℝ)*log 3 +
  (1/5+1/210-1/70 : ℝ)*log 5 + (1/7+1/210-1/70 : ℝ)*log 7

theorem slope_bounds : 0.9787954 < slope ∧ slope < 0.9787956 := by
  have a : (0:ℝ) < 7^4 := by norm_num
  have b : (0:ℝ) < 2^5*3*5^2 := by norm_num
  have h := log_tangent a b
  have k := log_tangent b a
  rw [log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num), log_pow, log_pow, log_pow] at h k
  push_cast at h k
  unfold slope
  constructor <;> linarith [log_two_lt_d9, log_two_gt_d9, log_three_lt_d9, log_three_gt_d9, log_five_lt_d9, log_five_gt_d9]

theorem balance_bounds (n : ℕ) (hn : 1 ≤ n) :
    0.9787954*n - 8*(log n+1) ≤ balance n ∧ balance n ≤ 0.9787956*n + 8*(log n+1) := by
  have h : expected n 1 + expected n 6 + expected n 70 - expected n 2 - expected n 3 -
      expected n 5 - expected n 7 - expected n 210 = slope*n := by
    unfold expected slope; push_cast
    rw [log_one, show (210:ℝ) = 3*70 by norm_num, show (70:ℝ) = 2*5*7 by norm_num, show (6:ℝ) = 2*3 by norm_num]
    simp only [log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0)]
    rw [log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num), log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)]
    ring
  have f (d : ℕ) (hd : 1 ≤ d) := abs_le.mp (fact_error hn d hd)
  unfold balance
  constructor <;> linarith only [h,f 1 (by norm_num),f 6 (by norm_num),f 70 (by norm_num),f 2 (by norm_num),f 3 (by norm_num),f 5 (by norm_num),f 7 (by norm_num),f 210 (by norm_num),
    mul_le_mul_of_nonneg_right slope_bounds.1.le (Nat.cast_nonneg n), mul_le_mul_of_nonneg_right slope_bounds.2.le (Nat.cast_nonneg n)]

def err (k n : ℕ) : ℝ := 10^(k+1) * (log n + 1)
def drop (k : ℕ) : ℝ := 6 / 2^k

theorem wheel_iteration (k n : ℕ) :
    (0.941071-drop k)*n - err k n ≤ ψ n ∧ ψ n ≤ (1.062629+drop k)*n + err k n := by
  have nn (a : ℕ) : 0 ≤ log a := by
    rcases Nat.eq_zero_or_pos a with rfl|h
    · simp
    exact log_nonneg (by exact_mod_cast h)
  have hb (j a : ℕ) : 10*(log a + 1) ≤ err j a := by
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by simp)) (by linarith [nn a])
  induction k generalizing n with
  | zero =>
    have h := psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) n)
    rw [log_four_eq] at h
    unfold drop; constructor <;> nlinarith [psi_nonneg (n:ℝ), nn n,hb 0 n, log_two_lt_d9]
  | succ k ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp only [Nat.cast_zero, psi_zero, mul_zero, zero_add, zero_sub, err, log_zero]
      constructor <;> first | positivity | exact neg_nonpos.mpr (by positivity)
    have hh : 0 ≤ drop k := by unfold drop; positivity
    have hp (d : ℕ) (hd : 1 ≤ d) :
        (0.941071-drop k)*((n:ℝ)/d) - err k n - 1 ≤ axis n d ∧
          axis n d ≤ (1.062629+drop k)*((n:ℝ)/d) + err k n := by
      have h : err k (n/d) ≤ err k n := by
        unfold err; refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by positivity)
        rcases Nat.eq_zero_or_pos (n/d) with h|h
        · rw [h,Nat.cast_zero,log_zero]; exact nn n
        exact log_le_log (by positivity) (by exact_mod_cast Nat.div_le_self n d)
      have ha : ((n/d : ℕ) : ℝ) ≤ (n:ℝ)/d := Nat.cast_div_le
      have he : (n:ℝ)/d < ((n/d : ℕ) : ℝ)+1 := by
        rw [div_lt_iff₀ (by positivity : (0:ℝ)<d)]
        exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (n/d))
      generalize hx : (n:ℝ)/d = y at ha he ⊢
      unfold axis
      have hmul : drop k * ↑(n/d:ℕ) ≤ drop k * y := mul_le_mul_of_nonneg_left ha hh
      constructor <;> nlinarith only [h, (ih (n/d)).1, (ih (n/d)).2, ha, he, hmul]
    have hs := split_mass n
    rw [show axis n 1 = ψ (n:ℝ) by simp [axis]] at hs
    rw [show drop (k+1) = drop k/2 by unfold drop; rw [pow_succ]; ring,
      show err (k+1) n = 10*err k n by unfold err; rw [pow_succ _ (k+1)]; ring]
    have aux := mul_nonneg hh (Nat.cast_nonneg (α := ℝ) n)
    constructor
    · linarith only [aux, Nat.cast_nonneg (α := ℝ) n, hb k n, nn n, (balance_bounds n hn).1, hs.2,
        (hp 13 (by norm_num)).2, (hp 14 (by norm_num)).1, (hp 15 (by norm_num)).1, (hp 17 (by norm_num)).2, (hp 19 (by norm_num)).2, (hp 20 (by norm_num)).1, (hp 73 (by norm_num)).2]
    · linarith only [aux, Nat.cast_nonneg (α := ℝ) n, hb k n, nn n, (balance_bounds n hn).2, hs.1,
        (hp 10 (by norm_num)).2, (hp 11 (by norm_num)).1, (hp 15 (by norm_num)).2, (hp 17 (by norm_num)).1, (hp 21 (by norm_num)).2, (hp 23 (by norm_num)).1, (hp 28 (by norm_num)).2]

theorem wheel210_chebyshev_psi_bounds (n : ℕ) :
    0.94107*n - 10^24*(log n + 1) ≤ ψ n ∧ ψ n ≤ 1.06263*n + 10^24*(log n+1) := by
  have h := wheel_iteration 23 n
  unfold err drop at h; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]

theorem primeCounting_bounds (n : ℕ) (hn : 4 ≤ n) :
    log (lcmAnchorNat n : ℝ) / log n ≤ (n.primeCounting:ℝ) ∧
      (n.primeCounting:ℝ) ≤ log 4*n / log (√(n:ℝ)) + √(n:ℝ) := by
  have h : 1 < (n:ℝ) := by exact_mod_cast (by linarith : 1 < n)
  have hi := pi_le_log4_mul_div h
  rw [Nat.floor_natCast] at hi
  refine ⟨(div_le_iff₀ (log_pos h)).mpr ?_,hi⟩
  simpa only [chebyshev_psi_eq_log_lcmAnchor, lcmAnchor] using psi_le_primeCounting_mul_log n

def mass (n : ℕ) := ∑ p ∈ n.primesLE, 1 / (p:ℝ)

theorem abel_step (n : ℕ) : mass (n+1) - ((n+1).primeCounting : ℝ)/((n:ℝ)+1) =
    mass n - (n.primeCounting:ℝ)/((n:ℝ)+1) := by
  have he : n+1 ∉ n.primesLE := by simp [Nat.mem_primesLE]
  unfold mass
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_succ]
  split
  · rw [sum_insert he, card_insert_of_notMem he]; push_cast; ring
  · rfl

theorem elementary_mertens_recip_prime_sum_lower (n : ℕ) (hn : 4 ≤ n) :
    log (log n) / 4 - 2 ≤ ∑ p ∈ (range (n+1)).filter Nat.Prime, 1 / (p:ℝ) := by
  suffices log (log n)/4 - 2 ≤ mass n - (n.primeCounting:ℝ)/n from
    this.trans (sub_le_self _ (by positivity))
  induction n, hn using Nat.le_induction with
  | base =>
    have hc : (Nat.primeCounting 4:ℝ) ≤ 5 := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact_mod_cast (card_filter_le (range 5) Nat.Prime).trans (card_range 5).le
    have h : 0 ≤ mass 4 := sum_nonneg fun _ _ => by positivity
    push_cast
    linarith [log_le_sub_one_of_pos (log_pos (by norm_num : (1:ℝ) < 4)), log_four_eq, log_two_lt_d9]
  | succ m hm ih =>
    have h : 4 ≤ (m:ℝ) := by exact_mod_cast hm
    have hp := log_pos (show 1 < (m:ℝ) by linarith)
    have hj := log_pos (show 1 < (m:ℝ)+1 by linarith)
    have hi := (div_le_iff₀ hp).mp (pi_ge_of_four_le hm)
    have h₁ := log_tangent (show (0:ℝ)<m by linarith) (show (0:ℝ)<m+1 by linarith)
    have h₂ := log_tangent hp hj
    have step : (log (log ((m:ℝ)+1))-log (log m))/4 ≤
        (m.primeCounting:ℝ)/m - (m.primeCounting:ℝ)/((m:ℝ)+1) := by
      rw [div_sub_div _ _ (by positivity : (m:ℝ) ≠ 0) (by positivity)]
      apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
      apply le_of_mul_le_mul_left _ hp
      have hh : (m:ℝ)*log m * (log (log ((m:ℝ)+1))-log (log m)) ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (m:ℝ)+1 by positivity),log_two_gt_d9,
        mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg m)]
    push_cast; rw [abel_step]; linarith

end
end
end ExactFlickerTheorem.Research.PegBoard
