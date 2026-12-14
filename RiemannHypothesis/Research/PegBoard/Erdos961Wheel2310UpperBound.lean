module

public import Goldbach.Research.PegBoard.Erdos961SylvesterSchurKorial
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import LegendreClosure.KorialFTDMFilterBank
public import RiemannHypothesis.Research.ColtonClosure.Wheel2310ChebyshevEnvelope
public import RiemannHypothesis.Research.ColtonClosure.WheelPrimeCounting

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoardErdos939And961
@[expose] public section
open Finset
open Real Chebyshev Filter PegBoard LegendreClosure.KorialFTDMFilterBank

variable {k m n a : ℕ}

theorem wheel_ratio_strict {x : ℝ} (hx : 312500 < x) : ψ x < ψ (1.0904*x) := by
  linarith [(wheel2310_chebyshev_psi_certified x (by linarith)).2,
    (wheel2310_chebyshev_psi_certified (1.0904*x) (by linarith)).1]

theorem log_range (hk : 10^100 ≤ k) :
    100 ≤ log (k:ℝ) ∧ (log (k:ℝ))^28 ≤ k := by
  have h : (10:ℝ)^100 ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := lt_of_lt_of_le (by norm_num) h
  have l := log_le_log (by norm_num) (show (2:ℝ)^200 ≤ k from le_trans (by norm_num) h)
  rw [log_pow] at l
  have hl : 100 ≤ log (k:ℝ) := by push_cast at l; linarith [log_two_gt_d9]
  refine ⟨hl,le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hp.le ?_⟩
  have u := log_le_rpow_div hp.le (show (0:ℝ) < 1/56 by norm_num)
  calc
    (log (k:ℝ)^28)^2 = log (k:ℝ)^56 := by rw [← pow_mul]
    _ ≤ (56*(k:ℝ)^(1/56:ℝ))^56 := pow_le_pow_left₀ (by linarith) (by linarith) _
    _ = 56^56 * k := by
      rw [mul_pow,← rpow_mul_natCast hp.le,show (1/56:ℝ)*(↑(56:ℕ)) = 1 by norm_num,rpow_one]
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) h) hp.le

noncomputable def trialWidth (k : ℕ) := ⌊2.99*(k:ℝ)/log k⌋₊ + 1

theorem trial_size (hk : 10^100 ≤ k) :
    2.99*(k:ℝ) < (trialWidth k:ℝ)*log k ∧
    (trialWidth k:ℝ) < 3*k/log k ∧ trialWidth k ≤ k := by
  obtain ⟨hl,hp⟩ := log_range hk
  have l : 0 < log (k:ℝ) := by linarith
  have long : 100*log (k:ℝ) < k := by
    have e := pow_le_pow_right₀ (show (1:ℝ) ≤ log k by linarith) (show 3 ≤ 28 by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right
      (show (101:ℝ) ≤ (log k)^2 by nlinarith) l.le]
  have up : (trialWidth k:ℝ) < 3*k/log k := by
    unfold trialWidth
    push_cast
    have h' := (le_div_iff₀ l).mp (Nat.floor_le (show 0 ≤ 2.99*(k:ℝ)/log k by positivity))
    exact (lt_div_iff₀ l).mpr (by linarith)
  refine ⟨?_,up,?_⟩
  · unfold trialWidth; push_cast
    exact (div_lt_iff₀ l).mp (Nat.lt_floor_add_one _)
  · have x : (trialWidth k:ℝ) ≤ k := up.le.trans ((div_le_iff₀ l).mpr
      (by nlinarith [Nat.cast_nonneg (α := ℝ) k]))
    exact_mod_cast x

theorem korial_log_lower (hm : k+1 ≤ m) (ha : a ≤ k) :
    (a:ℝ)*(log m - log k) ≤ log ((m+a-1).choose a : ℝ) := by
  by_cases h : k = 0
  · have ha0 : a = 0 := by linarith
    simp [ha0]
  have lo : m^a ≤ korial m a := by
    simpa [korial] using prod_le_prod (s := range a) (f := fun _ => m)
      (g := fun i => m+i) fun i _ => Nat.le_add_right m i
  rw [korial_choose (by linarith)] at lo
  have e := lo.trans (Nat.mul_le_mul_right _
    ((Nat.factorial_le_pow a).trans (Nat.pow_le_pow_left ha a)))
  have hn : a ≤ m+a-1 := Nat.le_sub_one_of_lt (by linarith)
  have hm' : 0 < m := by linarith
  have hp : 0 < (m+a-1).choose a := Nat.choose_pos hn
  have u := log_le_log (by positivity)
    (show (m:ℝ)^a ≤ (k:ℝ)^a * ((m+a-1).choose a : ℝ) by exact_mod_cast e)
  rw [log_mul (by positivity) (by positivity), log_pow,log_pow] at u
  linarith

theorem wheel_log_upper (hk : 1 ≤ k) (hn : 0 < n) (ha : a ≤ n)
    (s : (n.choose a).primeFactors ⊆ k.primesLE) :
    log (n.choose a:ℝ) ≤ 1.0435*k+(n.sqrt:ℝ)*log n := by
  have hp := primorial_pos k
  have hg := (Nat.choose_pos ha)
  have h := log_le_log (by positivity)
    (show (n.choose a:ℝ) ≤ (primorial k:ℝ)*(n:ℝ)^n.sqrt.primesLE.card by
      exact_mod_cast support_primorial hn ha s)
  rw [log_mul (by positivity) (by positivity),log_pow] at h
  have ht : log (primorial k:ℝ) = θ (k:ℝ) := by
    rw [theta_eq_sum_primesLE_log,primorial_eq_prod_primesLE,Nat.cast_prod,log_prod]
    exact fun p h => by have := (Nat.mem_primesLE.mp h).2.pos; positivity
  have hw := (theta_le_psi _).trans
    (wheel2310_chebyshev_psi_certified k (by exact_mod_cast hk)).2
  have sub : n.sqrt.primesLE ⊆ Icc 1 n.sqrt := fun p hp =>
    mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos,(Nat.mem_primesLE.mp hp).1⟩
  have count : (n.sqrt.primesLE.card:ℝ) ≤ n.sqrt := by
    exact_mod_cast (show n.sqrt.primesLE.card ≤ n.sqrt by simpa using card_le_card sub)
  linarith [mul_le_mul_of_nonneg_right count (log_nonneg
    (show (1:ℝ) ≤ n by exact_mod_cast hn))]

theorem near_log_tail (hk : 10^100 ≤ k) (hn : 0 < n) (low : n^5 ≤ k^8) :
    (n.sqrt:ℝ)*log n ≤ 0.00016*k := by
  obtain ⟨l,u⟩ := log_range hk
  have e := log_le_log (by positivity) (show (n:ℝ)^5 ≤ (k:ℝ)^8 by exact_mod_cast low)
  rw [log_pow,log_pow] at e
  push_cast at e
  have B : (n.sqrt:ℝ)^5 ≤ (k:ℝ)^4 := by
    have d : (n.sqrt^5)^2 ≤ (k^4)^2 := by
      rw [← pow_mul,mul_comm 5 2,pow_mul,sq n.sqrt,← pow_mul]
      exact (Nat.pow_le_pow_left (Nat.sqrt_le n) _).trans low
    exact_mod_cast (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp d
  have p : 0 ≤ log (k:ℝ) := by linarith
  have t : 10000*log (k:ℝ) ≤ (log k)^4 := by
    rw [show (log (k:ℝ))^4 = log k ^ 3 * log k by ring]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀
      (by norm_num : (0:ℝ) ≤ 100) l 3)) p
  have z : (10000*log (k:ℝ))^5 ≤ k := by
    refine (pow_le_pow_left₀ (by positivity) t _).trans ?_
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by linarith) (by norm_num)).trans u
  have c : (n.sqrt:ℝ)*(10000*log k) ≤ k := by
    apply le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity)
    rw [mul_pow,pow_succ (k:ℝ) 4]
    exact mul_le_mul B z (by positivity) (by positivity)
  linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) n.sqrt)]

theorem long_log_upper (hk : 10^100 ≤ k) (hn : 0 < n) (ha : a ≤ n)
    (s : (n.choose a).primeFactors ⊆ k.primesLE) :
    log (n.choose a:ℝ)*log k ≤ 1.06*k*log n := by
  have lk := (log_range hk).1
  have up := prime_upper_14 k (le_trans (by norm_num) hk)
  have u : (k.primeCounting:ℝ)*log k ≤ 1.06*k := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < log (k:ℝ))
    linarith [mul_le_mul_of_nonneg_right lk (Nat.cast_nonneg (α := ℝ) k)]
  have hp := Nat.choose_pos ha
  have x := log_le_log (by positivity)
    (show (n.choose a:ℝ) ≤ (n:ℝ)^k.primesLE.card by exact_mod_cast support_power hn ha s)
  rw [log_pow,Nat.primesLE_card_eq_primeCounting] at x
  linarith [mul_le_mul_of_nonneg_right x (by linarith : 0 ≤ log (k:ℝ)),
    mul_le_mul_of_nonneg_right u (log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn))]

/-- No restriction on the height above the threshold. -/
theorem wheel_far_window (hk : 10^100 ≤ k) (hm : k+1 ≤ m) (far : k^27 ≤ m^20) :
    ∃ i ∈ Set.Ico m (m+trialWidth k), i ∉ Nat.smoothNumbers (k+1) := by
  let n := m+trialWidth k-1
  obtain ⟨sz,_,wd⟩ := trial_size hk
  have hk1 : 1 ≤ k := le_trans (by norm_num) hk
  have pk : (0:ℝ) < k := by exact_mod_cast hk1
  have hm1 : 0 < m := by linarith
  have hw : 1 ≤ trialWidth k := Nat.succ_pos _
  have e : n+1 = m+trialWidth k := Nat.sub_add_cancel (by linarith)
  have hn : 0 < n := by linarith
  have ha : trialWidth k ≤ n := by linarith
  have l := (log_range hk).1
  by_contra miss
  have sup : (n.choose (trialWidth k)).primeFactors ⊆ k.primesLE :=
    smooth_support hm (fun i hi => by_contra fun h => miss ⟨i,hi,h⟩)
  have lb := korial_log_lower hm wd
  change _ ≤ log (n.choose (trialWidth k):ℝ) at lb
  rcases le_or_gt (n^5) (k^8) with low|high
  · have a := log_le_log (by positivity) (show (k:ℝ)^27 ≤ (m:ℝ)^20 by exact_mod_cast far)
    rw [log_pow,log_pow] at a
    push_cast at a
    linarith [wheel_log_upper hk1 hn ha sup,near_log_tail hk hn low,
      mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) (trialWidth k))]
  have b := log_le_log (by positivity) (show (k:ℝ)^8 ≤ (n:ℝ)^5 by exact_mod_cast high.le)
  rw [log_pow,log_pow] at b
  push_cast at b
  have c := log_le_log (by positivity) (show (n:ℝ) ≤ 2*m by exact_mod_cast (by linarith : n ≤ 2*m))
  rw [log_mul (by norm_num) (by positivity)] at c
  have gap : 0.36*log n ≤ log m - log k := by linarith [log_two_lt_d9]
  have z := mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α := ℝ) (trialWidth k))
  have lo := mul_le_mul_of_nonneg_right (z.trans lb) (by linarith : 0 ≤ log (k:ℝ))
  have lN : 0 < log (n:ℝ) := by linarith
  linarith only [lo,long_log_upper hk hn ha sup, mul_lt_mul_of_pos_right sz lN,
    mul_pos pk lN]

/-- A sufficient input for the short band. The fixed-ratio wheel alone
does not supply this prime-spacing assertion. -/
theorem erdos_961_erdos_upper_bound_of_spacing
    (spacing : ∀ᶠ m : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ m ≤ p ∧ (p-m)^7 ≤ m^5) :
    ∀ᶠ k : ℕ in atTop, (erdos961F k : ℝ) < 3*(k:ℝ)/log k := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 spacing
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop (10^100)] with k kK hk
  have pos : 0 < k := lt_of_lt_of_le (by norm_num) hk
  obtain ⟨l,u⟩ := log_range hk
  obtain ⟨lo,up,_⟩ := trial_size hk
  have cover : Erdos961Prop k (trialWidth k) := by
    intro m hm
    rcases le_or_gt (k^27) (m^20) with far|near
    · exact wheel_far_window hk hm far
    obtain ⟨p,pr,mp,step⟩ := hK m (kK.trans (Nat.le_of_succ_le hm))
    have d : (p-m)^28 ≤ k^27 := by
      apply (Nat.pow_le_pow_iff_left (by norm_num : 5 ≠ 0)).mp
      rw [← pow_mul,show 28*5 = 7*20 by norm_num,pow_mul]
      refine (Nat.pow_le_pow_left step _).trans ?_
      rw [← pow_mul,mul_comm 5 20,pow_mul]
      exact Nat.pow_le_pow_left near.le _
    have z : ((p-m:ℕ):ℝ)*log k ≤ k := by
      apply le_of_pow_le_pow_left₀ (by norm_num : 28 ≠ 0) (by positivity)
      rw [mul_pow,pow_succ (k:ℝ) 27]
      exact mul_le_mul (by exact_mod_cast d) u (by positivity) (by positivity)
    have small : p-m < trialWidth k := by
      have pp : (0:ℝ) < k := by positivity
      by_contra large
      have v : (trialWidth k:ℝ) ≤ ((p-m:ℕ):ℝ) := by exact_mod_cast le_of_not_gt large
      linarith [mul_le_mul_of_nonneg_right v (by linarith : 0 ≤ log (k:ℝ))]
    refine ⟨p,⟨mp,by linarith [Nat.sub_add_cancel mp]⟩,?_⟩
    intro sm
    have lt := (Nat.mem_smoothNumbers.mp sm).2 p
      ((Nat.mem_primeFactorsList pr.ne_zero).mpr ⟨pr,dvd_refl p⟩)
    linarith
  have c : erdos961F k ≤ trialWidth k := by
    rw [erdos961F,ite_eq_left pos]
    exact Nat.sInf_le cover
  exact lt_of_le_of_lt (by exact_mod_cast c) up

/-- Remove prime powers in the upper clip before claiming a prime. -/
theorem wheel_prime_ratio (hm : 10^12 ≤ m) :
    ∃ p : ℕ, p.Prime ∧ m < p ∧ (p:ℝ) ≤ 1.0904*m := by
  have h : (10:ℝ)^12 ≤ m := by exact_mod_cast hm
  let x := 1.0904*(m:ℝ)
  have root : √x ≤ 0.000002*m := by
    rw [Real.sqrt_le_iff]
    unfold x
    exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) m)]⟩
  have inc : θ (m:ℝ) < θ x := by
    have e := (theta_le_psi (m:ℝ)).trans (wheel2310_chebyshev_psi_certified m (by linarith)).2
    have t : 1 ≤ x := by unfold x; linarith
    have l := (wheel2310_chebyshev_psi_certified x t).1
    have b := psi_theta14 x t
    unfold x at *
    linarith
  rw [theta_eq_sum_primesLE_log,theta_eq_sum_primesLE] at inc
  by_contra fail
  have eq : ⌊x⌋₊.primesLE = m.primesLE := by
    apply Subset.antisymm
    · intro p hp
      obtain ⟨l,pr⟩ := Nat.mem_primesLE.mp hp
      have le : (p:ℝ) ≤ x := (Nat.cast_le.mpr l).trans (Nat.floor_le (by unfold x; positivity))
      exact Nat.mem_primesLE.mpr ⟨le_of_not_gt (fun g => fail ⟨p,pr,g,le⟩),pr⟩
    exact Nat.primesLE_mono (Nat.le_floor (by unfold x; linarith))
  rw [eq] at inc
  exact (lt_irrefl _ inc)

/-- Match opposite addresses of both rising products before taking logs. -/
theorem reflected_korial (hm : 11*a+12 ≤ m) : 23^a ≤ (m+a-1).choose a := by
  have cell (i j : ℕ) (hij : i+j+1 = a) :
      (23*(i+1))*(23*(j+1)) ≤ (m+i)*(m+j) := by
    have low := Nat.mul_le_mul (Nat.add_le_add_right hm i) (Nat.add_le_add_right hm j)
    rw [← hij] at low
    rcases le_total i j with e|e
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le e
      linarith only [low,Nat.zero_le (d*d)]
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le e
    linarith only [low,Nat.zero_le (d*d)]
  let f (i : ℕ) := 23*(i+1)
  let g (i : ℕ) := m+i
  have e : (∏ i ∈ range a, f i * f (a-1-i)) ≤ ∏ i ∈ range a, g i * g (a-1-i) := by
    apply Finset.prod_le_prod
    intro i hi
    have h : i+1 ≤ a := mem_range.mp hi
    apply cell
    linarith [Nat.sub_add_cancel (show i ≤ a-1 from Nat.le_sub_one_of_lt h),
      Nat.sub_add_cancel (show 1 ≤ a by linarith)]
  conv_rhs at e => rw [prod_mul_distrib,prod_range_reflect g,← sq]
  rw [prod_mul_distrib,prod_range_reflect f,← sq] at e
  have u : (∏ i ∈ range a, f i) ≤ korial m a :=
    (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp e
  unfold f at u
  rw [prod_mul_distrib,prod_const,card_range,← Nat.factorial_eq_prod_range_add_one,
    korial_choose (by linarith),mul_comm] at u
  exact Nat.le_of_mul_le_mul_left u a.factorial_pos

theorem wheel_mid_window (hk : 10^100 ≤ k) (hm : k+1 ≤ m) (band : m^20 < k^27)
    (ha : a = k/3+1) (step : 11*a+12 ≤ m) :
    ∃ i ∈ Set.Ico m (m+a), i ∉ Nat.smoothNumbers (k+1) := by
  have le : a ≤ k := by linarith [Nat.div_mul_le_self k 3]
  let n := m+a-1
  have e : n+1 = m+a := Nat.sub_add_cancel (by linarith)
  have hn : 0 < n := by linarith
  have lim : n^5 ≤ k^8 := by
    apply (Nat.pow_le_pow_iff_left (by norm_num : 4 ≠ 0)).mp
    rw [← pow_mul,← pow_mul]
    calc
      n^20 ≤ (2*m)^20 := Nat.pow_le_pow_left (by linarith) _
      _ ≤ k^5*k^27 := by
        rw [mul_pow]
        exact Nat.mul_le_mul ((show 2^20 ≤ 16^5 by norm_num).trans
          (Nat.pow_le_pow_left (by linarith) _)) band.le
      _ = k^32 := by rw [← pow_add]
  by_contra miss
  have support : (n.choose a).primeFactors ⊆ k.primesLE :=
    smooth_support hm (fun i hi => by_contra fun h => miss ⟨i,hi,h⟩)
  have upper := wheel_log_upper (by linarith) hn (show a ≤ n by linarith) support
  have bound := log_le_log (by norm_num) (show (2:ℝ)^113 ≤ 23^25 by norm_num)
  rw [log_pow,log_pow] at bound
  push_cast at bound
  have lb := log_le_log (by positivity)
    (show (23:ℝ)^a ≤ (n.choose a:ℝ) by exact_mod_cast reflected_korial step)
  rw [log_pow] at lb
  have v : (k:ℝ) < 3*a := by
    exact_mod_cast (show k < 3*a by linarith [Nat.div_add_mod k 3,Nat.mod_lt k (by norm_num : 0 < 3)])
  linarith [mul_le_mul_of_nonneg_right (show (3.132:ℝ) ≤ log 23 by
    linarith [log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) a),near_log_tail hk hn lim]

/-- A uniform improvement that uses no spacing hypothesis. -/
theorem wheel_third_window (hk : 10^100 ≤ k) : Erdos961Prop k (k/3+1) := by
  intro m hm
  let a := k/3+1
  have h : k < 3*a := by
    unfold a; linarith [Nat.div_add_mod k 3,Nat.mod_lt k (by norm_num : 0 < 3)]
  rcases le_or_gt (k^27) (m^20) with far|band
  · obtain ⟨i,⟨l,r⟩,w⟩ := wheel_far_window hk hm far
    have width : trialWidth k ≤ a := by
      have l := (log_range hk).1
      have e := (lt_div_iff₀ (by linarith : 0 < log (k:ℝ))).mp (trial_size hk).2.1
      have d : (k:ℝ) < 3*a := by exact_mod_cast h
      have u : (trialWidth k:ℝ) ≤ a := by
        linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) (trialWidth k)),
          Nat.cast_nonneg (α := ℝ) a]
      exact_mod_cast u
    exact ⟨i,⟨l,r.trans_le (Nat.add_le_add_left width _)⟩,w⟩
  rcases le_or_gt (11*a+12) m with step|step
  · exact wheel_mid_window hk hm band rfl step
  obtain ⟨p,pr,mp,u⟩ := wheel_prime_ratio (show 10^12 ≤ m by linarith)
  have t : (m:ℝ) < 11*a+12 := by exact_mod_cast step
  have big : (1000:ℝ) ≤ a := by exact_mod_cast (show 1000 ≤ a by linarith)
  have hi : p < m+a := by
    exact_mod_cast (show (p:ℝ) < m+a by linarith)
  refine ⟨p,⟨mp.le,hi⟩,?_⟩
  intro sm
  have lt := (Nat.mem_smoothNumbers.mp sm).2 p
    ((Nat.mem_primeFactorsList pr.ne_zero).mpr ⟨pr,dvd_refl p⟩)
  linarith

theorem wheel_third_bound (hk : 10^100 ≤ k) : erdos961F k ≤ k/3+1 := by
  rw [erdos961F,ite_eq_left (show 0 < k by linarith)]
  exact Nat.sInf_le (wheel_third_window hk)

end
end ExactFlickerTheorem.Research.PegBoardErdos939And961
