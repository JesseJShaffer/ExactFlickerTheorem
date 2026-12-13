module

public import RiemannHypothesis.Research.PegBoard.Wheel210ChebyshevAndPartialSum
public import LimitsAndBounds.GPFownershipRules
public import Goldbach.Research.PegBoard.Erdos413BigOmegaBarrier100k

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoard
@[expose] public section
noncomputable section
open Finset Real Chebyshev Filter LimitsAndBounds.GPFownershipRules

def IsRefactorable (k : ℕ) : Prop := k ≠ 0 ∧ k.divisors.card ∣ k
instance instRefactorable : DecidablePred IsRefactorable := fun k => by
  unfold IsRefactorable; infer_instance
def countRefactorableNat (m : ℕ) := ((Icc 1 m).filter IsRefactorable).card
def countRefactorable (x : ℝ) : ℕ :=
  if _hx : x ≥ 1 then countRefactorableNat (Int.toNat (Int.floor x)) else 0

theorem refactorable_iff (k : ℕ) : IsRefactorable k ↔ 1 ≤ k ∧ k.divisors.card ∣ k := by
  rw [IsRefactorable, ← Nat.pos_iff_ne_zero]; rfl

theorem count_refactorable_read (n : ℕ) :
    countRefactorableNat n = ((Icc 1 n).filter fun k => 1 ≤ k ∧ k.divisors.card ∣ k).card := by
  unfold countRefactorableNat
  apply congrArg Finset.card
  ext k; simp only [mem_filter, refactorable_iff]

def Core (D : ℕ) : Prop := 2 ≤ D ∧ 2 * D.divisors.card ∣ D
def Base (D : ℕ) : Prop := 2 ≤ D ∧ 4 * D.divisors.card ∣ D
def Fresh (D p : ℕ) := p.Prime ∧ gpfOf D < p

theorem fresh_read {D p : ℕ} (h : 2 ≤ D) (f : Fresh D p) :
    gpfOf (D*p) = p ∧ (D*p).divisors.card = 2 * D.divisors.card := by
  have hD : 0 < D := by linarith
  have hp := f.1
  have ha : ∀ q : ℕ, q.Prime → q ∣ D → q ≤ gpfOf D :=
    fun _ hq hd => mem_primeSupport_le_gpfOf ((mem_primeSupportFinset_iff hD).mpr ⟨hq, hd⟩)
  have hc := hp.coprime_iff_not_dvd.mpr (fun hpD => f.2.not_ge (ha p hp hpD))
  have hdp : 2 ≤ D*p := h.trans (Nat.le_mul_of_pos_right _ hp.pos)
  constructor
  · obtain ⟨hg,hd,_⟩ := gpfOf_prime_and_dvd hdp
    have hlo := mem_primeSupport_le_gpfOf ((mem_primeSupportFinset_iff (show 1 ≤ D*p by linarith)).mpr
      ⟨hp, dvd_mul_left _ _⟩)
    exact (hg.dvd_mul.mp hd).elim (fun he => False.elim ((ha _ hg he).trans_lt f.2 |>.not_ge <| hlo))
      (Nat.prime_dvd_prime_iff_eq hg hp).mp
  · rw [hc.symm.card_divisors_mul,hp.divisors,mul_comm]; simp [hp.ne_one.symm]

theorem fresh_injective {D E p q : ℕ} (hd : 2 ≤ D) (he : 2 ≤ E)
    (hp : Fresh D p) (hq : Fresh E q) (h : D*p = E*q) : D = E ∧ p = q := by
  have hh := (fresh_read hd hp).1
  rw [h, (fresh_read he hq).1] at hh
  subst q
  exact ⟨Nat.mul_right_cancel hp.1.pos h,rfl⟩

theorem core_hit {D p : ℕ} (hd : Core D) (hp : Fresh D p) : IsRefactorable (D*p) := by
  refine ⟨(Nat.mul_pos (by linarith [hd.1]) hp.1.pos).ne', ?_⟩
  rw [(fresh_read hd.1 hp).2]; exact dvd_mul_of_dvd_left hd.2 _

theorem base_step {D p : ℕ} (hd : Base D) (hp : Fresh D p) : Core (D*p) := by
  refine ⟨hd.1.trans (Nat.le_mul_of_pos_right _ hp.1.pos), ?_⟩
  rw [(fresh_read hd.1 hp).2, ← mul_assoc]; exact dvd_mul_of_dvd_left hd.2 _

theorem disjoint_core_and_base {D A L p q r : ℕ} (hd : Core D) (ha : Base A)
    (hp : Fresh D p) (hq : Fresh A q) (hr : r.Prime) (hqr : q < r)
    (hl : D ≤ L) (hu : L < A*q) :
    IsRefactorable (D*p) ∧ IsRefactorable (A*q*r) ∧ D*p ≠ A*q*r := by
  have hh := base_step ha hq
  have f : Fresh (A*q) r := ⟨hr, (fresh_read ha.1 hq).1.trans_lt hqr⟩
  exact ⟨core_hit hd hp, core_hit hh f, fun h =>
    (hl.trans_lt hu).ne (fresh_injective hd.1 hh.1 hp f h).1⟩

def ends (n D : ℕ) := (n/D).primesLE \ (gpfOf D).primesLE

theorem ends_spec {p n D : ℕ} (h : 0 < D) :
    p ∈ ends n D ↔ Fresh D p ∧ D*p ≤ n := by
  rw [ends,Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE, Fresh, Nat.le_div_iff_mul_le h, mul_comm p D]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨b, lt_of_not_ge fun ht => c ⟨ht,b⟩⟩,a⟩,
    fun ⟨⟨a,b⟩,c⟩ => ⟨⟨c,a⟩,fun z => b.not_ge z.1⟩⟩

theorem disjoint_core_count (s : Finset ℕ) (hs : ∀ D ∈ s, Core D) (n : ℕ) :
    ∑ D ∈ s, (ends n D).card ≤ countRefactorableNat n := by
  let t (D : ℕ) := (ends n D).image (D*·)
  have pos (D) (h : D ∈ s) : 0 < D := by linarith [(hs D h).1]
  have eq : ∀ D ∈ s, (ends n D).card = (t D).card := fun D h =>
    (card_image_of_injective _ (fun _ _ e => Nat.mul_left_cancel (pos D h) e)).symm
  rw [sum_congr rfl eq, ← card_biUnion]
  · apply card_le_card
    intro x hx
    obtain ⟨D,hD,ht⟩ := mem_biUnion.mp hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    obtain ⟨f,h⟩ := (ends_spec (pos D hD)).mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (pos D hD) f.1.pos,h⟩,core_hit (hs D hD) f⟩
  · intro D hD E hE hne
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,e⟩ := mem_image.mp hy
    exact hne (fresh_injective (hs D hD).1 (hs E hE).1 ((ends_spec (pos D hD)).mp hp).1
      ((ends_spec (pos E hE)).mp hq).1 e.symm).1

/-- Add the two disjoint families before taking any estimates. -/
theorem two_band_lower (s a : Finset ℕ) {A L : ℕ} (ha : Base A)
    (hs : ∀ D ∈ s, Core D ∧ D ≤ L) (hp : ∀ p ∈ a, Fresh A p ∧ L < A*p) (n : ℕ) :
    (∑ D ∈ s, (ends n D).card) + (∑ p ∈ a, (ends n (A*p)).card) ≤ countRefactorableNat n := by
  have ht : Disjoint s (a.image (A*·)) := by
    refine disjoint_left.mpr ?_
    intro D h h'
    obtain ⟨p,hm,rfl⟩ := mem_image.mp h'
    exact (hp p hm).2.not_ge (hs _ h).2
  have hu (D : ℕ) (hD : D ∈ s ∪ a.image (A*·)) : Core D := by
    rcases mem_union.mp hD with h|h
    · exact (hs D h).1
    obtain ⟨p,hm,rfl⟩ := mem_image.mp h
    exact base_step ha (hp p hm).1
  have h := disjoint_core_count _ hu n
  rw [sum_union ht, sum_image (fun _ _ _ _ he =>
    Nat.mul_left_cancel (show 0 < A by linarith [ha.1]) he)] at h
  exact h

theorem base36 : Base 36 ∧ gpfOf 36 = 3 := by
  have ht : (36:ℕ).divisors.card = 9 := by
    rw [show 36 = 2^2*3^2 by norm_num, Nat.Coprime.card_divisors_mul (by norm_num),
      Nat.divisors_prime_pow Nat.prime_two,Nat.divisors_prime_pow Nat.prime_three]
    simp
  refine ⟨⟨by norm_num,by rw [ht]⟩,?_⟩
  obtain ⟨hg,hd,_⟩ := gpfOf_prime_and_dvd (show 2 ≤ 36 by norm_num)
  have hlo := mem_primeSupport_le_gpfOf ((mem_primeSupportFinset_iff (show 1 ≤ 36 by norm_num)).mpr
    ⟨Nat.prime_three, by norm_num⟩)
  rw [show 36 = 2^2*3^2 by norm_num] at hd
  rcases hg.dvd_mul.mp hd with h|h
  · have := (Nat.prime_dvd_prime_iff_eq hg Nat.prime_two).mp (hg.dvd_of_dvd_pow h); linarith
  exact (Nat.prime_dvd_prime_iff_eq hg Nat.prime_three).mp (hg.dvd_of_dvd_pow h)

theorem root_estimates (m : ℕ) (h : 4 ≤ m) :
    √(m:ℝ) ≤ 4*m.primeCounting ∧ (m.primeCounting:ℝ) ≤ 6*m/log m := by
  have hr : 1 < (m:ℝ) := by exact_mod_cast (by linarith : 1 < m)
  have hl := log_pos hr
  have ht := log_le_self (sqrt_nonneg (m:ℝ))
  rw [log_sqrt (by positivity)] at ht
  have hc : √(m:ℝ) * log m ≤ 2*m := by
    nlinarith [mul_le_mul_of_nonneg_left ht (sqrt_nonneg (m:ℝ)),Real.sq_sqrt (Nat.cast_nonneg m)]
  constructor
  · have hp := (div_le_iff₀ hl).mp (pi_ge_of_four_le h)
    apply le_of_mul_le_mul_right _ hl
    nlinarith [log_two_gt_d9]
  · refine (primeCounting_bounds m h).2.trans ?_
    rw [log_sqrt (by positivity), log_four_eq, div_add' _ _ _ (by positivity)]
    field_simp; nlinarith [log_two_lt_d9]

theorem end_supply {D n : ℕ} (hd : Core D) (hn : 64*(D+1)^2 ≤ n/D) :
    (n:ℝ)/(8*log n)*(1/(D:ℝ)) ≤ (ends n D).card := by
  let m := n/D
  have hD : 0 < D := by linarith [hd.1]
  have hm : 4 ≤ m := by unfold m; nlinarith
  have hg := Nat.le_of_dvd hD (gpfOf_prime_and_dvd hd.1).2.1
  have hw : gpfOf D ≤ m := hg.trans (by unfold m; nlinarith)
  have hπ : (gpfOf D).primeCounting ≤ D+1 := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact (card_filter_le (range (gpfOf D+1)) Nat.Prime).trans
      ((card_range _).le.trans (Nat.succ_le_succ hg))
  have h₀ : 8*((D:ℝ)+1) ≤ √(m:ℝ) := by
    apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
    rw [mul_pow]; norm_num; exact_mod_cast hn
  have h₁ : 2*((gpfOf D).primeCounting:ℝ) ≤ m.primeCounting := by
    linarith [(root_estimates m hm).1, show ((gpfOf D).primeCounting:ℝ) ≤ D+1 by exact_mod_cast hπ]
  have hv : 1 < (m:ℝ) := by exact_mod_cast (by linarith : 1 < m)
  have hl := log_pos hv
  have hle : (m:ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n D
  have hln := log_pos (hv.trans_le hle)
  have ht : (n:ℝ) < ((m:ℝ)+1)*D := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self m)
  have hp : (m:ℝ) ≤ 2*m.primeCounting*log n := by
    nlinarith [(div_le_iff₀ hl).mp (pi_ge_of_four_le hm),
      mul_le_mul_of_nonneg_left (log_le_log (by linarith) hle)
        (Nat.cast_nonneg (α := ℝ) m.primeCounting), log_two_gt_d9]
  rw [ends,card_sdiff_of_subset (Nat.primesLE_mono hw),Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting, Nat.cast_sub (Nat.monotone_primeCounting hw)]
  change _ ≤ (m.primeCounting:ℝ) - (gpfOf D).primeCounting
  have hd' : (0:ℝ) < D := by exact_mod_cast hD
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hp hd'.le, mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ (D:ℝ)*log n by positivity)]

theorem colton_tail_of_disjoint_cores_and_bases (s : Finset ℕ) (hs : ∀ D ∈ s, Core D)
    (h : 24 ≤ ∑ D ∈ s, 1/(D:ℝ)) (N₀ : ℕ) (hh : 4 ≤ N₀)
    (hl : ∀ D ∈ s, 64*(D+1)^2 ≤ N₀/D) (n : ℕ) (hn : N₀ ≤ n) :
    Nat.primeCounting n ≤ 2 * countRefactorableNat n ∧
      3*(n:ℝ)/log n ≤ countRefactorableNat n := by
  have hp := log_pos (show 1 < (n:ℝ) by exact_mod_cast (by linarith : 1 < n))
  have hc : (∑ D ∈ s, ((ends n D).card:ℝ)) ≤ countRefactorableNat n := by
    exact_mod_cast disjoint_core_count s hs n
  have ht := (sum_le_sum fun D hD => end_supply (hs D hD)
    ((hl D hD).trans (Nat.div_le_div_right hn))).trans hc
  rw [← mul_sum] at ht
  have he : 3*(n:ℝ)/log n ≤ countRefactorableNat n := by
    rw [show 3*(n:ℝ)/log n = n/(8*log n)*24 by ring]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans ht
  exact ⟨by exact_mod_cast (show (n.primeCounting:ℝ) ≤ 2*countRefactorableNat n by
    exact (root_estimates n (hh.trans hn)).2.trans (by
      rw [show 6*(n:ℝ)/log n = 2*(3*n/log n) by ring]; gcongr)),he⟩

def coreBank (b : ℕ) := (b.primesLE \ Nat.primesLE 3).image (36*·)

theorem coreBank_spec {b D : ℕ} (h : D ∈ coreBank b) : Core D ∧ D ≤ 36*b := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hl,hr⟩ := Nat.mem_primesLE.mp ha
  exact ⟨base_step base36.1 ⟨hr,base36.2.trans_lt (lt_of_not_ge fun he =>
    hb (Nat.mem_primesLE.mpr ⟨he,hr⟩))⟩,Nat.mul_le_mul_left 36 hl⟩

theorem coreBank_rich {b : ℕ} (hb : 4 ≤ b) (h : 3500 ≤ log (log b)) :
    24 ≤ ∑ D ∈ coreBank b, 1/(D:ℝ) := by
  have h₁ := elementary_mertens_recip_prime_sum_lower b hb
  change _ ≤ mass b at h₁
  have h₂ : mass 3 ≤ 3 := by
    have he : Nat.primesLE 3 = {2,3} := by rfl
    rw [mass,he]; norm_num
  have ht := sum_sdiff (f := fun p : ℕ => 1/(p:ℝ))
    (Nat.primesLE_mono (show 3 ≤ b by linarith))
  rw [coreBank,sum_image (fun _ _ _ _ he => Nat.mul_left_cancel (by norm_num : 0 < 36) he)]
  have hf (p : ℕ) : 1/(↑(36*p:ℕ):ℝ) = 1/36 * (1/(p:ℝ)) := by push_cast; ring
  simp only [hf, ← mul_sum]; unfold mass at h₁ h₂; linarith

def bankLimit : ℕ := ⌈exp (exp 3500)⌉₊ + 4
def coltonCutoff : ℕ := 64*(36*bankLimit+1)^3

theorem colton_eventual (n : ℕ) (hn : coltonCutoff ≤ n) :
    Nat.primeCounting n ≤ 2 * countRefactorableNat n ∧
      3*(n:ℝ)/log n ≤ countRefactorableNat n := by
  have hb : 4 ≤ bankLimit := Nat.le_add_left _ _
  have he : exp (exp 3500) ≤ (bankLimit:ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (Nat.le_add_right _ 4))
  have hl : 3500 ≤ log (log bankLimit) := by
    have hh := log_le_log (exp_pos _) he
    rw [log_exp] at hh
    exact (log_exp _).symm.trans_le (log_le_log (exp_pos _) hh)
  refine colton_tail_of_disjoint_cores_and_bases _ (fun _ h => (coreBank_spec h).1)
    (coreBank_rich hb hl) _ ?_ ?_ n hn
  · unfold coltonCutoff
    exact (show 4 ≤ 64 by norm_num).trans (Nat.le_mul_of_pos_right _ (by positivity))
  intro D hD
  obtain ⟨hd,hu⟩ := coreBank_spec hD
  rw [Nat.le_div_iff_mul_le (show 0 < D by linarith [hd.1]),coltonCutoff,pow_succ _ 2,← mul_assoc]
  gcongr; linarith

theorem oeis_111291_conjecture : ∀ᶠ x in Filter.atTop,
    (countRefactorable x : ℝ) ≥ x / (2 * Real.log x) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),tendsto_nat_floor_atTop.eventually (eventually_ge_atTop coltonCutoff),
    tendsto_nat_floor_atTop.eventually (eventually_ge_atTop 2)] with x hx1 hx h
  have hs : 1 < (⌊x⌋₊:ℝ) := by exact_mod_cast (show 1 < ⌊x⌋₊ from h)
  have hp : 0 ≤ x := by linarith
  have ha := Nat.floor_le hp
  rw [countRefactorable,dite_eq_left (hs.le.trans ha), Int.floor_toNat]
  refine le_trans ?_ (colton_eventual _ hx).2
  exact div_le_div₀ (by positivity) (by linarith [Nat.lt_floor_add_one x]) (log_pos hs)
    (by linarith [log_le_log (by linarith) ha,log_pos hs])

theorem colton_conjecture
    (hPrefix : ∀ n : ℕ, n < coltonCutoff → Nat.primeCounting n ≤ 2 * countRefactorableNat n) :
    ∀ n : ℕ, Nat.primeCounting n ≤ 2 * countRefactorableNat n :=
  fun n => (lt_or_ge n coltonCutoff).elim (hPrefix n) (fun h => (colton_eventual n h).1)

def IsBarrier (f : ℕ → ℝ) (n : ℕ) : Prop := ∀ m < n, (m : ℝ) + f m ≤ n

theorem barrier_cast_iff (n : ℕ) :
    IsBarrier (fun m => ArithmeticFunction.cardFactors m) n ↔ NatBarrier n := by
  simp only [IsBarrier,ArithmeticFunction.cardFactors_apply,← Nat.cast_add,Nat.cast_le,
    NatBarrier, fun m => (clock_list m).1]

theorem erdos_413_bigOmega_largest_barrier_lt_100k :
    IsGreatest {n : ℕ | n < 10 ^ 5 ∧ IsBarrier (fun m => ArithmeticFunction.cardFactors m) n} 99840 := by
  simpa only [barrier_cast_iff] using erdos_413_bigOmega_largest_barrier_lt_100k_nat

end
end
end ExactFlickerTheorem.Research.PegBoard
