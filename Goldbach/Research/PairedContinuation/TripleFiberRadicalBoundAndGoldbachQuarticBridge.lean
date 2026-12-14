module

public import Goldbach.Research.PairedContinuation.SingleSumDiffOfSquaresAndPrimorialBirthBridge
public import Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.AdaptiveTailDepthAndFixedCoreObstructionBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SingleSumDiffOfSquaresAndPrimorialBirthBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge

@[expose] public section

/-!
# `23-M2` — Triple Fiber Radical-Harmonic Bound, Cardano Spread & Goldbach Quartic Shield Bridge
Pure discrete `ℕ / ℤ / ℚ` bridge (`LAW-4` / `LAW-5`): (1) `3/8` triple fiber (`Ω(x) ≤ 5`, `B_3 ≤ 10 * R_y`,
`|Q| ≤ R_y`), radical-fiber Euler identity `∏ (1 - 1/p^D) / φ(r)`, `H_D ≤ G(F_D)` & `|Q| ≤ 2N / H_D + D²`;
(2) corrected Cardano spread (`27 a = S³ - 3 S Δ₂ + Δ₃`), `LHH/HHH` primality & `N = 48,925` witness;
(3) Goldbach `E^{1/4}` cutoff, Shield exponent `q_E^h ≥ E` (`60,060 / 60,062 / 510,510`), Depth-1/3,
semiprime floor `E ≤ 2 r z`, phase-blind floor, pure-`ℚ` residue variance & Pillar-15 bundle.
-/

-- PRIVATE CONSTRUCTIVE HELPERS

private theorem primeFactors_eq_toFinset (n : ℕ) : n.primeFactors = n.primeFactorsList.toFinset := by
  by_cases hn : n = 0
  · subst hn; simp
  · ext p; simp [Nat.mem_primeFactors]
private theorem list_prod_pos : ∀ {L : List ℕ}, (∀ q ∈ L, 0 < q) → 0 < L.prod
  | [], _ => by simp
  | a :: rest, h => Nat.mul_pos (h a (List.mem_cons_self ..)) (list_prod_pos fun q hq => h q (List.mem_cons_of_mem a hq))
private theorem primeFactors_mul_prime {a m : ℕ} (ha : Nat.Prime a) (hm : m ≠ 0) : (a * m).primeFactors = insert a m.primeFactors := by
  ext q; simp only [Finset.mem_insert, Nat.mem_primeFactors, ne_eq, mul_eq_zero, not_or, ha.ne_zero, hm, not_false_eq_true, and_self, and_true]
  exact ⟨fun ⟨hq, hd⟩ => (hq.dvd_mul.mp hd).elim (fun hqa => Or.inl ((Nat.prime_dvd_prime_iff_eq hq ha).mp hqa)) (fun hqm => Or.inr ⟨hq, hqm⟩),
    fun h => h.elim (fun hqa => by subst hqa; exact ⟨ha, dvd_mul_right _ _⟩) (fun ⟨hq, hd⟩ => ⟨hq, dvd_mul_of_dvd_right hd _⟩)⟩
private theorem list_prod_primeFactors : ∀ {L : List ℕ}, (∀ q ∈ L, Nat.Prime q) → L.prod.primeFactors = L.toFinset
  | [], _ => by simp
  | a :: rest, hL => by
      have hr : ∀ q ∈ rest, Nat.Prime q := fun q hq => hL q (List.mem_cons_of_mem a hq)
      rw [List.prod_cons, primeFactors_mul_prime (hL a (List.mem_cons_self ..)) (Nat.ne_of_gt (list_prod_pos fun q hq => (hr q hq).pos)),
        list_prod_primeFactors hr, List.toFinset_cons]
private theorem prod_primes_primeFactors {r : Finset ℕ} (hr : ∀ p ∈ r, Nat.Prime p) : (∏ p ∈ r, p).primeFactors = r := by
  induction r using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
      have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hr q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert has, primeFactors_mul_prime (hr a (Finset.mem_insert_self a s)) (Nat.ne_of_gt (Finset.prod_pos fun p hp => (hs p hp).pos)), ih hs]
private theorem list_perm_count_filter (L : List ℕ) (p : ℕ) : L.Perm (List.replicate (L.count p) p ++ L.filter (· != p)) := by
  rw [List.perm_iff_count]; intro q; rw [List.count_append, List.count_replicate]
  by_cases h : q = p
  · subst h; simp [List.count_eq_zero]
  · simp [h, Ne.symm h, List.count_filter]
private theorem geom_sum_one_div_prime_pow (p M : ℕ) (hp : 2 ≤ p) :
    ((p - 1 : ℕ) : ℚ) * (∑ k ∈ Finset.Icc 1 M, (1 : ℚ) / (p : ℚ) ^ k) = 1 - (1 : ℚ) / (p : ℚ) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le M)), mul_add, ih]
      have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) hp))
      rw [Nat.cast_sub (le_trans (by norm_num) hp), Nat.cast_one, pow_succ]; field_simp [hpq]; ring
private theorem prod_le_one_rat {r : Finset ℕ} {f : ℕ → ℚ} (h : ∀ p ∈ r, 0 ≤ f p ∧ f p ≤ 1) : ∏ p ∈ r, f p ≤ 1 := by
  induction r using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
      rw [Finset.prod_insert has]
      nlinarith [(h a (Finset.mem_insert_self a s)).2, Finset.prod_nonneg fun p hp => (h p (Finset.mem_insert_of_mem hp)).1,
        ih fun p hp => h p (Finset.mem_insert_of_mem hp)]
private theorem fiber_inv_sum_le_prod_geom (r : Finset ℕ) (hr : ∀ p ∈ r, Nat.Prime p) (D : ℕ) :
    ∑ n ∈ (Finset.Icc 1 D).filter (fun n => n.primeFactors = r), (1 : ℚ) / (n : ℚ) ≤
      ∏ p ∈ r, ∑ k ∈ Finset.Icc 1 D, (1 : ℚ) / (p : ℚ) ^ k := by
  induction r using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty]
      have hsub : (Finset.Icc 1 D).filter (fun n => n.primeFactors = ∅) ⊆ {1} := fun n hn => by
        obtain ⟨hIcc, hpf⟩ := Finset.mem_filter.mp hn
        have hlen : n.primeFactorsList = [] := by rwa [primeFactors_eq_toFinset, List.toFinset_eq_empty_iff] at hpf
        have hprod := Nat.prod_primeFactorsList (Nat.ne_of_gt (Finset.mem_Icc.mp hIcc).1)
        rw [hlen, List.prod_nil] at hprod; exact Finset.mem_singleton.mpr hprod.symm
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by simp)
  | insert p s hps ih =>
      have hp := hr p (Finset.mem_insert_self p s); have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hr q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hps]; set fib := (Finset.Icc 1 D).filter (fun n => n.primeFactors = insert p s)
      have hpmul : ∀ n : ℕ, 1 ≤ n → p ^ n.primeFactorsList.count p * (n.primeFactorsList.filter (· != p)).prod = n := fun n hn1 => by
        have hpr := (list_perm_count_filter n.primeFactorsList p).prod_eq
        rw [Nat.prod_primeFactorsList (Nat.ne_of_gt hn1), List.prod_append, List.prod_replicate] at hpr; exact hpr.symm
      have hmaps : ∀ n ∈ fib, n.primeFactorsList.count p ∈ Finset.Icc 1 D := fun n hn => by
        obtain ⟨hIcc, hpf⟩ := Finset.mem_filter.mp hn; obtain ⟨hn1, hnD⟩ := Finset.mem_Icc.mp hIcc
        have hmem : p ∈ n.primeFactorsList := by rw [← List.mem_toFinset, ← primeFactors_eq_toFinset, hpf]; exact Finset.mem_insert_self p s
        have hmpos : 1 ≤ (n.primeFactorsList.filter (· != p)).prod := list_prod_pos fun q hq => (Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_filter hq)).pos
        exact Finset.mem_Icc.mpr ⟨List.count_pos_iff.mpr hmem, le_trans (le_of_lt Nat.lt_two_pow_self)
          (le_trans (Nat.pow_le_pow_left hp.two_le _) (le_trans (le_trans (Nat.le_mul_of_pos_right _ hmpos) (le_of_eq (hpmul n hn1))) hnD))⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_mul]; refine Finset.sum_le_sum fun k _ => ?_
      set fib_k := fib.filter (fun n => n.primeFactorsList.count p = k); set fib_s := (Finset.Icc 1 D).filter (fun m => m.primeFactors = s)
      have hdecomp : ∀ n ∈ fib_k, p ^ k * (n / p ^ k) = n ∧ n / p ^ k ∈ fib_s := fun n hn => by
        obtain ⟨hn_fib, hk_eq⟩ := Finset.mem_filter.mp hn; obtain ⟨hIcc, hpf⟩ := Finset.mem_filter.mp hn_fib; obtain ⟨hn1, hnD⟩ := Finset.mem_Icc.mp hIcc
        set L' := n.primeFactorsList.filter (· != p); have hmul : p ^ k * L'.prod = n := hk_eq ▸ hpmul n hn1
        have hdiv : n / p ^ k = L'.prod := by rw [← hmul, Nat.mul_div_cancel_left _ (pow_pos hp.pos k)]
        have hL'pr : ∀ q ∈ L', Nat.Prime q := fun q hq => Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_filter hq)
        have hmpf : L'.prod.primeFactors = s := by
          rw [list_prod_primeFactors hL'pr]; ext q; simp only [L', List.mem_toFinset, List.mem_filter, bne_iff_ne]
          rw [← List.mem_toFinset, ← primeFactors_eq_toFinset, hpf, Finset.mem_insert]
          exact ⟨fun ⟨hq, hne⟩ => hq.elim (fun h => absurd h hne) id, fun hq => ⟨Or.inr hq, fun heq => hps (heq ▸ hq)⟩⟩
        exact ⟨hdiv ▸ hmul, hdiv ▸ Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨list_prod_pos fun q hq => (hL'pr q hq).pos, le_trans (Nat.le_mul_of_pos_left _ (pow_pos hp.pos k)) (hmul.symm ▸ hnD)⟩, hmpf⟩⟩
      have hinj : Set.InjOn (fun n => n / p ^ k) (fib_k : Set ℕ) := fun n₁ h₁ n₂ h₂ heq => by
        dsimp only at heq; rw [← (hdecomp n₁ h₁).1, ← (hdecomp n₂ h₂).1, heq]
      have hterm : ∑ n ∈ fib_k, (1 : ℚ) / (n : ℚ) = ((1 : ℚ) / (p : ℚ) ^ k) * ∑ m ∈ fib_k.image (fun n => n / p ^ k), (1 : ℚ) / (m : ℚ) := by
        rw [Finset.sum_image hinj, Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn => ?_
        rw [show (n : ℚ) = (p : ℚ) ^ k * ((n / p ^ k : ℕ) : ℚ) by exact_mod_cast (hdecomp n hn).1.symm, one_div_mul_one_div]
      rw [hterm]; exact mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr fun n hn => (hdecomp n hn).2) fun _ _ _ => by positivity) (ih hs)) (by positivity)
private theorem phiProd_pos_aux {s : Finset ℕ} (hs : ∀ p ∈ s, 2 ≤ p) : 0 < phiProd s :=
  Finset.prod_pos fun p hp => Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_sub_of_add_le (hs p hp)))
private theorem selbergG_pos_aux {F : Finset (Finset ℕ)} (h0 : ∅ ∈ F) (hge2 : ∀ s ∈ F, ∀ p ∈ s, 2 ≤ p) : 0 < selbergG F :=
  Finset.sum_pos' (fun r hr => div_nonneg (by norm_num) (le_of_lt (phiProd_pos_aux (hge2 r hr)))) ⟨∅, h0, by simp [phiProd]⟩
private theorem selbergOptWeight_abs_le_one_aux {F : Finset (Finset ℕ)}
    (h0 : ∅ ∈ F) (hdown : ∀ s ∈ F, ∀ r ⊆ s, r ∈ F) (hge2 : ∀ s ∈ F, ∀ p ∈ s, 2 ≤ p) {s : Finset ℕ} (hs : s ∈ F) : |selbergOptWeight F s| ≤ 1 := by
  unfold selbergOptWeight; have hG := selbergG_pos_aux h0 hge2; have hφs := phiProd_pos_aux (hge2 s hs)
  have hPs : 0 < ∏ p ∈ s, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast lt_of_lt_of_le (by norm_num) (hge2 s hs p hp)
  have hsum_nn : 0 ≤ ∑ r ∈ F.filter (fun r => s ⊆ r), (1 : ℚ) / phiProd (r \ s) := Finset.sum_nonneg fun r hr =>
    div_nonneg (by norm_num) (le_of_lt (phiProd_pos_aux fun p hp => hge2 r (Finset.mem_filter.mp hr).1 p (Finset.mem_sdiff.mp hp).1))
  rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (div_pos hPs hφs), abs_of_pos hG, abs_of_nonneg hsum_nn, div_mul_eq_mul_div, div_le_one hG]
  have hrat : (∏ p ∈ s, (p : ℚ)) / phiProd s = ∑ u ∈ s.powerset, (1 : ℚ) / phiProd u := by
    unfold phiProd; rw [← Finset.prod_div_distrib]
    have h1 : ∏ p ∈ s, (p : ℚ) / ((p - 1 : ℕ) : ℚ) = ∏ p ∈ s, (1 + (1 : ℚ) / ((p - 1 : ℕ) : ℚ)) := Finset.prod_congr rfl fun p hp => by
      have h2 := hge2 s hs p hp; have hne : ((p - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_sub_of_add_le h2)))
      rw [Nat.cast_sub (le_trans (by norm_num) h2), Nat.cast_one] at hne ⊢; field_simp [hne]; ring
    rw [h1, Finset.prod_one_add]; exact Finset.sum_congr rfl fun u _ => by rw [Finset.prod_div_distrib, Finset.prod_const_one]
  set dom := s.powerset ×ˢ F.filter (fun r => s ⊆ r); set g : Finset ℕ × Finset ℕ → Finset ℕ := fun ur => ur.1 ∪ (ur.2 \ s)
  have hprod_sum : (∑ u ∈ s.powerset, (1 : ℚ) / phiProd u) * (∑ r ∈ F.filter (fun r => s ⊆ r), (1 : ℚ) / phiProd (r \ s)) =
      ∑ ur ∈ dom, (fun w => (1 : ℚ) / phiProd w) (g ur) := by
    rw [Finset.sum_mul, Finset.sum_product]; refine Finset.sum_congr rfl fun u hu => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [one_div_mul_one_div]; congr 1; exact (Finset.prod_union (Disjoint.mono_left (Finset.mem_powerset.mp hu) Finset.disjoint_sdiff)).symm
  have hinj : Set.InjOn g (dom : Set (Finset ℕ × Finset ℕ)) := fun ⟨u₁, r₁⟩ h₁ ⟨u₂, r₂⟩ h₂ heq => by
    have hu1 := Finset.mem_powerset.mp (Finset.mem_product.mp h₁).1; have hr1 := (Finset.mem_filter.mp (Finset.mem_product.mp h₁).2).2
    have hu2 := Finset.mem_powerset.mp (Finset.mem_product.mp h₂).1; have hr2 := (Finset.mem_filter.mp (Finset.mem_product.mp h₂).2).2
    have heq_u : u₁ = u₂ := by simpa only [g, Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hu1, Finset.inter_eq_left.mpr hu2, Finset.sdiff_inter_self, Finset.union_empty] using congrArg (· ∩ s) heq
    have hd : r₁ \ s = r₂ \ s := by simpa only [g, Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hu1, Finset.sdiff_eq_empty_iff_subset.mpr hu2, Finset.empty_union, Finset.sdiff_idem] using congrArg (· \ s) heq
    exact Prod.ext heq_u (by rw [← Finset.union_sdiff_of_subset hr1, hd, Finset.union_sdiff_of_subset hr2])
  have hsub : dom.image g ⊆ F := Finset.image_subset_iff.mpr fun ⟨u, r⟩ hur => let ⟨hrF, hsr⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hur).2
    hdown r hrF (u ∪ (r \ s)) (Finset.union_subset (Finset.Subset.trans (Finset.mem_powerset.mp (Finset.mem_product.mp hur).1) hsr) Finset.sdiff_subset)
  rw [hrat, hprod_sum, ← Finset.sum_image (f := fun w => (1 : ℚ) / phiProd w) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun w hw _ => div_nonneg (by norm_num) (le_of_lt (phiProd_pos_aux (hge2 w hw)))
private theorem centeredShellDiscrepancy_abs_le_one (N M : ℕ) (hM : 0 < M) : |centeredShellDiscrepancy N M| ≤ 1 := by
  unfold centeredShellDiscrepancy; have hMq : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
  have h2 : ((N ^ 2 % M : ℕ) : ℚ) / (M : ℚ) ≤ 1 := (div_le_one hMq).mpr (by exact_mod_cast le_of_lt (Nat.mod_lt (N ^ 2) hM))
  have h4 : ((((N + 1) ^ 2 - 1) % M : ℕ) : ℚ) / (M : ℚ) ≤ 1 := (div_le_one hMq).mpr (by exact_mod_cast le_of_lt (Nat.mod_lt ((N + 1) ^ 2 - 1) hM))
  rw [abs_le]; constructor <;> linarith [show (0 : ℚ) ≤ ((N ^ 2 % M : ℕ) : ℚ) / (M : ℚ) by positivity,
    show (0 : ℚ) ≤ ((((N + 1) ^ 2 - 1) % M : ℕ) : ℚ) / (M : ℚ) by positivity]

-- SECTION 1: ALL-INDEX `3/8` TRIPLE FIBER & RADICAL-HARMONIC BOUND (`Run 30 A1`)

/-- Rational harmonic number `H_D = ∑_{n=1}^D 1 / n`. -/
def harmonicQ (D : ℕ) : ℚ := ∑ n ∈ Finset.Icc 1 D, (1 : ℚ) / (n : ℚ)
/-- Constructive family of squarefree prime subsets `r` with `∏ p ∈ r, p ≤ D`. -/
def squarefreeSubsets (D : ℕ) : Finset (Finset ℕ) := (((Finset.Icc 1 D).filter Nat.Prime).powerset).filter (fun r => ∏ p ∈ r, p ≤ D)
/-- **All-Index `3/8` Triple-Hit `Ω(x) ≤ 5` & `ω(x) ≤ 5` Cutoff (`Run 30 A1`):** reuses `22-M2.primeFactorsList_length_le_of_lt_pow`. -/
theorem three_eighths_b3_hit_omega_le_five {N y p₁ p₂ p₃ m x : ℕ}
    (hm0 : 0 < m) (hx : x = p₁ * p₂ * p₃ * m) (hhi : x ≤ (N + 1) ^ 2 - 1)
    (hp1 : Nat.Prime p₁) (hp2 : Nat.Prime p₂) (hp3 : Nat.Prime p₃)
    (hy1 : y < p₁) (hy2 : y < p₂) (hy3 : y < p₃) (hy : (N + 1) ^ 3 ≤ y ^ 8) (hrough : ∀ q : ℕ, Nat.Prime q → q ∣ m → y < q) :
    m < y ^ 3 ∧ m.primeFactorsList.length ≤ 2 ∧ x.primeFactorsList.length ≤ 5 ∧ x.primeFactors.card ≤ 5 := by
  have hlt_sq : y ^ 3 * m < (N + 1) ^ 2 := lt_of_le_of_lt (le_trans (Nat.mul_le_mul_right m (by
    rw [show y ^ 3 = y * y * y by ring]; exact Nat.mul_le_mul (Nat.mul_le_mul (le_of_lt hy1) (le_of_lt hy2)) (le_of_lt hy3))) (hx ▸ hhi))
    (Nat.sub_lt (by positivity) Nat.zero_lt_one)
  have hpow4 : (y ^ 3 * m) ^ 4 < (y ^ 3 * y ^ 3) ^ 4 :=
    calc (y ^ 3 * m) ^ 4 < ((N + 1) ^ 2) ^ 4 := Nat.pow_lt_pow_left hlt_sq (by norm_num)
      _ = (N + 1) ^ 8 := by ring
      _ ≤ (N + 1) ^ 9 := Nat.pow_le_pow_right (Nat.succ_pos N) (by norm_num)
      _ ≤ (y ^ 8) ^ 3 := by rw [show (N + 1) ^ 9 = ((N + 1) ^ 3) ^ 3 by ring]; exact Nat.pow_le_pow_left hy 3
      _ = (y ^ 3 * y ^ 3) ^ 4 := by ring
  have hm_lt : m < y ^ 3 := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_not_ge fun hge => not_lt_of_ge (Nat.pow_le_pow_left hge 4) hpow4)
  have hm_len := primeFactorsList_length_le_of_lt_pow hm0 (fun q hq hqm => le_of_lt (hrough q hq hqm)) hm_lt
  have hlen_x : x.primeFactorsList.length = 3 + m.primeFactorsList.length := by
    have h12 : p₁ * p₂ ≠ 0 := mul_ne_zero hp1.ne_zero hp2.ne_zero
    rw [hx, (Nat.perm_primeFactorsList_mul (mul_ne_zero h12 hp3.ne_zero) (Nat.ne_of_gt hm0)).length_eq, List.length_append,
      (Nat.perm_primeFactorsList_mul h12 hp3.ne_zero).length_eq, List.length_append, (Nat.perm_primeFactorsList_mul hp1.ne_zero hp2.ne_zero).length_eq,
      List.length_append, Nat.primeFactorsList_prime hp1, Nat.primeFactorsList_prime hp2, Nat.primeFactorsList_prime hp3]; simp
  exact ⟨hm_lt, hm_len, by linarith, le_trans (primeFactors_eq_toFinset x ▸ List.toFinset_card_le _) (by linarith)⟩
/-- **Triple Fiber Multiplicity Bound (`B_3 ≤ 10 * R_y`, `|Q| ≤ R_y`, `Run 30 A1`):** `Nat.choose 5 3 = 10`. -/
theorem three_eighths_b3_fiber_multiplicity_le_ten {R_y : Finset ℕ} {B Q : Finset (Finset ℕ × ℕ)}
    (hR : ∀ x ∈ R_y, x.primeFactors.card ≤ 5) (hB : ∀ tx ∈ B, tx.2 ∈ R_y ∧ tx.1 ∈ tx.2.primeFactors.powersetCard 3)
    (hQ : ∀ tx ∈ Q, tx.2 ∈ R_y) (hQ_uniq : ∀ a ∈ Q, ∀ b ∈ Q, a.2 = b.2 → a = b) :
    (∀ x ∈ R_y, (x.primeFactors.powersetCard 3).card ≤ 10) ∧ B.card ≤ 10 * R_y.card ∧ Q.card ≤ R_y.card := by
  have h10 : ∀ x ∈ R_y, (x.primeFactors.powersetCard 3).card ≤ 10 := fun x hx => by rw [Finset.card_powersetCard]; exact Nat.choose_le_choose 3 (hR x hx)
  have hBsub : B ⊆ R_y.biUnion (fun x => (x.primeFactors.powersetCard 3).image (fun t => (t, x))) := fun tx htx =>
    let ⟨hxR, ht⟩ := hB tx htx; Finset.mem_biUnion.mpr ⟨tx.2, hxR, Finset.mem_image.mpr ⟨tx.1, ht, Prod.eta tx⟩⟩
  have hBcard : B.card ≤ 10 * R_y.card := calc B.card ≤ (R_y.biUnion (fun x => (x.primeFactors.powersetCard 3).image (fun t => (t, x)))).card := Finset.card_le_card hBsub
    _ ≤ ∑ x ∈ R_y, ((x.primeFactors.powersetCard 3).image (fun t => (t, x))).card := Finset.card_biUnion_le
    _ ≤ ∑ x ∈ R_y, (x.primeFactors.powersetCard 3).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ ≤ ∑ _x ∈ R_y, 10 := Finset.sum_le_sum h10
    _ = 10 * R_y.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact ⟨h10, hBcard, Finset.card_le_card_of_injOn Prod.snd (fun tx htx => hQ tx htx) hQ_uniq⟩
/-- **Exact Radical-Fiber Truncated Euler Product & `1 / φ(r)` Bound (`Run 30 A1`):** reuses `22-M4.phiProd`. -/
theorem radical_fiber_inv_sum_eq_inv_phi (r : Finset ℕ) (hr : ∀ p ∈ r, Nat.Prime p) (D : ℕ) :
    (∏ p ∈ r, ∑ k ∈ Finset.Icc 1 D, (1 : ℚ) / (p : ℚ) ^ k = (∏ p ∈ r, (1 - (1 : ℚ) / (p : ℚ) ^ D)) / phiProd r) ∧
    (∑ n ∈ (Finset.Icc 1 D).filter (fun n => n.primeFactors = r), (1 : ℚ) / (n : ℚ) ≤ 1 / phiProd r) := by
  have hge2 : ∀ p ∈ r, 2 ≤ p := fun p hp => (hr p hp).two_le; have hφpos := phiProd_pos_aux hge2
  have hEq : ∏ p ∈ r, ∑ k ∈ Finset.Icc 1 D, (1 : ℚ) / (p : ℚ) ^ k = (∏ p ∈ r, (1 - (1 : ℚ) / (p : ℚ) ^ D)) / phiProd r := by
    rw [eq_div_iff (ne_of_gt hφpos), mul_comm]; unfold phiProd; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p hp => geom_sum_one_div_prime_pow p D (hge2 p hp)
  have hnum_le : ∏ p ∈ r, (1 - (1 : ℚ) / (p : ℚ) ^ D) ≤ 1 := prod_le_one_rat fun p hp =>
    ⟨by linarith [(div_le_one (show (0 : ℚ) < (p : ℚ) ^ D from pow_pos (Nat.cast_pos.mpr (hr p hp).pos) D)).mpr (one_le_pow₀ (by exact_mod_cast (hr p hp).one_le))],
     by linarith [show (0 : ℚ) ≤ (1 : ℚ) / (p : ℚ) ^ D by positivity]⟩
  exact ⟨hEq, le_trans (fiber_inv_sum_le_prod_geom r hr D) (hEq ▸ div_le_div_of_nonneg_right hnum_le (le_of_lt hφpos))⟩
/-- **Rational Harmonic Lower Bound on `selbergG` (`Run 30 A1`):** `H_D ≤ G(squarefreeSubsets D)`. -/
theorem selberg_G_ge_harmonic_D (D : ℕ) : harmonicQ D ≤ selbergG (squarefreeSubsets D) := by
  unfold harmonicQ selbergG
  have hmaps : ∀ n ∈ Finset.Icc 1 D, n.primeFactors ∈ squarefreeSubsets D := fun n hn => by
    obtain ⟨hn1, hnD⟩ := Finset.mem_Icc.mp hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun p hp => ?_, ?_⟩
    · obtain ⟨hp_pr, hpn, _⟩ := Nat.mem_primeFactors.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.one_le, le_trans (Nat.le_of_dvd hn1 hpn) hnD⟩, hp_pr⟩
    · exact le_trans (Nat.le_of_dvd hn1 (prod_primeDivisors_dvd (S := n.primeFactors) (u := n)
        (fun p hp => (Nat.mem_primeFactors.mp hp).1) |> fun h => by rwa [Finset.filter_true_of_mem fun p hp => (Nat.mem_primeFactors.mp hp).2.1] at h)) hnD
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  exact Finset.sum_le_sum fun r hr => (radical_fiber_inv_sum_eq_inv_phi r
    (fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hr).1 hp)).2) D).2
/-- **All-Index Rational Harmonic Selberg Bound (`Run 30 A1`):** combines `selberg_G_ge_harmonic_D` & `22-M4`. -/
theorem triple_residual_rational_harmonic_bound {N D y Q_card : ℕ} {R_y : Finset ℕ}
    (hD : 1 ≤ D) (hDy : D ≤ y) (hR : ∀ x ∈ R_y, x ∈ Finset.Ioc (N ^ 2) ((N + 1) ^ 2 - 1) ∧ ∀ p : ℕ, Nat.Prime p → p ≤ y → ¬ p ∣ x) (hQ : Q_card ≤ R_y.card) :
    (R_y.card : ℚ) ≤ (2 * N : ℚ) / harmonicQ D + (D ^ 2 : ℚ) ∧ (Q_card : ℚ) ≤ (2 * N : ℚ) / harmonicQ D + (D ^ 2 : ℚ) := by
  set P_D := (Finset.Icc 1 D).filter Nat.Prime; set F := squarefreeSubsets D
  have hF0 : ∅ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simpa using hD⟩
  have hFpr : ∀ s ∈ F, ∀ p ∈ s, Nat.Prime p := fun s hs p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1 hp)).2
  have hFge2 : ∀ s ∈ F, ∀ p ∈ s, 2 ≤ p := fun s hs p hp => (hFpr s hs p hp).two_le
  have hFdown : ∀ s ∈ F, ∀ r ⊆ s, r ∈ F := fun s hs r hrs => Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.trans hrs (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)),
     le_trans (Finset.prod_le_prod_of_subset_of_one_le hrs fun p hp _ => (hFpr s hs p hp).one_le) (Finset.mem_filter.mp hs).2⟩
  have hopt := selberg_optimal_weight_with_euler_ratio F hF0 hFdown hFge2
  set lam : Finset ℕ → ℚ := fun s => if s ∈ F then selbergOptWeight F s else 0
  have hR_le : R_y.card ≤ sieveCoprimeCount P_D (N ^ 2) ((N + 1) ^ 2 - 1) := Finset.card_le_card fun x hx =>
    let ⟨hxIoc, hxrough⟩ := hR x hx; Finset.mem_filter.mpr ⟨hxIoc, fun p hp => hxrough p (Finset.mem_filter.mp hp).2 (le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2 hDy)⟩
  have hsel := anchoredCore_selbergSq_singleSum_upper_bound ∅ P_D (Finset.disjoint_empty_left P_D)
    (fun p hp => (Finset.mem_filter.mp ((Finset.mem_union.mp hp).elim (fun h => False.elim (Finset.notMem_empty p h)) id)).2)
    lam (by simp [lam, hF0, hopt.1]) (N ^ 2) ((N + 1) ^ 2 - 1)
  simp only [Finset.empty_union] at hsel; have hFsub : F ⊆ P_D.powerset := Finset.filter_subset _ _
  have hsum_eq : ∑ s₁ ∈ P_D.powerset, ∑ s₂ ∈ P_D.powerset, lam s₁ * lam s₂ * (sieveCoprimeCount ∅ (N ^ 2 / ∏ p ∈ s₁ ∪ s₂, p) (((N + 1) ^ 2 - 1) / ∏ p ∈ s₁ ∪ s₂, p) : ℚ) =
      (2 * N : ℚ) * selbergQuadForm F (selbergOptWeight F) + ∑ s₁ ∈ F, ∑ s₂ ∈ F, selbergOptWeight F s₁ * selbergOptWeight F s₂ * centeredShellDiscrepancy N (∏ p ∈ s₁ ∪ s₂, p) := by
    rw [← Finset.sum_subset hFsub fun s₁ _ hs₁ => by simp [lam, hs₁]]
    have h1 : ∀ s₁ ∈ F, ∑ s₂ ∈ P_D.powerset, lam s₁ * lam s₂ * (sieveCoprimeCount ∅ (N ^ 2 / ∏ p ∈ s₁ ∪ s₂, p) (((N + 1) ^ 2 - 1) / ∏ p ∈ s₁ ∪ s₂, p) : ℚ) =
        ∑ s₂ ∈ F, ((2 * N : ℚ) * (selbergOptWeight F s₁ * selbergOptWeight F s₂ / ∏ p ∈ s₁ ∪ s₂, (p : ℚ)) + selbergOptWeight F s₁ * selbergOptWeight F s₂ * centeredShellDiscrepancy N (∏ p ∈ s₁ ∪ s₂, p)) := fun s₁ hs₁ => by
      rw [← Finset.sum_subset hFsub fun s₂ _ hs₂ => by simp [lam, hs₂]]; refine Finset.sum_congr rfl fun s₂ hs₂ => ?_; simp only [lam, hs₁, hs₂, ↓reduceIte]; set M := ∏ p ∈ s₁ ∪ s₂, p
      have hMpos : 0 < M := Finset.prod_pos fun p hp => ((Finset.mem_union.mp hp).elim (hFpr s₁ hs₁ p) (hFpr s₂ hs₂ p)).pos
      have hup : (N + 1) ^ 2 - 1 = N ^ 2 + 2 * N := by rw [show (N + 1) ^ 2 = N ^ 2 + 2 * N + 1 by ring, Nat.add_sub_cancel]
      rw [show sieveCoprimeCount ∅ (N ^ 2 / M) (((N + 1) ^ 2 - 1) / M) = ((N + 1) ^ 2 - 1) / M - N ^ 2 / M by unfold sieveCoprimeCount; simp [Nat.card_Ioc],
        Nat.cast_sub (Nat.div_le_div_right (hup ▸ Nat.le_add_right (N ^ 2) (2 * N)))]
      have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hMpos)
      have hlo : (M : ℚ) * ((N ^ 2 / M : ℕ) : ℚ) + ((N ^ 2 % M : ℕ) : ℚ) = (N ^ 2 : ℚ) := by exact_mod_cast Nat.div_add_mod (N ^ 2) M
      have hhi : (M : ℚ) * ((((N + 1) ^ 2 - 1) / M : ℕ) : ℚ) + ((((N + 1) ^ 2 - 1) % M : ℕ) : ℚ) = (N ^ 2 : ℚ) + (2 * N : ℚ) := by
        exact_mod_cast (show M * (((N + 1) ^ 2 - 1) / M) + ((N + 1) ^ 2 - 1) % M = N ^ 2 + 2 * N by rw [Nat.div_add_mod, hup])
      rw [show ((((N + 1) ^ 2 - 1) / M : ℕ) : ℚ) - ((N ^ 2 / M : ℕ) : ℚ) = (2 * N : ℚ) / (M : ℚ) + centeredShellDiscrepancy N M by unfold centeredShellDiscrepancy; field_simp [hMq]; linarith,
        show (M : ℚ) = ∏ p ∈ s₁ ∪ s₂, (p : ℚ) from Nat.cast_prod _ _]; ring
    rw [Finset.sum_congr rfl h1]; unfold selbergQuadForm; rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hFcard_nat : F.card ≤ D := by
    simpa [Nat.card_Icc] using Finset.card_le_card_of_injOn (fun r : Finset ℕ => ∏ p ∈ r, p)
      (fun r hr => Finset.mem_Icc.mpr ⟨Finset.prod_pos fun p hp => (hFpr r hr p hp).pos, (Finset.mem_filter.mp hr).2⟩)
      (fun r₁ h₁ r₂ h₂ heq => by dsimp only at heq; rw [← prod_primes_primeFactors (hFpr r₁ h₁), heq, prod_primes_primeFactors (hFpr r₂ h₂)])
  have hFcard : (F.card : ℚ) ≤ (D : ℚ) := by exact_mod_cast hFcard_nat
  have herr : ∑ s₁ ∈ F, ∑ s₂ ∈ F, selbergOptWeight F s₁ * selbergOptWeight F s₂ * centeredShellDiscrepancy N (∏ p ∈ s₁ ∪ s₂, p) ≤ (D ^ 2 : ℚ) :=
    calc ∑ s₁ ∈ F, ∑ s₂ ∈ F, selbergOptWeight F s₁ * selbergOptWeight F s₂ * centeredShellDiscrepancy N (∏ p ∈ s₁ ∪ s₂, p)
        ≤ ∑ _s₁ ∈ F, ∑ _s₂ ∈ F, (1 : ℚ) := Finset.sum_le_sum fun s₁ hs₁ => Finset.sum_le_sum fun s₂ hs₂ => by
            have hMpos : 0 < ∏ p ∈ s₁ ∪ s₂, p := Finset.prod_pos fun p hp => ((Finset.mem_union.mp hp).elim (hFpr s₁ hs₁ p) (hFpr s₂ hs₂ p)).pos
            have h1 := selbergOptWeight_abs_le_one_aux hF0 hFdown hFge2 hs₁; have h2 := selbergOptWeight_abs_le_one_aux hF0 hFdown hFge2 hs₂
            have h3 := centeredShellDiscrepancy_abs_le_one N (∏ p ∈ s₁ ∪ s₂, p) hMpos
            have h12 : |selbergOptWeight F s₁| * |selbergOptWeight F s₂| ≤ 1 := by nlinarith [abs_nonneg (selbergOptWeight F s₁), abs_nonneg (selbergOptWeight F s₂)]
            exact le_trans (le_abs_self _) (by rw [abs_mul, abs_mul]; nlinarith [abs_nonneg (selbergOptWeight F s₁), abs_nonneg (selbergOptWeight F s₂), abs_nonneg (centeredShellDiscrepancy N (∏ p ∈ s₁ ∪ s₂, p))])
      _ = (F.card : ℚ) ^ 2 := by simp [sq]
      _ ≤ (D ^ 2 : ℚ) := by nlinarith
  have hHpos : 0 < harmonicQ D := Finset.sum_pos' (fun _ _ => by positivity) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hD⟩, by norm_num⟩
  have hmain : (2 * N : ℚ) * selbergQuadForm F (selbergOptWeight F) ≤ (2 * N : ℚ) / harmonicQ D := by
    rw [hopt.2.1, mul_one_div]; exact div_le_div_of_nonneg_left (by positivity) hHpos (selberg_G_ge_harmonic_D D)
  have hR_bound : (R_y.card : ℚ) ≤ (2 * N : ℚ) / harmonicQ D + (D ^ 2 : ℚ) := le_trans (by exact_mod_cast hR_le) (le_trans (hsum_eq ▸ hsel) (add_le_add hmain herr))
  exact ⟨hR_bound, le_trans (by exact_mod_cast hQ) hR_bound⟩

-- SECTION 2: CORRECTED CARDANO CENTERED-CUBIC SPREAD & ALL-INDEX `LHH/HHH` PRIMALITY (`Run 31 B` + `H3`)

/-- **Corrected Cardano Centered-Cubic Spread Identity (`Run 31 B` / `#319`):** exact `-3` (`27 a = S³ - 3 S Δ₂ + Δ₃`). -/
theorem cardano_centered_cubic_triple_spread_int (p₁ p₂ p₃ : ℤ) :
    let S := p₁ + p₂ + p₃; let e₂ := p₁ * p₂ + p₂ * p₃ + p₃ * p₁
    let twoΔ₂ := (p₁ - p₂) ^ 2 + (p₂ - p₃) ^ 2 + (p₃ - p₁) ^ 2; let Δ₃ := (3 * p₁ - S) * (3 * p₂ - S) * (3 * p₃ - S)
    54 * (p₁ * p₂ * p₃) = 2 * S ^ 3 - 3 * S * twoΔ₂ + 2 * Δ₃ ∧ twoΔ₂ = 2 * (S ^ 2 - 3 * e₂) ∧
    (∀ Δ₂ : ℤ, twoΔ₂ = 2 * Δ₂ → 27 * (p₁ * p₂ * p₃) = S ^ 3 - 3 * S * Δ₂ + Δ₃) := by
  dsimp only; refine ⟨by ring, by ring, fun Δ₂ hΔ => ?_⟩
  have h54 : 54 * (p₁ * p₂ * p₃) = 2 * (p₁ + p₂ + p₃) ^ 3 - 3 * (p₁ + p₂ + p₃) * ((p₁ - p₂) ^ 2 + (p₂ - p₃) ^ 2 + (p₃ - p₁) ^ 2) +
      2 * ((3 * p₁ - (p₁ + p₂ + p₃)) * (3 * p₂ - (p₁ + p₂ + p₃)) * (3 * p₃ - (p₁ + p₂ + p₃))) := by ring
  rw [hΔ] at h54; linarith
/-- **All-Index `LHH` & `HHH` Cofactor Primality (`Run 31 B2`):** proves `m < y²` and `Nat.Prime m`. -/
theorem three_eighths_upperTwoClasses_cofactor_prime {N y p₁ p₂ p₃ m : ℕ}
    (hN : 1 ≤ N) (hm2 : 2 ≤ m) (hhi : p₁ * p₂ * p₃ * m ≤ (N + 1) ^ 2 - 1) (hy1 : y < p₁)
    (hp2 : (N + 1) ^ 7 ≤ p₂ ^ 16) (hp3 : (N + 1) ^ 7 ≤ p₃ ^ 16) (hy : (N + 1) ^ 3 ≤ y ^ 8) (hrough : ∀ q : ℕ, Nat.Prime q → q ∣ m → y < q) :
    m < y ^ 2 ∧ Nat.Prime m := by
  have _ := hN; have hlt : p₁ * p₂ * p₃ * m < (N + 1) ^ 2 := lt_of_le_of_lt hhi (Nat.sub_lt (by positivity) Nat.zero_lt_one)
  have h16 : (y * m) ^ 16 * (N + 1) ^ 14 < (N + 1) ^ 18 * (N + 1) ^ 14 :=
    calc (y * m) ^ 16 * (N + 1) ^ 14 = y ^ 16 * (N + 1) ^ 7 * (N + 1) ^ 7 * m ^ 16 := by ring
      _ ≤ (p₁ * p₂ * p₃ * m) ^ 16 := by rw [show (p₁ * p₂ * p₃ * m) ^ 16 = p₁ ^ 16 * p₂ ^ 16 * p₃ ^ 16 * m ^ 16 by ring]
                                        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (le_of_lt hy1) 16) hp2) hp3)
      _ < (N + 1) ^ 18 * (N + 1) ^ 14 := by rw [show (N + 1) ^ 18 * (N + 1) ^ 14 = ((N + 1) ^ 2) ^ 16 by ring]; exact Nat.pow_lt_pow_left hlt (by norm_num)
  have hym16 : (y * m) ^ 16 < (y * y ^ 2) ^ 16 := calc (y * m) ^ 16 < (N + 1) ^ 18 := Nat.lt_of_mul_lt_mul_right h16
    _ ≤ (y ^ 8) ^ 6 := by rw [show (N + 1) ^ 18 = ((N + 1) ^ 3) ^ 6 by ring]; exact Nat.pow_le_pow_left hy 6
    _ = (y * y ^ 2) ^ 16 := by ring
  have hm_lt : m < y ^ 2 := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_not_ge fun hge => not_lt_of_ge (Nat.pow_le_pow_left hge 16) hym16)
  refine ⟨hm_lt, by by_contra hnp; have hyq := hrough m.minFac (Nat.minFac_prime (Nat.ne_of_gt (lt_of_lt_of_le Nat.one_lt_two hm2))) (Nat.minFac_dvd m)
                    exact not_lt_of_ge (Nat.minFac_sq_le_self (lt_of_lt_of_le (by norm_num) hm2) hnp) (lt_trans hm_lt (Nat.pow_lt_pow_left hyq (by norm_num)))⟩
/-- **Concrete `LLH` Composite Cofactor Witness (`Run 31 B2`, `N = 48,925`):** `61·67·113·(71·73)`. -/
theorem llh_composite_cofactor_witness_48925 :
    48925 ^ 2 < 61 * 67 * 113 * (71 * 73) ∧ 61 * 67 * 113 * (71 * 73) ≤ (48925 + 1) ^ 2 - 1 ∧ (48925 + 1) ^ 3 ≤ 59 ^ 8 ∧
    61 ^ 16 < (48925 + 1) ^ 7 ∧ 67 ^ 16 < (48925 + 1) ^ 7 ∧ (48925 + 1) ^ 7 ≤ 113 ^ 16 ∧ 59 < 71 ∧ 59 < 73 ∧ ¬ Nat.Prime (71 * 73) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Nat.not_prime_mul (by norm_num) (by norm_num)⟩

-- SECTION 3: GOLDBACH `E^{1/4}` QUARTIC CUTOFF, SHIELD EXPONENT, DEPTH-1/3 & PHASE-BLIND FLOOR (`Run 31 C` + `Run 32 B`)

/-- **Goldbach `E^{1/4}` Quartic Cutoff (`Run 31 C`):** reuses `22-M2.primeFactorsList_length_le_of_lt_pow`. -/
theorem goldbach_quartic_cofactor_omega_le_three {u E y : ℕ} (hu0 : 0 < u) (huE : u < E) (hEy : E ≤ y ^ 4)
    (hrough : ∀ p : ℕ, Nat.Prime p → p ∣ u → y ≤ p) : u.primeFactorsList.length ≤ 3 :=
  primeFactorsList_length_le_of_lt_pow hu0 hrough (lt_of_lt_of_le huE hEy)
/-- **Goldbach Quartic Middle-Divisor Cutoff:** directly reuses `22-M2.distinct_primeDivisors_card_le_of_lt_pow`. -/
theorem goldbach_quartic_middle_divisors_card_le_three {P_mid : Finset ℕ} {u E y : ℕ} (hP : ∀ p ∈ P_mid, Nat.Prime p)
    (hmin : ∀ p ∈ P_mid, y ≤ p) (hu0 : 0 < u) (huE : u < E) (hEy : E ≤ y ^ 4) : (P_mid.filter (fun p => p ∣ u)).card ≤ 3 :=
  distinct_primeDivisors_card_le_of_lt_pow hP hmin hu0 (lt_of_lt_of_le huE hEy)
/-- **General Goldbach Shield Exponent Theorem (`Run 32 B2 L248`):** `E ≤ q_E^h` (`2 ≤ h`) forces `Ω(E - p) < h`. -/
theorem goldbach_shield_general_exponent_omega_lt {E p u q_E h : ℕ}
    (hmin : ∀ r : ℕ, Nat.Prime r → r < q_E → r ∣ E) (hp : Nat.Prime p) (hp_gt : Nat.sqrt E < p)
    (hp_lt : p < E) (hu : u = E - p) (hEq : E ≤ q_E ^ h) (hh : 2 ≤ h) :
    (¬ Nat.Prime u → ∀ t : ℕ, Nat.Prime t → t ∣ u → q_E ≤ t) ∧
    (¬ p ∣ E → ∀ t : ℕ, Nat.Prime t → t ∣ u → q_E ≤ t) ∧ u.primeFactorsList.length < h := by
  have hu0 : 0 < u := hu ▸ Nat.sub_pos_of_lt hp_lt; have hup_eq : u + p = E := hu ▸ Nat.sub_add_cancel (le_of_lt hp_lt)
  have huE : u < E := hu ▸ Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le p) hp_lt) hp.pos
  have hdvd_eq_p : ∀ r : ℕ, Nat.Prime r → r ∣ u → r < q_E → r = p := fun r hr hru hrq =>
    (Nat.prime_dvd_prime_iff_eq hr hp).mp ((Nat.dvd_add_right hru).mp (hup_eq ▸ hmin r hr hrq))
  have hcomp_rough : ¬ Nat.Prime u → ∀ t : ℕ, Nat.Prime t → t ∣ u → q_E ≤ t := fun hnp t ht htu => by
    have hu1 : u ≠ 1 := fun h1 => ht.ne_one (Nat.dvd_one.mp (h1 ▸ htu))
    have hr_lt_p : u.minFac < p := lt_of_le_of_lt (Nat.le_sqrt.mpr (le_of_lt (lt_of_le_of_lt (sq u.minFac ▸ Nat.minFac_sq_le_self hu0 hnp) huE))) hp_gt
    exact le_trans (Nat.le_of_not_lt fun hlt => Nat.ne_of_lt hr_lt_p (hdvd_eq_p u.minFac (Nat.minFac_prime hu1) (Nat.minFac_dvd u) hlt)) (Nat.minFac_le_of_dvd ht.two_le htu)
  refine ⟨hcomp_rough, fun hnd t ht htu => Nat.le_of_not_lt fun hlt => hnd (hdvd_eq_p t ht htu hlt ▸ hmin t ht hlt), ?_⟩
  by_cases hpr : Nat.Prime u
  · rw [Nat.primeFactorsList_prime hpr]; exact lt_of_lt_of_le Nat.one_lt_two hh
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_trans (by norm_num : 1 ≤ 2) hh); rw [hk, add_comm 1 k] at hEq ⊢
    exact Nat.lt_succ_of_le (primeFactorsList_length_le_of_lt_pow hu0 (hcomp_rough hpr) (lt_of_lt_of_le huE hEq))
/-- **Zero-Choice Shield Exponent Witnesses (`Run 31 C` / `Run 32 B2`):** `60,060`, `60,062`, `510,510`. -/
theorem goldbach_shield_witnesses_60060_60062_510510 :
    (60060 ≤ 17 ^ 4 ∧ 17 ^ 4 = 83521) ∧ (3 ^ 10 = 59049 ∧ 3 ^ 10 < 60062 ∧ 60062 - 1013 = 3 ^ 10 ∧ 60062 ≤ 3 ^ 11) ∧
    (19 ^ 4 < 510510 ∧ 510510 ≤ 19 ^ 5 ∧ 19 ^ 5 = 2476099) :=
  ⟨⟨Nat.le_add_right 60060 23461, rfl⟩, ⟨rfl, Nat.lt_add_of_pos_right (Nat.succ_pos 1012), rfl, Nat.le_add_right 60062 117085⟩,
   ⟨Nat.lt_add_of_pos_right (Nat.succ_pos 380188), Nat.le_add_right 510510 1965589, rfl⟩⟩
/-- **Pointwise Goldbach Depth-1 Lower Bound & Exact Depth-3 Recovery (`Run 31 C`):** `k ≤ 3`. -/
theorem goldbach_depth1_lower_bound_and_depth3_exact {k : ℕ} (hk : k ≤ 3) :
    (1 - (k : ℤ)) ≤ (if k = 0 then (1 : ℤ) else 0) ∧
    (if k = 0 then (1 : ℤ) else 0) - (1 - (k : ℤ)) = (if k = 2 then (1 : ℤ) else if k = 3 then 2 else 0) ∧
    1 - (k : ℤ) + (Nat.choose k 2 : ℤ) - (Nat.choose k 3 : ℤ) = (if k = 0 then (1 : ℤ) else 0) := by
  rcases k with _ | _ | _ | _ | k <;> first | linarith | simp [Nat.choose]
/-- **Finset-Sum Goldbach Depth-1 Deficit (`W - L₁ = S + R + 2 T`) & Depth-3 Recovery (`W₃ = W`).** -/
theorem goldbach_depth1_deficit_and_depth3_finset_sum (U : Finset ℕ) (k : ℕ → ℕ) (isSemi : ℕ → Bool) (hk : ∀ u ∈ U, k u ≤ 3) :
    let W : ℤ := ((U.filter (fun u => k u = 0)).card : ℤ); let L₁ : ℤ := (U.card : ℤ) - ∑ u ∈ U, (k u : ℤ)
    let S : ℤ := ((U.filter (fun u => k u = 2 ∧ isSemi u = true)).card : ℤ); let R : ℤ := ((U.filter (fun u => k u = 2 ∧ isSemi u = false)).card : ℤ)
    let T : ℤ := ((U.filter (fun u => k u = 3)).card : ℤ); let W₃ : ℤ := ∑ u ∈ U, (1 - (k u : ℤ) + (Nat.choose (k u) 2 : ℤ) - (Nat.choose (k u) 3 : ℤ))
    L₁ ≤ W ∧ W - L₁ = S + R + 2 * T ∧ W₃ = W := by
  dsimp only; have hW : ((U.filter (fun u => k u = 0)).card : ℤ) = ∑ u ∈ U, (if k u = 0 then (1 : ℤ) else 0) := by rw [Finset.sum_boole]
  have hL : (U.card : ℤ) - ∑ u ∈ U, (k u : ℤ) = ∑ u ∈ U, (1 - (k u : ℤ)) := by rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2split : ((U.filter (fun u => k u = 2)).card : ℤ) = ((U.filter (fun u => k u = 2 ∧ isSemi u = true)).card : ℤ) +
      ((U.filter (fun u => k u = 2 ∧ isSemi u = false)).card : ℤ) := by
    simp_rw [← Finset.sum_boole]; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => by cases isSemi u <;> by_cases h : k u = 2 <;> simp [h]
  refine ⟨by rw [hL, hW]; exact Finset.sum_le_sum fun u hu => (goldbach_depth1_lower_bound_and_depth3_exact (hk u hu)).1, ?_,
    by rw [hW]; exact Finset.sum_congr rfl fun u hu => (goldbach_depth1_lower_bound_and_depth3_exact (hk u hu)).2.2⟩
  rw [hW, hL, ← Finset.sum_sub_distrib, ← h2split, ← Finset.sum_boole, ← Finset.sum_boole, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_; rw [(goldbach_depth1_lower_bound_and_depth3_exact (hk u hu)).2.1]; by_cases h2 : k u = 2 <;> by_cases h3 : k u = 3 <;> simp [h2, h3]
/-- **Double-Middle Semiprime Lower Bound (`Run 31 C`):** `u = r * s`, `E ≤ 2 u`, `r ≤ s ≤ z` force `E ≤ 2 r z`. -/
theorem goldbach_double_middle_semiprime_lower_bound {E u r s z : ℕ} (hu : u = r * s) (hEu : E ≤ 2 * u) (hrs : r ≤ s) (hsz : s ≤ z) :
    E ≤ 2 * r * z ∧ r ≤ z := ⟨by rw [show 2 * r * z = 2 * (r * z) by ring]; exact le_trans (hu ▸ hEu) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left r hsz)), le_trans hrs hsz⟩
/-- **Phase-Blind Max-Residue Goldbach Floor (`Run 32 B L158`):** `∑ maxRes < N_y` forces `0 < N_y - ∑ h`. -/
theorem goldbach_phaseBlind_maxResidue_floor {Q : Finset ℕ} {h maxRes : ℕ → ℕ} {N_y : ℕ} (hle : ∀ q ∈ Q, h q ≤ maxRes q) (hlt : ∑ q ∈ Q, maxRes q < N_y) :
    0 < (N_y : ℤ) - ∑ q ∈ Q, (h q : ℤ) := by
  have hsum : ∑ q ∈ Q, (h q : ℤ) ≤ ∑ q ∈ Q, (maxRes q : ℤ) := Finset.sum_le_sum fun q hq => Int.ofNat_le.mpr (hle q hq)
  linarith [show ∑ q ∈ Q, (maxRes q : ℤ) < (N_y : ℤ) by exact_mod_cast hlt]
/-- **Pure-`ℚ` Zero-Sum Residue Variance Max Bound (`Run 32 B L158`):** Cauchy–Schwarz ceiling in `ℚ`. -/
theorem goldbach_residue_variance_max_bound {s : ℕ} (hs : 2 ≤ s) (n : Fin s → ℚ) {N_y : ℚ} (hsum : ∑ b : Fin s, n b = N_y) :
    ∀ b₀ : Fin s, ((s : ℚ) * n b₀ - N_y) ^ 2 ≤ ((s : ℚ) - 1) * ((s : ℚ) * (∑ b : Fin s, (n b) ^ 2) - N_y ^ 2) := by
  intro b₀; set d : Fin s → ℚ := fun b => (s : ℚ) * n b - N_y; set S' : Finset (Fin s) := Finset.univ.erase b₀
  have hspos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hs
  have hScard : (S'.card : ℚ) = (s : ℚ) - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ b₀), Finset.card_fin, Nat.cast_sub (le_trans (by norm_num) hs), Nat.cast_one]
  have hd_sum : ∑ b : Fin s, d b = 0 := by simp only [d, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hd_S' : ∑ b ∈ S', d b = -d b₀ := by linarith [Finset.add_sum_erase Finset.univ d (Finset.mem_univ b₀)]
  have hd_sq : ∑ b : Fin s, (d b) ^ 2 = (s : ℚ) * ((s : ℚ) * (∑ b : Fin s, (n b) ^ 2) - N_y ^ 2) := by
    simp_rw [show ∀ b : Fin s, (d b) ^ 2 = (s : ℚ) ^ 2 * (n b) ^ 2 - 2 * (s : ℚ) * N_y * n b + N_y ^ 2 from fun _ => by simp only [d]; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hcs : (∑ b ∈ S', d b) ^ 2 ≤ (S'.card : ℚ) * (∑ b ∈ S', (d b) ^ 2) := by
    have hnn : (0 : ℚ) ≤ ∑ a ∈ S', ∑ b ∈ S', (d a - d b) ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hid : ∑ a ∈ S', ∑ b ∈ S', (d a - d b) ^ 2 = 2 * (S'.card : ℚ) * (∑ a ∈ S', (d a) ^ 2) - 2 * (∑ a ∈ S', d a) ^ 2 := by
      simp_rw [show ∀ a b : Fin s, (d a - d b) ^ 2 = (d a) ^ 2 - 2 * (d a * d b) + (d b) ^ 2 from fun _ _ => by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    linarith
  have hsplit_sq := Finset.add_sum_erase Finset.univ (fun b => (d b) ^ 2) (Finset.mem_univ b₀)
  rw [hd_S', hScard] at hcs; nlinarith

-- SECTION 4: COMPACT PILLAR-15 EXPORT BUNDLE (`def`, NOT `abbrev`)

/-- Compact Pillar-15 export bundle (`def`, not `abbrev`, for Capstone `.olean` budget). -/
def Pillar15TripleFiberCardanoAndGoldbachQuarticBundle : Prop :=
  (∀ {N y p₁ p₂ p₃ m x : ℕ}, 0 < m → x = p₁ * p₂ * p₃ * m → x ≤ (N + 1) ^ 2 - 1 → Nat.Prime p₁ → Nat.Prime p₂ → Nat.Prime p₃ →
      y < p₁ → y < p₂ → y < p₃ → (N + 1) ^ 3 ≤ y ^ 8 → (∀ q : ℕ, Nat.Prime q → q ∣ m → y < q) →
      m < y ^ 3 ∧ m.primeFactorsList.length ≤ 2 ∧ x.primeFactorsList.length ≤ 5 ∧ x.primeFactors.card ≤ 5) ∧
  (∀ {R_y : Finset ℕ} {B Q : Finset (Finset ℕ × ℕ)}, (∀ x ∈ R_y, x.primeFactors.card ≤ 5) → (∀ tx ∈ B, tx.2 ∈ R_y ∧ tx.1 ∈ tx.2.primeFactors.powersetCard 3) →
      (∀ tx ∈ Q, tx.2 ∈ R_y) → (∀ a ∈ Q, ∀ b ∈ Q, a.2 = b.2 → a = b) → (∀ x ∈ R_y, (x.primeFactors.powersetCard 3).card ≤ 10) ∧ B.card ≤ 10 * R_y.card ∧ Q.card ≤ R_y.card) ∧
  (∀ D : ℕ, harmonicQ D ≤ selbergG (squarefreeSubsets D)) ∧
  (∀ {N D y Q_card : ℕ} {R_y : Finset ℕ}, 1 ≤ D → D ≤ y → (∀ x ∈ R_y, x ∈ Finset.Ioc (N ^ 2) ((N + 1) ^ 2 - 1) ∧ ∀ p : ℕ, Nat.Prime p → p ≤ y → ¬ p ∣ x) →
      Q_card ≤ R_y.card → (R_y.card : ℚ) ≤ (2 * N : ℚ) / harmonicQ D + (D ^ 2 : ℚ) ∧ (Q_card : ℚ) ≤ (2 * N : ℚ) / harmonicQ D + (D ^ 2 : ℚ)) ∧
  (∀ p₁ p₂ p₃ : ℤ, let S := p₁ + p₂ + p₃; let e₂ := p₁ * p₂ + p₂ * p₃ + p₃ * p₁; let twoΔ₂ := (p₁ - p₂) ^ 2 + (p₂ - p₃) ^ 2 + (p₃ - p₁) ^ 2
      let Δ₃ := (3 * p₁ - S) * (3 * p₂ - S) * (3 * p₃ - S); 54 * (p₁ * p₂ * p₃) = 2 * S ^ 3 - 3 * S * twoΔ₂ + 2 * Δ₃ ∧ twoΔ₂ = 2 * (S ^ 2 - 3 * e₂) ∧
      (∀ Δ₂ : ℤ, twoΔ₂ = 2 * Δ₂ → 27 * (p₁ * p₂ * p₃) = S ^ 3 - 3 * S * Δ₂ + Δ₃)) ∧
  (∀ {N y p₁ p₂ p₃ m : ℕ}, 1 ≤ N → 2 ≤ m → p₁ * p₂ * p₃ * m ≤ (N + 1) ^ 2 - 1 → y < p₁ → (N + 1) ^ 7 ≤ p₂ ^ 16 → (N + 1) ^ 7 ≤ p₃ ^ 16 →
      (N + 1) ^ 3 ≤ y ^ 8 → (∀ q : ℕ, Nat.Prime q → q ∣ m → y < q) → m < y ^ 2 ∧ Nat.Prime m) ∧
  (48925 ^ 2 < 61 * 67 * 113 * (71 * 73) ∧ 61 * 67 * 113 * (71 * 73) ≤ (48925 + 1) ^ 2 - 1 ∧ (48925 + 1) ^ 3 ≤ 59 ^ 8 ∧
      61 ^ 16 < (48925 + 1) ^ 7 ∧ 67 ^ 16 < (48925 + 1) ^ 7 ∧ (48925 + 1) ^ 7 ≤ 113 ^ 16 ∧ 59 < 71 ∧ 59 < 73 ∧ ¬ Nat.Prime (71 * 73)) ∧
  (∀ {u E y : ℕ}, 0 < u → u < E → E ≤ y ^ 4 → (∀ p : ℕ, Nat.Prime p → p ∣ u → y ≤ p) → u.primeFactorsList.length ≤ 3) ∧
  (∀ {E p u q_E h : ℕ}, (∀ r : ℕ, Nat.Prime r → r < q_E → r ∣ E) → Nat.Prime p → Nat.sqrt E < p → p < E → u = E - p → E ≤ q_E ^ h → 2 ≤ h →
      (¬ Nat.Prime u → ∀ t : ℕ, Nat.Prime t → t ∣ u → q_E ≤ t) ∧ (¬ p ∣ E → ∀ t : ℕ, Nat.Prime t → t ∣ u → q_E ≤ t) ∧ u.primeFactorsList.length < h) ∧
  ((60060 ≤ 17 ^ 4 ∧ 17 ^ 4 = 83521) ∧ (3 ^ 10 = 59049 ∧ 3 ^ 10 < 60062 ∧ 60062 - 1013 = 3 ^ 10 ∧ 60062 ≤ 3 ^ 11) ∧
      (19 ^ 4 < 510510 ∧ 510510 ≤ 19 ^ 5 ∧ 19 ^ 5 = 2476099)) ∧
  (∀ {k : ℕ}, k ≤ 3 → (1 - (k : ℤ)) ≤ (if k = 0 then (1 : ℤ) else 0) ∧ (if k = 0 then (1 : ℤ) else 0) - (1 - (k : ℤ)) = (if k = 2 then (1 : ℤ) else if k = 3 then 2 else 0) ∧
      1 - (k : ℤ) + (Nat.choose k 2 : ℤ) - (Nat.choose k 3 : ℤ) = (if k = 0 then (1 : ℤ) else 0)) ∧
  (∀ {E u r s z : ℕ}, u = r * s → E ≤ 2 * u → r ≤ s → s ≤ z → E ≤ 2 * r * z ∧ r ≤ z) ∧
  (∀ {Q : Finset ℕ} {h maxRes : ℕ → ℕ} {N_y : ℕ}, (∀ q ∈ Q, h q ≤ maxRes q) → ∑ q ∈ Q, maxRes q < N_y → 0 < (N_y : ℤ) - ∑ q ∈ Q, (h q : ℤ)) ∧
  (∀ {s : ℕ}, 2 ≤ s → ∀ (n : Fin s → ℚ) {N_y : ℚ}, ∑ b : Fin s, n b = N_y →
      ∀ b₀ : Fin s, ((s : ℚ) * n b₀ - N_y) ^ 2 ≤ ((s : ℚ) - 1) * ((s : ℚ) * (∑ b : Fin s, (n b) ^ 2) - N_y ^ 2))
/-- Unconditional proof of `Pillar15TripleFiberCardanoAndGoldbachQuarticBundle`. -/
theorem pillar15TripleFiberCardanoAndGoldbachQuarticBundle_holds : Pillar15TripleFiberCardanoAndGoldbachQuarticBundle :=
  ⟨three_eighths_b3_hit_omega_le_five, three_eighths_b3_fiber_multiplicity_le_ten, selberg_G_ge_harmonic_D,
   triple_residual_rational_harmonic_bound, cardano_centered_cubic_triple_spread_int, three_eighths_upperTwoClasses_cofactor_prime,
   llh_composite_cofactor_witness_48925, goldbach_quartic_cofactor_omega_le_three, goldbach_shield_general_exponent_omega_lt,
   goldbach_shield_witnesses_60060_60062_510510, goldbach_depth1_lower_bound_and_depth3_exact,
   goldbach_double_middle_semiprime_lower_bound, goldbach_phaseBlind_maxResidue_floor, goldbach_residue_variance_max_bound⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
