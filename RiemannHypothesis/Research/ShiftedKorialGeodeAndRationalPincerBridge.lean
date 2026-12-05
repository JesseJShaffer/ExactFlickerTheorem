module

public import RiemannHypothesis.Research.UniversalOrderKFussCatalanAndBringJerrardBridge
public import Goldbach.Research.PairedContinuation.RSCCubicGeodeCollapseAndPillar17BundleBridge
public import Topologies.EuclideanFractionSignatures

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ShiftedKorialGeodeAndRationalPincerBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures (FractionPair)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge (korial)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.RSCCubicGeodeCollapseAndPillar17BundleBridge
  (rsc_characteristic_cubic_roots_and_disc_nonneg primeEx_geode_collapse_to_fuss_catalan_and_mur_integral)
open ExactFlickerTheorem.RiemannHypothesis.Research.UniversalOrderKFussCatalanAndBringJerrardBridge
  (orderKFussCatalan orderKFussCatalanTerm orderKFussCatalanSolver orderKFussCatalanPartial
    orderKFussCatalan_succ_lt_mul orderKFussCatalan_tail_bound bringJerrard_quintic_convergence_and_tail)

/-! # `V3.1-RH-02` — Shifted K-orial Geode Majorants, `RationalPincer` Brackets & `#085` Lemniscates -/

-- Section 1: `Option B` Pure-Rational K-orial Shifted Hyper-Catalan Geode Step & Majorant Tails

/-- Rising K-orial product `∏_{i=0}^{L-1} (a + i) = (a + L - 1)! / (a - 1)!`. -/
def korialProduct (a L : ℕ) : ℕ := ∏ i ∈ Finset.range L, (a + i)

/-- Exact factorial identity, positivity, `korial` equality, and order-`k` Fuss–Catalan quotient link. -/
theorem korialProduct_mul_factorial {a : ℕ} (ha : 1 ≤ a) (L : ℕ) {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (a - 1).factorial * korialProduct a L = (a + L - 1).factorial ∧ 0 < korialProduct a L ∧
      korialProduct a L = korial a L ∧
      ((k - 1) * n + 1) * n.factorial * orderKFussCatalan k n = korialProduct ((k - 1) * n + 1) n := by
  have hfac : (a - 1).factorial * korialProduct a L = (a + L - 1).factorial := by
    induction L with
    | zero => simp [korialProduct]
    | succ m ih =>
        have hstep : a + m = (a + m - 1) + 1 := (Nat.sub_add_cancel (by linarith)).symm
        have hsub : a + (m + 1) - 1 = (a + m - 1) + 1 := by rw [show a + (m + 1) = (a + m) + 1 by ring, Nat.add_sub_cancel]; exact hstep
        unfold korialProduct at ih ⊢
        rw [Finset.prod_range_succ, ← mul_assoc, ih, hsub, Nat.factorial_succ, ← hstep, mul_comm]
  exact ⟨hfac, Finset.prod_pos fun i _ => by linarith, rfl,
    (primeEx_geode_collapse_to_fuss_catalan_and_mur_integral 0 0 0 (by norm_num) hk n 0 0 0 0).2.2.2.2.1⟩

/-- Polynomial evaluation, formal first derivative, quadratic remainder, and shifted Taylor/K-orial step. -/
def polyEval {R : Type*} [CommRing R] (c : ℕ → R) (d : ℕ) (x : R) : R := ∑ k ∈ Finset.range (d + 1), c k * x ^ k
def polyDerivEval {R : Type*} [CommRing R] (c : ℕ → R) (d : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.range d, ((k + 1 : ℕ) : R) * c (k + 1) * x ^ k
def shiftedPolyRem {R : Type*} [CommRing R] (c : ℕ → R) (d : ℕ) (a δ : R) : R :=
  ∑ k ∈ Finset.range (d - 1), c (k + 2) * ∑ j ∈ Finset.range (k + 1), (Nat.choose (k + 2) (j + 2) : R) * a ^ (k - j) * δ ^ j
def shiftedPolyStep {R : Type*} [CommRing R] (c : ℕ → R) (d : ℕ) (a δ : R) : R :=
  polyEval c d a + polyDerivEval c d a * δ + δ ^ 2 * shiftedPolyRem c d a δ

private lemma pow_shift_decomp {R : Type*} [CommRing R] (a δ : R) (k : ℕ) :
    (a + δ) ^ (k + 2) = a ^ (k + 2) + ((k + 2 : ℕ) : R) * a ^ (k + 1) * δ +
      δ ^ 2 * ∑ j ∈ Finset.range (k + 1), (Nat.choose (k + 2) (j + 2) : R) * a ^ (k - j) * δ ^ j := by
  rw [add_comm a δ, add_pow, Finset.sum_range_succ', Finset.sum_range_succ', Finset.mul_sum]
  simp only [zero_add, pow_zero, pow_one, Nat.sub_zero, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_one, one_mul, mul_one, show k + 2 - 1 = k + 1 from rfl]
  have hsum : ∑ j ∈ Finset.range (k + 1), δ ^ (j + 1 + 1) * a ^ (k + 2 - (j + 1 + 1)) * (Nat.choose (k + 2) (j + 1 + 1) : R) =
      ∑ j ∈ Finset.range (k + 1), δ ^ 2 * ((Nat.choose (k + 2) (j + 2) : R) * a ^ (k - j) * δ ^ j) :=
    Finset.sum_congr rfl fun j _ => by
      rw [show j + 1 + 1 = j + 2 from rfl, Nat.add_sub_add_right, show δ ^ (j + 2) = δ ^ 2 * δ ^ j by rw [pow_add, mul_comm]]; ring
  rw [hsum]; ring

private lemma polyEval_add_eq_shiftedPolyStep {R : Type*} [CommRing R] (c : ℕ → R) (d : ℕ) (a δ : R) :
    polyEval c d (a + δ) = shiftedPolyStep c d a δ := by
  cases d with
  | zero => simp [polyEval, shiftedPolyStep, polyDerivEval, shiftedPolyRem]
  | succ d' =>
      cases d' with
      | zero => simp only [polyEval, shiftedPolyStep, polyDerivEval, shiftedPolyRem, Nat.add_sub_cancel,
          Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]; ring
      | succ m =>
          rw [polyEval, shiftedPolyStep, polyEval, polyDerivEval, shiftedPolyRem, Nat.add_sub_cancel,
            Finset.sum_range_succ' _ (m + 2), Finset.sum_range_succ' _ (m + 1),
            Finset.sum_range_succ' _ (m + 2), Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ' _ (m + 1)]
          simp only [zero_add, pow_zero, pow_one, Nat.cast_one, one_mul, mul_one]
          have hconv : ∑ k ∈ Finset.range (m + 1), c (k + 1 + 1) * (a + δ) ^ (k + 1 + 1) =
              (∑ k ∈ Finset.range (m + 1), c (k + 1 + 1) * a ^ (k + 1 + 1)) +
              (∑ k ∈ Finset.range (m + 1), ((k + 1 + 1 : ℕ) : R) * c (k + 1 + 1) * a ^ (k + 1)) * δ +
              δ ^ 2 * ∑ k ∈ Finset.range (m + 1), c (k + 2) *
                ∑ j ∈ Finset.range (k + 1), (Nat.choose (k + 2) (j + 2) : R) * a ^ (k - j) * δ ^ j := by
            rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ => by rw [show k + 1 + 1 = k + 2 from rfl, pow_shift_decomp a δ k]; ring
          rw [hconv]; ring

/-- Exact shifted polynomial Taylor/K-orial re-centering, Newton linear cancellation, and K-orial binomial law. -/
theorem shiftedPolyStep_taylor_identity {R : Type*} [CommRing R] (c : ℕ → R) (d : ℕ) (a δ : R) {k j : ℕ} (hjk : j ≤ k) :
    polyEval c d (a + δ) = shiftedPolyStep c d a δ ∧
      Nat.choose k j * j.factorial = korialProduct (k + 1 - j) j ∧
      (∀ (cq : ℕ → ℚ) (aq : ℚ), polyDerivEval cq d aq ≠ 0 →
        let δ₁ := -polyEval cq d aq / polyDerivEval cq d aq; polyEval cq d (aq + δ₁) = δ₁ ^ 2 * shiftedPolyRem cq d aq δ₁) := by
  have hkor : Nat.choose k j * j.factorial = korialProduct (k + 1 - j) j := by
    have hch := Nat.choose_mul_factorial_mul_factorial hjk
    have hsub1 : k + 1 - j - 1 = k - j := by rw [Nat.sub_sub, add_comm j 1, ← Nat.sub_sub, Nat.add_sub_cancel]
    have hsub2 : k + 1 - j + j - 1 = k := by rw [Nat.sub_add_cancel (by linarith), Nat.add_sub_cancel]
    have hfac := (korialProduct_mul_factorial (show 1 ≤ k + 1 - j from Nat.le_sub_of_add_le (by linarith)) j (by norm_num : 2 ≤ 2) 0).1
    rw [hsub1, hsub2] at hfac
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (k - j))
      (by calc Nat.choose k j * j.factorial * (k - j).factorial = k.factorial := hch
            _ = (k - j).factorial * korialProduct (k + 1 - j) j := hfac.symm
            _ = korialProduct (k + 1 - j) j * (k - j).factorial := mul_comm _ _)
  refine ⟨polyEval_add_eq_shiftedPolyStep c d a δ, hkor, fun cq aq hne => ?_⟩
  dsimp only; rw [polyEval_add_eq_shiftedPolyStep cq d aq _]; unfold shiftedPolyStep; rw [mul_div_cancel₀ _ hne]; ring

private lemma abs_orderKFussCatalanTerm_le_pow {k : ℕ} (hk : 2 ≤ k) (t c : ℝ) (n : ℕ) :
    |orderKFussCatalanTerm k t c n| ≤ |t| * (((k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k - 1)) * |c| * |t| ^ (k - 1)) ^ n := by
  set ρ : ℝ := ((k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k - 1)) * |c| * |t| ^ (k - 1)
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1R : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
  have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; positivity
  induction n with
  | zero => simp [orderKFussCatalanTerm, orderKFussCatalan]
  | succ m ih =>
      have hstep : |orderKFussCatalanTerm k t c (m + 1)| ≤ ρ * |orderKFussCatalanTerm k t c m| := by
        unfold orderKFussCatalanTerm
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_pow, abs_pow, abs_pow, abs_pow,
          pow_succ', show (k - 1) * (m + 1) + 1 = ((k - 1) * m + 1) + (k - 1) by ring, pow_add]
        have hm := mul_le_mul_of_nonneg_right (le_of_lt (orderKFussCatalan_succ_lt_mul hk m))
          (show 0 ≤ |c| * |t| ^ (k - 1) * |c| ^ m * |t| ^ ((k - 1) * m + 1) by positivity)
        dsimp only [ρ]
        linarith [hm,
          show (orderKFussCatalan k (m + 1) : ℝ) * (|c| ^ m * |c|) * (|t| ^ ((k - 1) * m + 1) * |t| ^ (k - 1)) =
            (orderKFussCatalan k (m + 1) : ℝ) * (|c| * |t| ^ (k - 1) * |c| ^ m * |t| ^ ((k - 1) * m + 1)) by ring,
          show ((k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k - 1)) * (orderKFussCatalan k m : ℝ) *
              (|c| * |t| ^ (k - 1) * |c| ^ m * |t| ^ ((k - 1) * m + 1)) =
            ((k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k - 1)) * |c| * |t| ^ (k - 1) *
              ((orderKFussCatalan k m : ℝ) * |c| ^ m * |t| ^ ((k - 1) * m + 1)) by ring]
      exact hstep.trans ((mul_le_mul_of_nonneg_left ih hρ0).trans (by rw [pow_succ']; ring_nf; rfl))

/-- `Option B` geometric majorant tail bound (real `∑'` & pure-`ℚ` finite sums) bridged to order-`k` Fuss–Catalan & Bring–Jerrard. -/
theorem optionB_geode_majorant_tail_bound :
    (∀ (a : ℕ → ℝ) (M r : ℝ), 0 ≤ M → 0 ≤ r → r < 1 → (∀ n : ℕ, |a n| ≤ M * r ^ n) →
      Summable a ∧ ∀ N : ℕ, |(∑' n : ℕ, a n) - ∑ n ∈ Finset.range N, a n| ≤ M * r ^ N / (1 - r)) ∧
    (∀ (a : ℕ → ℚ) (M r : ℚ), 0 ≤ M → 0 ≤ r → r < 1 → (∀ n : ℕ, |a n| ≤ M * r ^ n) →
      ∀ N K : ℕ, N ≤ K → |∑ n ∈ Finset.Ico N K, a n| ≤ M * r ^ N / (1 - r)) ∧
    (∀ {k : ℕ}, 2 ≤ k → ∀ {t c : ℝ}, (k : ℝ) ^ k * |c| * |t| ^ (k - 1) < ((k : ℝ) - 1) ^ (k - 1) → ∀ N : ℕ,
      let ρ := ((k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k - 1)) * |c| * |t| ^ (k - 1)
      |orderKFussCatalanSolver k t c - orderKFussCatalanPartial k t c N| ≤ |orderKFussCatalanTerm k t c (N + 1)| / (1 - ρ) ∧
      |orderKFussCatalanTerm k t c (N + 1)| / (1 - ρ) ≤ |t| * ρ ^ (N + 1) / (1 - ρ)) ∧
    (∀ {t c : ℝ}, 3125 * |c| * t ^ 4 < 256 → ∀ N : ℕ,
      let ρ₅ := (3125 / 256 : ℝ) * |c| * t ^ 4
      Summable (orderKFussCatalanTerm 5 t c) ∧
        |orderKFussCatalanSolver 5 t c - orderKFussCatalanPartial 5 t c N| ≤ |orderKFussCatalanTerm 5 t c (N + 1)| / (1 - ρ₅) ∧
        |orderKFussCatalanTerm 5 t c (N + 1)| / (1 - ρ₅) ≤ |t| * ρ₅ ^ (N + 1) / (1 - ρ₅)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a M r _ hr0 hr1 hbd
    have hsn : Summable (fun n : ℕ => ‖a n‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => by simpa only [Real.norm_eq_abs] using hbd n) ((summable_geometric_of_lt_one hr0 hr1).mul_left M)
    refine ⟨hsn.of_norm, fun N => ?_⟩
    have htail : (∑' n : ℕ, a n) - ∑ n ∈ Finset.range N, a n = ∑' k : ℕ, a (k + N) := by linarith [hsn.of_norm.sum_add_tsum_nat_add N]
    have hsnN : Summable (fun k : ℕ => ‖a (k + N)‖) := (summable_nat_add_iff N).mpr hsn
    rw [htail, ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hsnN).trans ((hsnN.tsum_le_tsum
      (fun k => by rw [Real.norm_eq_abs]; exact (hbd (k + N)).trans_eq (by rw [pow_add]; ring))
      ((summable_geometric_of_lt_one hr0 hr1).mul_left (M * r ^ N))).trans_eq
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, ← div_eq_mul_inv]))
  · intro a M r hM hr0 hr1 hbd N K hNK
    have h1r : (0 : ℚ) < 1 - r := sub_pos.mpr hr1
    have hind : ∀ K' : ℕ, N ≤ K' → |∑ n ∈ Finset.Ico N K', a n| ≤ M * (r ^ N - r ^ K') / (1 - r) := fun K' => by
      induction K' with
      | zero => intro h; have h0 : N = 0 := Nat.eq_zero_of_le_zero h; subst h0; simp
      | succ m ih =>
          intro hle; rcases Nat.eq_or_lt_of_le hle with rfl | hlt
          · simp
          · have hNm : N ≤ m := Nat.le_of_lt_succ hlt; rw [Finset.sum_Ico_succ_top hNm]
            have htri := (abs_add_le _ _).trans (add_le_add (ih hNm) (hbd m))
            have halg : M * (r ^ N - r ^ m) / (1 - r) + M * r ^ m = M * (r ^ N - r ^ (m + 1)) / (1 - r) := by
              rw [pow_succ]; field_simp [ne_of_gt h1r]; ring
            linarith
    exact (hind K hNK).trans (div_le_div_of_nonneg_right (by linarith [mul_nonneg hM (pow_nonneg hr0 K)]) (le_of_lt h1r))
  · intro k hk t c hρ N; dsimp only; have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hρ1 : ((k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k - 1)) * |c| * |t| ^ (k - 1) < 1 := by
      rw [mul_assoc, div_mul_eq_mul_div, div_lt_one (pow_pos (by linarith) _)]
      linarith [show (k : ℝ) ^ k * (|c| * |t| ^ (k - 1)) = (k : ℝ) ^ k * |c| * |t| ^ (k - 1) by ring]
    exact ⟨orderKFussCatalan_tail_bound hk hρ N,
      div_le_div_of_nonneg_right (abs_orderKFussCatalanTerm_le_pow hk t c (N + 1)) (by linarith)⟩
  · intro t c hρ N; dsimp only; obtain ⟨hsum, htail⟩ := bringJerrard_quintic_convergence_and_tail hρ N
    have ht4 : |t| ^ (5 - 1) = t ^ 4 := by
      calc |t| ^ (5 - 1) = (|t| ^ 2) ^ 2 := by rw [show (5 - 1 : ℕ) = 2 * 2 by norm_num, pow_mul]
        _ = (t ^ 2) ^ 2 := by rw [sq_abs]
        _ = t ^ 4 := by ring
    have hterm := abs_orderKFussCatalanTerm_le_pow (k := 5) (by norm_num) t c (N + 1)
    rw [show (((5 : ℕ) : ℝ) ^ 5 / (((5 : ℕ) : ℝ) - 1) ^ (5 - 1)) * |c| * |t| ^ (5 - 1) =
      (3125 / 256 : ℝ) * |c| * t ^ 4 by rw [ht4]; norm_num] at hterm
    exact ⟨hsum, htail, div_le_div_of_nonneg_right hterm (by linarith)⟩

-- Section 2: `RationalPincer` Root-Bracket Certification (Pure `ℚ`/`ℝ`, Zero Radicals)

/-- Pure-rational closed interval `[lo, hi]` with `lo ≤ hi` and rational width `hi - lo`. -/
structure RationalPincer where
  lo : ℚ
  hi : ℚ
  hlo : lo ≤ hi

def RationalPincer.width (I : RationalPincer) : ℚ := I.hi - I.lo
def RationalPincer.midpoint (I : RationalPincer) : ℚ := (I.lo + I.hi) / 2
def fractionPairToRat (x : FractionPair) : ℚ := (x.u : ℚ) / (x.v : ℚ)
theorem fractionPairToRat_le_of_cross (a b : FractionPair) (hord : a.u * (b.v : ℤ) ≤ b.u * (a.v : ℤ)) :
    fractionPairToRat a ≤ fractionPairToRat b := by
  unfold fractionPairToRat
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr a.hv) (Nat.cast_pos.mpr b.hv)]
  exact_mod_cast hord

def rationalPincerOfFractionPairs (a b : FractionPair) (hord : a.u * (b.v : ℤ) ≤ b.u * (a.v : ℤ)) : RationalPincer where
  lo := fractionPairToRat a; hi := fractionPairToRat b
  hlo := fractionPairToRat_le_of_cross a b hord

/-- `#150` `FractionPair` strict/nonstrict cross-multiplication compatibility and exact `#150` `pincerWidthQ` match. -/
theorem rationalPincer_fractionPair_compat (a b : FractionPair) :
    (fractionPairToRat a < fractionPairToRat b ↔ a.u * (b.v : ℤ) < b.u * (a.v : ℤ)) ∧
      (fractionPairToRat a ≤ fractionPairToRat b ↔ a.u * (b.v : ℤ) ≤ b.u * (a.v : ℤ)) ∧
      (∀ hord : a.u * (b.v : ℤ) ≤ b.u * (a.v : ℤ),
        let I := rationalPincerOfFractionPairs a b hord
        I.width = Topologies.EuclideanFractionSignatures.pincerWidthQ
          { loNum := a.u, loDen := a.v, hiNum := b.u, hiDen := b.v, hlo := a.hv, hhi := b.hv, hord := hord } ∧
        0 ≤ I.width ∧ (0 < I.width ↔ a.u * (b.v : ℤ) < b.u * (a.v : ℤ))) := by
  have ha : (0 : ℚ) < (a.v : ℚ) := Nat.cast_pos.mpr a.hv; have hb : (0 : ℚ) < (b.v : ℚ) := Nat.cast_pos.mpr b.hv
  have hlt : fractionPairToRat a < fractionPairToRat b ↔ a.u * (b.v : ℤ) < b.u * (a.v : ℤ) := by
    unfold fractionPairToRat; rw [div_lt_div_iff₀ ha hb]; exact_mod_cast Iff.rfl
  have hle : fractionPairToRat a ≤ fractionPairToRat b ↔ a.u * (b.v : ℤ) ≤ b.u * (a.v : ℤ) := by
    unfold fractionPairToRat; rw [div_le_div_iff₀ ha hb]; exact_mod_cast Iff.rfl
  refine ⟨hlt, hle, fun hord => ?_⟩
  dsimp only; unfold RationalPincer.width rationalPincerOfFractionPairs fractionPairToRat
    Topologies.EuclideanFractionSignatures.pincerWidthQ; dsimp only
  have hwidth : (b.u : ℚ) / (b.v : ℚ) - (a.u : ℚ) / (a.v : ℚ) =
      Rat.divInt (b.u * (a.v : ℤ) - a.u * (b.v : ℤ)) (((a.v * b.v : ℕ) : ℤ)) := by
    rw [Rat.divInt_eq_div]; push_cast; field_simp [ne_of_gt ha, ne_of_gt hb]
  exact ⟨hwidth, sub_nonneg.mpr (hle.mpr hord), by rw [sub_pos]; exact hlt⟩

private lemma abs_sub_midpoint_le_half_width (I : RationalPincer) {x : ℝ} (hx : x ∈ Set.Icc (I.lo : ℝ) (I.hi : ℝ)) :
    |x - ((I.lo + I.hi : ℚ) / 2 : ℝ)| ≤ ((I.hi - I.lo : ℚ) / 2 : ℝ) := by
  rw [Rat.cast_add, Rat.cast_sub, abs_le]; constructor <;> linarith [hx.1, hx.2]

/-- Intermediate-sign root-bracket certification on any `RationalPincer` (pure `ℝ`/`ℚ`, zero radicals). -/
theorem rationalPincer_root_bracket_continuous (I : RationalPincer) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc (I.lo : ℝ) (I.hi : ℝ)))
    (hsign : (f (I.lo : ℝ) ≤ 0 ∧ 0 ≤ f (I.hi : ℝ)) ∨ (0 ≤ f (I.lo : ℝ) ∧ f (I.hi : ℝ) ≤ 0)) :
    ∃ x ∈ Set.Icc (I.lo : ℝ) (I.hi : ℝ), f x = 0 ∧ |x - ((I.lo + I.hi : ℚ) / 2 : ℝ)| ≤ ((I.hi - I.lo : ℚ) / 2 : ℝ) := by
  have hloR : (I.lo : ℝ) ≤ (I.hi : ℝ) := Rat.cast_le.mpr I.hlo
  rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hloR hcont ⟨h1, h2⟩; exact ⟨x, hx, hfx, abs_sub_midpoint_le_half_width I hx⟩
  · obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hloR hcont ⟨h2, h1⟩; exact ⟨x, hx, hfx, abs_sub_midpoint_le_half_width I hx⟩

/-- Unique root certification on a `RationalPincer` whenever `f` is strictly monotone on `[lo, hi]`. -/
theorem rationalPincer_unique_root_strictMono (I : RationalPincer) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc (I.lo : ℝ) (I.hi : ℝ))) (hmono : StrictMonoOn f (Set.Icc (I.lo : ℝ) (I.hi : ℝ)))
    (hlo : f (I.lo : ℝ) ≤ 0) (hhi : 0 ≤ f (I.hi : ℝ)) :
    (∃! x : ℝ, x ∈ Set.Icc (I.lo : ℝ) (I.hi : ℝ) ∧ f x = 0) ∧
      ∀ x ∈ Set.Icc (I.lo : ℝ) (I.hi : ℝ), f x = 0 → |x - ((I.lo + I.hi : ℚ) / 2 : ℝ)| ≤ ((I.hi - I.lo : ℚ) / 2 : ℝ) := by
  obtain ⟨x, hx, hfx, _⟩ := rationalPincer_root_bracket_continuous I hcont (Or.inl ⟨hlo, hhi⟩)
  refine ⟨⟨x, ⟨hx, hfx⟩, fun y ⟨hy, hfy⟩ => ?_⟩, fun y hy _ => abs_sub_midpoint_le_half_width I hy⟩
  rcases lt_trichotomy y x with hlt | heq | hgt
  · exact absurd (hmono hy hx hlt) (by rw [hfy, hfx]; exact lt_irrefl 0)
  · exact heq
  · exact absurd (hmono hx hy hgt) (by rw [hfy, hfx]; exact lt_irrefl 0)

theorem bringJerrard_lo_le_hi : (7 / 6 : ℚ) ≤ 6 / 5 := by norm_num
theorem rsc108_lo_le_hi : (3 : ℚ) ≤ 5 := by norm_num

def bringJerrardPincer : RationalPincer :=
  { lo := 7 / 6, hi := 6 / 5, hlo := bringJerrard_lo_le_hi }

def rsc108Pincer : RationalPincer :=
  { lo := 3, hi := 5, hlo := rsc108_lo_le_hi }

def shiftPincer (I : RationalPincer) (c : ℚ) : RationalPincer :=
  { lo := I.lo - c, hi := I.hi - c, hlo := sub_le_sub_right I.hlo c }

/-- Certified `RationalPincer` `[7/6, 6/5]` for the Bring–Jerrard quintic `X^5 - X - 1 = 0` (width `1/30`, zero radicals). -/
theorem bringJerrard_quintic_rationalPincer_cert :
    let I : RationalPincer := bringJerrardPincer
    I.width = 1 / 30 ∧ I.midpoint = 71 / 60 ∧
      ((7 / 6 : ℚ) ^ 5 - (7 / 6 : ℚ) - 1 = -41 / 7776) ∧ ((6 / 5 : ℚ) ^ 5 - (6 / 5 : ℚ) - 1 = 901 / 3125) ∧
      (∃! x : ℝ, x ∈ Set.Icc (I.lo : ℝ) (I.hi : ℝ) ∧ x ^ 5 - x - 1 = 0) ∧
      (∀ x ∈ Set.Icc (I.lo : ℝ) (I.hi : ℝ), x ^ 5 - x - 1 = 0 → |x - (71 / 60 : ℝ)| ≤ (1 / 60 : ℝ)) := by
  let I : RationalPincer := bringJerrardPincer
  let f : ℝ → ℝ := fun x => x ^ 5 - x - 1
  have hcont : ContinuousOn f (Set.Icc (I.lo : ℝ) (I.hi : ℝ)) := (((continuous_pow 5).sub continuous_id).sub continuous_const).continuousOn
  have hmono : StrictMonoOn f (Set.Icc (I.lo : ℝ) (I.hi : ℝ)) := by
    intro x hx y hy hxy
    have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num [I, bringJerrardPincer]) hx.1; have hy1 : (1 : ℝ) ≤ y := le_trans hx1 (le_of_lt hxy)
    have hfac : f y - f x = (y - x) * (y ^ 4 + y ^ 3 * x + y ^ 2 * x ^ 2 + y * x ^ 3 + x ^ 4 - 1) := by dsimp only [f]; ring
    have hpos : (0 : ℝ) < y ^ 4 + y ^ 3 * x + y ^ 2 * x ^ 2 + y * x ^ 3 + x ^ 4 - 1 := by
      have h3 : (0 : ℝ) ≤ y ^ 3 * x + y ^ 2 * x ^ 2 + y * x ^ 3 := by positivity
      linarith [one_le_pow₀ hy1 (n := 4), one_le_pow₀ hx1 (n := 4)]
    linarith [mul_pos (sub_pos.mpr hxy) hpos]
  obtain ⟨huniq, hbd⟩ := rationalPincer_unique_root_strictMono I hcont hmono (by dsimp only [f, I, bringJerrardPincer]; norm_num) (by dsimp only [f, I, bringJerrardPincer]; norm_num)
  refine ⟨by norm_num [I, bringJerrardPincer, RationalPincer.width], by norm_num [I, bringJerrardPincer, RationalPincer.midpoint], by norm_num, by norm_num, huniq, fun x hx hfx => ?_⟩
  have h1 := hbd x hx hfx
  rwa [show ((I.lo + I.hi : ℚ) / 2 : ℝ) = (71 / 60 : ℝ) by dsimp only [I, bringJerrardPincer]; norm_num,
    show ((I.hi - I.lo : ℚ) / 2 : ℝ) = (1 / 60 : ℝ) by dsimp only [I, bringJerrardPincer]; norm_num] at h1

/-- Un-depressed & Tschirnhaus-depressed `RSC` characteristic cubic `RationalPincer` root localization + `N = 108` cert. -/
theorem rsc_characteristic_cubic_rationalPincer_localization {R S C N : ℕ} (hRSC : R * S ^ 2 * C ^ 3 = N) (I : RationalPincer) :
    let u : ℝ := R; let v : ℝ := (S : ℝ) ^ 2; let w : ℝ := (C : ℝ) ^ 3
    let sig : ℝ := u + v + w; let e₂ : ℝ := u * v + u * w + v * w
    let P_RSC : ℝ → ℝ := fun X => X ^ 3 - sig * X ^ 2 + e₂ * X - (N : ℝ)
    let Q_RSC : ℝ → ℝ := fun Y => Y ^ 3 + (e₂ - sig ^ 2 / 3) * Y + ((9 * sig * e₂ - 2 * sig ^ 3) / 27 - (N : ℝ))
    let sig_q : ℚ := (R : ℚ) + (S : ℚ) ^ 2 + (C : ℚ) ^ 3
    let I_dep : RationalPincer := shiftPincer I (sig_q / 3)
    (∀ X : ℝ, P_RSC X = (X - u) * (X - v) * (X - w)) ∧ (∀ Y : ℝ, P_RSC (Y + sig / 3) = Q_RSC Y) ∧ I_dep.width = I.width ∧
    (((P_RSC (I.lo : ℝ) ≤ 0 ∧ 0 ≤ P_RSC (I.hi : ℝ)) ∨ (0 ≤ P_RSC (I.lo : ℝ) ∧ P_RSC (I.hi : ℝ) ≤ 0)) →
      (∃ x ∈ Set.Icc (I.lo : ℝ) (I.hi : ℝ), P_RSC x = 0 ∧ (x = u ∨ x = v ∨ x = w) ∧
        |x - ((I.lo + I.hi : ℚ) / 2 : ℝ)| ≤ ((I.hi - I.lo : ℚ) / 2 : ℝ)) ∧
      (∃ y ∈ Set.Icc (I_dep.lo : ℝ) (I_dep.hi : ℝ), Q_RSC y = 0 ∧
        |y - ((I_dep.lo + I_dep.hi : ℚ) / 2 : ℝ)| ≤ ((I_dep.hi - I_dep.lo : ℚ) / 2 : ℝ))) ∧
    (let I₁₀₈ : RationalPincer := rsc108Pincer
     let P₁₀₈ : ℝ → ℝ := fun X => X ^ 3 - 32 * X ^ 2 + 139 * X - 108
     0 < 4 * ((32 : ℤ) ^ 2 - 3 * 139) ^ 3 - ((3 * 1 - 32) * (3 * 4 - 32) * (3 * 27 - 32)) ^ 2 ∧
     P₁₀₈ (I₁₀₈.lo : ℝ) = 48 ∧ P₁₀₈ (I₁₀₈.hi : ℝ) = -88 ∧ ∃ x ∈ Set.Icc (I₁₀₈.lo : ℝ) (I₁₀₈.hi : ℝ), P₁₀₈ x = 0 ∧ x = 4) := by
  dsimp only
  set u : ℝ := (R : ℝ); set v : ℝ := (S : ℝ) ^ 2; set w : ℝ := (C : ℝ) ^ 3
  set sig : ℝ := u + v + w; set e₂ : ℝ := u * v + u * w + v * w
  set P_RSC : ℝ → ℝ := fun X => X ^ 3 - sig * X ^ 2 + e₂ * X - (N : ℝ)
  set Q_RSC : ℝ → ℝ := fun Y => Y ^ 3 + (e₂ - sig ^ 2 / 3) * Y + ((9 * sig * e₂ - 2 * sig ^ 3) / 27 - (N : ℝ))
  set sig_q : ℚ := (R : ℚ) + (S : ℚ) ^ 2 + (C : ℚ) ^ 3
  set I_dep : RationalPincer := shiftPincer I (sig_q / 3)
  have hNR : (N : ℝ) = u * v * w := by dsimp only [u, v, w]; exact_mod_cast hRSC.symm
  have hfac : ∀ X : ℝ, P_RSC X = (X - u) * (X - v) * (X - w) := fun X => by dsimp only [P_RSC, sig, e₂]; rw [hNR]; ring
  have hdep : ∀ Y : ℝ, P_RSC (Y + sig / 3) = Q_RSC Y := fun Y => by dsimp only [P_RSC, Q_RSC]; ring
  have hsig_cast : (sig_q : ℝ) = sig := by dsimp only [sig_q, sig, u, v, w]; push_cast; ring
  have hcontP : ContinuousOn P_RSC (Set.Icc (I.lo : ℝ) (I.hi : ℝ)) :=
    (((((continuous_pow 3).sub (continuous_const.mul (continuous_pow 2))).add (continuous_const.mul continuous_id)).sub continuous_const)).continuousOn
  have hcontQ : ContinuousOn Q_RSC (Set.Icc (I_dep.lo : ℝ) (I_dep.hi : ℝ)) :=
    (((continuous_pow 3).add (continuous_const.mul continuous_id)).add continuous_const).continuousOn
  have h108_disc : 0 < 4 * ((32 : ℤ) ^ 2 - 3 * 139) ^ 3 - ((3 * 1 - 32) * (3 * 4 - 32) * (3 * 27 - 32)) ^ 2 := by
    have h := (rsc_characteristic_cubic_roots_and_disc_nonneg (R := 1) (S := 2) (C := 3) (N := 108) (p := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0).2.2.2.2.2.2.1 (by norm_num) (by norm_num)
    convert h using 1; norm_num
  refine ⟨hfac, hdep, by dsimp only [RationalPincer.width, I_dep, shiftPincer]; ring, fun hsign => ?_,
    ⟨h108_disc, by norm_num [rsc108Pincer], by norm_num [rsc108Pincer], 4, ⟨by norm_num [rsc108Pincer], by norm_num [rsc108Pincer]⟩, by norm_num, rfl⟩⟩
  obtain ⟨x, hx, hPx, hxb⟩ := rationalPincer_root_bracket_continuous I hcontP hsign
  have hroots : x = u ∨ x = v ∨ x = w := by rw [hfac] at hPx; simpa only [mul_eq_zero, sub_eq_zero, or_assoc] using hPx
  have hloQ : Q_RSC (I_dep.lo : ℝ) = P_RSC (I.lo : ℝ) := by rw [← hdep]; congr 1; dsimp only [I_dep, shiftPincer]; push_cast; rw [hsig_cast]; ring
  have hhiQ : Q_RSC (I_dep.hi : ℝ) = P_RSC (I.hi : ℝ) := by rw [← hdep]; congr 1; dsimp only [I_dep, shiftPincer]; push_cast; rw [hsig_cast]; ring
  obtain ⟨y, hy, hQy, hyb⟩ := rationalPincer_root_bracket_continuous I_dep hcontQ (by rwa [hloQ, hhiQ])
  exact ⟨⟨x, hx, hPx, hroots, hxb⟩, ⟨y, hy, hQy, hyb⟩⟩

-- Section 3: Explicit `25-M4b` Boundary-Singularity Witness (`s = 1, c = -1, α = 1`)

/-- Explicit `25-M4b` boundary-singularity witness at `(s, c, α) = (1, -1, 1)` over `ℚ` & `ℝ` vs. `1 - s * α^2 ≠ 0` equivalence. -/
theorem primeEx_geode_boundary_singularity_witness :
    ((1 - (1 : ℚ)) * (1 - (1 : ℚ) * (1 : ℚ) ^ 2) + (1 : ℚ) * (1 : ℚ) ^ 2 + (-1 : ℚ) * (1 : ℚ) ^ 3 = 0 ∧
      1 - (1 : ℚ) + ((1 : ℚ) + (-1 : ℚ)) * (1 : ℚ) ^ 3 = 0 ∧ 1 - (1 : ℚ) * (1 : ℚ) ^ 2 = 0) ∧
    ((1 - (1 : ℝ)) * (1 - (1 : ℝ) * (1 : ℝ) ^ 2) + (1 : ℝ) * (1 : ℝ) ^ 2 + (-1 : ℝ) * (1 : ℝ) ^ 3 = 0 ∧
      1 - (1 : ℝ) + ((1 : ℝ) + (-1 : ℝ)) * (1 : ℝ) ^ 3 = 0 ∧ 1 - (1 : ℝ) * (1 : ℝ) ^ 2 = 0) ∧
    (∀ s c α : ℚ, 1 - s * α ^ 2 ≠ 0 → ((1 - α) + (s + c) * α ^ 3 = 0 ↔ (1 - α) + (s * α ^ 2 + c * α ^ 3) / (1 - s * α ^ 2) = 0)) ∧
    (∀ s c α : ℝ, 1 - s * α ^ 2 ≠ 0 → ((1 - α) + (s + c) * α ^ 3 = 0 ↔ (1 - α) + (s * α ^ 2 + c * α ^ 3) / (1 - s * α ^ 2) = 0)) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro s c α hden
    have h4b := (primeEx_geode_collapse_to_fuss_catalan_and_mur_integral s c α hden (by norm_num : 2 ≤ 2) 0 0 0 0 0).2.2.1
    rw [add_div, ← add_assoc, h4b]; constructor <;> intro h <;> linarith
  · intro s c α hden
    have hfrac : (1 - α) + (s * α ^ 2 + c * α ^ 3) / (1 - s * α ^ 2) = ((1 - α) + (s + c) * α ^ 3) / (1 - s * α ^ 2) := by
      rw [eq_div_iff hden, add_mul, div_mul_cancel₀ _ hden]; ring
    rw [hfrac, div_eq_zero_iff, or_iff_left hden]

-- Section 4: `#085` Axis-Lemniscate & Half 1 Lemniscate Exact Rational-Point Certificates

/-- `#085` axis-lemniscate parametric rational-point family and concrete `(u, v) = (6 / 5, 2 / 5)` certificate (`k = 1/3, r = 4/3`). -/
theorem axis_lemniscate_rational_point_family :
    (∀ k r : ℚ, 2 * (1 - k ^ 2) = r ^ 2 → 1 + k ^ 2 ≠ 0 →
      let u := r / (1 + k ^ 2); let v := k * u; (u ^ 2 + v ^ 2) ^ 2 = 2 * (u ^ 2 - v ^ 2)) ∧
    (((6 / 5 : ℚ) ^ 2 + (2 / 5 : ℚ) ^ 2) ^ 2 = 2 * ((6 / 5 : ℚ) ^ 2 - (2 / 5 : ℚ) ^ 2) ∧
      (4 / 3 : ℚ) / (1 + (1 / 3 : ℚ) ^ 2) = 6 / 5 ∧ (1 / 3 : ℚ) * (6 / 5 : ℚ) = 2 / 5) := by
  refine ⟨fun k r hkr hden => ?_, ⟨by norm_num, by norm_num, by norm_num⟩⟩; dsimp only
  have h1 : (r / (1 + k ^ 2)) ^ 2 + (k * (r / (1 + k ^ 2))) ^ 2 = r ^ 2 / (1 + k ^ 2) := by field_simp [hden]
  have h2 : 2 * ((r / (1 + k ^ 2)) ^ 2 - (k * (r / (1 + k ^ 2))) ^ 2) = r ^ 2 * (2 * (1 - k ^ 2)) / (1 + k ^ 2) ^ 2 := by field_simp [hden]
  rw [h1, h2, hkr, div_pow]; ring

/-- Half 1 lemniscate exact rational-curve parameterization and concrete `(X, Y) = (24 / 13, 36 / 13)` certificate (`R_sq = 12, N = 6, t = 2`). -/
theorem half1_lemniscate_rational_curve_cert :
    (∀ R_sq N t : ℚ, N ≠ 0 → t ^ 4 + N ^ 2 ≠ 0 →
      let X := R_sq * t ^ 3 / (t ^ 4 + N ^ 2); let Y := R_sq * N * t / (t ^ 4 + N ^ 2); (X ^ 2 + Y ^ 2) ^ 2 = (R_sq ^ 2 / N) * X * Y) ∧
    (((24 / 13 : ℚ) ^ 2 + (36 / 13 : ℚ) ^ 2) ^ 2 = ((12 : ℚ) ^ 2 / 6) * (24 / 13 : ℚ) * (36 / 13 : ℚ) ∧
      (12 : ℚ) * 2 ^ 3 / (2 ^ 4 + 6 ^ 2) = 24 / 13 ∧ (12 : ℚ) * 6 * 2 / (2 ^ 4 + 6 ^ 2) = 36 / 13) := by
  refine ⟨fun R_sq N t hN hden => ?_, ⟨by norm_num, by norm_num, by norm_num⟩⟩; dsimp only
  have h1 : (R_sq * t ^ 3 / (t ^ 4 + N ^ 2)) ^ 2 + (R_sq * N * t / (t ^ 4 + N ^ 2)) ^ 2 = R_sq ^ 2 * t ^ 2 / (t ^ 4 + N ^ 2) := by field_simp [hden]
  rw [h1]; field_simp [hN, hden]

-- Section 5: Master Summary Bundle (`V3.1-RH-02`)

/-- Master `V3.1-RH-02` bundle uniting shifted K-orial Geode majorants, `RationalPincer` roots, boundary singularity & `#085` lemniscates. -/
theorem v3_1_rh_shifted_korial_geode_rational_pincer_bundle :
    (∀ {a : ℕ}, 1 ≤ a → ∀ L : ℕ, (a - 1).factorial * korialProduct a L = (a + L - 1).factorial ∧ 0 < korialProduct a L) ∧
    (∀ (c : ℕ → ℚ) (d : ℕ) (a δ : ℚ), polyEval c d (a + δ) = shiftedPolyStep c d a δ) ∧
    (∀ (a : ℕ → ℚ) (M r : ℚ), 0 ≤ M → 0 ≤ r → r < 1 → (∀ n : ℕ, |a n| ≤ M * r ^ n) →
      ∀ N K : ℕ, N ≤ K → |∑ n ∈ Finset.Ico N K, a n| ≤ M * r ^ N / (1 - r)) ∧
    (∀ (I : RationalPincer) {f : ℝ → ℝ}, ContinuousOn f (Set.Icc (I.lo : ℝ) (I.hi : ℝ)) →
      ((f (I.lo : ℝ) ≤ 0 ∧ 0 ≤ f (I.hi : ℝ)) ∨ (0 ≤ f (I.lo : ℝ) ∧ f (I.hi : ℝ) ≤ 0)) →
      ∃ x ∈ Set.Icc (I.lo : ℝ) (I.hi : ℝ), f x = 0 ∧ |x - ((I.lo + I.hi : ℚ) / 2 : ℝ)| ≤ ((I.hi - I.lo : ℚ) / 2 : ℝ)) ∧
    (∃! x : ℝ, x ∈ Set.Icc ((7 / 6 : ℚ) : ℝ) ((6 / 5 : ℚ) : ℝ) ∧ x ^ 5 - x - 1 = 0) ∧
    ((1 - (1 : ℚ)) * (1 - (1 : ℚ) * (1 : ℚ) ^ 2) + (1 : ℚ) * (1 : ℚ) ^ 2 + (-1 : ℚ) * (1 : ℚ) ^ 3 = 0 ∧
      1 - (1 : ℚ) * (1 : ℚ) ^ 2 = 0) ∧
    (((6 / 5 : ℚ) ^ 2 + (2 / 5 : ℚ) ^ 2) ^ 2 = 2 * ((6 / 5 : ℚ) ^ 2 - (2 / 5 : ℚ) ^ 2)) ∧
    (((24 / 13 : ℚ) ^ 2 + (36 / 13 : ℚ) ^ 2) ^ 2 = ((12 : ℚ) ^ 2 / 6) * (24 / 13 : ℚ) * (36 / 13 : ℚ)) :=
  ⟨fun ha L => let h := korialProduct_mul_factorial ha L (by norm_num : 2 ≤ 2) 0; ⟨h.1, h.2.1⟩,
   fun c d a δ => (shiftedPolyStep_taylor_identity c d a δ (le_refl 0)).1,
   optionB_geode_majorant_tail_bound.2.1,
   fun I => rationalPincer_root_bracket_continuous I,
   bringJerrard_quintic_rationalPincer_cert.2.2.2.2.1,
   ⟨primeEx_geode_boundary_singularity_witness.1.1, primeEx_geode_boundary_singularity_witness.1.2.2⟩,
   axis_lemniscate_rational_point_family.2.1,
   half1_lemniscate_rational_curve_cert.2.1⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.ShiftedKorialGeodeAndRationalPincerBridge
