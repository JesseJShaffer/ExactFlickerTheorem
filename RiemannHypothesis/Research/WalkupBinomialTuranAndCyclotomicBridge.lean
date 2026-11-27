module

public import RiemannHypothesis.Research.LanglandsSelbergProductAndAdditivityBridge
public import RiemannHypothesis.Research.CayleyLiQuartetDivergenceAndCyclotomicLanglands
public import RiemannHypothesis.Research.CsordasNorfolkVargaTuranTheorem
public import RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
public import RiemannHypothesis.Research.Chi8OddAllNTuranJensenTheorem
public import RiemannHypothesis.Research.DirichletMultiCharTuranTheorems

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.WalkupBinomialTuranAndCyclotomicBridge

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelFixedPointEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaChebyshevMomentEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedNoSiegelZeroDiscriminants
open ExactFlickerTheorem.RiemannHypothesis.Research.CsordasNorfolkVargaTuranTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi8OddAllNTuranJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletMultiCharTuranTheorems
open ExactFlickerTheorem.RiemannHypothesis.Research.LanglandsSelbergProductAndAdditivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CayleyLiQuartetDivergenceAndCyclotomicLanglands

@[expose] public section

-- ============================================================================
-- SECTION 1: WALKUP'S BINOMIAL-CONVOLUTION LOG-CONCAVITY THEOREM
-- ============================================================================

private def binomZ (n : ℕ) (k : ℤ) : ℕ := if 0 ≤ k then Nat.choose n k.toNat else 0

private theorem binomZ_of_nat (n k : ℕ) : binomZ n (k : ℤ) = Nat.choose n k := by
  unfold binomZ; split_ifs with h; rw [Int.toNat_natCast]; exact False.elim (h (Int.natCast_nonneg k))

private theorem binomZ_neg (n : ℕ) {k : ℤ} (hk : k < 0) : binomZ n k = 0 := by
  unfold binomZ; split_ifs with h; exact False.elim (not_lt.mpr h hk); rfl

private theorem binomZ_gt (n : ℕ) {k : ℤ} (hk : (n : ℤ) < k) : binomZ n k = 0 := by
  unfold binomZ; split_ifs with h
  · exact Nat.choose_eq_zero_of_lt (by exact_mod_cast (by rwa [Int.toNat_of_nonneg h] : (n : ℤ) < (k.toNat : ℤ)))
  · rfl

private theorem pascal_binomZ (n : ℕ) (k : ℤ) :
    (binomZ (n + 1) k : ℤ) = (binomZ n k : ℤ) + (binomZ n (k - 1) : ℤ) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [binomZ_neg (n + 1) hk, binomZ_neg n hk, binomZ_neg n (by linarith)]; rfl
  · have h0 : binomZ (n + 1) 0 = 1 := by simp [binomZ]
    have h1 : binomZ n 0 = 1 := by simp [binomZ]
    rw [h0, h1, show (0 : ℤ) - 1 = (-1 : ℤ) by ring, binomZ_neg n (by norm_num)]; norm_num
  · set m : ℕ := (k - 1).toNat; have hm_eq : (m : ℤ) = k - 1 := Int.toNat_of_nonneg (by linarith)
    rw [show k = ((m + 1 : ℕ) : ℤ) by push_cast; linarith, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring,
      binomZ_of_nat, binomZ_of_nat, binomZ_of_nat, Nat.choose_succ_succ]; push_cast; ring

private def tTerm (n M : ℕ) (x : ℤ) : ℤ := (binomZ n (x - 1) : ℤ) * (binomZ (n + 1) ((M : ℤ) - x) : ℤ)

private theorem binom_prod_diff_eq_telescope (n M : ℕ) (x : ℤ) :
    (binomZ (n + 1) x : ℤ) * (binomZ (n + 1) ((M : ℤ) - x) : ℤ) -
      (binomZ n x : ℤ) * (binomZ (n + 2) ((M : ℤ) - x) : ℤ) = tTerm n M x - tTerm n M (x + 1) := by
  unfold tTerm; rw [pascal_binomZ n x, pascal_binomZ (n + 1) ((M : ℤ) - x),
    show (M : ℤ) - (x + 1) = (M : ℤ) - x - 1 by ring]; ring

private theorem sum_Icc_int_telescope (f : ℤ → ℤ) {a b : ℤ} (hab : a ≤ b + 1) :
    ∑ x ∈ Finset.Icc a b, (f x - f (x + 1)) = f a - f (b + 1) := by
  set m : ℕ := (b + 1 - a).toNat; have hm : (m : ℤ) = b + 1 - a := Int.toNat_of_nonneg (by linarith)
  have hbij : ∑ k ∈ Finset.range m, (f (a + k) - f (a + (k : ℤ) + 1)) = ∑ x ∈ Finset.Icc a b, (f x - f (x + 1)) :=
    Finset.sum_bij (fun (k : ℕ) _ => a + k)
      (fun k hk => by have hk_lt : (k : ℤ) < m := by exact_mod_cast Finset.mem_range.mp hk
                      exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩)
      (fun _ _ _ _ heq => by exact_mod_cast (add_left_cancel heq))
      (fun x hx => by
        rcases Finset.mem_Icc.mp hx with ⟨hax, hxb⟩; have hxa : ((x - a).toNat : ℤ) = x - a := Int.toNat_of_nonneg (by linarith)
        exact ⟨(x - a).toNat, Finset.mem_range.mpr (by exact_mod_cast (by linarith : ((x - a).toNat : ℤ) < m)), by linarith⟩)
      (fun _ _ => rfl)
  rw [← hbij]
  have heq : (fun k : ℕ => f (a + k) - f (a + (k : ℤ) + 1)) = (fun k : ℕ => f (a + k) - f (a + ((k + 1 : ℕ) : ℤ))) := by
    funext k; push_cast; ring_nf
  rw [heq, Finset.sum_range_sub' (fun k : ℕ => f (a + k)) m, Nat.cast_zero, add_zero, hm]; ring_nf

private theorem sum_Icc_int_split_top (F : ℤ → ℤ) {a b : ℤ} (hab : a ≤ b) :
    ∑ x ∈ Finset.Icc a b, F x = (∑ x ∈ Finset.Icc a (b - 1), F x) + F b := by
  rw [← Finset.sum_erase_add _ F (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)]
  refine congrArg (· + F b) (Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl)
  simp only [Finset.mem_erase, Finset.mem_Icc]
  exact ⟨fun ⟨hne, h1, h2⟩ => ⟨h1, Int.le_sub_one_of_lt (lt_of_le_of_ne h2 hne)⟩, fun ⟨h1, h2⟩ => ⟨by linarith, h1, by linarith⟩⟩

private theorem sum_Icc_int_split_bot (F : ℤ → ℤ) {a b : ℤ} (hab : a ≤ b) :
    ∑ x ∈ Finset.Icc a b, F x = F a + ∑ x ∈ Finset.Icc (a + 1) b, F x := by
  rw [← Finset.add_sum_erase _ F (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)]
  refine congrArg (F a + ·) (Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl)
  simp only [Finset.mem_erase, Finset.mem_Icc]
  exact ⟨fun ⟨hne, h1, h2⟩ => ⟨Int.add_one_le_of_lt (lt_of_le_of_ne h1 hne.symm), h2⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith, h2⟩⟩

private theorem succ_mul_choose_eq' (n k : ℕ) : (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  have hdesc : ∀ d m : ℕ, d.descFactorial m = ∏ j ∈ Finset.range m, (d - j) := fun d m => by
    induction m with | zero => simp | succ m ih => rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, mul_comm]
  have hstep : (n + 1).descFactorial (k + 1) = (n + 1) * n.descFactorial k := by
    rw [hdesc (n + 1) (k + 1), Finset.prod_range_succ' (fun j => n + 1 - j) k, mul_comm, hdesc n k]
    simp only [Nat.sub_zero, Nat.succ_sub_succ]
  have h1 := Nat.descFactorial_eq_factorial_mul_choose (n + 1) (k + 1)
  have h3 := Nat.descFactorial_eq_factorial_mul_choose n k; rw [Nat.factorial_succ] at h1
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k) (by
    calc k.factorial * ((k + 1) * Nat.choose (n + 1) (k + 1)) = (k + 1) * k.factorial * Nat.choose (n + 1) (k + 1) := by ring
      _ = (n + 1) * (k.factorial * Nat.choose n k) := by rw [← h1, hstep, h3]
      _ = k.factorial * ((n + 1) * Nat.choose n k) := by ring)

private theorem sub_mul_choose_eq_succ_mul (n k : ℕ) : (n + 1 - k) * Nat.choose (n + 1) k = (n + 1) * Nat.choose n k := by
  by_cases hkn : k ≤ n + 1
  · have hsym := Nat.choose_symm hkn
    cases h : n + 1 - k with
    | zero => have hkn' : k = n + 1 := by linarith [Nat.sub_eq_zero_iff_le.mp h]
              rw [hkn', Nat.choose_self, mul_one, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), mul_zero]
    | succ m => have hmk : n + 1 = m + 1 + k := (Nat.sub_eq_iff_eq_add hkn).mp h; have hm_le : m ≤ n := by linarith
                have hnm : n - m = k := (Nat.sub_eq_iff_eq_add hm_le).mpr (by linarith)
                have h1 := succ_mul_choose_eq' n m; rw [h] at hsym; rw [hsym, ← Nat.choose_symm hm_le, hnm] at h1; exact h1
  · have hlt1 : n + 1 < k := Nat.lt_of_not_ge hkn
    rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_lt hlt1), mul_zero, mul_zero]

private theorem binom_swap_tail_ge {n : ℕ} {A B : ℤ} (hA0 : 0 ≤ A) (hAB : A ≤ B) :
    (binomZ n B : ℤ) * (binomZ (n + 1) A : ℤ) ≤ (binomZ n A : ℤ) * (binomZ (n + 1) B : ℤ) := by
  set a : ℕ := A.toNat; set b : ℕ := B.toNat
  have ha : (a : ℤ) = A := Int.toNat_of_nonneg hA0; have hb : (b : ℤ) = B := Int.toNat_of_nonneg (by linarith)
  rw [← ha, ← hb, binomZ_of_nat, binomZ_of_nat, binomZ_of_nat, binomZ_of_nat]; norm_cast
  by_cases hbn : n < b
  · rw [Nat.choose_eq_zero_of_lt hbn, zero_mul]; exact Nat.zero_le _
  · have hab' : a ≤ b := by exact_mod_cast (by linarith : (a : ℤ) ≤ (b : ℤ))
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.sub_pos_of_lt (Nat.lt_succ_of_le (hab'.trans (Nat.le_of_not_lt hbn))))
    calc (n + 1 - a) * (Nat.choose n b * Nat.choose (n + 1) a)
        = Nat.choose n b * ((n + 1 - a) * Nat.choose (n + 1) a) := by ring
      _ = Nat.choose n a * ((n + 1) * Nat.choose n b) := by rw [sub_mul_choose_eq_succ_mul n a]; ring
      _ = (n + 1 - b) * (Nat.choose n a * Nat.choose (n + 1) b) := by rw [← sub_mul_choose_eq_succ_mul n b]; ring
      _ ≤ (n + 1 - a) * (Nat.choose n a * Nat.choose (n + 1) b) := Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hab' (n + 1))

private theorem binom_shift_swap_ge {n : ℕ} {A B : ℤ} (hA0 : 0 ≤ A) (hAB : A ≤ B) :
    (binomZ n (A - 1) : ℤ) * (binomZ (n + 1) (B + 1) : ℤ) ≤ (binomZ n B : ℤ) * (binomZ (n + 1) A : ℤ) := by
  by_cases hA : A = 0
  · subst hA; rw [show (0 : ℤ) - 1 = (-1 : ℤ) by ring, binomZ_neg n (by norm_num), Nat.cast_zero, zero_mul]; positivity
  · have hA1' : 1 ≤ A := lt_of_le_of_ne hA0 (Ne.symm hA); set a : ℕ := A.toNat; set b : ℕ := B.toNat
    have ha : (a : ℤ) = A := Int.toNat_of_nonneg hA0; have hb : (b : ℤ) = B := Int.toNat_of_nonneg (by linarith)
    have ha1 : 1 ≤ a := by exact_mod_cast (by linarith : (1 : ℤ) ≤ a)
    have hab' : a ≤ b := by exact_mod_cast (by linarith : (a : ℤ) ≤ b)
    have hsub : ((a - 1 : ℕ) : ℤ) = A - 1 := by rw [Int.ofNat_sub ha1, ha]; push_cast; ring
    rw [← hsub, show B + 1 = ((b + 1 : ℕ) : ℤ) by push_cast; linarith, ← ha, ← hb,
      binomZ_of_nat, binomZ_of_nat, binomZ_of_nat, binomZ_of_nat]; norm_cast
    have h1 : a * Nat.choose (n + 1) a = (n + 1) * Nat.choose n (a - 1) := by
      have := succ_mul_choose_eq' n (a - 1); rwa [Nat.sub_add_cancel ha1] at this
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos b)
    calc (b + 1) * (Nat.choose n (a - 1) * Nat.choose (n + 1) (b + 1))
        = Nat.choose n (a - 1) * ((b + 1) * Nat.choose (n + 1) (b + 1)) := by ring
      _ = Nat.choose n b * ((n + 1) * Nat.choose n (a - 1)) := by rw [succ_mul_choose_eq' n b]; ring
      _ = a * (Nat.choose n b * Nat.choose (n + 1) a) := by rw [← h1]; ring
      _ ≤ (b + 1) * (Nat.choose n b * Nat.choose (n + 1) a) := Nat.mul_le_mul_right _ (by linarith)

private theorem binom_interval_dom (n M : ℕ) {x0 y0 : ℤ} (hM : x0 + y0 = (M : ℤ)) (hxy : x0 ≤ y0) (r s : ℕ) :
    ∑ x ∈ Finset.Icc (max (x0 - (r : ℤ)) (x0 - (s : ℤ) - 1)) (min (y0 + (r : ℤ)) (y0 + (s : ℤ) - 1)),
        (binomZ n x : ℤ) * (binomZ (n + 2) ((M : ℤ) - x) : ℤ) ≤
      ∑ x ∈ Finset.Icc (max (x0 - (r : ℤ)) (x0 - (s : ℤ))) (min (y0 + (r : ℤ)) (y0 + (s : ℤ))),
        (binomZ (n + 1) x : ℤ) * (binomZ (n + 1) ((M : ℤ) - x) : ℤ) := by
  have hS_tel : ∀ A B : ℤ, A ≤ B + 1 →
      ∑ x ∈ Finset.Icc A B, ((binomZ (n + 1) x : ℤ) * (binomZ (n + 1) ((M : ℤ) - x) : ℤ) -
        (binomZ n x : ℤ) * (binomZ (n + 2) ((M : ℤ) - x) : ℤ)) = tTerm n M A - tTerm n M (B + 1) := fun A B hAB => by
    simp_rw [binom_prod_diff_eq_telescope]; exact sum_Icc_int_telescope (tTerm n M) hAB
  rcases lt_or_ge r s with hrs | hsr
  · have hrs_z : (r : ℤ) + 1 ≤ (s : ℤ) := by exact_mod_cast hrs
    rw [max_eq_left (by linarith), min_eq_left (by linarith), max_eq_left (by linarith), min_eq_left (by linarith)]
    have hsum := hS_tel (x0 - r) (y0 + r) (by linarith); rw [Finset.sum_sub_distrib] at hsum
    have htel : tTerm n M (y0 + r + 1) ≤ tTerm n M (x0 - r) := by
      unfold tTerm
      have he1 : (M : ℤ) - (x0 - r) = y0 + r := by linarith
      have he2 : (M : ℤ) - (y0 + r + 1) = x0 - r - 1 := by linarith
      have he3 : (y0 + (r : ℤ) + 1) - 1 = y0 + r := by ring
      rw [he1, he2, he3]
      rcases le_or_gt (x0 - (r : ℤ)) 0 with hA0 | _
      · rw [binomZ_neg (n + 1) (show x0 - (r : ℤ) - 1 < 0 by linarith), binomZ_neg n (show x0 - (r : ℤ) - 1 < 0 by linarith)]; norm_num
      · exact binom_swap_tail_ge (by linarith) (by linarith)
    linarith
  · by_cases hrs_eq : r = s
    · rw [hrs_eq, max_self, min_self, max_eq_left (by linarith), min_eq_right (by linarith),
        sum_Icc_int_split_top _ (by linarith : x0 - (s : ℤ) ≤ y0 + s)]
      have hsum := hS_tel (x0 - s) (y0 + s - 1) (by linarith); rw [Finset.sum_sub_distrib] at hsum
      have ht_eq : -tTerm n M ((y0 + (s : ℤ) - 1) + 1) + (binomZ (n + 1) (y0 + s) : ℤ) * (binomZ (n + 1) ((M : ℤ) - (y0 + s)) : ℤ) =
          (binomZ n (y0 + s) : ℤ) * (binomZ (n + 1) ((M : ℤ) - (y0 + s)) : ℤ) := by
        rw [show (y0 + (s : ℤ) - 1) + 1 = y0 + s by ring]; unfold tTerm; rw [pascal_binomZ n (y0 + s)]; ring
      have hnn1 : 0 ≤ tTerm n M (x0 - s) := by unfold tTerm; positivity
      have hnn2 : 0 ≤ (binomZ n (y0 + s) : ℤ) * (binomZ (n + 1) ((M : ℤ) - (y0 + s)) : ℤ) := by positivity
      linarith
    · have hrs_z : (s : ℤ) + 1 ≤ (r : ℤ) := by exact_mod_cast lt_of_le_of_ne hsr (Ne.symm hrs_eq)
      rw [max_eq_right (by linarith), min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right (by linarith),
        sum_Icc_int_split_top _ (by linarith : x0 - (s : ℤ) ≤ y0 + s),
        sum_Icc_int_split_bot _ (by linarith : x0 - (s : ℤ) - 1 ≤ y0 + s - 1), show x0 - (s : ℤ) - 1 + 1 = x0 - s by ring]
      have hsum := hS_tel (x0 - s) (y0 + s - 1) (by linarith); rw [Finset.sum_sub_distrib] at hsum
      have htel_eq : tTerm n M (x0 - s) - tTerm n M ((y0 + (s : ℤ) - 1) + 1) +
          (binomZ (n + 1) (y0 + s) : ℤ) * (binomZ (n + 1) ((M : ℤ) - (y0 + s)) : ℤ) -
          (binomZ n (x0 - (s : ℤ) - 1) : ℤ) * (binomZ (n + 2) ((M : ℤ) - (x0 - (s : ℤ) - 1)) : ℤ) =
          (binomZ n (y0 + s) : ℤ) * (binomZ (n + 1) (x0 - s) : ℤ) - (binomZ n (x0 - (s : ℤ) - 1) : ℤ) * (binomZ (n + 1) (y0 + s + 1) : ℤ) := by
        unfold tTerm
        rw [show (y0 + (s : ℤ) - 1) + 1 = y0 + s by ring, show (M : ℤ) - (y0 + (s : ℤ)) = x0 - s by linarith,
          show (M : ℤ) - (x0 - (s : ℤ) - 1) = y0 + s + 1 by linarith, show (M : ℤ) - (x0 - (s : ℤ)) = y0 + s by linarith]
        simp only [pascal_binomZ n (y0 + s), pascal_binomZ (n + 1) (y0 + s + 1), show (y0 + (s : ℤ) + 1) - 1 = y0 + s by ring]; ring
      have hpos : (binomZ n (x0 - (s : ℤ) - 1) : ℤ) * (binomZ (n + 1) (y0 + s + 1) : ℤ) ≤
          (binomZ n (y0 + s) : ℤ) * (binomZ (n + 1) (x0 - s) : ℤ) := by
        rcases lt_or_ge (x0 - (s : ℤ)) 0 with hAn | hA0
        · rw [binomZ_neg n (by linarith), binomZ_neg (n + 1) hAn]; norm_num
        · exact binom_shift_swap_ge hA0 (by linarith)
      linarith

private theorem pair_antitone_rad {a : ℕ → ℝ} (hpos : ∀ k, 0 < a k) (hlc : ∀ k, a k * a (k + 2) ≤ a (k + 1) ^ 2)
    {x0 y0 r : ℕ} (hxy : x0 ≤ y0) (hr : r < x0) :
    a (x0 - (r + 1)) * a (y0 + (r + 1)) ≤ a (x0 - r) * a (y0 + r) := by
  have hcross : ∀ d i : ℕ, a i * a (i + d + 1) ≤ a (i + 1) * a (i + d) := fun d => by
    induction d with
    | zero => intro i; exact (mul_comm _ _).le
    | succ d ih => intro i; refine le_of_mul_le_mul_left ?_ (hpos (i + d + 1))
                   calc a (i + d + 1) * (a i * a (i + (d + 1) + 1)) = (a i * a (i + d + 1)) * a (i + d + 2) := by ring_nf
                     _ ≤ (a (i + 1) * a (i + d)) * a (i + d + 2) := mul_le_mul_of_nonneg_right (ih i) (hpos _).le
                     _ = a (i + 1) * (a (i + d) * a (i + d + 2)) := by ring
                     _ ≤ a (i + 1) * a (i + d + 1) ^ 2 := mul_le_mul_of_nonneg_left (hlc (i + d)) (hpos _).le
                     _ = a (i + d + 1) * (a (i + 1) * a (i + (d + 1))) := by ring_nf
  set i : ℕ := x0 - (r + 1)
  have hi1 : i + 1 = x0 - r := by
    have := Nat.sub_add_cancel (Nat.succ_le_of_lt hr); have := Nat.sub_add_cancel hr.le; dsimp only [i]; linarith
  have hi_le : i ≤ y0 + r := ((Nat.sub_le x0 (r + 1)).trans hxy).trans (Nat.le_add_right y0 r)
  have hcr := hcross ((y0 + r) - i) i
  rwa [hi1, Nat.add_sub_cancel' hi_le, show y0 + r + 1 = y0 + (r + 1) by ring] at hcr

private def radM (x0 y0 : ℤ) (x : ℤ) : ℕ := if x ≤ x0 then (x0 - x).toNat else (x - y0).toNat

private theorem radM_le_iff {x0 y0 : ℤ} (hxy : x0 ≤ y0) (hyx : y0 ≤ x0 + 1) (x : ℤ) (R : ℕ) :
    radM x0 y0 x ≤ R ↔ x0 - (R : ℤ) ≤ x ∧ x ≤ y0 + (R : ℤ) := by
  unfold radM; split_ifs with hx
  · have heq := Int.toNat_of_nonneg (by linarith : 0 ≤ x0 - x)
    refine ⟨fun hR => ⟨?_, by linarith⟩, fun ⟨h1, _⟩ => by exact_mod_cast (by linarith [heq] : ((x0 - x).toNat : ℤ) ≤ (R : ℤ))⟩
    have hR' : ((x0 - x).toNat : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
    linarith [heq]
  · have heq := Int.toNat_of_nonneg (by linarith : 0 ≤ x - y0)
    refine ⟨fun hR => ⟨by linarith, ?_⟩, fun ⟨_, h2⟩ => by exact_mod_cast (by linarith [heq] : ((x - y0).toNat : ℤ) ≤ (R : ℤ))⟩
    have hR' : ((x - y0).toNat : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
    linarith [heq]

private theorem pair_eval_radM (c : ℕ → ℝ) {x0 y0 K : ℕ} (hK : x0 + y0 = K)
    (hxy : x0 ≤ y0) (hyx : y0 ≤ x0 + 1) {u : ℤ} (hu0 : 0 ≤ u) (huK : u ≤ (K : ℤ)) :
    radM (x0 : ℤ) (y0 : ℤ) u ≤ x0 ∧
    c u.toNat * c ((K : ℤ) - u).toNat =
      (if radM (x0 : ℤ) (y0 : ℤ) u ≤ x0 then c (x0 - radM (x0 : ℤ) (y0 : ℤ) u) * c (y0 + radM (x0 : ℤ) (y0 : ℤ) u) else 0) := by
  have hiff := (radM_le_iff (by exact_mod_cast hxy : (x0 : ℤ) ≤ y0) (by exact_mod_cast hyx : (y0 : ℤ) ≤ (x0 : ℤ) + 1) u x0).mpr
    ⟨by linarith, by linarith⟩
  refine ⟨hiff, ?_⟩; split_ifs
  have hu_eq : (u.toNat : ℤ) = u := Int.toNat_of_nonneg hu0
  have hKu_eq : (((K : ℤ) - u).toNat : ℤ) = (K : ℤ) - u := Int.toNat_of_nonneg (by linarith)
  unfold radM; split_ifs with hle
  · have hr := Int.toNat_of_nonneg (by linarith : 0 ≤ (x0 : ℤ) - u)
    have hr_le : ((x0 : ℤ) - u).toNat ≤ x0 := by exact_mod_cast (by linarith : (((x0 : ℤ) - u).toNat : ℤ) ≤ x0)
    have hu_n : u.toNat = x0 - ((x0 : ℤ) - u).toNat := by exact_mod_cast (by rw [Int.ofNat_sub hr_le]; linarith : (u.toNat : ℤ) = ((x0 - ((x0 : ℤ) - u).toNat : ℕ) : ℤ))
    have hKu_n : ((K : ℤ) - u).toNat = y0 + ((x0 : ℤ) - u).toNat := by exact_mod_cast (by push_cast; linarith : (((K : ℤ) - u).toNat : ℤ) = ((y0 + ((x0 : ℤ) - u).toNat : ℕ) : ℤ))
    rw [hu_n, hKu_n]
  · have hr := Int.toNat_of_nonneg (by linarith : 0 ≤ u - (y0 : ℤ))
    have hr_le : (u - (y0 : ℤ)).toNat ≤ x0 := by exact_mod_cast (by linarith : ((u - (y0 : ℤ)).toNat : ℤ) ≤ x0)
    have hKu_n : ((K : ℤ) - u).toNat = x0 - (u - (y0 : ℤ)).toNat := by exact_mod_cast (by rw [Int.ofNat_sub hr_le]; linarith : (((K : ℤ) - u).toNat : ℤ) = ((x0 - (u - (y0 : ℤ)).toNat : ℕ) : ℤ))
    have hu_n : u.toNat = y0 + (u - (y0 : ℤ)).toNat := by exact_mod_cast (by push_cast; linarith : (u.toNat : ℤ) = ((y0 + (u - (y0 : ℤ)).toNat : ℕ) : ℤ))
    rw [hKu_n, hu_n, mul_comm]

private theorem sum_range_diff_indicator {F : ℕ → ℝ} (M r : ℕ) (hr : r ≤ M) (hF1 : F (M + 1) = 0) :
    F r = ∑ R ∈ Finset.range (M + 1), (if r ≤ R then (1 : ℝ) else 0) * (F R - F (R + 1)) := by
  have h1 : ∑ R ∈ Finset.range (M + 1), (if r ≤ R then (1 : ℝ) else 0) * (F R - F (R + 1)) =
      ∑ R ∈ Finset.Ico r (M + 1), (F R - F (R + 1)) := by
    have heq : (fun R => (if r ≤ R then (1 : ℝ) else 0) * (F R - F (R + 1))) = (fun R => if r ≤ R then F R - F (R + 1) else 0) := by
      funext R; split_ifs <;> ring
    rw [heq, ← Finset.sum_filter]; congr 1; apply Finset.ext; intro R; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; exact and_comm
  rw [h1, Finset.sum_Ico_eq_sub _ (by linarith : r ≤ M + 1), Finset.sum_range_sub' F (M + 1), Finset.sum_range_sub' F r, hF1]; ring

private theorem abel_box_swap (M x0 y0 p0 : ℕ) (hxy : x0 ≤ y0) (hyx : y0 ≤ x0 + 1) (c : ℤ → ℤ)
    (hc0 : ∀ x : ℤ, c x ≠ 0 → 0 ≤ x ∧ x ≤ (M : ℤ)) (f g : ℕ → ℝ) (hfM : f (x0 + 1) = 0) (hgM : g (p0 + 1) = 0)
    (sB : ℤ → ℕ) (loB hiB : ℕ → ℤ) (hs_iff : ∀ x S, S ≤ p0 → (sB x ≤ S ↔ loB S ≤ x ∧ x ≤ hiB S))
    (hr_bd : ∀ x : ℤ, c x ≠ 0 → radM x0 y0 x ≤ x0 ∧ sB x ≤ p0) :
    ∑ x ∈ Finset.Icc (0 : ℤ) (M : ℤ), (c x : ℝ) * f (radM x0 y0 x) * g (sB x) =
      ∑ R ∈ Finset.range (x0 + 1), ∑ S ∈ Finset.range (p0 + 1),
        (∑ x ∈ Finset.Icc (max ((x0 : ℤ) - R) (loB S)) (min ((y0 : ℤ) + R) (hiB S)), (c x : ℝ)) * (f R - f (R + 1)) * (g S - g (S + 1)) := by
  have h1 : ∑ x ∈ Finset.Icc (0 : ℤ) (M : ℤ), (c x : ℝ) * f (radM x0 y0 x) * g (sB x) =
      ∑ x ∈ Finset.Icc (0 : ℤ) (M : ℤ), ∑ R ∈ Finset.range (x0 + 1), ∑ S ∈ Finset.range (p0 + 1),
        (c x : ℝ) * ((if radM x0 y0 x ≤ R then (1 : ℝ) else 0) * (f R - f (R + 1))) *
          ((if sB x ≤ S then (1 : ℝ) else 0) * (g S - g (S + 1))) := by
    refine Finset.sum_congr rfl fun x _ => ?_; by_cases hcx : c x = 0; simp [hcx]
    obtain ⟨hr, hs⟩ := hr_bd x hcx
    conv_lhs => rw [sum_range_diff_indicator x0 (radM x0 y0 x) hr hfM, sum_range_diff_indicator p0 (sB x) hs hgM]
    rw [mul_assoc (c x : ℝ), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ => by rw [← mul_assoc (c x : ℝ), Finset.mul_sum]
  rw [h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun R _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S hS => ?_
  have hSp := Nat.lt_succ_iff.mp (Finset.mem_range.mp hS)
  have hmin : ∑ x ∈ Finset.Icc (0 : ℤ) (M : ℤ), (if radM x0 y0 x ≤ R ∧ sB x ≤ S then (c x : ℝ) else 0) =
      ∑ x ∈ Finset.Icc (max ((x0 : ℤ) - R) (loB S)) (min ((y0 : ℤ) + R) (hiB S)), (c x : ℝ) := by
    rw [← Finset.sum_filter]; refine Finset.sum_subset (fun x hx => ?_) (fun x hx hnot => ?_)
    · obtain ⟨_, hR1, hS2⟩ := Finset.mem_filter.mp hx
      have h1' := (radM_le_iff (by exact_mod_cast hxy : (x0 : ℤ) ≤ y0) (by exact_mod_cast hyx : (y0 : ℤ) ≤ (x0 : ℤ) + 1) x R).mp hR1
      have h2' := (hs_iff x S hSp).mp hS2; exact Finset.mem_Icc.mpr ⟨max_le h1'.1 h2'.1, le_min h1'.2 h2'.2⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hnot
      by_cases hcx : c x = 0; simp [hcx]
      rcases Finset.mem_Icc.mp hx with ⟨hlo, hhi⟩
      have h1' := (radM_le_iff (by exact_mod_cast hxy : (x0 : ℤ) ≤ y0) (by exact_mod_cast hyx : (y0 : ℤ) ≤ (x0 : ℤ) + 1) x R).mpr
        ⟨le_trans (le_max_left _ _) hlo, le_trans hhi (min_le_left _ _)⟩
      have h2' := (hs_iff x S hSp).mpr ⟨le_trans (le_max_right _ _) hlo, le_trans hhi (min_le_right _ _)⟩
      exact False.elim (hnot ⟨hc0 x hcx, h1', h2'⟩)
  rw [← hmin, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_; by_cases hR' : radM x0 y0 x ≤ R <;> by_cases hS' : sB x ≤ S <;> simp [hR', hS']

private theorem conv_prod_eq_sum_M (a b : ℕ → ℝ) (n n1 n2 : ℕ) (hn : n1 + n2 = 2 * n + 2) :
    jensenBinomConv a b n1 * jensenBinomConv a b n2 =
      ∑ M ∈ Finset.range (2 * n + 3), ∑ x ∈ Finset.Icc (0 : ℤ) (M : ℤ),
        (binomZ n1 x : ℝ) * (binomZ n2 ((M : ℤ) - x) : ℝ) *
          a x.toNat * a ((M : ℤ) - x).toNat * b ((n1 : ℤ) - x).toNat * b ((n2 : ℤ) - ((M : ℤ) - x)).toNat := by
  let sub := ((Finset.range (2 * n + 3)).sigma (fun M => Finset.Icc (0 : ℤ) (M : ℤ))).filter
    (fun q => q.2 ≤ (n1 : ℤ) ∧ (q.1 : ℤ) - q.2 ≤ (n2 : ℤ))
  calc jensenBinomConv a b n1 * jensenBinomConv a b n2
      = ∑ p ∈ Finset.range (n1 + 1) ×ˢ Finset.range (n2 + 1),
          ((Nat.choose n1 p.1 : ℝ) * a p.1 * b (n1 - p.1)) * ((Nat.choose n2 p.2 : ℝ) * a p.2 * b (n2 - p.2)) := by
            rw [jensenBinomConv, jensenBinomConv, Finset.sum_mul_sum, ← Finset.sum_product']
    _ = ∑ q ∈ sub, (binomZ n1 q.2 : ℝ) * (binomZ n2 ((q.1 : ℤ) - q.2) : ℝ) *
          a q.2.toNat * a ((q.1 : ℤ) - q.2).toNat * b ((n1 : ℤ) - q.2).toNat * b ((n2 : ℤ) - ((q.1 : ℤ) - q.2)).toNat := by
            refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, (p.1 : ℤ)⟩)
              (fun p hp => by
                rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
                have h1' := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1); have h2' := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2)
                simp only [sub, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
                refine ⟨⟨by linarith, Int.natCast_nonneg _, by exact_mod_cast (by linarith : p.1 ≤ p.1 + p.2)⟩, by exact_mod_cast h1', ?_⟩
                rw [show ((p.1 + p.2 : ℕ) : ℤ) - (p.1 : ℤ) = (p.2 : ℤ) by push_cast; ring]; exact_mod_cast h2')
              (fun p₁ _ p₂ _ heq => by
                have hf := congrArg Sigma.fst heq
                have h1 : p₁.1 = p₂.1 := by exact_mod_cast (by have := congrArg Sigma.snd heq; simpa using this)
                ext <;> [exact h1; linarith])
              (fun q hq => by
                simp only [sub, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq
                set i : ℕ := q.2.toNat; set j : ℕ := ((q.1 : ℤ) - q.2).toNat
                have hi : (i : ℤ) = q.2 := Int.toNat_of_nonneg hq.1.2.1; have hj : (j : ℤ) = (q.1 : ℤ) - q.2 := Int.toNat_of_nonneg (by linarith)
                exact ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by exact_mod_cast (by linarith : (i : ℤ) < n1 + 1)),
                  Finset.mem_range.mpr (by exact_mod_cast (by linarith : (j : ℤ) < n2 + 1))⟩,
                  Sigma.ext (by exact_mod_cast (by linarith : (i + j : ℤ) = (q.1 : ℤ))) (by simp [hi])⟩)
              (fun p hp => by
                rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
                have h1' := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1); have h2' := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2)
                dsimp only; rw [binomZ_of_nat, show ((p.1 + p.2 : ℕ) : ℤ) - (p.1 : ℤ) = (p.2 : ℤ) by push_cast; ring,
                  binomZ_of_nat, Int.toNat_natCast, Int.toNat_natCast,
                  show (n1 : ℤ) - (p.1 : ℤ) = ((n1 - p.1 : ℕ) : ℤ) by push_cast [Int.ofNat_sub h1']; ring,
                  show (n2 : ℤ) - (p.2 : ℤ) = ((n2 - p.2 : ℕ) : ℤ) by push_cast [Int.ofNat_sub h2']; ring,
                  Int.toNat_natCast, Int.toNat_natCast]; ring)
    _ = ∑ q ∈ (Finset.range (2 * n + 3)).sigma (fun M => Finset.Icc (0 : ℤ) (M : ℤ)),
          (binomZ n1 q.2 : ℝ) * (binomZ n2 ((q.1 : ℤ) - q.2) : ℝ) *
            a q.2.toNat * a ((q.1 : ℤ) - q.2).toNat * b ((n1 : ℤ) - q.2).toNat * b ((n2 : ℤ) - ((q.1 : ℤ) - q.2)).toNat := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hnot => ?_
          simp only [sub, Finset.mem_filter, not_and, not_le] at hnot
          by_cases h1 : q.2 ≤ (n1 : ℤ); rw [binomZ_gt n2 (hnot ‹_› h1)]; simp; rw [binomZ_gt n1 (lt_of_not_ge h1)]; simp
    _ = _ := (Finset.sum_sigma' (Finset.range (2 * n + 3)) (fun M => Finset.Icc (0 : ℤ) (M : ℤ))
          (fun M x => (binomZ n1 x : ℝ) * (binomZ n2 ((M : ℤ) - x) : ℝ) *
            a x.toNat * a ((M : ℤ) - x).toNat * b ((n1 : ℤ) - x).toNat * b ((n2 : ℤ) - ((M : ℤ) - x)).toNat)).symm

private def binomC1 (n M : ℕ) (x : ℤ) : ℤ := (binomZ (n + 1) x : ℤ) * (binomZ (n + 1) ((M : ℤ) - x) : ℤ)
private def binomC2 (n M : ℕ) (x : ℤ) : ℤ := (binomZ n x : ℤ) * (binomZ (n + 2) ((M : ℤ) - x) : ℤ)

private theorem walkup_fixedM_core {a b : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_lc : ∀ k, a k * a (k + 2) ≤ a (k + 1) ^ 2)
    (hb_pos : ∀ k, 0 < b k) (hb_lc : ∀ k, b k * b (k + 2) ≤ b (k + 1) ^ 2) (n M x0 y0 Mb p0 q0 : ℕ)
    (hM_xy : x0 + y0 = M) (hxy_le : x0 ≤ y0) (hyx_le1 : y0 ≤ x0 + 1)
    (hMb_eq : (Mb : ℤ) = 2 * (n : ℤ) + 2 - (M : ℤ)) (hp_eq : (p0 : ℤ) = (n : ℤ) + 1 - (y0 : ℤ)) (hq_eq : (q0 : ℤ) = (n : ℤ) + 1 - (x0 : ℤ))
    (hMb_pq : p0 + q0 = Mb) (hpq_le : p0 ≤ q0) (hqp_le1 : q0 ≤ p0 + 1) :
    ∑ x ∈ Finset.Icc (0 : ℤ) (M : ℤ), (binomC2 n M x : ℝ) * a x.toNat * a ((M : ℤ) - x).toNat *
        b ((n : ℤ) - x).toNat * b ((n + 2 : ℤ) - ((M : ℤ) - x)).toNat ≤
      ∑ x ∈ Finset.Icc (0 : ℤ) (M : ℤ), (binomC1 n M x : ℝ) * a x.toNat * a ((M : ℤ) - x).toNat *
        b ((n + 1 : ℤ) - x).toNat * b ((n + 1 : ℤ) - ((M : ℤ) - x)).toNat := by
  let f : ℕ → ℝ := fun r => if r ≤ x0 then a (x0 - r) * a (y0 + r) else 0
  let g : ℕ → ℝ := fun s => if s ≤ p0 then b (p0 - s) * b (q0 + s) else 0
  have hf_anti : ∀ R ∈ Finset.range (x0 + 1), 0 ≤ f R - f (R + 1) := fun R hR => by
    have hRx := Nat.lt_succ_iff.mp (Finset.mem_range.mp hR); dsimp only [f]
    by_cases hR1 : R + 1 ≤ x0
    · simp only [hRx, hR1, ↓reduceIte, sub_nonneg]; exact pair_antitone_rad ha_pos ha_lc hxy_le hR1
    · simp only [hRx, hR1, ↓reduceIte, sub_zero]; exact mul_nonneg (ha_pos _).le (ha_pos _).le
  have hg_anti : ∀ S ∈ Finset.range (p0 + 1), 0 ≤ g S - g (S + 1) := fun S hS => by
    have hSp := Nat.lt_succ_iff.mp (Finset.mem_range.mp hS); dsimp only [g]
    by_cases hS1 : S + 1 ≤ p0
    · simp only [hSp, hS1, ↓reduceIte, sub_nonneg]; exact pair_antitone_rad hb_pos hb_lc hpq_le hS1
    · simp only [hSp, hS1, ↓reduceIte, sub_zero]; exact mul_nonneg (hb_pos _).le (hb_pos _).le
  have hbinom_bd : ∀ k : ℤ, ∀ m : ℕ, binomZ m k ≠ 0 → 0 ≤ k ∧ k ≤ (m : ℤ) := fun k m hne => by
    by_contra hnot; rw [not_and_or, not_le, not_le] at hnot; rcases hnot with hk | hk <;> [exact hne (binomZ_neg m hk); exact hne (binomZ_gt m hk)]
  have hrB : ∀ x : ℤ, radM (p0 : ℤ) (q0 : ℤ) ((n + 1 : ℤ) - x) = radM (x0 : ℤ) (y0 : ℤ) x := fun x => by
    unfold radM; rw [hp_eq, hq_eq]
    by_cases hx : x ≤ (x0 : ℤ)
    · by_cases hp : (n + 1 : ℤ) - x ≤ (n : ℤ) + 1 - (y0 : ℤ)
      · simp only [hp, hx, ↓reduceIte]; have : (x0 : ℤ) ≤ y0 := by exact_mod_cast hxy_le
        congr 1; linarith
      · simp only [hp, hx, ↓reduceIte]; congr 1; linarith
    · by_cases hp : (n + 1 : ℤ) - x ≤ (n : ℤ) + 1 - (y0 : ℤ)
      · simp only [hp, hx, ↓reduceIte]; congr 1; linarith
      · have : (y0 : ℤ) ≤ (x0 : ℤ) + 1 := by exact_mod_cast hyx_le1
        exfalso; linarith
  have hrew : ∀ (c : ℤ → ℤ) (n1 n2 : ℕ), (n1 : ℤ) + (n2 : ℤ) = 2 * (n : ℤ) + 2 → ∀ (sB : ℤ → ℕ),
      (∀ x, c x ≠ 0 → 0 ≤ (n1 : ℤ) - x ∧ (n1 : ℤ) - x ≤ (Mb : ℤ) ∧ 0 ≤ x ∧ x ≤ (M : ℤ) ∧ sB x = radM (p0 : ℤ) (q0 : ℤ) ((n1 : ℤ) - x)) →
      ∑ x ∈ Finset.Icc (0 : ℤ) (M : ℤ), (c x : ℝ) * a x.toNat * a ((M : ℤ) - x).toNat *
        b ((n1 : ℤ) - x).toNat * b ((n2 : ℤ) - ((M : ℤ) - x)).toNat =
      ∑ x ∈ Finset.Icc (0 : ℤ) (M : ℤ), (c x : ℝ) * f (radM x0 y0 x) * g (sB x) := fun c n1 n2 hn12 sB hsB => by
    refine Finset.sum_congr rfl fun x _ => ?_; by_cases hcx : c x = 0; simp [hcx]
    obtain ⟨hn1x, hn1M, hx0, hxM, hs_eq⟩ := hsB x hcx
    have hA := pair_eval_radM a hM_xy hxy_le hyx_le1 hx0 hxM; have hB := pair_eval_radM b hMb_pq hpq_le hqp_le1 hn1x hn1M
    rw [show (Mb : ℤ) - ((n1 : ℤ) - x) = (n2 : ℤ) - ((M : ℤ) - x) by linarith, ← hs_eq] at hB
    calc (c x : ℝ) * a x.toNat * a ((M : ℤ) - x).toNat * b ((n1 : ℤ) - x).toNat * b ((n2 : ℤ) - ((M : ℤ) - x)).toNat
        = (c x : ℝ) * (a x.toNat * a ((M : ℤ) - x).toNat) * (b ((n1 : ℤ) - x).toNat * b ((n2 : ℤ) - ((M : ℤ) - x)).toNat) := by ring
      _ = (c x : ℝ) * f (radM x0 y0 x) * g (sB x) := by rw [hA.2, hB.2]
  have hc1_ok : ∀ x, binomC1 n M x ≠ 0 → 0 ≤ (n + 1 : ℤ) - x ∧ (n + 1 : ℤ) - x ≤ (Mb : ℤ) ∧ 0 ≤ x ∧ x ≤ (M : ℤ) ∧ radM x0 y0 x = radM p0 q0 ((n + 1 : ℤ) - x) := fun x hx => by
    have h1 := hbinom_bd x (n + 1) (fun h => hx (by simp [binomC1, h])); push_cast at h1
    have h2 := hbinom_bd ((M : ℤ) - x) (n + 1) (fun h => hx (by simp [binomC1, h])); push_cast at h2
    exact ⟨by linarith, by linarith [hMb_eq], h1.1, by linarith, (hrB x).symm⟩
  have hc2_ok : ∀ x, binomC2 n M x ≠ 0 → 0 ≤ (n : ℤ) - x ∧ (n : ℤ) - x ≤ (Mb : ℤ) ∧ 0 ≤ x ∧ x ≤ (M : ℤ) ∧ radM p0 q0 ((n : ℤ) - x) = radM p0 q0 ((n : ℤ) - x) := fun x hx => by
    have h1 := hbinom_bd x n (fun h => hx (by simp [binomC2, h]))
    have h2 := hbinom_bd ((M : ℤ) - x) (n + 2) (fun h => hx (by simp [binomC2, h])); push_cast at h2
    exact ⟨by linarith, by linarith [hMb_eq], h1.1, by linarith, rfl⟩
  have hLHS_sw := abel_box_swap M x0 y0 p0 hxy_le hyx_le1 (binomC1 n M) (fun x hx => ⟨(hc1_ok x hx).2.2.1, (hc1_ok x hx).2.2.2.1⟩)
    f g (by dsimp only [f]; split_ifs with h; linarith; rfl) (by dsimp only [g]; split_ifs with h; linarith; rfl)
    (radM x0 y0) (fun S => (x0 : ℤ) - S) (fun S => (y0 : ℤ) + S)
    (fun x S _ => radM_le_iff (by exact_mod_cast hxy_le) (by exact_mod_cast hyx_le1) x S)
    (fun x hx => by
      obtain ⟨h1, _, _, _, h5⟩ := hc1_ok x hx
      refine ⟨(radM_le_iff (by exact_mod_cast hxy_le) (by exact_mod_cast hyx_le1) x x0).mpr ⟨by linarith, by linarith⟩, ?_⟩
      rw [h5]; exact (radM_le_iff (by exact_mod_cast hpq_le) (by exact_mod_cast hqp_le1) ((n + 1 : ℤ) - x) p0).mpr ⟨by linarith, by linarith [hMb_pq, hp_eq, hq_eq]⟩)
  have hRHS_sw := abel_box_swap M x0 y0 p0 hxy_le hyx_le1 (binomC2 n M) (fun x hx => ⟨(hc2_ok x hx).2.2.1, (hc2_ok x hx).2.2.2.1⟩)
    f g (by dsimp only [f]; split_ifs with h; linarith; rfl) (by dsimp only [g]; split_ifs with h; linarith; rfl)
    (fun x => radM p0 q0 ((n : ℤ) - x)) (fun S => (x0 : ℤ) - S - 1) (fun S => (y0 : ℤ) + S - 1)
    (fun x S _ => by
      rw [radM_le_iff (by exact_mod_cast hpq_le) (by exact_mod_cast hqp_le1) ((n : ℤ) - x) S, hp_eq, hq_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩)
    (fun x hx => by
      obtain ⟨h1, _, _, _, _⟩ := hc2_ok x hx
      exact ⟨(radM_le_iff (by exact_mod_cast hxy_le) (by exact_mod_cast hyx_le1) x x0).mpr ⟨by linarith, by linarith⟩,
        (radM_le_iff (by exact_mod_cast hpq_le) (by exact_mod_cast hqp_le1) ((n : ℤ) - x) p0).mpr ⟨by linarith, by linarith [hMb_pq, hp_eq, hq_eq]⟩⟩)
  have hrew1 := hrew (binomC1 n M) (n + 1) (n + 1) (by push_cast; ring) (radM x0 y0) hc1_ok
  have hrew2 := hrew (binomC2 n M) n (n + 2) (by push_cast; ring) (fun x => radM p0 q0 ((n : ℤ) - x)) hc2_ok
  push_cast at hrew1 hrew2; rw [hrew1, hrew2, hLHS_sw, hRHS_sw]
  refine Finset.sum_le_sum fun R hR => Finset.sum_le_sum fun S hS => ?_
  have hdom : ∑ x ∈ Finset.Icc (max ((x0 : ℤ) - (R : ℤ)) ((x0 : ℤ) - (S : ℤ) - 1)) (min ((y0 : ℤ) + (R : ℤ)) ((y0 : ℤ) + (S : ℤ) - 1)), (binomC2 n M x : ℝ) ≤
      ∑ x ∈ Finset.Icc (max ((x0 : ℤ) - (R : ℤ)) ((x0 : ℤ) - (S : ℤ))) (min ((y0 : ℤ) + (R : ℤ)) ((y0 : ℤ) + (S : ℤ))), (binomC1 n M x : ℝ) := by
    have hz : ∑ x ∈ Finset.Icc (max ((x0 : ℤ) - (R : ℤ)) ((x0 : ℤ) - (S : ℤ) - 1)) (min ((y0 : ℤ) + (R : ℤ)) ((y0 : ℤ) + (S : ℤ) - 1)), binomC2 n M x ≤
        ∑ x ∈ Finset.Icc (max ((x0 : ℤ) - (R : ℤ)) ((x0 : ℤ) - (S : ℤ))) (min ((y0 : ℤ) + (R : ℤ)) ((y0 : ℤ) + (S : ℤ))), binomC1 n M x :=
      binom_interval_dom n M (by exact_mod_cast hM_xy) (by exact_mod_cast hxy_le) R S
    simpa only [Int.cast_sum] using (Int.cast_le (R := ℝ)).mpr hz
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdom (hf_anti R hR)) (hg_anti S hS)

private theorem walkup_fixedM_ineq {a b : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_lc : ∀ k, a k * a (k + 2) ≤ a (k + 1) ^ 2)
    (hb_pos : ∀ k, 0 < b k) (hb_lc : ∀ k, b k * b (k + 2) ≤ b (k + 1) ^ 2) (n M : ℕ) (hM : M ≤ 2 * n + 2) :
    ∑ x ∈ Finset.Icc (0 : ℤ) (M : ℤ), (binomZ n x : ℝ) * (binomZ (n + 2) ((M : ℤ) - x) : ℝ) *
        a x.toNat * a ((M : ℤ) - x).toNat * b ((n : ℤ) - x).toNat * b ((n + 2 : ℤ) - ((M : ℤ) - x)).toNat ≤
      ∑ x ∈ Finset.Icc (0 : ℤ) (M : ℤ), (binomZ (n + 1) x : ℝ) * (binomZ (n + 1) ((M : ℤ) - x) : ℝ) *
        a x.toNat * a ((M : ℤ) - x).toNat * b ((n + 1 : ℤ) - x).toNat * b ((n + 1 : ℤ) - ((M : ℤ) - x)).toNat := by
  set x0 : ℕ := M / 2; set y0 : ℕ := M - x0
  have hM_xy : x0 + y0 = M := Nat.add_sub_of_le (Nat.div_le_self M 2)
  have hx0_def : 2 * x0 + M % 2 = M := Nat.div_add_mod M 2; have hml : M % 2 < 2 := Nat.mod_lt M (by norm_num)
  have hxy_le : x0 ≤ y0 := by exact_mod_cast (by
    have h0 : (0 : ℤ) ≤ ((M % 2 : ℕ) : ℤ) := Int.natCast_nonneg _
    linarith [show 2 * (x0 : ℤ) + ((M % 2 : ℕ) : ℤ) = (M : ℤ) by exact_mod_cast hx0_def, show (x0 : ℤ) + (y0 : ℤ) = (M : ℤ) by exact_mod_cast hM_xy] : (x0 : ℤ) ≤ (y0 : ℤ))
  have hyx_le1 : y0 ≤ x0 + 1 := Nat.sub_le_iff_le_add.mpr (by linarith [hx0_def, hml])
  have hy0_n1 : y0 ≤ n + 1 := by by_contra hlt; push Not at hlt; linarith
  set Mb : ℕ := 2 * n + 2 - M; set p0 : ℕ := n + 1 - y0; set q0 : ℕ := n + 1 - x0; have hx0_n1 : x0 ≤ n + 1 := hxy_le.trans hy0_n1
  have hMb_eq : (Mb : ℤ) = 2 * (n : ℤ) + 2 - (M : ℤ) := by dsimp only [Mb]; rw [Int.ofNat_sub hM]; push_cast; ring
  have hp_eq : (p0 : ℤ) = (n : ℤ) + 1 - (y0 : ℤ) := by dsimp only [p0]; rw [Int.ofNat_sub hy0_n1]; push_cast; ring
  have hq_eq : (q0 : ℤ) = (n : ℤ) + 1 - (x0 : ℤ) := by dsimp only [q0]; rw [Int.ofNat_sub hx0_n1]; push_cast; ring
  have hM_z : (x0 : ℤ) + (y0 : ℤ) = (M : ℤ) := by exact_mod_cast hM_xy
  have hxy_z : (x0 : ℤ) ≤ (y0 : ℤ) := by exact_mod_cast hxy_le
  have hyx_z : (y0 : ℤ) ≤ (x0 : ℤ) + 1 := by exact_mod_cast hyx_le1
  simpa only [binomC1, binomC2, Int.cast_mul, Int.cast_natCast] using walkup_fixedM_core ha_pos ha_lc hb_pos hb_lc n M x0 y0 Mb p0 q0
    hM_xy hxy_le hyx_le1 hMb_eq hp_eq hq_eq
    (by exact_mod_cast (by linarith [hMb_eq, hp_eq, hq_eq, hM_z] : (p0 : ℤ) + (q0 : ℤ) = (Mb : ℤ)))
    (by exact_mod_cast (by linarith [hp_eq, hq_eq, hxy_z] : (p0 : ℤ) ≤ (q0 : ℤ)))
    (by exact_mod_cast (by linarith [hp_eq, hq_eq, hyx_z] : (q0 : ℤ) ≤ (p0 : ℤ) + 1))

/-- **Walkup's Theorem on `jensenBinomConv` (`GRH37.1`):** -/
theorem walkup_binomConv_all_n_turan_and_deg2_hyperbolic {a b : ℕ → ℝ}
    (ha : ∀ k : ℕ, 0 < a k ∧ a k * a (k + 2) ≤ a (k + 1) ^ 2)
    (hb : ∀ k : ℕ, 0 < b k ∧ b k * b (k + 2) ≤ b (k + 1) ^ 2) (n : ℕ) :
    let γ := jensenBinomConv a b
    0 < γ n ∧ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n) := by
  dsimp only
  have hγ_pos : ∀ m : ℕ, 0 < jensenBinomConv a b m := fun m => by
    unfold jensenBinomConv; refine Finset.sum_pos (fun k hk => ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
    exact mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (ha k).1) (hb _).1
  have hsq := conv_prod_eq_sum_M a b n (n + 1) (n + 1) (by ring); have hprod := conv_prod_eq_sum_M a b n n (n + 2) (by ring); rw [← sq] at hsq
  have hturan : jensenBinomConv a b n * jensenBinomConv a b (n + 2) ≤ jensenBinomConv a b (n + 1) ^ 2 := by
    rw [hsq, hprod]; exact Finset.sum_le_sum fun M hM => walkup_fixedM_ineq (fun k => (ha k).1) (fun k => (ha k).2)
      (fun k => (hb k).1) (fun k => (hb k).2) n M (Nat.lt_succ_iff.mp (Finset.mem_range.mp hM))
  exact ⟨hγ_pos n, hturan, (jensenPoly_deg2_hyperbolic_iff_turan (hγ_pos (n + 2)).ne').mpr hturan⟩

-- ============================================================================
-- SECTION 2: QUADRATIC DEDEKIND & BIQUADRATIC WALKUP BRIDGES (`GRH37.2`)
-- ============================================================================

/-- Balanced 4-factor binomial convolution for biquadratic and cyclotomic Zeta fields. -/
noncomputable def quadrupleBinomConv (γ₀ γ₁ γ₂ γ₃ : ℕ → ℝ) (n : ℕ) : ℝ :=
  jensenBinomConv (jensenBinomConv γ₀ γ₁) (jensenBinomConv γ₂ γ₃) n

/-- Four-factor Walkup closure on `quadrupleBinomConv`. -/
theorem walkup4_all_n_turan_and_deg2_hyperbolic {γ₀ γ₁ γ₂ γ₃ : ℕ → ℝ}
    (h0 : ∀ k : ℕ, 0 < γ₀ k ∧ γ₀ k * γ₀ (k + 2) ≤ γ₀ (k + 1) ^ 2) (h1 : ∀ k : ℕ, 0 < γ₁ k ∧ γ₁ k * γ₁ (k + 2) ≤ γ₁ (k + 1) ^ 2)
    (h2 : ∀ k : ℕ, 0 < γ₂ k ∧ γ₂ k * γ₂ (k + 2) ≤ γ₂ (k + 1) ^ 2) (h3 : ∀ k : ℕ, 0 < γ₃ k ∧ γ₃ k * γ₃ (k + 2) ≤ γ₃ (k + 1) ^ 2) (n : ℕ) :
    let γ := quadrupleBinomConv γ₀ γ₁ γ₂ γ₃
    0 < γ n ∧ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n) :=
  walkup_binomConv_all_n_turan_and_deg2_hyperbolic
    (fun k => let h := walkup_binomConv_all_n_turan_and_deg2_hyperbolic h0 h1 k; ⟨h.1, h.2.1⟩)
    (fun k => let h := walkup_binomConv_all_n_turan_and_deg2_hyperbolic h2 h3 k; ⟨h.1, h.2.1⟩) n

private theorem xiPolyaJensenGamma_summable' (R : ℝ) (hR : 0 < R) :
    Summable (fun k : ℕ => |xiPolyaJensenGamma k| * R ^ k / (Nat.factorial k : ℝ)) := by
  have hhs := (completedXiAbsorber_eq_polyaIntegral_and_gamma_series ((Real.sqrt R : ℝ) : ℂ)).2.summable
  have hre : Summable (fun k : ℕ => xiPolyaJensenGamma k / (Nat.factorial k : ℝ) * R ^ k) := by
    refine (hhs.map (Complex.reCLM : ℂ →L[ℝ] ℝ) Complex.reCLM.continuous).congr fun k => ?_
    have hsq : ((Real.sqrt R : ℝ) : ℂ) ^ (2 * k) = ((R ^ k : ℝ) : ℂ) := by rw [pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt hR.le, Complex.ofReal_pow]
    simp only [Function.comp_apply, Complex.reCLM_apply, hsq, ← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact hre.congr fun k => by rw [abs_of_pos (xiPolyaJensenGamma_pos_and_raw_moments_logConvex k).2.1]; ring

private theorem completedXiAbsorber_one_mul_zero_ne : completedXiAbsorber ((1 : ℂ) * (1 - 1)) ≠ 0 := by
  have h0 := xiUnitDiskH_origin_and_circle_ray.1; unfold xiUnitDiskH at h0
  rw [show -(0 : ℂ) / (1 - 0) ^ 2 = 0 by norm_num] at h0; rw [show (1 : ℂ) * (1 - 1) = 0 by ring, h0]; norm_num

private theorem completedCharAbsorber_one_mul_zero_ne {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hcert : CertifiedNoSiegelZero D χ χZ) :
    let ε : CharParity := if χ.Even then .even0 else .odd1; completedCharAbsorber D χZ ε ((1 : ℂ) * (1 - 1)) ≠ 0 := by
  intro ε; obtain ⟨hprim, hinv, hroot, hlift, _, _, _⟩ := hcert
  have hD_c0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have hχ_ne1 : χ ≠ 1 := fun h => by unfold DirichletCharacter.IsPrimitive at hprim; rw [h, DirichletCharacter.conductor_one] at hprim; linarith
  have hL1 := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ_ne1) (by rw [Complex.one_re])
  have hcomp1 : DirichletCharacter.completedLFunction χ 1 ≠ 0 := fun hc0 =>
    hL1 (by rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 1 (Or.inl one_ne_zero), hc0, zero_div])
  rcases χ.even_or_odd with he | ho
  · simp only [ε, he, ↓reduceIte]; rw [completedCharAbsorber_even_eq_completedLFunction hD2 hprim he hinv hroot hlift.1 1]
    exact mul_ne_zero (by rw [ne_eq, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hD_c0) hcomp1
  · simp only [ε, ho.not_even, ↓reduceIte]; rw [completedCharAbsorber_odd_eq_completedLFunction hD2 hprim ho hinv hroot hlift.1 1]
    exact mul_ne_zero (by rw [ne_eq, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hD_c0) hcomp1

private theorem char_grh_of_row0_factor {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hcert : CertifiedNoSiegelZero D χ χZ)
    {γ : ℕ → ℝ} (hsum : ∀ R : ℝ, 0 < R → Summable (fun k : ℕ => |γ k| * R ^ k / (Nat.factorial k : ℝ)))
    (hG_ne0 : ∃ w : ℂ, jensenLimitFn γ w ≠ 0) (hhyp : ∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly γ d 0))
    (hvanish : ∀ s : ℂ, completedCharAbsorber D χZ (if χ.Even then .even0 else .odd1) (s * (1 - s)) = 0 →
      jensenLimitFn γ ((s - (1 / 2 : ℂ)) ^ 2) = 0) :
    ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 := by
  intro s hz h0 h1; obtain ⟨hprim, hinv, hroot, hlift, _, hnosiegel, _⟩ := hcert
  let z : ℂ := s - (1 / 2 : ℂ); have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at h0; exact lt_irrefl 0 h0
  have hcomp0 : DirichletCharacter.completedLFunction χ s = 0 := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0)] at hz
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def] at hz; exact (div_eq_zero_iff.mp hz).resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos h0)
    · rw [ho.gammaFactor_def] at hz; exact (div_eq_zero_iff.mp hz).resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith))
  have habs0 : completedCharAbsorber D χZ (if χ.Even then .even0 else .odd1) (s * (1 - s)) = 0 := by
    rcases χ.even_or_odd with he | ho
    · simp only [he, ↓reduceIte]; rw [completedCharAbsorber_even_eq_completedLFunction hD2 hprim he hinv hroot hlift.1 s, hcomp0, mul_zero]
    · simp only [ho.not_even, ↓reduceIte]; rw [completedCharAbsorber_odd_eq_completedLFunction hD2 hprim ho hinv hroot hlift.1 s, hcomp0, mul_zero]
  have him0 := (jensenPoly_rescaled_tendstoUniformlyOn_and_polya_hurwitz hsum).2.2 hG_ne0 hhyp (z ^ 2) (hvanish s habs0)
  have him_prod : 2 * z.re * z.im = 0 := by rw [sq, Complex.mul_im] at him0; linarith
  rcases mul_eq_zero.mp him_prod with h2re | hzim
  · dsimp only [z] at h2re; simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re] at h2re; linarith
  · have hsim : s.im = 0 := by dsimp only [z] at hzim; simp only [Complex.sub_im, Complex.div_ofNat_im, Complex.one_im] at hzim; linarith
    have hs_real : s = (s.re : ℂ) := Complex.ext rfl hsim
    rcases lt_trichotomy s.re (1 / 2 : ℝ) with hlt | heq | hgt
    · have h1s := (primitive_dirichlet_LFunction_zero_symm_one_sub hprim h0 h1).mp hz
      rw [hinv, hs_real, show (1 : ℂ) - (s.re : ℂ) = ((1 - s.re : ℝ) : ℂ) by push_cast; rfl] at h1s; exact False.elim (hnosiegel (1 - s.re) (by linarith) (by linarith) h1s)
    · exact heq
    · rw [hs_real] at hz; exact False.elim (hnosiegel s.re hgt h1 hz)

private theorem xi_rh_of_row0_factor {γ : ℕ → ℝ}
    (hsum : ∀ R : ℝ, 0 < R → Summable (fun k : ℕ => |γ k| * R ^ k / (Nat.factorial k : ℝ)))
    (hG_ne0 : ∃ w : ℂ, jensenLimitFn γ w ≠ 0) (hhyp : ∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly γ d 0))
    (hvanish : ∀ s : ℂ, completedXiAbsorber (s * (1 - s)) = 0 → jensenLimitFn γ ((s - (1 / 2 : ℂ)) ^ 2) = 0) :
    RiemannHypothesisTarget := fun s hz h0 h1 => by
  let z : ℂ := s - (1 / 2 : ℂ); have hne0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at h0; exact lt_irrefl 0 h0
  have hne1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at h1; exact lt_irrefl 1 h1
  have hxi0 : completedXiAbsorber (s * (1 - s)) = 0 := by
    rw [completedXiAbsorber_eq_completedRiemannZeta hne0 hne1,
      show completedRiemannZeta s = riemannZeta s * Complex.Gammaℝ s by
        rw [riemannZeta_def_of_ne_zero hne0, div_mul_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos h0)], hz, zero_mul, mul_zero]
  have him0 := (jensenPoly_rescaled_tendstoUniformlyOn_and_polya_hurwitz hsum).2.2 hG_ne0 hhyp (z ^ 2) (hvanish s hxi0)
  have him_prod : 2 * z.re * z.im = 0 := by rw [sq, Complex.mul_im] at him0; linarith
  rcases mul_eq_zero.mp him_prod with h2re | hzim
  · dsimp only [z] at h2re; simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re] at h2re; linarith
  · have hsim : s.im = 0 := by dsimp only [z] at hzim; simp only [Complex.sub_im, Complex.div_ofNat_im, Complex.one_im] at hzim; linarith
    have hs_real : s = (s.re : ℂ) := Complex.ext rfl hsim
    rcases lt_trichotomy s.re (1 / 2 : ℝ) with hlt | heq | hgt
    · have h1s_z : riemannZeta ((1 - s.re : ℝ) : ℂ) = 0 := by
        have h1s_ne0 : ((1 - s.re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        have h1s_ne1 : ((1 - s.re : ℝ) : ℂ) ≠ 1 := fun heq1 => by have := congrArg Complex.re heq1; simp at this; linarith
        have hsym : ((1 - s.re : ℝ) : ℂ) * (1 - ((1 - s.re : ℝ) : ℂ)) = (s.re : ℂ) * (1 - (s.re : ℂ)) := by push_cast; ring
        rw [hs_real] at hxi0; have h0' : completedXiAbsorber (((1 - s.re : ℝ) : ℂ) * (1 - ((1 - s.re : ℝ) : ℂ))) = 0 := by rwa [hsym]
        rw [completedXiAbsorber_eq_completedRiemannZeta h1s_ne0 h1s_ne1] at h0'
        have hcomp0 := (mul_eq_zero.mp h0').resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) h1s_ne0) (sub_ne_zero.mpr h1s_ne1))
        rw [riemannZeta_def_of_ne_zero h1s_ne0, hcomp0, zero_div]
      exact False.elim (completedXiAbsorber_nonzero_on_real_critical_interval (by linarith) (by linarith) h1s_z)
    · exact heq
    · rw [hs_real] at hz; exact False.elim (completedXiAbsorber_nonzero_on_real_critical_interval hgt h1 hz)

/-- **Universal Biquadratic Walkup–Pólya–Jensen Bridge:** -/
theorem biquadratic_polya_bridge_and_jensen_rh_grh
    {D₁ D₂ D₃ : ℕ} [NeZero D₁] [NeZero D₂] [NeZero D₃] (hD1 : 2 ≤ D₁) (hD2 : 2 ≤ D₂) (hD3 : 2 ≤ D₃)
    {χ₁ : DirichletCharacter ℂ D₁} {χZ₁ : ℤ → ℤ} (hc₁ : CertifiedNoSiegelZero D₁ χ₁ χZ₁)
    {χ₂ : DirichletCharacter ℂ D₂} {χZ₂ : ℤ → ℤ} (hc₂ : CertifiedNoSiegelZero D₂ χ₂ χZ₂)
    {χ₃ : DirichletCharacter ℂ D₃} {χZ₃ : ℤ → ℤ} (hc₃ : CertifiedNoSiegelZero D₃ χ₃ χZ₃) :
    let ε₁ : CharParity := if χ₁.Even then .even0 else .odd1
    let ε₂ : CharParity := if χ₂.Even then .even0 else .odd1
    let ε₃ : CharParity := if χ₃.Even then .even0 else .odd1
    let G := quadrupleBinomConv xiPolyaJensenGamma
      (charPolyaJensenGamma D₁ χZ₁ ε₁) (charPolyaJensenGamma D₂ χZ₂ ε₂) (charPolyaJensenGamma D₃ χZ₃ ε₃)
    (∀ z : ℂ, completedXiAbsorber ((1 / 4 : ℂ) - z ^ 2) *
        completedCharAbsorber D₁ χZ₁ ε₁ ((1 / 4 : ℂ) - z ^ 2) *
        completedCharAbsorber D₂ χZ₂ ε₂ ((1 / 4 : ℂ) - z ^ 2) *
        completedCharAbsorber D₃ χZ₃ ε₃ ((1 / 4 : ℂ) - z ^ 2) = jensenLimitFn G (z ^ 2)) ∧
    (∀ R : ℝ, 0 < R → Summable (fun n : ℕ => |G n| * R ^ n / (Nat.factorial n : ℝ))) ∧
    ((∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly G d 0)) →
      RiemannHypothesisTarget ∧
      (∀ s : ℂ, DirichletCharacter.LFunction χ₁ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) ∧
      (∀ s : ℂ, DirichletCharacter.LFunction χ₂ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) ∧
      (∀ s : ℂ, DirichletCharacter.LFunction χ₃ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2)) := by
  intro ε₁ ε₂ ε₃ G
  have hxi_ser : ∀ z : ℂ, completedXiAbsorber ((1 / 4 : ℂ) - z ^ 2) = jensenLimitFn xiPolyaJensenGamma (z ^ 2) := fun z => by
    unfold jensenLimitFn; have hhs := (completedXiAbsorber_eq_polyaIntegral_and_gamma_series z).2
    rw [← hhs.tsum_eq]; exact tsum_congr fun n => by rw [pow_mul]
  have hbr₁ := completedCharAbsorber_eq_charPolyaIntegral_and_gamma_series hD1 hc₁.2.2.2.1 ε₁ rfl
  have hbr₂ := completedCharAbsorber_eq_charPolyaIntegral_and_gamma_series hD2 hc₂.2.2.2.1 ε₂ rfl
  have hbr₃ := completedCharAbsorber_eq_charPolyaIntegral_and_gamma_series hD3 hc₃.2.2.2.1 ε₃ rfl
  have h01 := jensenLimitFn_binomConv_mul xiPolyaJensenGamma_summable' hbr₁.2.2
  have h23 := jensenLimitFn_binomConv_mul hbr₂.2.2 hbr₃.2.2; have h0123 := jensenLimitFn_binomConv_mul h01.1 h23.1
  have hG_unfold : G = jensenBinomConv (jensenBinomConv xiPolyaJensenGamma (charPolyaJensenGamma D₁ χZ₁ ε₁))
      (jensenBinomConv (charPolyaJensenGamma D₂ χZ₂ ε₂) (charPolyaJensenGamma D₃ χZ₃ ε₃)) := rfl
  have hprod_eq : ∀ z : ℂ, completedXiAbsorber ((1 / 4 : ℂ) - z ^ 2) * completedCharAbsorber D₁ χZ₁ ε₁ ((1 / 4 : ℂ) - z ^ 2) *
      completedCharAbsorber D₂ χZ₂ ε₂ ((1 / 4 : ℂ) - z ^ 2) * completedCharAbsorber D₃ χZ₃ ε₃ ((1 / 4 : ℂ) - z ^ 2) = jensenLimitFn G (z ^ 2) := fun z => by
    rw [hG_unfold, h0123.2 (z ^ 2), h01.2 (z ^ 2), h23.2 (z ^ 2), ← hxi_ser z, ← hbr₁.2.1 z, ← hbr₂.2.1 z, ← hbr₃.2.1 z]; ring
  refine ⟨hprod_eq, by rw [hG_unfold]; exact h0123.1, fun hhyp => ?_⟩
  have hG_ne0 : ∃ w : ℂ, jensenLimitFn G w ≠ 0 := ⟨(1 / 4 : ℂ), by
    rw [show (1 / 4 : ℂ) = (1 / 2 : ℂ) ^ 2 by norm_num, ← hprod_eq (1 / 2 : ℂ), show (1 / 4 : ℂ) - (1 / 2 : ℂ) ^ 2 = (1 : ℂ) * (1 - 1) by norm_num]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero completedXiAbsorber_one_mul_zero_ne (completedCharAbsorber_one_mul_zero_ne hD1 hc₁))
      (completedCharAbsorber_one_mul_zero_ne hD2 hc₂)) (completedCharAbsorber_one_mul_zero_ne hD3 hc₃)⟩
  have hsumG : ∀ R : ℝ, 0 < R → Summable (fun n : ℕ => |G n| * R ^ n / (Nat.factorial n : ℝ)) := by rw [hG_unfold]; exact h0123.1
  exact ⟨xi_rh_of_row0_factor hsumG hG_ne0 hhyp (fun s hxi => by rw [← hprod_eq (s - 1 / 2), show (1 / 4 : ℂ) - (s - 1 / 2 : ℂ) ^ 2 = s * (1 - s) by ring, hxi]; simp only [zero_mul]),
    char_grh_of_row0_factor hD1 hc₁ hsumG hG_ne0 hhyp (fun s ha => by rw [← hprod_eq (s - 1 / 2), show (1 / 4 : ℂ) - (s - 1 / 2 : ℂ) ^ 2 = s * (1 - s) by ring, ha, mul_zero, zero_mul, zero_mul]),
    char_grh_of_row0_factor hD2 hc₂ hsumG hG_ne0 hhyp (fun s ha => by rw [← hprod_eq (s - 1 / 2), show (1 / 4 : ℂ) - (s - 1 / 2 : ℂ) ^ 2 = s * (1 - s) by ring, ha, mul_zero, zero_mul]),
    char_grh_of_row0_factor hD3 hc₃ hsumG hG_ne0 hhyp (fun s ha => by rw [← hprod_eq (s - 1 / 2), show (1 / 4 : ℂ) - (s - 1 / 2 : ℂ) ^ 2 = s * (1 - s) by ring, ha, mul_zero])⟩

/-- **`GRH37.2` (Six Quadratic Dedekind Zeta Fields `ℚ(√d)` for `d ∈ {-3, -4, -8, +5, +8, +12}`):** -/
theorem six_quadratic_dedekind_all_n_turan_and_deg2_hyperbolic (n : ℕ) :
    let _ := fact_prime3; let _ := fact_prime5
    let γm3 := dedekindQuadJensenGamma 3 (fun m => quadraticChar (ZMod 3) (m : ZMod 3)) .odd1
    let γm4 := dedekindQuadJensenGamma 4 chi4Z .odd1; let γm8 := dedekindQuadJensenGamma 8 (fun m => ZMod.χ₈' (m : ZMod 8)) .odd1
    let γp5 := dedekindQuadJensenGamma 5 (fun m => quadraticChar (ZMod 5) (m : ZMod 5)) .even0
    let γp8 := dedekindQuadJensenGamma 8 (fun m => ZMod.χ₈ (m : ZMod 8)) .even0; let γp12 := dedekindQuadJensenGamma 12 chi12Z .even0
    (0 < γm3 n ∧ γm3 n * γm3 (n + 2) ≤ γm3 (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γm3 2 n)) ∧
    (0 < γm4 n ∧ γm4 n * γm4 (n + 2) ≤ γm4 (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γm4 2 n)) ∧
    (0 < γm8 n ∧ γm8 n * γm8 (n + 2) ≤ γm8 (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γm8 2 n)) ∧
    (0 < γp5 n ∧ γp5 n * γp5 (n + 2) ≤ γp5 (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γp5 2 n)) ∧
    (0 < γp8 n ∧ γp8 n * γp8 (n + 2) ≤ γp8 (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γp8 2 n)) ∧
    (0 < γp12 n ∧ γp12 n * γp12 (n + 2) ≤ γp12 (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γp12 2 n)) := by
  let _ : Fact (Nat.Prime 3) := fact_prime3; let _ : Fact (Nat.Prime 5) := fact_prime5
  have hxi : ∀ k, 0 < xiPolyaJensenGamma k ∧ xiPolyaJensenGamma k * xiPolyaJensenGamma (k + 2) ≤ xiPolyaJensenGamma (k + 1) ^ 2 :=
    fun k => let h := csordas_norfolk_varga_xi_turan_and_deg2_jensen_hyperbolic k; ⟨h.1, h.2.1⟩
  exact ⟨walkup_binomConv_all_n_turan_and_deg2_hyperbolic hxi (fun k => let h := dirichlet_chiNeg3_all_n_turan_and_deg2_jensen_hyperbolic k; ⟨h.1, h.2.1⟩) n,
    walkup_binomConv_all_n_turan_and_deg2_hyperbolic hxi (fun k => let h := dirichlet_chi4_all_n_turan_and_deg2_jensen_hyperbolic k; ⟨h.1, h.2.1⟩) n,
    walkup_binomConv_all_n_turan_and_deg2_hyperbolic hxi (fun k => let h := dirichlet_chiNeg8_all_n_turan_and_deg2_jensen_hyperbolic k; ⟨h.1, h.2.1⟩) n,
    walkup_binomConv_all_n_turan_and_deg2_hyperbolic hxi (fun k => let h := dirichlet_chiPos5_all_n_turan_and_deg2_jensen_hyperbolic k; ⟨h.1, h.2.1⟩) n,
    walkup_binomConv_all_n_turan_and_deg2_hyperbolic hxi (fun k => let h := dirichlet_chiPos8_all_n_turan_and_deg2_jensen_hyperbolic k; ⟨h.1, h.2.1⟩) n,
    walkup_binomConv_all_n_turan_and_deg2_hyperbolic hxi (fun k => let h := dirichlet_chi12_all_n_turan_and_deg2_jensen_hyperbolic k; ⟨h.1, h.2.1⟩) n⟩

-- ============================================================================
-- SECTION 3: EXHAUSTIVE CHARACTERIZATION & ALL-`n` CYCLOTOMIC `ℚ(ζ_8), ℚ(ζ_{12})`
-- ============================================================================

private theorem zmod_not_unit_of_dvd_mod {N r d : ℕ} [NeZero N] (hd1 : 1 < d) (hdr : d ∣ r) (hdN : d ∣ N) : ¬ IsUnit (r : ZMod N) := by
  rw [ZMod.isUnit_iff_coprime]; intro hcop
  have h2 : d ∣ Nat.gcd r N := Nat.dvd_gcd hdr hdN; rw [hcop.gcd_eq_one] at h2; exact absurd (Nat.le_of_dvd zero_lt_one h2) (by linarith)

/-- Exhaustive classification of all `4` Dirichlet characters modulo `8`: -/
theorem dirichletChar8_exhaustive (χ : DirichletCharacter ℂ 8) :
    χ = 1 ∨ χ = DirichletCharacter.changeLevel (by norm_num : 4 ∣ 8) char4C ∨ χ = char8EvenC ∨ χ = char8OddC := by
  have hsq3 : (χ ((3 : ℕ) : ZMod 8)) ^ 2 = 1 := by rw [sq, ← map_mul χ, show ((3 : ℕ) : ZMod 8) * ((3 : ℕ) : ZMod 8) = 1 by rfl, map_one]
  have hsq5 : (χ ((5 : ℕ) : ZMod 8)) ^ 2 = 1 := by rw [sq, ← map_mul χ, show ((5 : ℕ) : ZMod 8) * ((5 : ℕ) : ZMod 8) = 1 by rfl, map_one]
  have hnu : ∀ (ψ₁ ψ₂ : DirichletCharacter ℂ 8) (r : ℕ), 2 ∣ r → ψ₁ (r : ZMod 8) = ψ₂ (r : ZMod 8) := fun ψ₁ ψ₂ r hr => by
    rw [MulChar.map_nonunit _ (zmod_not_unit_of_dvd_mod (by norm_num) hr ⟨4, by norm_num⟩), MulChar.map_nonunit _ (zmod_not_unit_of_dvd_mod (by norm_num) hr ⟨4, by norm_num⟩)]
  have hev : ∀ (ψ : DirichletCharacter ℂ 8), ψ ((3 : ℕ) : ZMod 8) = χ ((3 : ℕ) : ZMod 8) →
      ψ ((5 : ℕ) : ZMod 8) = χ ((5 : ℕ) : ZMod 8) → ψ ((7 : ℕ) : ZMod 8) = χ ((3 : ℕ) : ZMod 8) * χ ((5 : ℕ) : ZMod 8) → χ = ψ := fun ψ h3 h5 h7 => by
    refine DFunLike.ext χ ψ fun x => ?_; have hx : x = ((x.val : ℕ) : ZMod 8) := (ZMod.natCast_zmod_val x).symm; have hlt : x.val < 8 := ZMod.val_lt x
    have h7x : χ ((7 : ℕ) : ZMod 8) = χ ((3 : ℕ) : ZMod 8) * χ ((5 : ℕ) : ZMod 8) := by rw [show ((7 : ℕ) : ZMod 8) = ((3 : ℕ) : ZMod 8) * ((5 : ℕ) : ZMod 8) by rfl, map_mul χ]
    rcases hx_val : x.val with _ | _ | _ | _ | _ | _ | _ | _ | k <;> rw [hx, hx_val]
    · exact hnu χ ψ 0 ⟨0, rfl⟩
    · rw [show ((Nat.succ 0 : ℕ) : ZMod 8) = 1 from rfl, map_one, map_one]
    · exact hnu χ ψ 2 ⟨1, rfl⟩
    · exact h3.symm
    · exact hnu χ ψ 4 ⟨2, rfl⟩
    · exact h5.symm
    · exact hnu χ ψ 6 ⟨3, rfl⟩
    · exact h7x.trans h7.symm
    · exfalso; linarith
  have hc4 : ∀ r : ℕ, IsCoprime (r : ℤ) (8 : ℤ) → DirichletCharacter.changeLevel (by norm_num : 4 ∣ 8) char4C (r : ZMod 8) = char4C (r : ZMod 4) := fun r hc => by
    simpa only [Int.cast_natCast] using DirichletCharacter.changeLevel_eq_cast_of_dvd' char4C (by norm_num : 4 ∣ 8) hc
  have h1u : ∀ r : ℕ, Nat.Coprime r 8 → (1 : DirichletCharacter ℂ 8) (r : ZMod 8) = 1 := fun r h => MulChar.one_apply ((ZMod.isUnit_iff_coprime r 8).mpr h)
  have h48 := char4_char8_primitive_and_lifts
  have hv4 : ∀ r : ℕ, char4C (r : ZMod 4) = ((ZMod.χ₄ (r : ZMod 4) : ℤ) : ℂ) := fun r => by simpa only [Int.cast_natCast] using (h48.1.2.2.2.1 r).symm
  have hv8e : ∀ r : ℕ, char8EvenC (r : ZMod 8) = ((ZMod.χ₈ (r : ZMod 8) : ℤ) : ℂ) := fun r => by simpa only [Int.cast_natCast] using (h48.2.1.2.2.2.1 r).symm
  have hv8o : ∀ r : ℕ, char8OddC (r : ZMod 8) = ((ZMod.χ₈' (r : ZMod 8) : ℤ) : ℂ) := fun r => by simpa only [Int.cast_natCast] using (h48.2.2.2.2.2.1 r).symm
  rcases sq_eq_one_iff.mp hsq3 with h3p | h3n <;> rcases sq_eq_one_iff.mp hsq5 with h5p | h5n
  · left; exact hev 1 (by rw [h1u 3 (by norm_num), h3p]) (by rw [h1u 5 (by norm_num), h5p]) (by rw [h1u 7 (by norm_num), h3p, h5p, one_mul])
  · right; right; right; refine hev char8OddC (by rw [hv8o 3, show ZMod.χ₈' ((3 : ℕ) : ZMod 8) = 1 from rfl, h3p]; norm_num)
      (by rw [hv8o 5, show ZMod.χ₈' ((5 : ℕ) : ZMod 8) = -1 from rfl, h5n]; norm_num)
      (by rw [hv8o 7, show ZMod.χ₈' ((7 : ℕ) : ZMod 8) = -1 from rfl, h3p, h5n]; norm_num)
  · right; left; refine hev (DirichletCharacter.changeLevel (by norm_num : 4 ∣ 8) char4C)
      (by rw [hc4 3 ⟨3, -1, by norm_num⟩, hv4 3, show ZMod.χ₄ ((3 : ℕ) : ZMod 4) = -1 from rfl, h3n]; norm_num)
      (by rw [hc4 5 ⟨-3, 2, by norm_num⟩, hv4 5, show ZMod.χ₄ ((5 : ℕ) : ZMod 4) = 1 from rfl, h5p]; norm_num)
      (by rw [hc4 7 ⟨-1, 1, by norm_num⟩, hv4 7, show ZMod.χ₄ ((7 : ℕ) : ZMod 4) = -1 from rfl, h3n, h5p]; norm_num)
  · right; right; left; refine hev char8EvenC (by rw [hv8e 3, show ZMod.χ₈ ((3 : ℕ) : ZMod 8) = -1 from rfl, h3n]; norm_num)
      (by rw [hv8e 5, show ZMod.χ₈ ((5 : ℕ) : ZMod 8) = -1 from rfl, h5n]; norm_num)
      (by rw [hv8e 7, show ZMod.χ₈ ((7 : ℕ) : ZMod 8) = 1 from rfl, h3n, h5n]; norm_num)

/-- Exhaustive classification of all `4` Dirichlet characters modulo `12`: -/
theorem dirichletChar12_exhaustive (χ : DirichletCharacter ℂ 12) :
    χ = 1 ∨ χ = DirichletCharacter.changeLevel (by norm_num : 3 ∣ 12) (let _ := fact_prime3; oddPrimeQuadCharC 3) ∨
    χ = DirichletCharacter.changeLevel (by norm_num : 4 ∣ 12) char4C ∨ χ = char12EvenC := by
  let _ : Fact (Nat.Prime 3) := fact_prime3
  have hsq5 : (χ ((5 : ℕ) : ZMod 12)) ^ 2 = 1 := by rw [sq, ← map_mul χ, show ((5 : ℕ) : ZMod 12) * ((5 : ℕ) : ZMod 12) = 1 by rfl, map_one]
  have hsq7 : (χ ((7 : ℕ) : ZMod 12)) ^ 2 = 1 := by rw [sq, ← map_mul χ, show ((7 : ℕ) : ZMod 12) * ((7 : ℕ) : ZMod 12) = 1 by rfl, map_one]
  have hnu : ∀ (ψ₁ ψ₂ : DirichletCharacter ℂ 12) (r d : ℕ), 1 < d → d ∣ r → d ∣ 12 → ψ₁ (r : ZMod 12) = ψ₂ (r : ZMod 12) := fun ψ₁ ψ₂ r d hd hr h12 => by
    rw [MulChar.map_nonunit _ (zmod_not_unit_of_dvd_mod hd hr h12), MulChar.map_nonunit _ (zmod_not_unit_of_dvd_mod hd hr h12)]
  have hev : ∀ (ψ : DirichletCharacter ℂ 12), ψ ((5 : ℕ) : ZMod 12) = χ ((5 : ℕ) : ZMod 12) →
      ψ ((7 : ℕ) : ZMod 12) = χ ((7 : ℕ) : ZMod 12) → ψ ((11 : ℕ) : ZMod 12) = χ ((5 : ℕ) : ZMod 12) * χ ((7 : ℕ) : ZMod 12) → χ = ψ := fun ψ h5 h7 h11 => by
    refine DFunLike.ext χ ψ fun x => ?_; have hx : x = ((x.val : ℕ) : ZMod 12) := (ZMod.natCast_zmod_val x).symm; have hlt : x.val < 12 := ZMod.val_lt x
    have h11x : χ ((11 : ℕ) : ZMod 12) = χ ((5 : ℕ) : ZMod 12) * χ ((7 : ℕ) : ZMod 12) := by rw [show ((11 : ℕ) : ZMod 12) = ((5 : ℕ) : ZMod 12) * ((7 : ℕ) : ZMod 12) by rfl, map_mul χ]
    rcases hx_val : x.val with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> rw [hx, hx_val]
    · exact hnu χ ψ 0 2 (by norm_num) ⟨0, rfl⟩ ⟨6, rfl⟩
    · rw [show ((Nat.succ 0 : ℕ) : ZMod 12) = 1 from rfl, map_one, map_one]
    · exact hnu χ ψ 2 2 (by norm_num) ⟨1, rfl⟩ ⟨6, rfl⟩
    · exact hnu χ ψ 3 3 (by norm_num) ⟨1, rfl⟩ ⟨4, rfl⟩
    · exact hnu χ ψ 4 2 (by norm_num) ⟨2, rfl⟩ ⟨6, rfl⟩
    · exact h5.symm
    · exact hnu χ ψ 6 2 (by norm_num) ⟨3, rfl⟩ ⟨6, rfl⟩
    · exact h7.symm
    · exact hnu χ ψ 8 2 (by norm_num) ⟨4, rfl⟩ ⟨6, rfl⟩
    · exact hnu χ ψ 9 3 (by norm_num) ⟨3, rfl⟩ ⟨4, rfl⟩
    · exact hnu χ ψ 10 2 (by norm_num) ⟨5, rfl⟩ ⟨6, rfl⟩
    · exact h11x.trans h11.symm
    · exfalso; linarith
  have hc3 : ∀ r : ℕ, IsCoprime (r : ℤ) (12 : ℤ) → DirichletCharacter.changeLevel (by norm_num : 3 ∣ 12) (oddPrimeQuadCharC 3) (r : ZMod 12) = oddPrimeQuadCharC 3 (r : ZMod 3) := fun r hc => by
    simpa only [Int.cast_natCast] using DirichletCharacter.changeLevel_eq_cast_of_dvd' (oddPrimeQuadCharC 3) (by norm_num : 3 ∣ 12) hc
  have hc4 : ∀ r : ℕ, IsCoprime (r : ℤ) (12 : ℤ) → DirichletCharacter.changeLevel (by norm_num : 4 ∣ 12) char4C (r : ZMod 12) = char4C (r : ZMod 4) := fun r hc => by
    simpa only [Int.cast_natCast] using DirichletCharacter.changeLevel_eq_cast_of_dvd' char4C (by norm_num : 4 ∣ 12) hc
  have h1u : ∀ r : ℕ, Nat.Coprime r 12 → (1 : DirichletCharacter ℂ 12) (r : ZMod 12) = 1 := fun r h => MulChar.one_apply ((ZMod.isUnit_iff_coprime r 12).mpr h)
  have h3_neg1 : oddPrimeQuadCharC 3 (2 : ZMod 3) = -1 := by rw [show (2 : ZMod 3) = (-1 : ZMod 3) by rfl]; exact (oddPrimeQuadCharC_primitive_and_lift 3 (by norm_num)).2.2.2.1 rfl
  have hv4 : ∀ r : ℕ, char4C (r : ZMod 4) = ((ZMod.χ₄ (r : ZMod 4) : ℤ) : ℂ) := fun r => by simpa only [Int.cast_natCast] using (char4_char8_primitive_and_lifts.1.2.2.2.1 r).symm
  have hv12 : ∀ r : ℕ, char12EvenC (r : ZMod 12) = (chi12Z (r : ℤ) : ℂ) := fun r => by simpa only [Int.cast_natCast] using (char12EvenC_primitive_and_lift.2.2.2.1 r).symm
  rcases sq_eq_one_iff.mp hsq5 with h5p | h5n <;> rcases sq_eq_one_iff.mp hsq7 with h7p | h7n
  · left; exact hev 1 (by rw [h1u 5 (by norm_num), h5p]) (by rw [h1u 7 (by norm_num), h7p]) (by rw [h1u 11 (by norm_num), h5p, h7p, one_mul])
  · right; right; left; refine hev (DirichletCharacter.changeLevel (by norm_num : 4 ∣ 12) char4C)
      (by rw [hc4 5 ⟨5, -2, by norm_num⟩, hv4 5, show ZMod.χ₄ ((5 : ℕ) : ZMod 4) = 1 from rfl, h5p]; norm_num)
      (by rw [hc4 7 ⟨-5, 3, by norm_num⟩, hv4 7, show ZMod.χ₄ ((7 : ℕ) : ZMod 4) = -1 from rfl, h7n]; norm_num)
      (by rw [hc4 11 ⟨-1, 1, by norm_num⟩, hv4 11, show ZMod.χ₄ ((11 : ℕ) : ZMod 4) = -1 from rfl, h5p, h7n]; norm_num)
  · right; left; refine hev (DirichletCharacter.changeLevel (by norm_num : 3 ∣ 12) (oddPrimeQuadCharC 3))
      (by rw [hc3 5 ⟨5, -2, by norm_num⟩, show ((5 : ℕ) : ZMod 3) = (2 : ZMod 3) by rfl, h3_neg1, h5n])
      (by rw [hc3 7 ⟨-5, 3, by norm_num⟩, show ((7 : ℕ) : ZMod 3) = 1 by rfl, map_one, h7p])
      (by rw [hc3 11 ⟨-1, 1, by norm_num⟩, show ((11 : ℕ) : ZMod 3) = (2 : ZMod 3) by rfl, h3_neg1, h5n, h7p]; norm_num)
  · right; right; right; refine hev char12EvenC (by rw [hv12 5, show chi12Z ((5 : ℕ) : ℤ) = -1 from rfl, h5n]; norm_num)
      (by rw [hv12 7, show chi12Z ((7 : ℕ) : ℤ) = -1 from rfl, h7n]; norm_num)
      (by rw [hv12 11, show chi12Z ((11 : ℕ) : ℤ) = 1 from rfl, h5n, h7n]; norm_num)

/-- Combined Pólya–Jensen moment sequence for the full cyclotomic zeta function `ζ_{ℚ(ζ_8)}(s)`. -/
noncomputable def cyclotomic8JensenGamma (n : ℕ) : ℝ :=
  quadrupleBinomConv xiPolyaJensenGamma (charPolyaJensenGamma 4 chi4Z .odd1)
    (charPolyaJensenGamma 8 (fun m => ZMod.χ₈' (m : ZMod 8)) .odd1) (charPolyaJensenGamma 8 (fun m => ZMod.χ₈ (m : ZMod 8)) .even0) n

/-- Combined Pólya–Jensen moment sequence for the full cyclotomic zeta function `ζ_{ℚ(ζ_{12})}(s)`. -/
noncomputable def cyclotomic12JensenGamma (n : ℕ) : ℝ :=
  quadrupleBinomConv xiPolyaJensenGamma (charPolyaJensenGamma 3 (fun m => quadraticChar (ZMod 3) (m : ZMod 3)) .odd1)
    (charPolyaJensenGamma 4 chi4Z .odd1) (charPolyaJensenGamma 12 chi12Z .even0) n

private theorem eulerFactor_ne_zero_re_pos {p : ℕ} (hp : p.Prime) {c s : ℂ} (hc : ‖c‖ ≤ 1) (hs : 0 < s.re) : 1 - c * (p : ℂ) ^ (-s) ≠ 0 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hnorm : ‖c * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, show (p : ℂ) = ((p : ℝ) : ℂ) from rfl, Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans zero_lt_one hp1), Complex.neg_re]
    exact (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (by linarith) _)).trans_lt (by rw [one_mul]; exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith))
  intro h; have h1 : c * (p : ℂ) ^ (-s) = 1 := by linear_combination -h
  rw [h1, norm_one] at hnorm; exact lt_irrefl 1 hnorm

private theorem grh_of_changeLevel {D m : ℕ} [NeZero D] [NeZero m] (hd : D ∣ m) (ψ : DirichletCharacter ℂ D)
    (hψ : ∀ s : ℂ, DirichletCharacter.LFunction ψ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) :
    ∀ s : ℂ, DirichletCharacter.LFunction (DirichletCharacter.changeLevel hd ψ) s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 := fun s hz h0 h1 => by
  have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at h1; exact lt_irrefl 1 h1
  have hchg := DirichletCharacter.LFunction_changeLevel hd ψ (Or.inr hs1); rw [hchg] at hz
  exact hψ s ((mul_eq_zero.mp hz).resolve_right (Finset.prod_ne_zero_iff.mpr fun p hp => eulerFactor_ne_zero_re_pos (Nat.prime_of_mem_primeFactors hp) (ψ.norm_le_one _) h0)) h0 h1

private theorem grh_of_trivChar (m : ℕ) [NeZero m] (hRH : RiemannHypothesisTarget) :
    ∀ s : ℂ, DirichletCharacter.LFunction (1 : DirichletCharacter ℂ m) s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 := fun s hz h0 h1 => by
  have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at h1; exact lt_irrefl 1 h1
  change DirichletCharacter.LFunctionTrivChar m s = 0 at hz
  rw [@DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta m _ s hs1] at hz
  exact hRH s ((mul_eq_zero.mp hz).resolve_left (Finset.prod_ne_zero_iff.mpr fun p hp => by
    simpa only [one_mul] using eulerFactor_ne_zero_re_pos (Nat.prime_of_mem_primeFactors hp) (c := 1) (by simp) h0)) h0 h1

/-- **`GRH37.3a` (Full Cyclotomic Zeta Field `ℚ(ζ_8)` — Unconditional All-`n` Turán & Disk Bridge):** -/
theorem cyclotomic8_all_n_turan_and_deg2_jensen_and_disk_bridge :
    (∀ n : ℕ, 0 < cyclotomic8JensenGamma n ∧ cyclotomic8JensenGamma n * cyclotomic8JensenGamma (n + 2) ≤ cyclotomic8JensenGamma (n + 1) ^ 2 ∧
      IsHyperbolicRealPoly (jensenPoly cyclotomic8JensenGamma 2 n)) ∧
    (∀ R : ℝ, 0 < R → Summable (fun n : ℕ => |cyclotomic8JensenGamma n| * R ^ n / (Nat.factorial n : ℝ))) ∧
    ((∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly cyclotomic8JensenGamma d 0)) → RiemannHypothesisTarget ∧
      (∀ χ : DirichletCharacter ℂ 8, ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) ∧
      (∀ u : ℂ, ‖u‖ < 1 → cyclotomicUnitDiskProd 8 u ≠ 0)) := by
  have h4 := certified_tierA_seven_fundamental_discriminants.2.1; have h8o := certified_tierA_seven_fundamental_discriminants.2.2.2.1
  have h8e := certified_tierA_seven_fundamental_discriminants.2.2.2.2.2.2
  have hbr := biquadratic_polya_bridge_and_jensen_rh_grh (by norm_num : 2 ≤ 4) (by norm_num : 2 ≤ 8) (by norm_num : 2 ≤ 8) h4 h8o h8e
  have h48 := char4_char8_primitive_and_lifts
  have hG_eq : cyclotomic8JensenGamma = quadrupleBinomConv xiPolyaJensenGamma (charPolyaJensenGamma 4 chi4Z (if char4C.Even then .even0 else .odd1))
      (charPolyaJensenGamma 8 (fun m => ZMod.χ₈' (m : ZMod 8)) (if char8OddC.Even then .even0 else .odd1))
      (charPolyaJensenGamma 8 (fun m => ZMod.χ₈ (m : ZMod 8)) (if char8EvenC.Even then .even0 else .odd1)) := by
    funext n; unfold cyclotomic8JensenGamma; simp only [h48.1.2.2.1.not_even, h48.2.2.2.2.1.not_even, h48.2.1.2.2.1, ↓reduceIte]
  refine ⟨fun n => walkup4_all_n_turan_and_deg2_hyperbolic (fun k => let h := csordas_norfolk_varga_xi_turan_and_deg2_jensen_hyperbolic k; ⟨h.1, h.2.1⟩)
      (fun k => let h := dirichlet_chi4_all_n_turan_and_deg2_jensen_hyperbolic k; ⟨h.1, h.2.1⟩)
      (fun k => let h := dirichlet_chiNeg8_all_n_turan_and_deg2_jensen_hyperbolic k; ⟨h.1, h.2.1⟩)
      (fun k => let h := dirichlet_chiPos8_all_n_turan_and_deg2_jensen_hyperbolic k; ⟨h.1, h.2.1⟩) n, by rw [hG_eq]; exact hbr.2.1, fun hhyp => ?_⟩
  rw [hG_eq] at hhyp; obtain ⟨hRH, hG4, hG8o, hG8e⟩ := hbr.2.2 hhyp
  have hGRH : ∀ χ : DirichletCharacter ℂ 8, ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 := fun χ => by
    rcases dirichletChar8_exhaustive χ with rfl | rfl | rfl | rfl
    · exact grh_of_trivChar 8 hRH
    · exact grh_of_changeLevel (by norm_num : 4 ∣ 8) char4C hG4
    · exact hG8e
    · exact hG8o
  exact ⟨hRH, hGRH, (cyclotomic_langlands_product_li_weil_and_pair_cancellation.{0} 8).2.2.2.2.1.mpr ⟨hRH, hGRH⟩⟩

/-- **`GRH37.3b` (Full Cyclotomic Zeta Field `ℚ(ζ_{12})` — Unconditional All-`n` Turán & Disk Bridge):** -/
theorem cyclotomic12_all_n_turan_and_deg2_jensen_and_disk_bridge :
    (∀ n : ℕ, 0 < cyclotomic12JensenGamma n ∧ cyclotomic12JensenGamma n * cyclotomic12JensenGamma (n + 2) ≤ cyclotomic12JensenGamma (n + 1) ^ 2 ∧
      IsHyperbolicRealPoly (jensenPoly cyclotomic12JensenGamma 2 n)) ∧
    (∀ R : ℝ, 0 < R → Summable (fun n : ℕ => |cyclotomic12JensenGamma n| * R ^ n / (Nat.factorial n : ℝ))) ∧
    ((∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly cyclotomic12JensenGamma d 0)) → RiemannHypothesisTarget ∧
      (∀ χ : DirichletCharacter ℂ 12, ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) ∧
      (∀ u : ℂ, ‖u‖ < 1 → cyclotomicUnitDiskProd 12 u ≠ 0)) := by
  let _ : Fact (Nat.Prime 3) := fact_prime3
  have h3 := certified_tierA_seven_fundamental_discriminants.1; have h4 := certified_tierA_seven_fundamental_discriminants.2.1; have h12 := certified_noSiegelZero_d12
  have hbr := biquadratic_polya_bridge_and_jensen_rh_grh (by norm_num : 2 ≤ 3) (by norm_num : 2 ≤ 4) (by norm_num : 2 ≤ 12) h3 h4 h12
  have h3p := (oddPrimeQuadCharC_primitive_and_lift 3 (by norm_num)).2.2.2.1 rfl; have h4p := char4_char8_primitive_and_lifts.1.2.2.1; have h12p := char12EvenC_primitive_and_lift.2.2.1
  have hG_eq : cyclotomic12JensenGamma = quadrupleBinomConv xiPolyaJensenGamma (charPolyaJensenGamma 3 (fun m => quadraticChar (ZMod 3) (m : ZMod 3))
      (if (oddPrimeQuadCharC 3).Even then .even0 else .odd1)) (charPolyaJensenGamma 4 chi4Z (if char4C.Even then .even0 else .odd1))
      (charPolyaJensenGamma 12 chi12Z (if char12EvenC.Even then .even0 else .odd1)) := by
    funext n; unfold cyclotomic12JensenGamma; simp only [h3p.not_even, h4p.not_even, h12p, ↓reduceIte]
  refine ⟨fun n => walkup4_all_n_turan_and_deg2_hyperbolic (fun k => let h := csordas_norfolk_varga_xi_turan_and_deg2_jensen_hyperbolic k; ⟨h.1, h.2.1⟩)
      (fun k => let h := dirichlet_chiNeg3_all_n_turan_and_deg2_jensen_hyperbolic k; ⟨h.1, h.2.1⟩)
      (fun k => let h := dirichlet_chi4_all_n_turan_and_deg2_jensen_hyperbolic k; ⟨h.1, h.2.1⟩)
      (fun k => let h := dirichlet_chi12_all_n_turan_and_deg2_jensen_hyperbolic k; ⟨h.1, h.2.1⟩) n, by rw [hG_eq]; exact hbr.2.1, fun hhyp => ?_⟩
  rw [hG_eq] at hhyp; obtain ⟨hRH, hG3, hG4, hG12⟩ := hbr.2.2 hhyp
  have hGRH : ∀ χ : DirichletCharacter ℂ 12, ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 := fun χ => by
    rcases dirichletChar12_exhaustive χ with rfl | rfl | rfl | rfl
    · exact grh_of_trivChar 12 hRH
    · exact grh_of_changeLevel (by norm_num : 3 ∣ 12) (oddPrimeQuadCharC 3) hG3
    · exact grh_of_changeLevel (by norm_num : 4 ∣ 12) char4C hG4
    · exact hG12
  exact ⟨hRH, hGRH, (cyclotomic_langlands_product_li_weil_and_pair_cancellation.{0} 12).2.2.2.2.1.mpr ⟨hRH, hGRH⟩⟩

end

#print axioms walkup_binomConv_all_n_turan_and_deg2_hyperbolic
#print axioms walkup4_all_n_turan_and_deg2_hyperbolic
#print axioms biquadratic_polya_bridge_and_jensen_rh_grh
#print axioms six_quadratic_dedekind_all_n_turan_and_deg2_hyperbolic
#print axioms dirichletChar8_exhaustive
#print axioms dirichletChar12_exhaustive
#print axioms cyclotomic8_all_n_turan_and_deg2_jensen_and_disk_bridge
#print axioms cyclotomic12_all_n_turan_and_deg2_jensen_and_disk_bridge

end ExactFlickerTheorem.RiemannHypothesis.Research.WalkupBinomialTuranAndCyclotomicBridge