module

public import ExactSpecies.ExactSpecies_canonicalDefinitions
public import Topologies.ModularSignatures

set_option autoImplicit false

namespace ExactFlickerTheorem.ExactSpecies.Catalan.CatalanWeightingFunctions

@[expose] public section

/-- Pure-`ℚ` Catalan weight `w_G(n) = χ_4(n) / n^2` and local prime ratio `z_p = χ_4(p) / p^2`. -/
def catalanWeightQ (n : ℕ) : ℚ :=
  (Topologies.ModularSignatures.chi4Nat n : ℚ) / ((n : ℚ) ^ 2)

/-- Truncated Catalan power series `G_N(x) = ∑_{n ≤ N odd} (χ_4(n) / n^2) x^n` in `Polynomial ℚ` (`ExactExtract.md` Part 2 §1). -/
noncomputable def catalanPowerSeriesTrunc (N : ℕ) : Polynomial ℚ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun m => m % 2 == 1),
    Polynomial.C (catalanWeightQ n) * (Polynomial.X : Polynomial ℚ) ^ n

/-- Canonical 6-marker variable assignment (`u_P, u_{SQA}, u_{SQB}, u_{CA}, u_{SQACA}, u_{SQBCA}`) in `MvPolynomial (Fin 6) ℚ`. -/
noncomputable def localSpeciesMarker6 :
    PrimeEX.PrimeExDefinitions.LocalPrimeExSpecies → MvPolynomial (Fin 6) ℚ
  | .Neutral        => 1
  | .PA_Single      => MvPolynomial.X 0
  | .SQA_Square     => MvPolynomial.X 1
  | .SQB_Even _     => MvPolynomial.X 2
  | .CA_Cube        => MvPolynomial.X 3
  | .SQACA_Shared5  => MvPolynomial.X 4
  | .SQBCA_Shared _ => MvPolynomial.X 5

/-- **6-Marker Catalan Integer-Indexed Power Series `F_N(x; u)` (`ExactExtract.md` Part 2 §4 eq. 312 & Part 3 §7):** -/
noncomputable def markedCatalanPowerSeriesTrunc (N : ℕ) :
    Polynomial (MvPolynomial (Fin 6) ℚ) :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun m => m % 2 == 1),
    Polynomial.C
      (MvPolynomial.C (catalanWeightQ n) *
        ∏ p ∈ PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
          localSpeciesMarker6
            (PrimeEX.PrimeExDefinitions.classifyLocalExponent
              (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p))) *
      (Polynomial.X : Polynomial (MvPolynomial (Fin 6) ℚ)) ^ n

/-- Finite odd-prime Catalan Euler product `G_q = ∏_{3 ≤ p ≤ q prime} (1 - χ_4(p) / p^2)^{-1} ∈ ℚ` (`ExactExtract.md` Part 4 §4),
    paired with `List.foldl` evaluator `catalanEulerProductExec` so `G_3 = 9/10, G_5 = 15/16, G_7 = 147/160` reduce constructively (`0` decidability tactic). -/
def catalanEulerProductUpTo (q : ℕ) : ℚ :=
  ∏ p ∈ (Finset.Icc 3 q).filter (fun r => Topologies.Domains.PvenDomains.detectionZeroSupport r == ∅),
    (1 - catalanWeightQ p)⁻¹

def catalanEulerProductExec (q : ℕ) : ℚ :=
  (((List.range (q + 1)).drop 3).filter
    (fun r => Topologies.Domains.PvenDomains.detectionZeroSupport r == ∅)).foldl
    (fun acc p => acc * (1 - catalanWeightQ p)⁻¹) 1

theorem catalanWeightQ_mul (a b : ℕ) :
    catalanWeightQ (a * b) = catalanWeightQ a * catalanWeightQ b := by
  unfold catalanWeightQ
  rw [Topologies.ModularSignatures.chi4Nat_mul, Int.cast_mul, Nat.cast_mul, mul_pow,
    div_mul_div_comm]

private theorem eval_ones_localSpeciesMarker6
    (sp : PrimeEX.PrimeExDefinitions.LocalPrimeExSpecies) :
    MvPolynomial.eval (fun _ => (1 : ℚ)) (localSpeciesMarker6 sp) = 1 := by
  cases sp <;> simp [localSpeciesMarker6]

private theorem poly_map_finset_sum {α R S : Type*} [DecidableEq α] [Semiring R] [Semiring S]
    (φ : R →+* S) (T : Finset α) (f : α → Polynomial R) :
    (∑ a ∈ T, f a).map φ = ∑ a ∈ T, (f a).map φ := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.map_add, ih]

theorem markedCatalanPowerSeries_eval_all_ones_eq_catalanPowerSeries (N : ℕ) :
    (markedCatalanPowerSeriesTrunc N).map (MvPolynomial.eval (fun _ => (1 : ℚ))) =
      catalanPowerSeriesTrunc N := by
  unfold markedCatalanPowerSeriesTrunc catalanPowerSeriesTrunc
  rw [poly_map_finset_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    map_mul, MvPolynomial.eval_C, map_prod]
  have hprod1 :
      (∏ p ∈ PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
        MvPolynomial.eval (fun _ => (1 : ℚ))
          (localSpeciesMarker6
            (PrimeEX.PrimeExDefinitions.classifyLocalExponent
              (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)))) = 1 :=
    Finset.prod_eq_one fun _ _ => eval_ones_localSpeciesMarker6 _
  rw [hprod1, mul_one]

private theorem list_drop3_range_succ {q : ℕ} (hq : 2 ≤ q) :
    (List.range (q + 2)).drop 3 = (List.range (q + 1)).drop 3 ++ [q + 1] := by
  rw [List.range_succ, List.drop_append_of_le_length]
  rw [List.length_range]
  linarith

theorem catalanEulerProductUpTo_eq_exec (q : ℕ) :
    catalanEulerProductUpTo q = catalanEulerProductExec q := by
  induction q with
  | zero =>
    unfold catalanEulerProductUpTo catalanEulerProductExec
    have h0 : Finset.Icc 3 0 = ∅ := by simp
    rw [h0]; rfl
  | succ m ih =>
    rcases lt_or_ge m 2 with hlt2 | hge2
    · rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm1
      · unfold catalanEulerProductUpTo catalanEulerProductExec
        have h1 : Finset.Icc 3 1 = ∅ := by simp
        rw [h1]; rfl
      · have hm_eq1 : m = 1 := le_antisymm (Nat.lt_succ_iff.mp hlt2) (Nat.succ_le_of_lt hm1)
        subst hm_eq1
        unfold catalanEulerProductUpTo catalanEulerProductExec
        have h2 : Finset.Icc 3 2 = ∅ := by simp
        rw [h2]; rfl
    · have hins : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        constructor
        · rintro ⟨hx3, hxle⟩
          rcases eq_or_lt_of_le hxle with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hx3, Nat.lt_succ_iff.mp hlt⟩
        · rintro (rfl | ⟨hx3, hxm⟩)
          · exact ⟨by linarith, le_rfl⟩
          · exact ⟨hx3, hxm.trans (Nat.le_succ m)⟩
      have hnot : m + 1 ∉ Finset.Icc 3 m := by
        rw [Finset.mem_Icc]; intro h; linarith [h.2]
      unfold catalanEulerProductUpTo catalanEulerProductExec at ih ⊢
      rw [hins, Finset.filter_insert, list_drop3_range_succ hge2, List.filter_append,
        List.filter_cons]
      by_cases hp : Topologies.Domains.PvenDomains.detectionZeroSupport (m + 1) == ∅
      · have hnot_f :
            m + 1 ∉ (Finset.Icc 3 m).filter
              (fun r => Topologies.Domains.PvenDomains.detectionZeroSupport r == ∅) :=
          fun hf => hnot (Finset.mem_filter.mp hf).1
        simp only [hp, ↓reduceIte, List.filter_nil, Finset.prod_insert hnot_f, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
        rw [ih, mul_comm]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
        exact ih

private theorem detectionZeroSupport_three_four_five_six_seven :
    (Topologies.Domains.PvenDomains.detectionZeroSupport 3 == ∅) = true ∧
    (Topologies.Domains.PvenDomains.detectionZeroSupport 4 == ∅) = false ∧
    (Topologies.Domains.PvenDomains.detectionZeroSupport 5 == ∅) = true ∧
    (Topologies.Domains.PvenDomains.detectionZeroSupport 6 == ∅) = false ∧
    (Topologies.Domains.PvenDomains.detectionZeroSupport 7 == ∅) = true := by
  have h3 : Topologies.Domains.PvenDomains.detectionZeroSupport 3 = ∅ :=
    (Topologies.Domains.PvenDomains.c04_prime_iff_unit_terminal (by norm_num)).1.mp (by norm_num)
  have h5 : Topologies.Domains.PvenDomains.detectionZeroSupport 5 = ∅ :=
    (Topologies.Domains.PvenDomains.c04_prime_iff_unit_terminal (by norm_num)).1.mp (by norm_num)
  have h7 : Topologies.Domains.PvenDomains.detectionZeroSupport 7 = ∅ :=
    (Topologies.Domains.PvenDomains.c04_prime_iff_unit_terminal (by norm_num)).1.mp (by norm_num)
  have h4 : Topologies.Domains.PvenDomains.detectionZeroSupport 4 ≠ ∅ := by
    rw [← Finset.nonempty_iff_ne_empty,
      Topologies.Domains.PvenDomains.c01_detectionZeroSupport_nonempty_iff_composite (by norm_num)]
    norm_num
  have h6 : Topologies.Domains.PvenDomains.detectionZeroSupport 6 ≠ ∅ := by
    rw [← Finset.nonempty_iff_ne_empty,
      Topologies.Domains.PvenDomains.c01_detectionZeroSupport_nonempty_iff_composite (by norm_num)]
    norm_num
  exact ⟨beq_iff_eq.mpr h3, beq_false_of_ne h4, beq_iff_eq.mpr h5, beq_false_of_ne h6,
    beq_iff_eq.mpr h7⟩

/-- Exact rational Euler checkpoints (`ExactExtract.md` lines 358, 830–838) verified via `catalanEulerProductUpTo_eq_exec`:
    `G_3 = 9/10`, `G_5 = 15/16`, `G_7 = 147/160`, and `G_7 - G_5 = -3/160` (`= -0.01875`). -/
theorem catalanEulerProduct_worked_rfl_checkpoints :
    catalanEulerProductUpTo 3 = 9 / 10 ∧
    catalanEulerProductUpTo 5 = 15 / 16 ∧
    catalanEulerProductUpTo 7 = 147 / 160 ∧
    catalanEulerProductUpTo 7 - catalanEulerProductUpTo 5 = -3 / 160 := by
  obtain ⟨hd3, hd4, hd5, hd6, hd7⟩ := detectionZeroSupport_three_four_five_six_seven
  rw [catalanEulerProductUpTo_eq_exec 3, catalanEulerProductUpTo_eq_exec 5,
    catalanEulerProductUpTo_eq_exec 7]
  have he3 : catalanEulerProductExec 3 = 9 / 10 := by
    unfold catalanEulerProductExec
    have hr3 : (List.range 4).drop 3 = [3] := rfl
    rw [hr3]
    simp only [List.filter_cons, hd3, ↓reduceIte, List.filter_nil, List.foldl_cons, List.foldl_nil]
    unfold catalanWeightQ Topologies.ModularSignatures.chi4Nat
    norm_num
  have he5 : catalanEulerProductExec 5 = 15 / 16 := by
    unfold catalanEulerProductExec
    have hr5 : (List.range 6).drop 3 = [3, 4, 5] := rfl
    rw [hr5]
    simp only [List.filter_cons, hd3, hd4, hd5, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
      List.foldl_cons, List.foldl_nil]
    unfold catalanWeightQ Topologies.ModularSignatures.chi4Nat
    norm_num
  have he7 : catalanEulerProductExec 7 = 147 / 160 := by
    unfold catalanEulerProductExec
    have hr7 : (List.range 8).drop 3 = [3, 4, 5, 6, 7] := rfl
    rw [hr7]
    simp only [List.filter_cons, hd3, hd4, hd5, hd6, hd7, Bool.false_eq_true, ↓reduceIte,
      List.filter_nil, List.foldl_cons, List.foldl_nil]
    unfold catalanWeightQ Topologies.ModularSignatures.chi4Nat
    norm_num
  rw [he3, he5, he7]
  norm_num

theorem catalanWeightQ_reflected_goldbach_mul {M a : ℕ} (ha : a ≤ 2 * M) (hOdd : a % 2 = 1) :
    catalanWeightQ a * catalanWeightQ (2 * M - a) =
      (if M % 2 == 0 then (-1 : ℚ) else 1) / (((a : ℚ) ^ 2) * (((2 * M - a : ℕ) : ℚ) ^ 2)) := by
  unfold catalanWeightQ
  rw [div_mul_div_comm]
  congr 1
  set b := 2 * M - a
  have hab : a + b = 2 * M := Nat.add_sub_of_le ha
  have ha_mod4 : a % 4 = 1 ∨ a % 4 = 3 := by
    have hdm4 : 4 * (a / 4) + a % 4 = a := Nat.div_add_mod a 4
    have hlt4 : a % 4 < 4 := Nat.mod_lt a (by norm_num)
    have hm2 : (a % 4) % 2 = 1 := by
      have ha_eq : a = a % 4 + (2 * (a / 4)) * 2 := by linarith
      calc
        (a % 4) % 2 = (a % 4 + (2 * (a / 4)) * 2) % 2 := (Nat.add_mul_mod_self_right _ _ _).symm
        _ = a % 2 := by rw [← ha_eq]
        _ = 1 := hOdd
    rcases eq_or_lt_of_le (Nat.zero_le (a % 4)) with h | h; · rw [← h] at hm2; norm_num at hm2
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · exact Or.inl h.symm
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · rw [← h] at hm2; norm_num at hm2
    exact Or.inr (le_antisymm (Nat.lt_succ_iff.mp hlt4) (Nat.succ_le_of_lt h))
  have hb_odd : b % 2 = 1 := by
    have h2 : (a + b) % 2 = 0 := by rw [hab, Nat.mul_mod_right]
    rw [Nat.add_mod, hOdd] at h2
    have hlt2 : b % 2 < 2 := Nat.mod_lt b (by norm_num)
    rcases eq_or_lt_of_le (Nat.zero_le (b % 2)) with h0 | hpos
    · rw [← h0] at h2; norm_num at h2
    · exact le_antisymm (Nat.lt_succ_iff.mp hlt2) (Nat.succ_le_of_lt hpos)
  have hM_lt2 : M % 2 < 2 := Nat.mod_lt M (by norm_num)
  have hdmM : 2 * (M / 2) + M % 2 = M := Nat.div_add_mod M 2
  unfold Topologies.ModularSignatures.chi4Nat
  rw [hOdd, hb_odd]
  rcases eq_or_lt_of_le (Nat.zero_le (M % 2)) with hM0 | hMp
  · have hM_even : M % 2 = 0 := hM0.symm
    have h2M_mod4 : (2 * M) % 4 = 0 := by
      have h4 : 2 * M = 0 + (M / 2) * 4 := by linarith
      rw [h4, Nat.add_mul_mod_self_right]
    have hsum_mod4 : (a % 4 + b % 4) % 4 = 0 := by
      rw [← Nat.add_mod, hab, h2M_mod4]
    have hb_lt4 : b % 4 < 4 := Nat.mod_lt b (by norm_num)
    rw [hM_even]
    rcases ha_mod4 with ha1 | ha3
    · rw [ha1] at hsum_mod4 ⊢
      have hb3 : b % 4 = 3 := by
        rcases eq_or_lt_of_le (Nat.zero_le (b % 4)) with h | h; · rw [← h] at hsum_mod4; norm_num at hsum_mod4
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · rw [← h] at hsum_mod4; norm_num at hsum_mod4
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · rw [← h] at hsum_mod4; norm_num at hsum_mod4
        exact le_antisymm (Nat.lt_succ_iff.mp hb_lt4) (Nat.succ_le_of_lt h)
      norm_num [hb3]
    · rw [ha3] at hsum_mod4 ⊢
      have hb1 : b % 4 = 1 := by
        rcases eq_or_lt_of_le (Nat.zero_le (b % 4)) with h | h; · rw [← h] at hsum_mod4; norm_num at hsum_mod4
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · exact h.symm
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · rw [← h] at hsum_mod4; norm_num at hsum_mod4
        have hb3 : b % 4 = 3 := le_antisymm (Nat.lt_succ_iff.mp hb_lt4) (Nat.succ_le_of_lt h)
        rw [hb3] at hsum_mod4; norm_num at hsum_mod4
      norm_num [hb1]
  · have hM_odd : M % 2 = 1 := le_antisymm (Nat.lt_succ_iff.mp hM_lt2) (Nat.succ_le_of_lt hMp)
    have h2M_mod4 : (2 * M) % 4 = 2 := by
      have h4 : 2 * M = 2 + (M / 2) * 4 := by linarith
      rw [h4, Nat.add_mul_mod_self_right]
    have hsum_mod4 : (a % 4 + b % 4) % 4 = 2 := by
      rw [← Nat.add_mod, hab, h2M_mod4]
    have hb_lt4 : b % 4 < 4 := Nat.mod_lt b (by norm_num)
    rw [hM_odd]
    rcases ha_mod4 with ha1 | ha3
    · rw [ha1] at hsum_mod4 ⊢
      have hb1 : b % 4 = 1 := by
        rcases eq_or_lt_of_le (Nat.zero_le (b % 4)) with h | h; · rw [← h] at hsum_mod4; norm_num at hsum_mod4
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · exact h.symm
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · rw [← h] at hsum_mod4; norm_num at hsum_mod4
        have hb3 : b % 4 = 3 := le_antisymm (Nat.lt_succ_iff.mp hb_lt4) (Nat.succ_le_of_lt h)
        rw [hb3] at hsum_mod4; norm_num at hsum_mod4
      norm_num [hb1]
    · rw [ha3] at hsum_mod4 ⊢
      have hb3 : b % 4 = 3 := by
        rcases eq_or_lt_of_le (Nat.zero_le (b % 4)) with h | h; · rw [← h] at hsum_mod4; norm_num at hsum_mod4
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · rw [← h] at hsum_mod4; norm_num at hsum_mod4
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · rw [← h] at hsum_mod4; norm_num at hsum_mod4
        exact le_antisymm (Nat.lt_succ_iff.mp hb_lt4) (Nat.succ_le_of_lt h)
      norm_num [hb3]

end

end ExactFlickerTheorem.ExactSpecies.Catalan.CatalanWeightingFunctions
