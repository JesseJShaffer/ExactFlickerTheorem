module

public import ExactSpecies.RSC_canonicalDefinitions
public import Mathlib.Algebra.Polynomial.Derivative

set_option autoImplicit false

namespace ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions

@[expose] public section

/-- **Exclusive Fine-14 (`UNIT` + 13 Global Species) Classifier (`ExactExtract.md` & `SpecSheet 3.0` §4):** -/
inductive ExactSpecies14 where
  | UNIT | P_A | P_B | SQ_A | SQ_B | SQ_SQ
  | C_A | SQ_A_C_A | SQ_B_C_A | C_C
  | P_SQ | P_C | SQ_C | P_SQ_C
  deriving DecidableEq, Repr

def classify5Tuple (I : RSC_canonicalDefinitions.IndexedRSC5Tuple) : ExactSpecies14 :=
  if I.k == 0 && I.j == 0 && I.ell == 0 then .UNIT
  else if I.j == 0 && I.ell == 0 then (if I.k == 1 then .P_A else .P_B)
  else if I.k == 0 && I.ell == 0 then
    (if I.j == 1 then (if I.B == 1 then .SQ_A else .SQ_B) else .SQ_SQ)
  else if I.k == 0 && I.j0 == 0 then
    (if I.ell == 1 then
      (if I.s == 0 then .C_A else if I.B == 1 then .SQ_A_C_A else .SQ_B_C_A)
     else .C_C)
  else if I.ell == 0 then .P_SQ
  else if I.j0 == 0 then .P_C
  else if I.k == 0 then .SQ_C
  else .P_SQ_C

def exactSpeciesOf (n : ℕ) : ExactSpecies14 :=
  classify5Tuple (RSC_canonicalDefinitions.indexedRSC5Of n)

/-- **Formula Set I (`ExactExtract.md` §§3–6): Complete 14-Term Ring-Generic Formula Bundle over `[CommRing R]`:**
    Given prime support `S` and local `(P_p, SQ_A_p, SQ_B_p, C_A_p, SQA_CA_p, SQB_CA_p)` with `Q_p = SQ_A_p + SQ_B_p`, `C_p = C_A_p + SQA_CA_p + SQB_CA_p`: -/
structure GlobalExactSpeciesFormulaBundle (R : Type*) [CommRing R] where
  H_P : R
  H_Q : R
  H_C : R
  H_PQ : R
  H_PC : R
  H_QC : R
  H_PQC : R
  D_PA : R
  D_PB : R
  D_SQA : R
  D_SQB : R
  D_SQSQ : R
  D_CA : R
  D_SQACA : R
  D_SQBCA : R
  D_CC : R
  D_PSQ : R
  D_PC : R
  D_SQC : R
  D_PSQC : R
  D_PP_distinct : R
  D_SP_semiprime : R

def mkGlobalExactSpeciesFormulas {R : Type*} [CommRing R]
    (S : Finset ℕ) (P SQ_A SQ_B C_A SQA_CA SQB_CA : ℕ → R) :
    GlobalExactSpeciesFormulaBundle R :=
  let Q : ℕ → R := fun p => SQ_A p + SQ_B p
  let C : ℕ → R := fun p => C_A p + SQA_CA p + SQB_CA p
  let H_P := ∏ p ∈ S, (1 + P p)
  let H_Q := ∏ p ∈ S, (1 + Q p)
  let H_C := ∏ p ∈ S, (1 + C p)
  let H_PQ := ∏ p ∈ S, (1 + P p + Q p)
  let H_PC := ∏ p ∈ S, (1 + P p + C p)
  let H_QC := ∏ p ∈ S, (1 + Q p + C p)
  let H_PQC := ∏ p ∈ S, (1 + P p + Q p + C p)
  let D_PA := ∑ p ∈ S, P p
  let D_PB := H_P - 1 - D_PA
  let D_SQA := ∑ p ∈ S, SQ_A p
  let D_SQB := ∑ p ∈ S, SQ_B p
  let D_SQSQ := H_Q - 1 - (D_SQA + D_SQB)
  let D_CA := ∑ p ∈ S, C_A p
  let D_SQACA := ∑ p ∈ S, SQA_CA p
  let D_SQBCA := ∑ p ∈ S, SQB_CA p
  let D_CC := H_C - 1 - (D_CA + D_SQACA + D_SQBCA)
  let D_PSQ := H_PQ - H_P - H_Q + 1
  let D_PC := H_PC - H_P - H_C + 1
  let D_SQC := H_QC - H_Q - H_C + 1
  let D_PSQC := H_PQC - H_PQ - H_PC - H_QC + H_P + H_Q + H_C - 1
  let D_PP_distinct := ∑ p ∈ S, ∑ q ∈ S.filter (p < ·), P p * P q
  let D_SP_semiprime := D_PP_distinct + D_SQA
  { H_P := H_P, H_Q := H_Q, H_C := H_C, H_PQ := H_PQ, H_PC := H_PC, H_QC := H_QC, H_PQC := H_PQC
    D_PA := D_PA, D_PB := D_PB
    D_SQA := D_SQA, D_SQB := D_SQB, D_SQSQ := D_SQSQ
    D_CA := D_CA, D_SQACA := D_SQACA, D_SQBCA := D_SQBCA, D_CC := D_CC
    D_PSQ := D_PSQ, D_PC := D_PC, D_SQC := D_SQC, D_PSQC := D_PSQC
    D_PP_distinct := D_PP_distinct, D_SP_semiprime := D_SP_semiprime }

/-- **6-Marker Master Local-Species Euler Product `D_6(u)` (`ExactExtract.md` §7):** -/
noncomputable def sixMarkerSpeciesEulerProduct {R : Type*} [CommRing R]
    (S : Finset ℕ) (P SQ_A SQ_B C_A SQA_CA SQB_CA : ℕ → R) : MvPolynomial (Fin 6) R :=
  ∏ p ∈ S,
    (1 +
      MvPolynomial.C (P p) * MvPolynomial.X 0 +
      MvPolynomial.C (SQ_A p) * MvPolynomial.X 1 +
      MvPolynomial.C (SQ_B p) * MvPolynomial.X 2 +
      MvPolynomial.C (C_A p) * MvPolynomial.X 3 +
      MvPolynomial.C (SQA_CA p) * MvPolynomial.X 4 +
      MvPolynomial.C (SQB_CA p) * MvPolynomial.X 5)

/-- **Formula Set III (`PseudoExactSpeciesDefinitions` §4): 5-Marker Physical Cardinal Position Generator `Φ_I(x; u,v,w,h,a)`:** -/
noncomputable def cardinalPosition5MarkerPoly (I : Finset ℕ) :
    Polynomial (MvPolynomial (Fin 5) ℤ) :=
  ∑ n ∈ I,
    let rsc := RSC_canonicalDefinitions.indexedRSC5Of n
    Polynomial.C
      ((MvPolynomial.X 0 : MvPolynomial (Fin 5) ℤ) ^ rsc.k *
       (MvPolynomial.X 1 : MvPolynomial (Fin 5) ℤ) ^ rsc.j *
       (MvPolynomial.X 2 : MvPolynomial (Fin 5) ℤ) ^ rsc.ell *
       (MvPolynomial.X 3 : MvPolynomial (Fin 5) ℤ) ^ rsc.s *
       (MvPolynomial.X 4 : MvPolynomial (Fin 5) ℤ) ^ rsc.B) *
      (Polynomial.X : Polynomial (MvPolynomial (Fin 5) ℤ)) ^ n

noncomputable def familyCardinalPositionPoly (pred : ℕ → Bool) (I : Finset ℕ) : Polynomial ℤ :=
  ∑ n ∈ I, if pred n then (Polynomial.X : Polynomial ℤ) ^ n else 0

/-- **Formula Set V (`PseudoExactSpeciesDefinitions` §§5–9, 12): `ExactGapSignature` & Linked Gap Generators:** -/
def speciesCardinalList (sp : ExactSpecies14) (N : ℕ) : List ℕ :=
  (List.range N).map (· + 1) |>.filter (fun n => exactSpeciesOf n = sp)

def adjacentStepList : List ℕ → List ℕ
  | [] | [_] => []
  | x :: y :: xs => (y - x) :: adjacentStepList (y :: xs)

def exactGapSignatureList (xs : List ℕ) : List ℕ :=
  (adjacentStepList xs).map (· - 1)

/-- Physical step `G_{F,I}(y) = ∑ y^{Δ_i}`, open integer gap `H_{F,I}(z) = ∑ z^{Δ_i - 1}`,
    lattice-step interior `V_{F,I}(w) = ∑ w^{Δ_i / λ - 1}`, and `leftWeightedGapPolynomial` (by direct structural recursion preserving step multiplicity). -/
noncomputable def gapStepPolyG : List ℕ → Polynomial ℤ
  | [] | [_] => 0
  | x :: y :: xs => (Polynomial.X : Polynomial ℤ) ^ (y - x) + gapStepPolyG (y :: xs)

noncomputable def gapOpenPolyH : List ℕ → Polynomial ℤ
  | [] | [_] => 0
  | x :: y :: xs => (Polynomial.X : Polynomial ℤ) ^ ((y - x) - 1) + gapOpenPolyH (y :: xs)

noncomputable def gapLatticePolyV (lam : ℕ) : List ℕ → Polynomial ℤ
  | [] | [_] => 0
  | x :: y :: xs => (Polynomial.X : Polynomial ℤ) ^ (((y - x) / lam) - 1) + gapLatticePolyV lam (y :: xs)

noncomputable def leftWeightedGapPolynomial (c : ℕ → ℚ) : List ℕ → Polynomial ℚ
  | [] | [_] => 0
  | x :: y :: xs =>
    Polynomial.C (c x) * (Polynomial.X : Polynomial ℚ) ^ (y - x) +
      leftWeightedGapPolynomial c (y :: xs)

/-- Universal One-Hot Consecutive-Member Selector Gap Sum (`PseudoExactSpeciesDefinitions` §6 eq. 196):
    `∑_{i < j} f_i f_j (∏_{i < m < j} (1 - f_m)) y^{λ(j - i)}`. -/
noncomputable def selectorConsecutiveGapPoly (lam K : ℕ) (f : ℕ → ℤ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range K,
    ∑ j ∈ Finset.Ico (i + 1) K,
      Polynomial.C (f i * f j * ∏ m ∈ Finset.Ioo i j, (1 - f m)) *
        (Polynomial.X : Polynomial ℤ) ^ (lam * (j - i))

/-- Directed Family-to-Family First-Target Transition Generator `T_{F → G, I}(y)` (§8 eq. 245). -/
noncomputable def directedTransitionGapPoly (lam K : ℕ) (f g : ℕ → ℤ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range K,
    ∑ j ∈ Finset.Ico (i + 1) K,
      Polynomial.C (f i * g j * ∏ m ∈ Finset.Ioo i j, (1 - g m)) *
        (Polynomial.X : Polynomial ℤ) ^ (lam * (j - i))

/-- **Master 14-Term ExactExtract Partition & `H_P * H_Q` Decoupling (`ExactSpeciesGlobalFactorization`):** -/
theorem master_fourteen_species_partition_and_HP_HQ_decoupling {R : Type*} [CommRing R]
    (S : Finset ℕ) (P SQ_A SQ_B C_A SQA_CA SQB_CA : ℕ → R) :
    let B := mkGlobalExactSpeciesFormulas S P SQ_A SQ_B C_A SQA_CA SQB_CA
    1 + B.D_PA + B.D_PB + B.D_SQA + B.D_SQB + B.D_SQSQ
      + B.D_CA + B.D_SQACA + B.D_SQBCA + B.D_CC
      + B.D_PSQ + B.D_PC + B.D_SQC + B.D_PSQC = B.H_PQC ∧
    ((∀ p ∈ S, C_A p + SQA_CA p + SQB_CA p = P p * (SQ_A p + SQ_B p)) →
      B.H_PQC = B.H_P * B.H_Q) := by
  unfold mkGlobalExactSpeciesFormulas
  dsimp only
  refine ⟨by ring, ?_⟩
  intro hC_eq
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [hC_eq p hp]
  ring

private theorem ordered_pairs_sum_eq_purePk2 {R : Type*} [CommRing R]
    (S : Finset ℕ) (P : ℕ → R) :
    (∑ p ∈ S, ∑ q ∈ S.filter (p < ·), P p * P q) =
      RSC_canonicalDefinitions.purePkSymmetricSum S P 2 := by
  -- Induct via Finset.sort (ascending order) or Finset.min' induction on S.card:
  suffices h_n : ∀ n : ℕ, ∀ T : Finset ℕ, T.card = n →
      (∑ p ∈ T, ∑ q ∈ T.filter (p < ·), P p * P q) =
        RSC_canonicalDefinitions.purePkSymmetricSum T P 2 from h_n S.card S rfl
  intro n
  induction n with
  | zero =>
    intro T hcard
    have hemp : T = ∅ := Finset.card_eq_zero.mp hcard
    subst hemp
    unfold RSC_canonicalDefinitions.purePkSymmetricSum
    simp [Polynomial.coeff_one]
  | succ m ih =>
    intro T hcard
    have hne : T.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos m)
    set a := T.min' hne
    have ha_mem : a ∈ T := Finset.min'_mem T hne
    set s := T.erase a
    have ha_not : a ∉ s := Finset.notMem_erase a T
    have hT_eq : T = insert a s := (Finset.insert_erase ha_mem).symm
    have hs_card : s.card = m := by
      have hc := Finset.card_insert_of_notMem ha_not
      rw [← hT_eq, hcard] at hc
      exact Nat.succ.inj hc.symm
    have ha_lt_s : ∀ q ∈ s, a < q := by
      intro q hq
      obtain ⟨hq_ne, hq_T⟩ := Finset.mem_erase.mp hq
      exact lt_of_le_of_ne (Finset.min'_le T q hq_T) hq_ne.symm
    have hfilt_a : T.filter (a < ·) = s := by
      ext q
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hqT, haq⟩
        exact Finset.mem_erase.mpr ⟨ne_of_gt haq, hqT⟩
      · intro hqs
        exact ⟨Finset.erase_subset a T hqs, ha_lt_s q hqs⟩
    have hfilt_other : ∀ p ∈ s, T.filter (p < ·) = s.filter (p < ·) := by
      intro p hp
      have hap : a < p := ha_lt_s p hp
      ext q
      simp only [Finset.mem_filter, hT_eq, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hqs, hpq⟩
        · exact absurd (lt_trans hap hpq) (lt_irrefl a)
        · exact ⟨hqs, hpq⟩
      · rintro ⟨hqs, hpq⟩
        exact ⟨Or.inr hqs, hpq⟩
    have h_lhs :
        (∑ p ∈ T, ∑ q ∈ T.filter (p < ·), P p * P q) =
          P a * (∑ q ∈ s, P q) + ∑ p ∈ s, ∑ q ∈ s.filter (p < ·), P p * P q := by
      conv_lhs => rw [hT_eq]
      rw [Finset.sum_insert ha_not, ← hT_eq, hfilt_a, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hfilt_other p hp]
    have h_rhs :
        RSC_canonicalDefinitions.purePkSymmetricSum T P 2 =
          RSC_canonicalDefinitions.purePkSymmetricSum s P 2 +
            P a * RSC_canonicalDefinitions.purePkSymmetricSum s P 1 := by
      rw [hT_eq]
      unfold RSC_canonicalDefinitions.purePkSymmetricSum
      set Q := ∏ p ∈ s, (1 + Polynomial.C (P p) * (Polynomial.X : Polynomial R))
      have hprod :
          (∏ p ∈ insert a s, (1 + Polynomial.C (P p) * (Polynomial.X : Polynomial R))) =
            Q + Polynomial.C (P a) * (Polynomial.X * Q) := by
        rw [Finset.prod_insert ha_not]
        ring
      rw [hprod, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    rw [h_lhs, h_rhs, ih s hs_card,
      (RSC_canonicalDefinitions.pureP1_P2_P3_newton_girard_formulas s P).2.1]
    ring

/-- **`CC-1` (`PureP(k)` ↔ `P-A` / `P-B` / `Semiprime` Cross-Correlation):**
    `D_PA = D_{PureP(1)}`, `D_PB = ∑_{k = 2}^{|S|} D_{PureP(k)}`, and `D_SP = D_{PureP(2)} + D_SQA`. -/
theorem cc1_purePk_refines_PA_PB_and_semiprime {R : Type*} [CommRing R]
    (S : Finset ℕ) (P SQ_A SQ_B C_A SQA_CA SQB_CA : ℕ → R) :
    let B := mkGlobalExactSpeciesFormulas S P SQ_A SQ_B C_A SQA_CA SQB_CA
    B.D_PA = RSC_canonicalDefinitions.purePkSymmetricSum S P 1 ∧
    B.D_PB = (∑ k ∈ Finset.Icc 2 S.card, RSC_canonicalDefinitions.purePkSymmetricSum S P k) ∧
    B.D_SP_semiprime = RSC_canonicalDefinitions.purePkSymmetricSum S P 2 + B.D_SQA ∧
    ((∀ p ∈ S, SQ_A p = (P p) ^ 2) →
      2 * B.D_SP_semiprime = (∑ p ∈ S, P p) ^ 2 + ∑ p ∈ S, SQ_A p) := by
  dsimp only
  set B := mkGlobalExactSpeciesFormulas S P SQ_A SQ_B C_A SQA_CA SQB_CA
  obtain ⟨he0, he1, he2, _⟩ := RSC_canonicalDefinitions.pureP1_P2_P3_newton_girard_formulas S P
  have hsum_all := RSC_canonicalDefinitions.sum_purePkSymmetricSum_eq_H_P S P
  have h_pa : B.D_PA = RSC_canonicalDefinitions.purePkSymmetricSum S P 1 := he1.symm
  have h_pb :
      B.D_PB = ∑ k ∈ Finset.Icc 2 S.card, RSC_canonicalDefinitions.purePkSymmetricSum S P k := by
    change (∏ p ∈ S, (1 + P p)) - 1 - (∑ p ∈ S, P p) = _
    rw [← hsum_all, ← he0, ← he1]
    rcases eq_or_lt_of_le (Nat.zero_le S.card) with hc0 | hc_pos
    · rw [← hc0]
      have hemp_S : S = ∅ := Finset.card_eq_zero.mp hc0.symm
      subst hemp_S
      rw [he1]
      simp
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hc_pos) with hc1 | hc_ge2
      · rw [← hc1]
        have hemp_icc : Finset.Icc 2 1 = ∅ := by simp
        rw [hemp_icc, Finset.sum_empty, Finset.sum_range_succ, Finset.sum_range_one]
        ring
      · have h_decomp :
            Finset.range (S.card + 1) = insert 0 (insert 1 (Finset.Icc 2 S.card)) := by
          ext k
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          constructor
          · intro hlt
            rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk1
            · exact Or.inl rfl
            · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk1) with rfl | hk2
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr ⟨Nat.succ_le_of_lt hk2, Nat.lt_succ_iff.mp hlt⟩)
          · rintro (rfl | rfl | ⟨_, hkle⟩)
            · linarith
            · linarith
            · exact Nat.lt_succ_of_le hkle
        have h1_not : (1 : ℕ) ∉ Finset.Icc 2 S.card := by simp
        have h0_not : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 S.card) := by simp
        rw [h_decomp, Finset.sum_insert h0_not, Finset.sum_insert h1_not]
        ring
  have h_pp : B.D_PP_distinct = RSC_canonicalDefinitions.purePkSymmetricSum S P 2 :=
    ordered_pairs_sum_eq_purePk2 S P
  have h_sp : B.D_SP_semiprime = RSC_canonicalDefinitions.purePkSymmetricSum S P 2 + B.D_SQA := by
    change B.D_PP_distinct + B.D_SQA = _
    rw [h_pp]
  refine ⟨h_pa, h_pb, h_sp, ?_⟩
  intro hsq
  have hsq_sum : ∑ p ∈ S, SQ_A p = ∑ p ∈ S, (P p) ^ 2 := Finset.sum_congr rfl hsq
  have h_sqa : B.D_SQA = ∑ p ∈ S, SQ_A p := rfl
  calc
    2 * B.D_SP_semiprime
        = 2 * RSC_canonicalDefinitions.purePkSymmetricSum S P 2 + 2 * ∑ p ∈ S, SQ_A p := by
            rw [h_sp, h_sqa]; ring
    _ = ((∑ p ∈ S, P p) ^ 2 - ∑ p ∈ S, (P p) ^ 2) + 2 * ∑ p ∈ S, (P p) ^ 2 := by
          rw [he2, ← hsq_sum]
    _ = (∑ p ∈ S, P p) ^ 2 + ∑ p ∈ S, SQ_A p := by
          rw [hsq_sum]; ring

private theorem derivative_X_pow_quad_eval_one (d : ℕ) :
    ((Polynomial.X : Polynomial ℤ) ^ d).derivative.derivative.eval 1 +
      ((Polynomial.X : Polynomial ℤ) ^ d).derivative.eval 1 = (d : ℤ) ^ 2 := by
  rcases d with _ | _ | m
  · simp
  · simp
  · rw [Polynomial.derivative_X_pow, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    simp only [Nat.add_sub_cancel, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, Nat.cast_add, Nat.cast_one]
    ring

/-- **`CC-4` (Gap Transformations, One-Hot Selector Equivalence, Coalescence & Burau Energy):** -/
theorem cc4_gap_polynomial_identities_and_burau_energy {xs : List ℕ}
    (h_inc : List.IsChain (· < ·) xs) :
    gapStepPolyG xs = Polynomial.X * gapOpenPolyH xs ∧
    (∀ d₁ d₂ : ℕ, (Polynomial.X : Polynomial ℤ) ^ (d₁ + d₂) - (Polynomial.X ^ d₁ + Polynomial.X ^ d₂) =
      (Polynomial.X ^ d₁ - 1) * (Polynomial.X ^ d₂ - 1) - 1) ∧
    (((adjacentStepList xs).map (fun d : ℕ => (d : ℤ) ^ 2)).sum) =
      (gapStepPolyG xs).derivative.derivative.eval 1 + (gapStepPolyG xs).derivative.eval 1 := by
  have h_coal :
      ∀ d₁ d₂ : ℕ,
        (Polynomial.X : Polynomial ℤ) ^ (d₁ + d₂) - (Polynomial.X ^ d₁ + Polynomial.X ^ d₂) =
          (Polynomial.X ^ d₁ - 1) * (Polynomial.X ^ d₂ - 1) - 1 := by
    intro d₁ d₂
    rw [pow_add]
    ring
  have h_both :
      ∀ ys : List ℕ, List.IsChain (· < ·) ys →
        gapStepPolyG ys = Polynomial.X * gapOpenPolyH ys ∧
        (((adjacentStepList ys).map (fun d : ℕ => (d : ℤ) ^ 2)).sum) =
          (gapStepPolyG ys).derivative.derivative.eval 1 + (gapStepPolyG ys).derivative.eval 1 := by
    intro ys
    induction ys with
    | nil =>
      intro _
      simp [gapStepPolyG, gapOpenPolyH, adjacentStepList]
    | cons x rest ih =>
      rcases rest with _ | ⟨y, zs⟩
      · intro _
        simp [gapStepPolyG, gapOpenPolyH, adjacentStepList]
      · intro hch
        cases hch with
        | cons_cons hxy htail =>
          obtain ⟨ih_gh, ih_en⟩ := ih htail
          have hd_pos : 1 ≤ y - x := by
            have := Nat.sub_add_cancel (le_of_lt hxy)
            linarith
          have hpow_split :
              (Polynomial.X : Polynomial ℤ) ^ (y - x) =
                Polynomial.X * (Polynomial.X : Polynomial ℤ) ^ ((y - x) - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hd_pos]
            rw [pow_succ']
          refine ⟨?_, ?_⟩
          · simp only [gapStepPolyG, gapOpenPolyH]
            rw [hpow_split, ih_gh, mul_add]
          · simp only [adjacentStepList, List.map_cons, List.sum_cons, gapStepPolyG,
              Polynomial.derivative_add, Polynomial.eval_add]
            rw [ih_en, ← derivative_X_pow_quad_eval_one (y - x)]
            ring
  obtain ⟨h1, h3⟩ := h_both xs h_inc
  exact ⟨h1, h_coal, h3⟩

/-- Fixed-source species gap step factorization (`PseudoExactSpeciesDefinitions` §9 eq. 294):
    `B_0 * (q_{i+1}^e - q_i^e) = B_0 * (q_{i+1} - q_i) * ∑_{h < e} q_{i+1}^{e - 1 - h} * q_i^h`. -/
theorem fixed_source_species_gap_factorization {B_0 q_lo q_hi e : ℕ} (hle : q_lo ≤ q_hi) :
    B_0 * (q_hi ^ e - q_lo ^ e) =
      B_0 * (q_hi - q_lo) * ∑ h ∈ Finset.range e, q_hi ^ (e - 1 - h) * q_lo ^ h := by
  suffices h_core :
      q_hi ^ e - q_lo ^ e =
        (q_hi - q_lo) * ∑ h ∈ Finset.range e, q_hi ^ (e - 1 - h) * q_lo ^ h by
    rw [h_core, mul_assoc]
  induction e with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have h_factor :
        (∑ h ∈ Finset.range m, q_hi ^ (m - h) * q_lo ^ h) =
          q_hi * ∑ h ∈ Finset.range m, q_hi ^ (m - 1 - h) * q_lo ^ h := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h hh => ?_
      have hh_lt : h < m := Finset.mem_range.mp hh
      have hexp : m - h = (m - 1 - h) + 1 := by
        have h1 : h + 1 ≤ m := Nat.succ_le_of_lt hh_lt
        set d := m - (h + 1)
        have hm_eq : m = d + h + 1 := by
          have := Nat.sub_add_cancel h1
          linarith
        have hm1 : m - 1 = d + h := by
          rw [hm_eq, Nat.add_sub_cancel]
        have hmh : m - h = d + 1 := by
          have hm_eq2 : m = (d + 1) + h := by linarith
          rw [hm_eq2, Nat.add_sub_cancel]
        rw [hm1, Nat.add_sub_cancel, hmh]
      rw [hexp, pow_succ']
      ring
    rw [h_factor, mul_add, ← mul_assoc, mul_comm (q_hi - q_lo) q_hi, mul_assoc, ← ih]
    have hpow_le : q_lo ^ m ≤ q_hi ^ m := Nat.pow_le_pow_left hle m
    have h1 := Nat.sub_add_cancel hpow_le
    have h2 := Nat.sub_add_cancel hle
    have h_add :
        (q_hi * (q_hi ^ m - q_lo ^ m) + (q_hi - q_lo) * q_lo ^ m) + q_lo ^ (m + 1) =
          q_hi ^ (m + 1) := by
      calc
        (q_hi * (q_hi ^ m - q_lo ^ m) + (q_hi - q_lo) * q_lo ^ m) + q_lo ^ (m + 1)
            = q_hi * (q_hi ^ m - q_lo ^ m) + ((q_hi - q_lo) + q_lo) * q_lo ^ m := by
                rw [pow_succ']; ring
        _ = q_hi * (q_hi ^ m - q_lo ^ m) + q_hi * q_lo ^ m := by rw [h2]
        _ = q_hi * ((q_hi ^ m - q_lo ^ m) + q_lo ^ m) := by ring
        _ = q_hi ^ (m + 1) := by rw [h1, pow_succ']
    exact (Nat.eq_sub_of_add_eq h_add).symm

/-- `ExactExtract.md` §7: Evaluating all 6 local species markers of `sixMarkerSpeciesEulerProduct` at `1`
    recovers the total Euler product `H_PQC = ∏_{p ∈ S} (1 + P_p + Q_p + C_p)`. -/
theorem sixMarkerSpeciesEulerProduct_eval_one_eq_H_PQC {R : Type*} [CommRing R]
    (S : Finset ℕ) (P SQ_A SQ_B C_A SQA_CA SQB_CA : ℕ → R) :
    MvPolynomial.eval (fun _ => (1 : R))
      (sixMarkerSpeciesEulerProduct S P SQ_A SQ_B C_A SQA_CA SQB_CA) =
      (mkGlobalExactSpeciesFormulas S P SQ_A SQ_B C_A SQA_CA SQB_CA).H_PQC := by
  unfold sixMarkerSpeciesEulerProduct mkGlobalExactSpeciesFormulas
  dsimp only
  rw [map_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp only [map_add, map_mul, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_one]
  ring

/-- Coefficient extraction for the 5-marker physical cardinal position generator `cardinalPosition5MarkerPoly`. -/
theorem cardinalPosition5MarkerPoly_coeff (I : Finset ℕ) (n : ℕ) :
    (cardinalPosition5MarkerPoly I).coeff n =
      if n ∈ I then
        let rsc := RSC_canonicalDefinitions.indexedRSC5Of n
        (MvPolynomial.X 0 : MvPolynomial (Fin 5) ℤ) ^ rsc.k *
        (MvPolynomial.X 1 : MvPolynomial (Fin 5) ℤ) ^ rsc.j *
        (MvPolynomial.X 2 : MvPolynomial (Fin 5) ℤ) ^ rsc.ell *
        (MvPolynomial.X 3 : MvPolynomial (Fin 5) ℤ) ^ rsc.s *
        (MvPolynomial.X 4 : MvPolynomial (Fin 5) ℤ) ^ rsc.B
      else 0 := by
  unfold cardinalPosition5MarkerPoly
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, ih]
    by_cases hna : n = a
    · subst hna; simp [ha]
    · simp [hna]

private theorem adjPairs_gapStepPolyG : ∀ (ys : List ℕ), List.Pairwise (· < ·) ys →
    (∑ ij ∈ (ys.toFinset ×ˢ ys.toFinset).filter
        (fun ij => ij.1 < ij.2 ∧ Disjoint (Finset.Ioo ij.1 ij.2) ys.toFinset),
      (Polynomial.X : Polynomial ℤ) ^ (ij.2 - ij.1)) = gapStepPolyG ys
  | [], _ => by simp [gapStepPolyG]
  | [x], _ => by
    have hfin : ([x] : List ℕ).toFinset = {x} := rfl
    have hemp : (({x} : Finset ℕ) ×ˢ ({x} : Finset ℕ)).filter
        (fun ij => ij.1 < ij.2 ∧ Disjoint (Finset.Ioo ij.1 ij.2) {x}) = ∅ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨⟨rfl, rfl⟩, hab, _⟩; exact lt_irrefl _ hab
    rw [hfin, hemp, Finset.sum_empty]; rfl
  | x :: y :: zs, hpw => by
    obtain ⟨hx_lt_all, hpw_tail⟩ := List.pairwise_cons.mp hpw
    have hxy : x < y := hx_lt_all y List.mem_cons_self
    set T := (y :: zs).toFinset
    have hx_lt_T : ∀ z ∈ T, x < z := fun z hz => hx_lt_all z (List.mem_toFinset.mp hz)
    have hy_in_T : y ∈ T := List.mem_toFinset.mpr List.mem_cons_self
    have hy_le_T : ∀ z ∈ T, y ≤ z := by
      intro z hz
      rcases List.mem_cons.mp (List.mem_toFinset.mp hz) with rfl | hzs
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp hpw_tail).1 z hzs)
    set F := ((insert x T) ×ˢ (insert x T)).filter
      (fun ij => ij.1 < ij.2 ∧ Disjoint (Finset.Ioo ij.1 ij.2) (insert x T))
    set F_tail := (T ×ˢ T).filter (fun ij => ij.1 < ij.2 ∧ Disjoint (Finset.Ioo ij.1 ij.2) T)
    have hxy_not : (x, y) ∉ F_tail := fun h =>
      (ne_of_lt (hx_lt_T x (Finset.mem_product.mp (Finset.mem_of_mem_filter _ h)).1)) rfl
    have hF_eq : F = insert (x, y) F_tail := by
      ext ⟨a, b⟩
      simp only [F, F_tail, Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab, hdisj⟩
        rcases hb with rfl | hbT
        · exfalso
          rcases ha with rfl | haT
          · exact lt_irrefl _ hab
          · exact not_lt_of_gt (hx_lt_T a haT) hab
        · rcases ha with rfl | haT
          · left
            refine ⟨rfl, le_antisymm ?_ (hy_le_T b hbT)⟩
            by_contra hgt
            exact Finset.disjoint_left.mp hdisj
              (Finset.mem_Ioo.mpr ⟨hxy, Nat.lt_of_not_ge hgt⟩) (Finset.mem_insert_of_mem hy_in_T)
          · right
            refine ⟨⟨haT, hbT⟩, hab, Finset.disjoint_left.mpr fun m hm hmT => ?_⟩
            exact Finset.disjoint_left.mp hdisj hm (Finset.mem_insert_of_mem hmT)
      · rintro (⟨rfl, rfl⟩ | ⟨⟨haT, hbT⟩, hab, hdisjT⟩)
        · refine ⟨⟨Or.inl rfl, Or.inr hy_in_T⟩, hxy, Finset.disjoint_left.mpr fun m hm hmin => ?_⟩
          obtain ⟨hxm, hmy⟩ := Finset.mem_Ioo.mp hm
          rcases Finset.mem_insert.mp hmin with rfl | hmT
          · exact lt_irrefl _ hxm
          · exact not_lt_of_ge (hy_le_T m hmT) hmy
        · refine ⟨⟨Or.inr haT, Or.inr hbT⟩, hab, Finset.disjoint_left.mpr fun m hm hmin => ?_⟩
          rcases Finset.mem_insert.mp hmin with rfl | hmT
          · exact not_lt_of_gt (hx_lt_T a haT) (Finset.mem_Ioo.mp hm).1
          · exact Finset.disjoint_left.mp hdisjT hm hmT
    have hTf : (x :: y :: zs).toFinset = insert x T := by simp only [T, List.toFinset_cons]
    rw [hTf]
    change (∑ ij ∈ F, (Polynomial.X : Polynomial ℤ) ^ (ij.2 - ij.1)) =
      (Polynomial.X : Polynomial ℤ) ^ (y - x) + gapStepPolyG (y :: zs)
    rw [hF_eq, Finset.sum_insert hxy_not, adjPairs_gapStepPolyG (y :: zs) hpw_tail]

private theorem pairwise_lt_of_le_nodup : ∀ ys : List ℕ,
    ys.Pairwise (· ≤ ·) → ys.Nodup → ys.Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | _ :: ys, hLe, hN =>
    List.pairwise_cons.mpr ⟨fun y hy => lt_of_le_of_ne ((List.pairwise_cons.mp hLe).1 y hy)
      (fun he => (List.nodup_cons.mp hN).1 (he ▸ hy)),
      pairwise_lt_of_le_nodup ys (List.pairwise_cons.mp hLe).2 (List.nodup_cons.mp hN).2⟩

open Classical in
/-- **`CC-4` Selector, Weighted-Step & Directed-Transition Bridges:**
    1. Unit left weight `leftWeightedGapPolynomial (fun _ => 1) xs` equals `Polynomial.map (Int.castRingHom ℚ) (gapStepPolyG xs)`,
    2. Diagonal `f = g` transition `directedTransitionGapPoly lam K f f = selectorConsecutiveGapPoly lam K f`, and
    3. `{0, 1}` indicator specialization on `S ⊆ Finset.range K`:
       `selectorConsecutiveGapPoly 1 K (fun k => if k ∈ S then 1 else 0) = gapStepPolyG (S.sort (· ≤ ·))`! -/
theorem cc4_selector_and_weighted_gap_bridges
    (lam K : ℕ) (f : ℕ → ℤ) (xs : List ℕ) {S : Finset ℕ} (hS : S ⊆ Finset.range K) :
    leftWeightedGapPolynomial (fun _ => (1 : ℚ)) xs =
      Polynomial.map (Int.castRingHom ℚ) (gapStepPolyG xs) ∧
    directedTransitionGapPoly lam K f f = selectorConsecutiveGapPoly lam K f ∧
    selectorConsecutiveGapPoly 1 K (fun k => if k ∈ S then 1 else 0) =
      gapStepPolyG (S.sort (· ≤ ·)) := by
  have hw : ∀ ys : List ℕ,
      leftWeightedGapPolynomial (fun _ => (1 : ℚ)) ys =
        Polynomial.map (Int.castRingHom ℚ) (gapStepPolyG ys) := by
    intro ys
    induction ys with
    | nil => simp [leftWeightedGapPolynomial, gapStepPolyG]
    | cons x rest ih =>
      rcases rest with _ | ⟨y, zs⟩
      · simp [leftWeightedGapPolynomial, gapStepPolyG]
      · simp only [leftWeightedGapPolynomial, gapStepPolyG, map_one, one_mul,
          Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, ih]
  refine ⟨hw xs, rfl, ?_⟩
  unfold selectorConsecutiveGapPoly
  set ind : ℕ → ℤ := fun k => if k ∈ S then 1 else 0
  have hprod_ind : ∀ i j : ℕ,
      (∏ m ∈ Finset.Ioo i j, (1 - ind m)) = if Disjoint (Finset.Ioo i j) S then 1 else 0 := by
    intro i j
    by_cases hd : Disjoint (Finset.Ioo i j) S
    · rw [ite_eq_left_iff.mpr fun h => absurd hd h]
      exact Finset.prod_eq_one fun m hm => by
        have hmS : m ∉ S := Finset.disjoint_left.mp hd hm
        simp [ind, hmS]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hd]
      obtain ⟨m, hmI, hmS⟩ := Finset.not_disjoint_iff.mp hd
      exact Finset.prod_eq_zero hmI (by simp [ind, hmS])
  set P_all := (Finset.range K ×ˢ Finset.range K).filter
    (fun ij => ij.1 < ij.2 ∧ ij.1 ∈ S ∧ ij.2 ∈ S ∧ Disjoint (Finset.Ioo ij.1 ij.2) S)
  set P_S := (S ×ˢ S).filter (fun ij => ij.1 < ij.2 ∧ Disjoint (Finset.Ioo ij.1 ij.2) S)
  have hP_eq : P_all = P_S := by
    ext ⟨i, j⟩
    simp only [P_all, P_S, Finset.mem_filter, Finset.mem_product]
    exact ⟨fun ⟨_, hij, hiS, hjS, hd⟩ => ⟨⟨hiS, hjS⟩, hij, hd⟩,
      fun ⟨⟨hiS, hjS⟩, hij, hd⟩ => ⟨⟨hS hiS, hS hjS⟩, hij, hiS, hjS, hd⟩⟩
  have hsum_eq :
      (∑ i ∈ Finset.range K, ∑ j ∈ Finset.Ico (i + 1) K,
        Polynomial.C (ind i * ind j * ∏ m ∈ Finset.Ioo i j, (1 - ind m)) *
          (Polynomial.X : Polynomial ℤ) ^ (1 * (j - i))) =
      ∑ ij ∈ P_all, (Polynomial.X : Polynomial ℤ) ^ (ij.2 - ij.1) := by
    calc
      _ = ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
            if i < j ∧ i ∈ S ∧ j ∈ S ∧ Disjoint (Finset.Ioo i j) S then
              (Polynomial.X : Polynomial ℤ) ^ (j - i)
            else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsub_ico : Finset.Ico (i + 1) K = (Finset.range K).filter (fun j => i < j) := by
          ext j; simp [Finset.mem_Ico, Finset.mem_range, and_comm]
        rw [hsub_ico, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hprod_ind i j, one_mul]
        by_cases hij : i < j <;> by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S <;>
          by_cases hd : Disjoint (Finset.Ioo i j) S <;> simp [ind, hij, hiS, hjS, hd]
      _ = ∑ ij ∈ Finset.range K ×ˢ Finset.range K,
            if ij.1 < ij.2 ∧ ij.1 ∈ S ∧ ij.2 ∈ S ∧ Disjoint (Finset.Ioo ij.1 ij.2) S then
              (Polynomial.X : Polynomial ℤ) ^ (ij.2 - ij.1)
            else 0 := by
        rw [← Finset.sum_product']
      _ = ∑ ij ∈ P_all, (Polynomial.X : Polynomial ℤ) ^ (ij.2 - ij.1) :=
            (Finset.sum_filter _ _).symm
  rw [hsum_eq, hP_eq]
  have hsort_fin : (S.sort (· ≤ ·)).toFinset = S := Finset.sort_toFinset S (· ≤ ·)
  have hsort_pw : List.Pairwise (· < ·) (S.sort (· ≤ ·)) :=
    pairwise_lt_of_le_nodup _ (Finset.pairwise_sort S (· ≤ ·)) (Finset.sort_nodup S (· ≤ ·))
  simpa only [P_S, hsort_fin] using adjPairs_gapStepPolyG (S.sort (· ≤ ·)) hsort_pw

end

end ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions
