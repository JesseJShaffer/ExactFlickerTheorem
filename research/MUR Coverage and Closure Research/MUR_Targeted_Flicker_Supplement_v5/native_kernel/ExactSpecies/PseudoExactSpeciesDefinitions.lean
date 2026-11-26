module

public import ExactSpecies.PseudoRSC_canonicalDefinitions
public import ExactSpecies.ExactSpecies_canonicalDefinitions

set_option autoImplicit false

namespace ExactFlickerTheorem.ExactSpecies.PseudoExactSpeciesDefinitions

@[expose] public section

/-- Presence-flag `Coarse9` (`k>0, j>0, ℓ>0` distinguishing `P-A`/`P-B`) and `Triadic8` (`R>1, S>1, C>1`) (`SpecSheet 3.0` §§4–5). -/
inductive PseudoSpecies9 where
  | PS_UNIT | PS_PA | PS_PB | PS_SQ | PS_C | PS_P_SQ | PS_P_C | PS_SQ_C | PS_P_SQ_C
  deriving DecidableEq, Repr

inductive TriadicOccupancy8 where
  | UnitNeutral | PurePrime | PureSquare | PureCube
  | SqPlusPrime | CbPlusPrime | CbPlusSq | FullTriadic
  deriving DecidableEq, Repr

def presenceCoarse9Of (I : RSC_canonicalDefinitions.IndexedRSC5Tuple) : PseudoSpecies9 :=
  if I.k == 0 && I.j == 0 && I.ell == 0 then .PS_UNIT
  else if I.j == 0 && I.ell == 0 then (if I.k == 1 then .PS_PA else .PS_PB)
  else if I.k == 0 && I.ell == 0 then .PS_SQ
  else if I.k == 0 && I.j == 0 then .PS_C
  else if I.ell == 0 then .PS_P_SQ
  else if I.j == 0 then .PS_P_C
  else if I.k == 0 then .PS_SQ_C
  else .PS_P_SQ_C

def triadicOccupancy8Of (I : RSC_canonicalDefinitions.IndexedRSC5Tuple) : TriadicOccupancy8 :=
  if I.k == 0 && I.j == 0 && I.ell == 0 then .UnitNeutral
  else if I.j == 0 && I.ell == 0 then .PurePrime
  else if I.k == 0 && I.ell == 0 then .PureSquare
  else if I.k == 0 && I.j == 0 then .PureCube
  else if I.ell == 0 then .SqPlusPrime
  else if I.j == 0 then .CbPlusPrime
  else if I.k == 0 then .CbPlusSq
  else .FullTriadic

def pseudoSpeciesOf (n : ℕ) : PseudoSpecies9 :=
  presenceCoarse9Of (RSC_canonicalDefinitions.indexedRSC5Of n)

/-- Rank-marked physical position generators `Φ_{A, I}(x; r) = ∑_{n ∈ I} x^n r^{ρ_A(n)}` and `Φ_{B, I}(x; r)` (§4). -/
noncomputable def pseudoModelAPositionPoly (I : Finset ℕ) : Polynomial (Polynomial ℤ) :=
  ∑ n ∈ I,
    Polynomial.C
      ((Polynomial.X : Polynomial ℤ) ^
        PseudoRSC_canonicalDefinitions.pseudoRankModelA
          (RSC_canonicalDefinitions.indexedRSC5Of n)) *
      (Polynomial.X : Polynomial (Polynomial ℤ)) ^ n

noncomputable def pseudoModelBPositionPoly (I : Finset ℕ) : Polynomial (Polynomial ℤ) :=
  ∑ n ∈ I,
    Polynomial.C
      ((Polynomial.X : Polynomial ℤ) ^
        PseudoRSC_canonicalDefinitions.pseudoRankModelB
          (RSC_canonicalDefinitions.indexedRSC5Of n)) *
      (Polynomial.X : Polynomial (Polynomial ℤ)) ^ n

/-- Symmetric cardinal location list and gap polynomials for any `PseudoSpecies9`. -/
def pseudoCardinalList (ps : PseudoSpecies9) (N : ℕ) : List ℕ :=
  (List.range N).map (· + 1) |>.filter (fun n => pseudoSpeciesOf n = ps)

/-- Finite-horizon whole-square gap series on `ℕ` (`m ∈ [2, M]`, `Δ_m = 2m + 1`) and on odds (`2k + 1` for `k ∈ [1, M]`, `Δ = 8k + 8`, open `8k + 7`). -/
noncomputable def wholeSquareGapSeriesFull (M : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.Icc 2 M, (Polynomial.X : Polynomial ℤ) ^ (2 * m + 1)

noncomputable def wholeSquareOddStepSeriesG (M : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.Icc 1 M, (Polynomial.X : Polynomial ℤ) ^ (8 * k + 8)

noncomputable def wholeSquareOddOpenSeriesH (M : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.Icc 1 M, (Polynomial.X : Polynomial ℤ) ^ (8 * k + 7)

noncomputable def wholeSquareOddInteriorSeriesV (M : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.Icc 1 M, (Polynomial.X : Polynomial ℤ) ^ (4 * k + 3)

/-- `CC-6`: `96 = 2^5 * 3` is `.P_C` in `ExactSpecies14` (`j_0 = 0`) and `.PS_P_SQ_C` / `.FullTriadic` under presence flags (`j = 1`),
    while `32 = 2^5` is `.SQ_A_C_A` in `ExactSpecies14` and `.PS_SQ_C` / `.CbPlusSq` under presence flags. -/
theorem cc6_exclusive_fine14_vs_presence_coarse9_witnesses :
    ExactSpecies_canonicalDefinitions.exactSpeciesOf 96 = .P_C ∧
    pseudoSpeciesOf 96 = .PS_P_SQ_C ∧
    ExactSpecies_canonicalDefinitions.exactSpeciesOf 32 = .SQ_A_C_A ∧
    pseudoSpeciesOf 32 = .PS_SQ_C ∧
    triadicOccupancy8Of (RSC_canonicalDefinitions.indexedRSC5Of 32) = .CbPlusSq ∧
    triadicOccupancy8Of (RSC_canonicalDefinitions.indexedRSC5Of 96) = .FullTriadic :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Rank-degree extraction for `pseudoModelAPositionPoly` (`Φ_{A,I}`) and `pseudoModelBPositionPoly` (`Φ_{B,I}`). -/
theorem pseudoModelPositionPoly_coeff_eq_rank_monomial (I : Finset ℕ) (n : ℕ) :
    (pseudoModelAPositionPoly I).coeff n =
      (if n ∈ I then
        (Polynomial.X : Polynomial ℤ) ^
          PseudoRSC_canonicalDefinitions.pseudoRankModelA (RSC_canonicalDefinitions.indexedRSC5Of n)
      else 0) ∧
    (pseudoModelBPositionPoly I).coeff n =
      (if n ∈ I then
        (Polynomial.X : Polynomial ℤ) ^
          PseudoRSC_canonicalDefinitions.pseudoRankModelB (RSC_canonicalDefinitions.indexedRSC5Of n)
      else 0) := by
  unfold pseudoModelAPositionPoly pseudoModelBPositionPoly
  have hcoeff : ∀ (f : ℕ → Polynomial ℤ),
      (∑ m ∈ I, Polynomial.C (f m) * (Polynomial.X : Polynomial (Polynomial ℤ)) ^ m).coeff n =
        if n ∈ I then f n else 0 := by
    intro f
    induction I using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, ih]
      by_cases hna : n = a
      · subst hna; simp [ha]
      · simp [hna]
  exact ⟨hcoeff _, hcoeff _⟩

private theorem icc_succ_insert {a b : ℕ} (h : a ≤ b + 1) :
    Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  constructor
  · rintro ⟨hax, hxle⟩
    rcases eq_or_lt_of_le hxle with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨hax, Nat.lt_succ_iff.mp hlt⟩
  · rintro (rfl | ⟨hax, hxb⟩)
    · exact ⟨h, le_rfl⟩
    · exact ⟨hax, hxb.trans (Nat.le_succ b)⟩

/-- `PseudoExactSpeciesDefinitions` §10 eqs. (305)–(315): Cleared-denominator closed rational forms
    `(1 - y^2) * G_{pseudoSQ} = y^5 - y^{2M+3}`, `(1 - y^8) * G_{pseudoSQ,odd} = y^{16} - y^{8M+16}`,
    `(1 - z^8) * H_{pseudoSQ,odd} = z^{15} - z^{8M+15}`, and `(1 - w^4) * V_{pseudoSQ,odd} = w^7 - w^{4M+7}`! -/
theorem wholeSquare_closed_rational_gap_identities (M : ℕ) (hM2 : 2 ≤ M) :
    (1 - (Polynomial.X : Polynomial ℤ) ^ 2) * wholeSquareGapSeriesFull M =
      Polynomial.X ^ 5 - Polynomial.X ^ (2 * M + 3) ∧
    (1 - (Polynomial.X : Polynomial ℤ) ^ 8) * wholeSquareOddStepSeriesG M =
      Polynomial.X ^ 16 - Polynomial.X ^ (8 * M + 16) ∧
    (1 - (Polynomial.X : Polynomial ℤ) ^ 8) * wholeSquareOddOpenSeriesH M =
      Polynomial.X ^ 15 - Polynomial.X ^ (8 * M + 15) ∧
    wholeSquareOddStepSeriesG M = Polynomial.X * wholeSquareOddOpenSeriesH M ∧
    (1 - (Polynomial.X : Polynomial ℤ) ^ 4) * wholeSquareOddInteriorSeriesV M =
      Polynomial.X ^ 7 - Polynomial.X ^ (4 * M + 7) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, M = d + 2 := ⟨M - 2, (Nat.sub_add_cancel hM2).symm⟩
  induction d with
  | zero =>
    unfold wholeSquareGapSeriesFull wholeSquareOddStepSeriesG wholeSquareOddOpenSeriesH
      wholeSquareOddInteriorSeriesV
    have h22 : Finset.Icc 2 2 = {2} := by simp
    have h12 : Finset.Icc 1 2 = insert 2 {1} := icc_succ_insert (by norm_num)
    rw [h22, h12, Finset.sum_singleton, Finset.sum_insert (by simp), Finset.sum_singleton,
      Finset.sum_insert (by simp), Finset.sum_singleton,
      Finset.sum_insert (by simp), Finset.sum_singleton]
    refine ⟨by ring, by ring, by ring, by ring, by ring⟩
  | succ k ih =>
    have hk2 : 2 ≤ k + 2 := by linarith
    obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := ih hk2
    have hnot2 : k + 3 ∉ Finset.Icc 2 (k + 2) := by
      rw [Finset.mem_Icc]; intro h; linarith [h.2]
    have hnot1 : k + 3 ∉ Finset.Icc 1 (k + 2) := by
      rw [Finset.mem_Icc]; intro h; linarith [h.2]
    have h_f :
        wholeSquareGapSeriesFull (k + 3) =
          wholeSquareGapSeriesFull (k + 2) + (Polynomial.X : Polynomial ℤ) ^ (2 * (k + 3) + 1) := by
      unfold wholeSquareGapSeriesFull
      rw [icc_succ_insert (b := k + 2) (by linarith), Finset.sum_insert hnot2, add_comm]
    have h_g :
        wholeSquareOddStepSeriesG (k + 3) =
          wholeSquareOddStepSeriesG (k + 2) + (Polynomial.X : Polynomial ℤ) ^ (8 * (k + 3) + 8) := by
      unfold wholeSquareOddStepSeriesG
      rw [icc_succ_insert (b := k + 2) (by linarith), Finset.sum_insert hnot1, add_comm]
    have h_h :
        wholeSquareOddOpenSeriesH (k + 3) =
          wholeSquareOddOpenSeriesH (k + 2) + (Polynomial.X : Polynomial ℤ) ^ (8 * (k + 3) + 7) := by
      unfold wholeSquareOddOpenSeriesH
      rw [icc_succ_insert (b := k + 2) (by linarith), Finset.sum_insert hnot1, add_comm]
    have h_v :
        wholeSquareOddInteriorSeriesV (k + 3) =
          wholeSquareOddInteriorSeriesV (k + 2) + (Polynomial.X : Polynomial ℤ) ^ (4 * (k + 3) + 3) := by
      unfold wholeSquareOddInteriorSeriesV
      rw [icc_succ_insert (b := k + 2) (by linarith), Finset.sum_insert hnot1, add_comm]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [h_f, mul_add, ih1]
      have hexp : 2 * (k + 3) + 3 = (2 * (k + 3) + 1) + 2 := by ring
      have hexp0 : 2 * (k + 2) + 3 = 2 * (k + 3) + 1 := by ring
      rw [hexp, hexp0, pow_add]; ring
    · rw [h_g, mul_add, ih2]
      have hexp : 8 * (k + 3) + 16 = (8 * (k + 3) + 8) + 8 := by ring
      have hexp0 : 8 * (k + 2) + 16 = 8 * (k + 3) + 8 := by ring
      rw [hexp, hexp0, pow_add]; ring
    · rw [h_h, mul_add, ih3]
      have hexp : 8 * (k + 3) + 15 = (8 * (k + 3) + 7) + 8 := by ring
      have hexp0 : 8 * (k + 2) + 15 = 8 * (k + 3) + 7 := by ring
      rw [hexp, hexp0, pow_add]; ring
    · rw [h_g, h_h, ih4]
      have hexp : 8 * (k + 3) + 8 = (8 * (k + 3) + 7) + 1 := by ring
      rw [hexp, pow_succ']; ring
    · rw [h_v, mul_add, ih5]
      have hexp : 4 * (k + 3) + 7 = (4 * (k + 3) + 3) + 4 := by ring
      have hexp0 : 4 * (k + 2) + 7 = 4 * (k + 3) + 3 := by ring
      rw [hexp, hexp0, pow_add]; ring

end

end ExactFlickerTheorem.ExactSpecies.PseudoExactSpeciesDefinitions
