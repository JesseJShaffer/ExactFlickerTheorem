module

public import Operations.MUR.MURminWindowRules
public import LimitsAndBounds.UniversalExactSpeciesDensities

set_option autoImplicit false

namespace ExactFlickerTheorem.Operations.MUR.MURmaxWindowRules

@[expose] public section

attribute [local instance 10] Classical.propDecidable

def lowerPrimeToRadius (M p : ℕ) : ℕ := M - p

/-- Primes in `[natMax 3 (isqrtExec (2 * M) + 1), M - 1]` not dividing `2 * M`. -/
def bertrandCoprimeLowerPrimes (M : ℕ) : Finset ℕ :=
  ((Finset.Icc (Topologies.Domains.NaturalNumbers.natMax 3
      (Topologies.Domains.NaturalNumbers.isqrtExec (2 * M) + 1)) (M - 1)).filter Nat.Prime).filter
    (fun p => ¬ (p ∣ 2 * M))

/-- **Canonical Increasing-Source Row `s_j = 3 + 2j` (`R_j = M - 3 - 2j`), Consecutive `ℓ`-Row Window & Integer `[a, a + L)` Window:** -/
def canonicalLowerSourceAt (j : ℕ) : ℕ := 3 + 2 * j
def canonicalRadiusFromSourceRow (M j : ℕ) : ℕ := M - (3 + 2 * j)

def canonicalRowRadiusWindow (M a ℓ : ℕ) : Finset ℕ :=
  (Finset.Ico a (a + ℓ)).image (canonicalRadiusFromSourceRow M)

def integerSlidingRadiusWindow (M a L : ℕ) : Finset ℕ :=
  (LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M).filter
    (fun R => a ≤ M - R ∧ M - R < a + L)

/-- **Exact Sliding-Window Coverage Multiplicity `w_ℓ(j)` & Normalized 4-Way Minimum (`LPFSlidingCoverageWeights`):** -/
def rowWindowCoverageWeight (n ℓ j : ℕ) : ℕ :=
  if j < n ∧ 1 ≤ ℓ ∧ ℓ ≤ n then
    Topologies.Domains.NaturalNumbers.natMin j (n - ℓ) + 1 - (j + 1 - ℓ)
  else 0

def offsetCoverageMinFour (M L R : ℕ) : ℕ :=
  Topologies.Domains.NaturalNumbers.natMin
    (Topologies.Domains.NaturalNumbers.natMin L (M - L))
    (Topologies.Domains.NaturalNumbers.natMin (M - R - 1) (R + 1))

/-- **Arbitrary-Anchor `QRCoordinate` Point & Phase (`MURZeroFiberAnchorPhase`, `Class 15`, `GUARD-44`):** -/
def murAnchorPoint (A k t : ℕ) : ℕ :=
  Topologies.ModularTopologies.qrDecode A (k, t)

def murAnchorPhase (A k t q : ℕ) : ℕ :=
  (k * (Topologies.ModularTopologies.qrEncode A q).2 + t) % q

/-- **Physical Lower-Prime Zero-Fiber Sets & Canonical First-Owner Partition (`Classes 10, 16, 21`):** -/
def murLowerPrimeSources (M : ℕ) : Finset ℕ :=
  (Finset.Icc 2 M).filter Nat.Prime

def murActiveZeroStages (M : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec (2 * M))).filter Nat.Prime

noncomputable def murUpperZeroFiber (M q : ℕ) : Finset ℕ :=
  if q ∈ murActiveZeroStages M then
    (murLowerPrimeSources M).filter (fun p =>
      (Topologies.ModularTopologies.qrEncode (2 * M - p) q).2 = 0 ∧ q < 2 * M - p)
  else ∅

noncomputable def murOwnerZeroFiber (M q : ℕ) : Finset ℕ :=
  (murUpperZeroFiber M q).filter (fun p => (2 * M - p).minFac = q)

noncomputable def murZeroFiberBlocked (M : ℕ) : Finset ℕ :=
  (murActiveZeroStages M).biUnion (murUpperZeroFiber M)

noncomputable def murZeroFiberSurvivors (M : ℕ) : Finset ℕ :=
  murLowerPrimeSources M \ murZeroFiberBlocked M

theorem lowerPrimeToRadius_bijOn {M : ℕ} (hM : 6 ≤ M) :
    Set.BijOn (lowerPrimeToRadius M)
      (↑(bertrandCoprimeLowerPrimes M))
      (↑((bertrandCoprimeLowerPrimes M).image (lowerPrimeToRadius M))) := by
  have _ := hM
  rw [Finset.coe_image]
  refine Set.InjOn.bijOn_image fun p₁ hp₁ p₂ hp₂ heq => ?_
  have h1 : p₁ ≤ M - 1 :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).1).1).2
  have h2 : p₂ ≤ M - 1 :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).1).1).2
  unfold lowerPrimeToRadius at heq
  have hs1 := Nat.sub_add_cancel (h1.trans (Nat.sub_le M 1))
  have hs2 := Nat.sub_add_cancel (h2.trans (Nat.sub_le M 1))
  linarith

private theorem covering_starts_card_eq_weight {n ℓ j : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) (hjn : j < n) :
    ((Finset.range (n - ℓ + 1)).filter (fun st => j ∈ Finset.Ico st (st + ℓ))).card =
      rowWindowCoverageWeight n ℓ j ∧
    1 ≤ rowWindowCoverageWeight n ℓ j ∧
    rowWindowCoverageWeight n ℓ j ≤ ℓ := by
  unfold rowWindowCoverageWeight
  rw [ite_eq_left ⟨hjn, hℓ1, hℓn⟩]
  set lo := j + 1 - ℓ
  set hi := Topologies.Domains.NaturalNumbers.natMin j (n - ℓ)
  have hhi_le_j : hi ≤ j := Topologies.Domains.NaturalNumbers.natMin_le_left j (n - ℓ)
  have hhi_le_nl : hi ≤ n - ℓ := Topologies.Domains.NaturalNumbers.natMin_le_right j (n - ℓ)
  have hlo_le_j : lo ≤ j := Nat.sub_le_of_le_add (by linarith)
  have hlo_le_nl : lo ≤ n - ℓ := by
    dsimp only [lo]
    exact Nat.sub_le_sub_right (Nat.succ_le_of_lt hjn) ℓ
  have hlo_le_hi : lo ≤ hi := by
    dsimp only [hi]
    rw [Topologies.Domains.NaturalNumbers.natMin_eq_min]
    exact le_min hlo_le_j hlo_le_nl
  have him : (Finset.range (n - ℓ + 1)).filter (fun st => j ∈ Finset.Ico st (st + ℓ)) =
      Finset.Icc lo hi := by
    ext st
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Finset.mem_Icc, lo, hi,
      Topologies.Domains.NaturalNumbers.natMin_eq_min, le_min_iff]
    constructor
    · rintro ⟨hst_lt, hst_j, hj_lt⟩
      exact ⟨Nat.sub_le_of_le_add (Nat.succ_le_of_lt hj_lt), hst_j, Nat.le_of_lt_succ hst_lt⟩
    · rintro ⟨hlo_st, hst_j, hst_nl⟩
      refine ⟨Nat.lt_succ_of_le hst_nl, hst_j, ?_⟩
      rcases le_or_gt ℓ (j + 1) with hle_j1 | hgt_j1
      · have hs := Nat.sub_add_cancel hle_j1
        linarith
      · linarith
  rw [him, Nat.card_Icc]
  refine ⟨rfl, Nat.sub_pos_of_lt (Nat.lt_succ_of_le hlo_le_hi), ?_⟩
  rcases le_or_gt ℓ (j + 1) with hle_j1 | hgt_j1
  · have hs := Nat.sub_add_cancel hle_j1
    have hhi1 : hi + 1 ≤ j + 1 := Nat.add_le_add_right hhi_le_j 1
    exact (Nat.sub_le_sub_right hhi1 lo).trans (le_of_eq (Nat.eq_sub_of_add_eq' hs).symm)
  · have hlo0 : lo = 0 := Nat.sub_eq_zero_of_le hgt_j1.le
    rw [hlo0, Nat.sub_zero]
    linarith

private theorem rowWeighted_double_count {n ℓ : ℕ} (f : ℕ → ℕ)
    (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) :
    (∑ st ∈ Finset.range (n - ℓ + 1), ∑ j ∈ Finset.Ico st (st + ℓ), f j) =
      ∑ j ∈ Finset.range n, rowWindowCoverageWeight n ℓ j * f j := by
  have hlhs : (∑ st ∈ Finset.range (n - ℓ + 1), ∑ j ∈ Finset.Ico st (st + ℓ), f j) =
      ∑ st ∈ Finset.range (n - ℓ + 1), ∑ j ∈ Finset.range n,
        (if j ∈ Finset.Ico st (st + ℓ) then f j else 0) := by
    refine Finset.sum_congr rfl fun st hst => ?_
    have hst_le : st ≤ n - ℓ := Nat.le_of_lt_succ (Finset.mem_range.mp hst)
    have hsub : Finset.Ico st (st + ℓ) ⊆ Finset.range n := fun j hj => by
      have hj_lt := (Finset.mem_Ico.mp hj).2
      have hnl := Nat.sub_add_cancel hℓn
      exact Finset.mem_range.mpr (by linarith)
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j < n := Finset.mem_range.mp hj
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
    (covering_starts_card_eq_weight hℓ1 hℓn hjn).1]

private theorem offsetCoverageMinFour_eq_rowWeight {M L R : ℕ}
    (hM2 : 2 ≤ M) (hL1 : 1 ≤ L) (hLM : L ≤ M - 1) (hR : R < M - 1) :
    offsetCoverageMinFour M L R = rowWindowCoverageWeight (M - 1) L R := by
  have _ := hM2
  unfold offsetCoverageMinFour rowWindowCoverageWeight
  rw [ite_eq_left ⟨hR, hL1, hLM⟩]
  simp only [Topologies.Domains.NaturalNumbers.natMin_eq_min]
  have hM1_sub : M - 1 + 1 = M := Nat.sub_add_cancel (by linarith)
  have hR_le_M2 : R + 1 ≤ M - 1 := Nat.succ_le_of_lt hR
  have hMR1_eq : M - R - 1 = (M - 1) - R := by
    rw [Nat.sub_right_comm M R 1]
  rw [hMR1_eq]
  have hML_eq : M - L = (M - 1) - L + 1 := by
    have hs := Nat.sub_add_cancel hLM
    exact Nat.sub_eq_of_eq_add (by linarith)
  rcases le_or_gt (R + 1) L with hRL | hLR
  · have hsub0 : R + 1 - L = 0 := Nat.sub_eq_zero_of_le hRL
    rw [hsub0, Nat.sub_zero]
    have hmin_add : min R (M - 1 - L) + 1 = min (R + 1) (M - 1 - L + 1) :=
      (Nat.add_min_add_right R (M - 1 - L) 1).symm
    rw [hmin_add, ← hML_eq]
    have h1 : min L (M - L) ≥ min (R + 1) (M - L) := min_le_min_right (M - L) hRL
    have h2 : M - L ≤ (M - 1) - R := by
      rw [hML_eq]
      have hs1 := Nat.sub_add_cancel hLM
      have hs2 := Nat.sub_add_cancel (by linarith : R ≤ M - 1)
      linarith
    have h3 : min (R + 1) (M - L) ≤ min (M - 1 - R) (R + 1) :=
      le_min ((min_le_right _ _).trans h2) (min_le_left _ _)
    apply le_antisymm _ (le_min h1 h3)
    rcases le_total (R + 1) (M - L) with hc | hc
    · rw [min_eq_left hc]; exact min_le_of_right_le (min_le_right _ _)
    · rw [min_eq_right hc]; exact min_le_of_left_le (min_le_right _ _)
  · have hLR_le : L ≤ R := Nat.le_of_lt_succ hLR
    have hRL_sub : (R + 1 - L) + L = R + 1 := Nat.sub_add_cancel hLR.le
    rcases le_or_gt R (M - 1 - L) with hR_mid | hR_hi
    · rw [min_eq_left hR_mid]
      have hres_L : R + 1 - (R + 1 - L) = L := (Nat.eq_sub_of_add_eq' hRL_sub).symm
      rw [hres_L]
      have hL_le_ML : L ≤ M - L := by
        have hs := Nat.sub_add_cancel hLM
        linarith
      have hL_le_MR : L ≤ M - 1 - R := by
        have hs1 := Nat.sub_add_cancel hLM
        have hs2 := Nat.sub_add_cancel (by linarith : R ≤ M - 1)
        linarith
      rw [min_eq_left hL_le_ML, min_eq_left (le_min hL_le_MR hLR.le)]
    · rw [min_eq_right hR_hi.le]
      have hs1 := Nat.sub_add_cancel hLM
      have hs2 := Nat.sub_add_cancel (by linarith : R ≤ M - 1)
      have hres_MR : (M - 1 - L + 1) - (R + 1 - L) = M - 1 - R :=
        Nat.sub_eq_of_eq_add (by linarith)
      rw [hres_MR]
      have hMR_lt_L : M - 1 - R < L := by linarith
      have hMR_le_ML : M - 1 - R ≤ M - L := by linarith
      have hMR_le_R1 : M - 1 - R ≤ R + 1 := by linarith
      rw [min_eq_left hMR_le_R1, min_eq_right (le_min hMR_lt_L.le hMR_le_ML)]

theorem sliding_boundary_exchange_and_weighted_coverage
    {M n ℓ L a : ℕ} (f : ℕ → ℕ)
    (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) (hM2 : 2 ≤ M) (hL1 : 1 ≤ L) (hLM : L ≤ M - 1) :
    (∑ j ∈ Finset.Ico (a + 1) (a + 1 + ℓ), f j) + f a =
      (∑ j ∈ Finset.Ico a (a + ℓ), f j) + f (a + ℓ) ∧
    (∀ j < n, 1 ≤ rowWindowCoverageWeight n ℓ j ∧ rowWindowCoverageWeight n ℓ j ≤ ℓ) ∧
    (∑ j ∈ Finset.range n, rowWindowCoverageWeight n ℓ j) = ℓ * (n - ℓ + 1) ∧
    (∑ R ∈ Finset.range (M - 1), offsetCoverageMinFour M L R) = L * (M - L) ∧
    (∑ st ∈ Finset.range (n - ℓ + 1), ∑ j ∈ Finset.Ico st (st + ℓ), f j) =
      (∑ j ∈ Finset.range n, rowWindowCoverageWeight n ℓ j * f j) ∧
    ((0 < ∑ j ∈ Finset.range n, f j) ↔
      (∃ st ∈ Finset.range (n - ℓ + 1), 0 < ∑ j ∈ Finset.Ico st (st + ℓ), f j)) := by
  -- 1. Boundary exchange:
  have hexch : (∑ j ∈ Finset.Ico (a + 1) (a + 1 + ℓ), f j) + f a =
      (∑ j ∈ Finset.Ico a (a + ℓ), f j) + f (a + ℓ) := by
    have h1 : Finset.Ico a (a + 1 + ℓ) = Finset.Ico a (a + 1) ∪ Finset.Ico (a + 1) (a + 1 + ℓ) :=
      (Finset.Ico_union_Ico_eq_Ico (Nat.le_succ a) (by linarith)).symm
    have h2 : Finset.Ico a (a + 1 + ℓ) = Finset.Ico a (a + ℓ) ∪ Finset.Ico (a + ℓ) (a + 1 + ℓ) :=
      (Finset.Ico_union_Ico_eq_Ico (by linarith) (by linarith)).symm
    have hd1 := Finset.Ico_disjoint_Ico_consecutive a (a + 1) (a + 1 + ℓ)
    have hd2 := Finset.Ico_disjoint_Ico_consecutive a (a + ℓ) (a + 1 + ℓ)
    have hs1 : Finset.Ico a (a + 1) = {a} := Nat.Ico_succ_singleton a
    have hs2 : Finset.Ico (a + ℓ) (a + 1 + ℓ) = {a + ℓ} := by
      rw [show a + 1 + ℓ = a + ℓ + 1 by ring]; exact Nat.Ico_succ_singleton (a + ℓ)
    have heq_both : (∑ j ∈ Finset.Ico a (a + 1 + ℓ), f j) = f a + ∑ j ∈ Finset.Ico (a + 1) (a + 1 + ℓ), f j := by
      rw [h1, Finset.sum_union hd1, hs1, Finset.sum_singleton]
    have heq_both2 : (∑ j ∈ Finset.Ico a (a + 1 + ℓ), f j) = (∑ j ∈ Finset.Ico a (a + ℓ), f j) + f (a + ℓ) := by
      rw [h2, Finset.sum_union hd2, hs2, Finset.sum_singleton]
    linarith
  -- 2. Bounds:
  have hbnds : ∀ j < n, 1 ≤ rowWindowCoverageWeight n ℓ j ∧ rowWindowCoverageWeight n ℓ j ≤ ℓ :=
    fun j hj => (covering_starts_card_eq_weight hℓ1 hℓn hj).2
  -- 5. Weighted double count:
  have hdbl := rowWeighted_double_count f hℓ1 hℓn
  -- 3. Total mass for rowWindowCoverageWeight (specialize f := 1):
  have hmass_row : (∑ j ∈ Finset.range n, rowWindowCoverageWeight n ℓ j) = ℓ * (n - ℓ + 1) := by
    have h1 := rowWeighted_double_count (fun _ => 1) hℓ1 hℓn
    simp only [mul_one, Finset.sum_const, Nat.card_Ico, Finset.card_range,
      add_tsub_cancel_left, smul_eq_mul] at h1
    rw [← h1, mul_comm]
  -- 4. Total mass for offsetCoverageMinFour:
  have hmass_off : (∑ R ∈ Finset.range (M - 1), offsetCoverageMinFour M L R) = L * (M - L) := by
    have hcongr : (∑ R ∈ Finset.range (M - 1), offsetCoverageMinFour M L R) =
        ∑ R ∈ Finset.range (M - 1), rowWindowCoverageWeight (M - 1) L R :=
      Finset.sum_congr rfl fun R hR =>
        offsetCoverageMinFour_eq_rowWeight hM2 hL1 hLM (Finset.mem_range.mp hR)
    have h1 := rowWeighted_double_count (n := M - 1) (ℓ := L) (fun _ => 1) hL1 hLM
    simp only [mul_one, Finset.sum_const, Nat.card_Ico, Finset.card_range,
      add_tsub_cancel_left, smul_eq_mul] at h1
    have hsub : M - 1 - L + 1 = M - L := by
      have hs := Nat.sub_add_cancel hLM
      have hsM := Nat.sub_add_cancel (by linarith : 1 ≤ M)
      apply Nat.eq_sub_of_add_eq
      linarith
    rw [hcongr, ← h1, hsub, mul_comm]
  -- 6. Positivity equivalence:
  have hpos_eq : (0 < ∑ j ∈ Finset.range n, f j) ↔
      (∃ st ∈ Finset.range (n - ℓ + 1), 0 < ∑ j ∈ Finset.Ico st (st + ℓ), f j) := by
    constructor
    · intro hpos
      have hpos_w : 0 < ∑ j ∈ Finset.range n, rowWindowCoverageWeight n ℓ j * f j := by
        refine lt_of_lt_of_le hpos (Finset.sum_le_sum fun j hj => ?_)
        have h1 := (hbnds j (Finset.mem_range.mp hj)).1
        calc f j = 1 * f j := (one_mul _).symm
          _ ≤ rowWindowCoverageWeight n ℓ j * f j := Nat.mul_le_mul_right (f j) h1
      rw [← hdbl] at hpos_w
      by_contra hnone
      push Not at hnone
      have hz : (∑ st ∈ Finset.range (n - ℓ + 1), ∑ j ∈ Finset.Ico st (st + ℓ), f j) = 0 :=
        Finset.sum_eq_zero fun st hst => Nat.eq_zero_of_le_zero (hnone st hst)
      linarith
    · rintro ⟨st, hst, hpos_st⟩
      have hle_sum : ∑ j ∈ Finset.Ico st (st + ℓ), f j ≤
          ∑ st' ∈ Finset.range (n - ℓ + 1), ∑ j ∈ Finset.Ico st' (st' + ℓ), f j :=
        Finset.single_le_sum (f := fun st' => ∑ j ∈ Finset.Ico st' (st' + ℓ), f j)
          (fun _ _ => Nat.zero_le _) hst
      have hpos_w : 0 < ∑ j ∈ Finset.range n, rowWindowCoverageWeight n ℓ j * f j := by
        rw [← hdbl]; exact lt_of_lt_of_le hpos_st hle_sum
      by_contra hz
      have h0 : ∑ j ∈ Finset.range n, f j = 0 := Nat.eq_zero_of_not_pos hz
      rw [Finset.sum_eq_zero_iff] at h0
      have hw0 : ∑ j ∈ Finset.range n, rowWindowCoverageWeight n ℓ j * f j = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [h0 j hj, mul_zero]
      linarith
  exact ⟨hexch, hbnds, hmass_row, hmass_off, hdbl, hpos_eq⟩

theorem zeroFiber_anchorQR_and_reciprocal_quotient_laws
    {M A k t q p E : ℕ} (hM : 2 ≤ M) (hq_pos : 0 < q) (hpq : p + q = E) :
    (Topologies.ModularTopologies.qrEncode (murAnchorPoint A k t) q).2 = murAnchorPhase A k t q ∧
    (q ∣ A → Topologies.ModularTopologies.qrEncode (murAnchorPoint A k t) q =
      (k * (A / q) + t / q, t % q)) ∧
    murZeroFiberSurvivors M =
      (murLowerPrimeSources M).filter (fun s => Nat.Prime (2 * M - s)) ∧
    (∀ q₁ q₂ : ℕ, q₁ ≠ q₂ → Disjoint (murOwnerZeroFiber M q₁) (murOwnerZeroFiber M q₂)) ∧
    murZeroFiberBlocked M = (murActiveZeroStages M).biUnion (murOwnerZeroFiber M) ∧
    (murLowerPrimeSources M).card =
      (murZeroFiberSurvivors M).card +
        ∑ q_st ∈ murActiveZeroStages M, (murOwnerZeroFiber M q_st).card ∧
    ((murZeroFiberSurvivors M).Nonempty ↔ murZeroFiberBlocked M ≠ murLowerPrimeSources M) ∧
    (p < q → Topologies.ModularTopologies.qrEncode E q = (1, p)) ∧
    (p = q → 0 < p → Topologies.ModularTopologies.qrEncode E q = (2, 0)) := by
  -- 1a. Anchor phase:
  have hphase : (Topologies.ModularTopologies.qrEncode (murAnchorPoint A k t) q).2 =
      murAnchorPhase A k t q := by
    unfold murAnchorPoint murAnchorPhase Topologies.ModularTopologies.qrDecode Topologies.ModularTopologies.qrEncode
    dsimp only
    calc (k * A + t) % q = ((k * A) % q + t % q) % q := Nat.add_mod _ _ _
      _ = (((k % q) * (A % q)) % q + t % q) % q := by rw [Nat.mul_mod]
      _ = ((k * (A % q)) % q + t % q) % q := by
          conv_rhs => rw [Nat.mul_mod k (A % q), Nat.mod_mod]
      _ = (k * (A % q) + t) % q := (Nat.add_mod _ _ _).symm
  -- 1b. Exact rebase when q ∣ A:
  have hdivA : q ∣ A → Topologies.ModularTopologies.qrEncode (murAnchorPoint A k t) q =
      (k * (A / q) + t / q, t % q) := by
    intro hqA
    unfold murAnchorPoint Topologies.ModularTopologies.qrDecode Topologies.ModularTopologies.qrEncode
    dsimp only
    have hA_eq : A = (A / q) * q := (Nat.div_mul_cancel hqA).symm
    have hrew : k * A + t = t + (k * (A / q)) * q :=
      (congrArg (fun x => k * x + t) hA_eq).trans (by ring)
    rw [hrew, Nat.add_mul_div_right _ _ hq_pos, Nat.add_mul_mod_self_right]
    exact Prod.ext (add_comm _ _) rfl
  -- 2a. Zero-fiber survivors characterization (for all M ≥ 2, including M = 2!):
  have hsurv_eq : murZeroFiberSurvivors M =
      (murLowerPrimeSources M).filter (fun s => Nat.Prime (2 * M - s)) := by
    ext s
    simp only [murZeroFiberSurvivors, murZeroFiberBlocked, Finset.mem_sdiff, Finset.mem_biUnion,
      Finset.mem_filter]
    constructor
    · rintro ⟨hs_low, hnot_blk⟩
      refine ⟨hs_low, ?_⟩
      push Not at hnot_blk
      obtain ⟨hs_icc, _⟩ := Finset.mem_filter.mp hs_low
      obtain ⟨hs2, hsM⟩ := Finset.mem_Icc.mp hs_icc
      have h2Ms_2 : 2 ≤ 2 * M - s := Nat.le_sub_of_add_le (by linarith)
      by_contra hnp
      set d := (2 * M - s).minFac
      have hd_pr : Nat.Prime d := Nat.minFac_prime (by linarith)
      obtain ⟨_, hd_sq⟩ := Topologies.GeometricTopologies.composite_minFac_le_isqrtExec h2Ms_2 hnp
      have hd_le : d ≤ Topologies.Domains.NaturalNumbers.isqrtExec (2 * M) := by
        apply hd_sq.trans
        rw [Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt,
          Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt]
        exact Nat.sqrt_le_sqrt (Nat.sub_le _ _)
      have hd_act : d ∈ murActiveZeroStages M :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pr.two_le, hd_le⟩, hd_pr⟩
      have hd_lt : d < 2 * M - s :=
        lt_of_le_of_ne (Nat.minFac_le (by linarith)) fun heq => hnp (heq ▸ hd_pr)
      have hin_up : s ∈ murUpperZeroFiber M d := by
        unfold murUpperZeroFiber
        rw [ite_eq_left hd_act]
        exact Finset.mem_filter.mpr ⟨hs_low, Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd _), hd_lt⟩
      exact hnot_blk d hd_act hin_up
    · rintro ⟨hs_low, hp_2Ms⟩
      refine ⟨hs_low, ?_⟩
      rintro ⟨q_st, hq_act, hs_up⟩
      unfold murUpperZeroFiber at hs_up
      rw [ite_eq_left hq_act] at hs_up
      obtain ⟨_, hmod, hlt⟩ := Finset.mem_filter.mp hs_up
      have hq_pr : Nat.Prime q_st := (Finset.mem_filter.mp hq_act).2
      rcases hp_2Ms.eq_one_or_self_of_dvd q_st (Nat.dvd_of_mod_eq_zero hmod) with rfl | hself <;>
        linarith [hq_pr.two_le]
  -- 2b. Owner fibers pairwise disjoint:
  have hown_disj : ∀ q₁ q₂ : ℕ, q₁ ≠ q₂ → Disjoint (murOwnerZeroFiber M q₁) (murOwnerZeroFiber M q₂) := by
    intro q₁ q₂ hne
    exact Finset.disjoint_left.mpr fun s h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  -- 2c. Blocked = biUnion of owner fibers:
  have hblk_own : murZeroFiberBlocked M = (murActiveZeroStages M).biUnion (murOwnerZeroFiber M) := by
    ext s
    simp only [murZeroFiberBlocked, Finset.mem_biUnion]
    constructor
    · rintro ⟨q_st, hq_act, hs_up⟩
      unfold murUpperZeroFiber at hs_up
      rw [ite_eq_left hq_act] at hs_up
      obtain ⟨hs_low, hmod, hlt⟩ := Finset.mem_filter.mp hs_up
      have hq_pr : Nat.Prime q_st := (Finset.mem_filter.mp hq_act).2
      have h2Ms_2 : 2 ≤ 2 * M - s := by linarith [hq_pr.two_le]
      have hnp : ¬ Nat.Prime (2 * M - s) := fun hp_c => by
        rcases hp_c.eq_one_or_self_of_dvd q_st (Nat.dvd_of_mod_eq_zero hmod) with rfl | hself <;>
          linarith [hq_pr.two_le]
      set d := (2 * M - s).minFac
      have hd_pr : Nat.Prime d := Nat.minFac_prime (by linarith)
      obtain ⟨_, hd_sq⟩ := Topologies.GeometricTopologies.composite_minFac_le_isqrtExec h2Ms_2 hnp
      have hd_le : d ≤ Topologies.Domains.NaturalNumbers.isqrtExec (2 * M) := by
        apply hd_sq.trans
        rw [Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt,
          Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt]
        exact Nat.sqrt_le_sqrt (Nat.sub_le _ _)
      have hd_act : d ∈ murActiveZeroStages M :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pr.two_le, hd_le⟩, hd_pr⟩
      have hd_lt : d < 2 * M - s := lt_of_le_of_ne (Nat.minFac_le (by linarith)) fun heq => hnp (heq ▸ hd_pr)
      refine ⟨d, hd_act, Finset.mem_filter.mpr ⟨?_, rfl⟩⟩
      unfold murUpperZeroFiber; rw [ite_eq_left hd_act]
      exact Finset.mem_filter.mpr ⟨hs_low, Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd _), hd_lt⟩
    · rintro ⟨q_st, hq_act, hs_own⟩
      exact ⟨q_st, hq_act, (Finset.mem_filter.mp hs_own).1⟩
  -- 2d & 2e. Conservation & Nonempty iff:
  have hblk_sub : murZeroFiberBlocked M ⊆ murLowerPrimeSources M := by
    intro s hs
    obtain ⟨q_st, hq_act, hs_up⟩ := Finset.mem_biUnion.mp hs
    unfold murUpperZeroFiber at hs_up
    rw [ite_eq_left hq_act] at hs_up
    exact (Finset.mem_filter.mp hs_up).1
  have hcard_cons : (murLowerPrimeSources M).card =
      (murZeroFiberSurvivors M).card +
        ∑ q_st ∈ murActiveZeroStages M, (murOwnerZeroFiber M q_st).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hblk_sub
    have h2 : (murZeroFiberBlocked M).card =
        ∑ q_st ∈ murActiveZeroStages M, (murOwnerZeroFiber M q_st).card := by
      rw [hblk_own]
      exact Finset.card_biUnion fun q₁ _ q₂ _ hne => hown_disj q₁ q₂ hne
    unfold murZeroFiberSurvivors
    linarith
  have hne_iff : (murZeroFiberSurvivors M).Nonempty ↔ murZeroFiberBlocked M ≠ murLowerPrimeSources M := by
    unfold murZeroFiberSurvivors
    rw [Finset.sdiff_nonempty]
    exact ⟨fun hnot heq => hnot (heq ▸ Finset.Subset.rfl),
      fun hne hsub => hne (Finset.Subset.antisymm hblk_sub hsub)⟩
  -- 3. Reciprocal QRCoordinate lock:
  have hrec_lt : p < q → Topologies.ModularTopologies.qrEncode E q = (1, p) := by
    intro hp_lt
    unfold Topologies.ModularTopologies.qrEncode
    have hrew : E = p + 1 * q := by rw [← hpq]; ring
    rw [hrew, Nat.add_mul_div_right _ _ hq_pos, Nat.div_eq_zero_iff.mpr (Or.inr hp_lt), zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp_lt]
  have hrec_eq : p = q → 0 < p → Topologies.ModularTopologies.qrEncode E q = (2, 0) := by
    intro hp_eq _
    unfold Topologies.ModularTopologies.qrEncode
    have hrew : E = 0 + 2 * q := by rw [← hpq, hp_eq]; ring
    rw [hrew, Nat.add_mul_div_right _ _ hq_pos, Nat.zero_div, zero_add,
      Nat.add_mul_mod_self_right, Nat.zero_mod]
  exact ⟨hphase, hdivA, hsurv_eq, hown_disj, hblk_own, hcard_cons, hne_iff, hrec_lt, hrec_eq⟩

theorem windowPairProperSupport_eq_pairProperSupport (M R : ℕ) (J : Finset ℕ) :
    MURminWindowRules.windowPairProperSupport M R J =
      LimitsAndBounds.PseudoLPFownershipRules.pairProperSupport M R J := rfl

theorem canonicalRow_and_integerSliding_window_laws {M a ℓ L : ℕ} (hM : 3 ≤ M) :
    (a + ℓ ≤ (M - 1) / 2 →
      canonicalRowRadiusWindow M a ℓ ⊆ LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M ∧
      (canonicalRowRadiusWindow M a ℓ).card = ℓ) ∧
    integerSlidingRadiusWindow M a L ⊆ LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M := by
  refine ⟨fun haℓ => ⟨?_, ?_⟩, Finset.filter_subset _ _⟩
  · intro R hR
    obtain ⟨j, hj_ico, rfl⟩ := Finset.mem_image.mp hR
    have hj_lt : j < (M - 1) / 2 := (Finset.mem_Ico.mp hj_ico).2.trans_le haℓ
    have h2j : 2 * (j + 1) ≤ M - 1 :=
      (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hj_lt)).trans (Nat.mul_div_le (M - 1) 2)
    have hM1 : M - 1 + 1 = M := Nat.sub_add_cancel (by linarith)
    have hsrc_le : 3 + 2 * j ≤ M := by linarith
    unfold canonicalRadiusFromSourceRow LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset
    have hMR_eq : M - (M - (3 + 2 * j)) = 3 + 2 * j :=
      Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel hsrc_le])
    have hR_lt : M - (3 + 2 * j) < M - 2 := by
      have hM2 : M - 2 + 2 = M := Nat.sub_add_cancel (by linarith)
      have := Nat.sub_add_cancel hsrc_le; linarith
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hR_lt, ?_⟩
    rw [hMR_eq, Nat.add_mul_mod_self_left]
  · unfold canonicalRowRadiusWindow
    have hinj : Set.InjOn (canonicalRadiusFromSourceRow M) (↑(Finset.Ico a (a + ℓ)) : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      unfold canonicalRadiusFromSourceRow at heq
      have h1_lt : j₁ < (M - 1) / 2 := (Finset.mem_Ico.mp hj₁).2.trans_le haℓ
      have h2_lt : j₂ < (M - 1) / 2 := (Finset.mem_Ico.mp hj₂).2.trans_le haℓ
      have hM1 : M - 1 + 1 = M := Nat.sub_add_cancel (by linarith)
      have h1_le : 3 + 2 * j₁ ≤ M := by
        have := (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt h1_lt)).trans (Nat.mul_div_le (M - 1) 2); linarith
      have h2_le : 3 + 2 * j₂ ≤ M := by
        have := (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt h2_lt)).trans (Nat.mul_div_le (M - 1) 2); linarith
      linarith [Nat.sub_add_cancel h1_le, Nat.sub_add_cancel h2_le]
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico, Nat.add_sub_cancel_left]

end

end ExactFlickerTheorem.Operations.MUR.MURmaxWindowRules
