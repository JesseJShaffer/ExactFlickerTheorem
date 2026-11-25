module

public import FTDM_Orthogonal_WaveModulator.CosetTensorBridge
public import FlickerWaveform.Evolution.LucasLimiters
public import FlickerWaveform.Evolution.PseudoLucasLimiters

set_option autoImplicit false

namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor

@[expose] public section

/-- Pointwise LPF time-division strike indicator over `ℤ`: `1` iff `X ≥ 2 ∧ X.minFac = q`, else `0`. -/
def chiLPF (X q : ℕ) : ℤ :=
  if 2 ≤ X ∧ X.minFac = q then 1 else 0

/-- 2D bilateral TDM time-slot record pairing forward `(Qf, rf)` and reflected `(Qref, rref)` at `N - X` (`Step229.burauDepthTimeSlot`, `PREF-1` quotient retention). -/
structure TDMTimeSlot where
  q : ℕ
  X : ℕ
  N : ℕ
  Qf : ℕ
  rf : ℕ
  Qref : ℕ
  rref : ℕ
  h_forward : q * Qf + rf = X
  h_rf_lt : rf < q
  h_reflected : q * Qref + rref = N - X
  h_rref_lt : rref < q

def mkBurauDepthTimeSlot (m M n : ℕ) (hm : 0 < m) : TDMTimeSlot :=
  { q := m, X := n, N := 2 * M
    Qf := n / m, rf := n % m
    Qref := (2 * M - n) / m, rref := (2 * M - n) % m
    h_forward := Nat.div_add_mod n m
    h_rf_lt := Nat.mod_lt n hm
    h_reflected := Nat.div_add_mod (2 * M - n) m
    h_rref_lt := Nat.mod_lt (2 * M - n) hm }

/-- Directed physical-step gap polynomial `∑_{(i,j) ∈ directedGapPairs S T} weight(i) * y^{step * (j - i)}` (`Step232`). -/
noncomputable def directedGapPolynomial (source destination : Finset ℕ)
    (step : ℕ) (weight : ℕ → ℚ) : Polynomial ℚ :=
  ∑ ij ∈ BurauPseudoGapRepresentation.directedGapPairs source destination,
    Polynomial.monomial (step * (ij.2 - ij.1)) (weight ij.1)

theorem tdm_lpf_zero_crosstalk (X p q : ℕ) (hne : p ≠ q) :
    chiLPF X p * chiLPF X q = 0 := by
  unfold chiLPF
  by_cases hp : 2 ≤ X ∧ X.minFac = p
  · simp [hp, hne]
  · simp [hp]

theorem tdm_lpf_sum_eq_one_of_ge_two {X : ℕ} (hX : 2 ≤ X) :
    ∑ q ∈ (Finset.Icc 2 X).filter Nat.Prime, chiLPF X q = 1 := by
  have hm_pr : Nat.Prime X.minFac := Nat.minFac_prime (by linarith)
  have hm_mem : X.minFac ∈ (Finset.Icc 2 X).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pr.two_le, Nat.minFac_le (by linarith)⟩, hm_pr⟩
  rw [Finset.sum_eq_single_of_mem X.minFac hm_mem]
  · simp [chiLPF, hX]
  · intro q _ hne
    unfold chiLPF
    exact ite_eq_right_iff.mpr fun h => absurd h.2.symm hne

theorem tdm_lpf_composite_sum_le_isqrtExec {X : ℕ} (hX : 2 ≤ X) (hnp : ¬ Nat.Prime X) :
    ∑ q ∈ (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec X)).filter Nat.Prime,
      chiLPF X q = 1 := by
  have hm_pr : Nat.Prime X.minFac := Nat.minFac_prime (by linarith)
  obtain ⟨_, hm_le⟩ := Topologies.GeometricTopologies.composite_minFac_le_isqrtExec hX hnp
  have hm_mem : X.minFac ∈ (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec X)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pr.two_le, hm_le⟩, hm_pr⟩
  rw [Finset.sum_eq_single_of_mem X.minFac hm_mem]
  · simp [chiLPF, hX]
  · intro q _ hne
    unfold chiLPF
    exact ite_eq_right_iff.mpr fun h => absurd h.2.symm hne

private theorem mem_directedGapPairs_iff {source destination : Finset ℕ} {i j : ℕ} :
    (i, j) ∈ BurauPseudoGapRepresentation.directedGapPairs source destination ↔
      i ∈ source ∧ j ∈ destination ∧ i < j ∧ ∀ k ∈ destination, i < k → j ≤ k := by
  simp only [BurauPseudoGapRepresentation.directedGapPairs, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨hi, hj⟩, hij, hClear⟩
    exact ⟨hi, hj, hij, fun k hk hik => le_of_not_gt fun hkj =>
      (Finset.disjoint_left.mp hClear) (Finset.mem_Ioo.mpr ⟨hik, hkj⟩) hk⟩
  · rintro ⟨hi, hj, hij, hFirst⟩
    refine ⟨⟨hi, hj⟩, hij, Finset.disjoint_left.mpr ?_⟩
    intro k hk hkG
    exact (not_lt_of_ge (hFirst k hkG (Finset.mem_Ioo.mp hk).1)) (Finset.mem_Ioo.mp hk).2

private theorem directedGapPairs_insert_min (G : Finset ℕ) (x y : ℕ)
    (hy : y ∈ G) (hx : ∀ z ∈ G, x < z) (hMin : ∀ z ∈ G, y ≤ z) :
    BurauPseudoGapRepresentation.directedGapPairs (insert x G) (insert x G) =
      insert (x, y) (BurauPseudoGapRepresentation.directedGapPairs G G) := by
  ext ⟨i, j⟩
  simp only [Finset.mem_insert]
  constructor
  · intro h
    obtain ⟨hi, hj, hij, hFirst⟩ := mem_directedGapPairs_iff.mp h
    rcases Finset.mem_insert.mp hi with rfl | hiG
    · have hyj : j ≤ y := hFirst y (Finset.mem_insert_of_mem hy) (hx y hy)
      have hjG : j ∈ G := (Finset.mem_insert.mp hj).resolve_left (by linarith)
      have hjy : y ≤ j := hMin j hjG
      exact Or.inl (Prod.ext rfl (le_antisymm hyj hjy))
    · have hjG : j ∈ G := (Finset.mem_insert.mp hj).resolve_left (by linarith [hx i hiG])
      exact Or.inr (mem_directedGapPairs_iff.mpr
        ⟨hiG, hjG, hij, fun k hk hik => hFirst k (Finset.mem_insert_of_mem hk) hik⟩)
  · rintro (h | h)
    · obtain ⟨hix, hjy⟩ := Prod.mk.inj h
      subst i; subst j
      refine mem_directedGapPairs_iff.mpr
        ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hy, hx y hy, ?_⟩
      intro k hk hxk
      rcases Finset.mem_insert.mp hk with rfl | hkG
      · linarith
      · exact hMin k hkG
    · obtain ⟨hi, hj, hij, hFirst⟩ := mem_directedGapPairs_iff.mp h
      refine mem_directedGapPairs_iff.mpr
        ⟨Finset.mem_insert_of_mem hi, Finset.mem_insert_of_mem hj, hij, ?_⟩
      intro k hk hik
      rcases Finset.mem_insert.mp hk with rfl | hkG
      · linarith [hx i hi]
      · exact hFirst k hkG hik

private noncomputable def indexWeightedGapPoly (step : ℕ) (weight : ℕ → ℚ) :
    List ℕ → Polynomial ℚ
  | [] => 0
  | [_] => 0
  | x :: y :: xs =>
    Polynomial.monomial (step * (y - x)) (weight x) + indexWeightedGapPoly step weight (y :: xs)

private theorem directedGapPolynomial_toFinset (step : ℕ) (weight : ℕ → ℚ) :
    ∀ xs : List ℕ, xs.Pairwise (· < ·) →
      directedGapPolynomial xs.toFinset xs.toFinset step weight =
        indexWeightedGapPoly step weight xs
  | [], _ => by
    simp [directedGapPolynomial, BurauPseudoGapRepresentation.directedGapPairs, indexWeightedGapPoly]
  | [x], _ => by
    have hPairs : BurauPseudoGapRepresentation.directedGapPairs {x} {x} = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro ij hij
      obtain ⟨hi, hj, hLt, _⟩ := mem_directedGapPairs_iff.mp hij
      rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj] at hLt
      exact lt_irrefl _ hLt
    simp [directedGapPolynomial, hPairs, indexWeightedGapPoly]
  | x :: y :: xs, h => by
    obtain ⟨hx, hTail⟩ := List.pairwise_cons.mp h
    have hMin : ∀ z ∈ (y :: xs).toFinset, y ≤ z := by
      intro z hz
      rcases List.mem_cons.mp (List.mem_toFinset.mp hz) with rfl | hzs
      · exact le_rfl
      · exact ((List.pairwise_cons.mp hTail).1 z hzs).le
    have hxG : ∀ z ∈ (y :: xs).toFinset, x < z := fun z hz => hx z (List.mem_toFinset.mp hz)
    have hyG : y ∈ (y :: xs).toFinset := by simp
    have hPairs := directedGapPairs_insert_min (y :: xs).toFinset x y hyG hxG hMin
    have hNot : (x, y) ∉ BurauPseudoGapRepresentation.directedGapPairs (y :: xs).toFinset (y :: xs).toFinset :=
      fun hxy => Nat.lt_irrefl x (hxG x (mem_directedGapPairs_iff.mp hxy).1)
    rw [show (x :: y :: xs).toFinset = insert x (y :: xs).toFinset by simp only [List.toFinset_cons]]
    change (∑ ij ∈ BurauPseudoGapRepresentation.directedGapPairs
        (insert x (y :: xs).toFinset) (insert x (y :: xs).toFinset),
        Polynomial.monomial (step * (ij.2 - ij.1)) (weight ij.1)) = _
    rw [hPairs, Finset.sum_insert hNot]
    change Polynomial.monomial (step * (y - x)) (weight x) +
        directedGapPolynomial (y :: xs).toFinset (y :: xs).toFinset step weight = _
    rw [directedGapPolynomial_toFinset step weight (y :: xs) hTail]
    rfl

private theorem pairwise_lt_of_le_nodup : ∀ xs : List ℕ,
    xs.Pairwise (· ≤ ·) → xs.Nodup → xs.Pairwise (· < ·)
  | [], _, _ => by simp
  | x :: xs, hLe, hN => by
    obtain ⟨hx, hTail⟩ := List.pairwise_cons.mp hLe
    obtain ⟨hNot, hND⟩ := List.nodup_cons.mp hN
    exact List.pairwise_cons.mpr ⟨fun y hy =>
      lt_of_le_of_ne (hx y hy) (fun he => hNot (he ▸ hy)),
      pairwise_lt_of_le_nodup xs hTail hND⟩

private theorem indexWeightedGapPoly_eq_leftWeighted (base step : ℕ) (weight : ℕ → ℚ) :
    ∀ xs : List ℕ, xs.Pairwise (· < ·) →
      indexWeightedGapPoly step (fun i => weight (base + step * i)) xs =
        ExactSpecies.ExactSpecies_canonicalDefinitions.leftWeightedGapPolynomial weight
          (xs.map (fun i => base + step * i))
  | [], _ => by simp [indexWeightedGapPoly, ExactSpecies.ExactSpecies_canonicalDefinitions.leftWeightedGapPolynomial]
  | [_], _ => by simp [indexWeightedGapPoly, ExactSpecies.ExactSpecies_canonicalDefinitions.leftWeightedGapPolynomial]
  | x :: y :: xs, h => by
    have hxy : x < y := (List.pairwise_cons.mp h).1 y (by simp)
    have hTail := (List.pairwise_cons.mp h).2
    have hsub : (base + step * y) - (base + step * x) = step * (y - x) := by
      apply Nat.sub_eq_of_eq_add
      have hmul : step * y = step * (y - x) + step * x := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hxy.le]
      linarith
    simp only [indexWeightedGapPoly, List.map_cons,
      ExactSpecies.ExactSpecies_canonicalDefinitions.leftWeightedGapPolynomial]
    rw [hsub, Polynomial.C_mul_X_pow_eq_monomial,
      indexWeightedGapPoly_eq_leftWeighted base step weight (y :: xs) hTail]
    rfl

private theorem leftWeightedGap_eval_one_add_last (c : ℕ → ℚ) :
    ∀ xs : List ℕ,
      (ExactSpecies.ExactSpecies_canonicalDefinitions.leftWeightedGapPolynomial c xs).eval 1 +
        (xs.getLast?.map c).getD 0 = (xs.map c).sum
  | [] => by simp [ExactSpecies.ExactSpecies_canonicalDefinitions.leftWeightedGapPolynomial]
  | [_] => by simp [ExactSpecies.ExactSpecies_canonicalDefinitions.leftWeightedGapPolynomial]
  | x :: y :: xs => by
    simp only [ExactSpecies.ExactSpecies_canonicalDefinitions.leftWeightedGapPolynomial,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, mul_one, List.getLast?_cons_cons, List.map_cons, List.sum_cons]
    rw [add_assoc, leftWeightedGap_eval_one_add_last c (y :: xs)]
    rfl

/-- `Step232.directedGapPolynomial_eval_one_add_terminal`: Evaluating `directedGapPolynomial` at `y = 1`
    plus the terminal element's weight recovers the total physical weight sum `∑_{i ∈ G} weight(base + step * i)`! -/
theorem directedGapPolynomial_eval_one_add_terminal (G : Finset ℕ) (base step : ℕ) (weight : ℕ → ℚ) :
    (directedGapPolynomial G G step (fun i => weight (base + step * i))).eval 1 +
      Option.getD (Option.map weight
        (List.getLast? ((G.sort (· ≤ ·)).map (fun i => base + step * i)))) 0 =
        ∑ i ∈ G, weight (base + step * i) := by
  have hp : (G.sort (· ≤ ·)).Pairwise (· < ·) :=
    pairwise_lt_of_le_nodup _ (Finset.pairwise_sort G (· ≤ ·)) (Finset.sort_nodup G (· ≤ ·))
  have h1 := directedGapPolynomial_toFinset step (fun i => weight (base + step * i)) (G.sort (· ≤ ·)) hp
  rw [Finset.sort_toFinset] at h1
  rw [h1, indexWeightedGapPoly_eq_leftWeighted base step weight (G.sort (· ≤ ·)) hp,
    leftWeightedGap_eval_one_add_last weight]
  rw [Finset.sum_eq_multiset_sum]
  have h := congrArg (fun s : Multiset ℕ => (s.map (fun i => weight (base + step * i))).sum)
    (Finset.sort_eq G (· ≤ ·))
  simpa only [Multiset.map_coe, Multiset.sum_coe, List.map_map, Function.comp_def] using h

end

end ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor
