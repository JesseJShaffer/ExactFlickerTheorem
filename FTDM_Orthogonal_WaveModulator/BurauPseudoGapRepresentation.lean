module

public import FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
public import ExactSpecies.PseudoExactSpeciesDefinitions

set_option autoImplicit false

namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauPseudoGapRepresentation

@[expose] public section

/-- Triadic harmonic band flag distinguishing linear (`Band1_PA`), square (`Band2_SQA`), and cube (`Band3_CA`) carriers. -/
inductive FDMBandFlag where
  | Band1_PA  : FDMBandFlag
  | Band2_SQA : FDMBandFlag
  | Band3_CA  : FDMBandFlag
  deriving DecidableEq, Repr

/-- Folded pseudo-Burau band sum grouping even-depth square transitions vs. odd-depth cube transitions up to `D`. -/
def pseudoSquareBandSignal (p D : ℕ) (x : ℤ) : ℤ :=
  ∑ b ∈ Finset.range D, BurauGapRepresentation.depthBand p (2 * b + 1) x

/-- **3-Channel Kronecker Burau Action `B_t ⊗ I_3` (`BurauPrefixTensor_v4` §4):**
    Acts simultaneously by direct structural recursion on `(Band1_PA, Band2_SQA, Band3_CA)` 3-channel step vectors `List (R × R × R)`. -/
def burauHead3Channel3 {R : Type*} [CommRing R] (t : R) : List (R × R × R) → List (R × R × R)
  | (a₁, b₁, c₁) :: (a₂, b₂, c₂) :: (a₃, b₃, c₃) :: rest =>
    (a₁ + a₂, b₁ + b₂, c₁ + c₂) :: (-t * a₂, -t * b₂, -t * c₂) ::
      (t * a₂ + a₃, t * b₂ + b₃, t * c₂ + c₃) :: rest
  | ds => ds

def burauAtChannel3 {R : Type*} [CommRing R] (t : R) : ℕ → List (R × R × R) → List (R × R × R)
  | 0, ds => burauHead3Channel3 t ds
  | _ + 1, [] => []
  | k + 1, d :: rest => d :: burauAtChannel3 t k rest

/-- **Complete Physical Gap Event Label (`Step232.PhysicalGapLabel` & `2026-10-27` §9.C):**
    Retains `(indexedRSC5, species14, pseudoRankA, pseudoRankB, lpf, gpf)` at every coordinate so identically-spaced
    prime vs. composite configurations (`(3,5,7,11)` vs. `(91,93,95,99)`) never collide! -/
structure PhysicalGapLabel where
  indexed : ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple
  species14 : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14
  sourceRankA : ℕ
  squareRankB : ℕ
  lpf : ℕ
  gpf : ℕ
  deriving DecidableEq, Repr

def physicalGapLabelOf (n : ℕ) : PhysicalGapLabel :=
  let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
  { indexed := I
    species14 := ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n
    sourceRankA := ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelA I
    squareRankB := ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB I
    lpf := Topologies.Domains.PvenDomains.unitYV4 n
    gpf := FlickerWaveform.ExactFlicker.gpfMaxPrime n }

/-- **Directed First-Target Gap Pairs & Interior-Species Marked Gap Polynomial (`Step232` lines 22–176):** -/
def directedGapPairs (source destination : Finset ℕ) : Finset (ℕ × ℕ) :=
  (source ×ˢ destination).filter (fun ij =>
    ij.1 < ij.2 ∧ Disjoint (Finset.Ioo ij.1 ij.2) destination)

noncomputable def interiorGapDegrees {Species : Type*} [DecidableEq Species]
    (label : ℕ → Species) (base step i j : ℕ) : Option Species →₀ ℕ :=
  Finsupp.single none (step * (j - i)) +
    ∑ k ∈ Finset.Ioo i j, Finsupp.single (some (label (base + step * k))) 1

noncomputable def markedInteriorGapPolynomial {Species : Type*} [DecidableEq Species]
    (G : Finset ℕ) (label : ℕ → Species) (base step : ℕ) : MvPolynomial (Option Species) ℕ :=
  ∑ ij ∈ directedGapPairs G G,
    MvPolynomial.monomial (interiorGapDegrees label base step ij.1 ij.2) 1

/-- Odd-prime interior composite-run generator `Z_I(w) = ∑ w^{(q - p)/2 - 1}` (`Step232.oddCompositeRunPolynomial` & `BurauPrefixTensor_v4` §5). -/
def oddPrimeIndices (lo hi : ℕ) : Finset ℕ :=
  (Finset.Icc lo hi).filter (fun k => Nat.Prime (1 + 2 * k))

noncomputable def oddCompositeRunPolynomial (lo hi : ℕ) : Polynomial ℚ :=
  ∑ ij ∈ directedGapPairs (oddPrimeIndices lo hi) (oddPrimeIndices lo hi),
    (Polynomial.X : Polynomial ℚ) ^ ((Finset.Ioo ij.1 ij.2).card)

private theorem sum_depthPulse_range {p M e : ℕ} (hp : 0 < p) (he : e ≤ M) :
    (∑ n ∈ Finset.range (p ^ M), BurauGapRepresentation.depthPulse p e (n : ℤ)) =
      (p : ℤ) ^ (M - e) := by
  have hPow : p ^ M = p ^ e * p ^ (M - e) := by rw [← pow_add, Nat.add_sub_of_le he]
  have hCarrier : (Finset.range (p ^ M)).filter (fun n => p ^ e ∣ n) =
      (Finset.range (p ^ (M - e))).image (fun q => p ^ e * q) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hLt, q, rfl⟩
      rw [hPow, Nat.mul_lt_mul_left (pow_pos hp e)] at hLt
      exact ⟨q, hLt, rfl⟩
    · rintro ⟨q, hLt, rfl⟩
      rw [hPow, Nat.mul_lt_mul_left (pow_pos hp e)]
      exact ⟨hLt, dvd_mul_right _ _⟩
  calc
    _ = (((Finset.range (p ^ M)).filter (fun n => p ^ e ∣ n)).card : ℤ) := by
      simp only [BurauGapRepresentation.depthPulse, ← Int.natCast_pow, Int.natCast_dvd_natCast,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = _ := by
      rw [hCarrier, Finset.card_image_of_injective _
        (fun _ _ h => Nat.eq_of_mul_eq_mul_left (pow_pos hp e) h), Finset.card_range, Int.natCast_pow]

theorem complete_pseudoSquareBandSignal_zero_mean {p D M : ℕ}
    (hp : 0 < p) (hD : 2 * D ≤ M) :
    (∑ n ∈ Finset.range (p ^ M), pseudoSquareBandSignal p D (n : ℤ)) = 0 := by
  unfold pseudoSquareBandSignal
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b hb
  have hb_lt : b < D := Finset.mem_range.mp hb
  have hk1 : (2 * b + 1) + 1 ≤ M := by linarith
  have hk0 : 2 * b + 1 ≤ M := by linarith
  have hsub : M - (2 * b + 1) = M - ((2 * b + 1) + 1) + 1 := by
    apply Nat.add_right_cancel (m := 2 * b + 1)
    rw [Nat.sub_add_cancel hk0, Nat.add_assoc, Nat.add_comm 1 (2 * b + 1), Nat.sub_add_cancel hk1]
  unfold BurauGapRepresentation.depthBand
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_depthPulse_range hp hk1, sum_depthPulse_range hp hk0, hsub, pow_succ', sub_self]

theorem clipped_depthBand_cross_affine {p : ℕ} (hp : 0 < p) (A t_0 J : ℕ) (u : ℤ)
    {k l : ℕ} (hkl : k < l) :
    (∑ t ∈ Finset.Ico t_0 (t_0 + J),
      BurauGapRepresentation.depthBand p k ((A : ℤ) * (t : ℤ) + u) *
      BurauGapRepresentation.depthBand p l ((A : ℤ) * (t : ℤ) + u)) =
      ((p : ℤ) - 1) *
        ((p : ℤ) * (FlickerWaveform.PrimeFlicker_Definitions.shiftedClockCountNat A (p ^ (l + 1)) t_0 J u : ℤ) -
          (FlickerWaveform.PrimeFlicker_Definitions.shiftedClockCountNat A (p ^ l) t_0 J u : ℤ)) :=
  (BurauGapRepresentation.f11_f12_localized_affine_depthBand_gram hp A t_0 J u hkl).2

theorem burauAtChannel3_projections_eq_burauAt {R : Type*} [CommRing R]
    (t : R) (k : ℕ) (ds : List (R × R × R)) :
    (burauAtChannel3 t k ds).map (·.1) = BurauGapRepresentation.burauAt t k (ds.map (·.1)) ∧
    (burauAtChannel3 t k ds).map (·.2.1) = BurauGapRepresentation.burauAt t k (ds.map (·.2.1)) ∧
    (burauAtChannel3 t k ds).map (·.2.2) = BurauGapRepresentation.burauAt t k (ds.map (·.2.2)) := by
  induction k generalizing ds with
  | zero =>
    rcases ds with _ | ⟨⟨a₁, b₁, c₁⟩, _ | ⟨⟨a₂, b₂, c₂⟩, _ | ⟨⟨a₃, b₃, c₃⟩, rest⟩⟩⟩ <;>
      exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    rcases ds with _ | ⟨d, rest⟩
    · exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := ih rest
      simp [burauAtChannel3, BurauGapRepresentation.burauAt, h1, h2, h3]

theorem burauAtChannel3_yang_baxter {R : Type*} [CommRing R]
    (t : R) (k : ℕ) (ds : List (R × R × R)) (hk : k + 4 ≤ ds.length) :
    burauAtChannel3 t k (burauAtChannel3 t (k + 1) (burauAtChannel3 t k ds)) =
      burauAtChannel3 t (k + 1) (burauAtChannel3 t k (burauAtChannel3 t (k + 1) ds)) := by
  induction k generalizing ds with
  | zero =>
    rcases ds with _ | ⟨⟨a₁, b₁, c₁⟩, _ | ⟨⟨a₂, b₂, c₂⟩, _ | ⟨⟨a₃, b₃, c₃⟩, _ | ⟨⟨a₄, b₄, c₄⟩, rest⟩⟩⟩⟩
    · simp only [List.length_nil] at hk; linarith
    · simp only [List.length_cons, List.length_nil] at hk; linarith
    · simp only [List.length_cons, List.length_nil] at hk; linarith
    · simp only [List.length_cons, List.length_nil] at hk; linarith
    · simp only [burauAtChannel3, burauHead3Channel3]
      have mk3 : ∀ {x₁ x₂ y₁ y₂ z₁ z₂ : R}, x₁ = x₂ → y₁ = y₂ → z₁ = z₂ →
          (x₁, y₁, z₁) = (x₂, y₂, z₂) := by rintro _ _ _ _ _ _ rfl rfl rfl; rfl
      refine congrArg₂ List.cons (mk3 (by ring) (by ring) (by ring))
        (congrArg₂ List.cons (mk3 (by ring) (by ring) (by ring))
          (congrArg₂ List.cons (mk3 (by ring) (by ring) (by ring))
            (congrArg₂ List.cons (mk3 (by ring) (by ring) (by ring)) rfl)))
  | succ k ih =>
    rcases ds with _ | ⟨d, rest⟩
    · simp only [List.length_nil] at hk; linarith
    · simp only [List.length_cons] at hk
      simp only [burauAtChannel3]
      exact congrArg (d :: ·) (ih rest (by linarith))

theorem markedInteriorGapPolynomial_coeff {Species : Type*} [DecidableEq Species]
    (G : Finset ℕ) (label : ℕ → Species) (base step : ℕ) (degree : Option Species →₀ ℕ) :
    (markedInteriorGapPolynomial G label base step).coeff degree =
      ((directedGapPairs G G).filter
        (fun ij => interiorGapDegrees label base step ij.1 ij.2 = degree)).card := by
  unfold markedInteriorGapPolynomial
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_id]

theorem interiorGapDegrees_speciesCount {Species : Type*} [DecidableEq Species]
    (label : ℕ → Species) (base step i j : ℕ) (s : Species) :
    interiorGapDegrees label base step i j (some s) =
      ((Finset.Ioo i j).filter (fun k => label (base + step * k) = s)).card := by
  simp only [interiorGapDegrees, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq,
    ite_false, zero_add]
  change Finsupp.applyAddHom (some s)
    (∑ k ∈ Finset.Ioo i j, Finsupp.single (some (label (base + step * k))) 1) = _
  rw [map_sum]
  simp only [Finsupp.applyAddHom_apply, Finsupp.single_apply, Option.some.injEq]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_id]

/-- `2026-10-27` §9.C Non-Conflation Witness: `[3, 5, 7, 11]` and `[91, 93, 95, 99]` share open gaps `[1, 1, 3]`,
    but `physicalGapLabelOf` separates them on every element! -/
theorem same_gap_different_species_nonconflation :
    ExactSpecies.ExactSpecies_canonicalDefinitions.exactGapSignatureList [3, 5, 7, 11] =
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactGapSignatureList [91, 93, 95, 99] ∧
    (physicalGapLabelOf 3).species14 ≠ (physicalGapLabelOf 91).species14 := by
  have h3 : (physicalGapLabelOf 3).species14 = .P_A := rfl
  have h91 : (physicalGapLabelOf 91).species14 = .P_B := rfl
  refine ⟨rfl, ?_⟩
  rw [h3, h91]
  exact ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14.noConfusion

/-- `Step232.oddPrimeGapPolynomial_eq_compositeRuns`: Physical odd-prime gap polynomial equals `y^2 * Z_I(y^2)`! -/
theorem oddPrimeGap_eq_X_sq_mul_compositeRun_comp_sq (lo hi : ℕ) :
    (∑ ij ∈ directedGapPairs (oddPrimeIndices lo hi) (oddPrimeIndices lo hi),
      (Polynomial.X : Polynomial ℚ) ^ (2 * (ij.2 - ij.1))) =
      (Polynomial.X : Polynomial ℚ) ^ 2 *
        (oddCompositeRunPolynomial lo hi).comp ((Polynomial.X : Polynomial ℚ) ^ 2) := by
  unfold oddCompositeRunPolynomial
  change _ = (Polynomial.X : Polynomial ℚ) ^ 2 *
    Polynomial.compRingHom ((Polynomial.X : Polynomial ℚ) ^ 2) (∑ _ ∈ _, _)
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij hij
  have hlt : ij.1 < ij.2 := ((Finset.mem_filter.mp hij).2).1
  have hpos : 1 ≤ ij.2 - ij.1 := Nat.sub_pos_of_lt hlt
  rw [map_pow]
  simp only [Polynomial.coe_compRingHom_apply, Polynomial.X_comp,
    ← pow_mul, ← pow_add, Nat.card_Ioo]
  congr 1
  have h2 : (2 : ℕ) = 2 * 1 := rfl
  conv_rhs => rw [h2, ← Nat.mul_add, Nat.add_comm 1, Nat.sub_add_cancel hpos]

end

end ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauPseudoGapRepresentation
