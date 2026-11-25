module

public import ExactSpecies.FourRailPrimeSpecies
public import ExactSpecies.PrimeEX.RehydratingPrimeEx

set_option autoImplicit false

namespace ExactFlickerTheorem.ExactSpecies.SixRail_EvenSpecies

@[expose] public section

open FourRailPrimeSpecies (Mod12PrimeRail mod12PrimeRailOf)

/-- Six populated mod-12 even target classes above the `P_Lower` boundary, plus `E_Lower = {2, 4}`. -/
inductive EvenRailMod12 where
  | E_Lower -- E ∈ {2, 4}
  | E_R0    -- E ≥ 6, E % 12 = 0 (Threeven 2x-chord anchor M = 6k)
  | E_R2    -- E ≥ 6, E % 12 = 2 (Pure homo-rail R1² ⊔ R7², M = 6k + 1)
  | E_R4    -- E ≥ 6, E % 12 = 4 (Locked cross-rail R5 + R11, 0 squares, M = 6k + 2)
  | E_R6    -- E ≥ 6, E % 12 = 6 (Threeven 2x-chord anchor M = 6k + 3)
  | E_R8    -- E ≥ 6, E % 12 = 8 (Locked cross-rail R1 + R7, R1 square-loaded, M = 6k + 4)
  | E_R10   -- E ≥ 6, E % 12 = 10 (Pure homo-rail R5² ⊔ R11², 0 squares, M = 6k + 5)
  deriving DecidableEq, Repr

/-- **Zero-Vacuity 5-State Odd-Core Species Overlay (`Primes Minus One Modulo` pp. 7–8, 42–43):**
    Eliminates the 6 dead cells `{6, 9, 18, 21, 30, 33}` of `Step165` by separating `Core_Unit` (`U = 1`, `E = 2^a`)
    and crossing the 4 nonunit odd-core labels with the 6 `EvenRailMod12` lanes. The `1 + 6 × 4 = 25` count
    groups the dyadic spine once. The `E_R6 × Core_Singleton` cell contains exactly the target 6. -/
inductive OddCoreSpecies5 where
  | Core_Unit       -- U = 1 (pure dyadic spine E = 2^a, E % 12 ∈ {2, 4, 8})
  | Core_Singleton  -- k = 1, j0 = 0, ell = 0 (U = q odd prime)
  | Core_MultiPrime -- k ≥ 2, j0 = 0, ell = 0 (U squarefree composite)
  | Core_PurePower  -- k = 0, j0 + ell ≥ 1 (U = S_0^2 * K_odd > 1)
  | Core_Mixed      -- k ≥ 1, j0 + ell ≥ 1 (squarefree R > 1 with power factor)
  deriving DecidableEq, Repr

/-- Legacy `Step165` 6 × 6 = 36-cell crosswalk projections (retained solely for `CC-6` provenance comparison). -/
inductive DyadicChiral6 where
  | E2_Pos | E2_Neg | E4_Pos | E4_Neg | E8_Pos | E8_Neg
  deriving DecidableEq, Repr

inductive OddCoreClass6 where
  | U0_Neutral | UP_Singleton | UB_MultiPrime | UQ_PureSquare | UC_CubeFamily | UM_MixedCore
  deriving DecidableEq, Repr

def evenTwoAdicDepth (E : ℕ) : ℕ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec E 2
def evenOddCore (E : ℕ) : ℕ := E / (2 ^ evenTwoAdicDepth E)

def evenRailOf (E : ℕ) : Option EvenRailMod12 :=
  if E % 2 != 0 || E == 0 then none
  else if E < 6 then some .E_Lower
  else if E % 12 == 0 then some .E_R0
  else if E % 12 == 2 then some .E_R2
  else if E % 12 == 4 then some .E_R4
  else if E % 12 == 6 then some .E_R6
  else if E % 12 == 8 then some .E_R8
  else some .E_R10

def oddCoreSpecies5Of (E : ℕ) : OddCoreSpecies5 :=
  let U := evenOddCore E
  if U ≤ 1 then .Core_Unit
  else
    let I := RSC_canonicalDefinitions.indexedRSC5Of U
    if I.j0 + I.ell == 0 then
      if I.k == 1 then .Core_Singleton else .Core_MultiPrime
    else if I.k == 0 then .Core_PurePower
    else .Core_Mixed

/-- **Exact Unordered High-Scale Rail-Pair Routing Table (`Primes Minus One Modulo` pp. 11, 41, 43):**
    Note the critical arithmetic correction to `PrimeEvenSubfamilies.MD` line 24: `5 + 11 = 16 ≡ 4 (mod 12)`
    belongs **exclusively** to `.E_R4`, while `.E_R2` is pure homo-rail `[(.R1, .R1), (.R7, .R7)]`! -/
def admissibleUnorderedRailPairs : EvenRailMod12 → List (Mod12PrimeRail × Mod12PrimeRail)
  | .E_Lower => []
  | .E_R0    => [(.R1, .R11), (.R5, .R7)]
  | .E_R2    => [(.R1, .R1), (.R7, .R7)]
  | .E_R4    => [(.R5, .R11)]
  | .E_R6    => [(.R1, .R5), (.R7, .R11)]
  | .E_R8    => [(.R1, .R7)]
  | .E_R10   => [(.R5, .R5), (.R11, .R11)]

/-- **Closed-Form Unordered Admissible Chord Count `A_ge7(E)` (`7 ≤ x_lo ≤ x_hi`, `Coprime x_lo 6`, `Coprime x_hi 6`, pp. 29, 41, 43):** -/
def closedFormChordCountGe7 (E : ℕ) : ℕ :=
  let k := E / 12
  if E % 2 != 0 || E < 14 then 0
  else if E % 12 == 0 then 2 * (k - 1)
  else if E % 12 == 2 then k
  else if E % 12 == 4 then k - 1
  else if E % 12 == 6 then 2 * k - 1
  else if E % 12 == 8 then k
  else k

def classifyEven36Cell (E : ℕ) : DyadicChiral6 × OddCoreClass6 :=
  let α := evenTwoAdicDepth E
  let U := evenOddCore E
  let dc : DyadicChiral6 :=
    if α == 1 then (if U % 4 == 1 then .E2_Pos else .E2_Neg)
    else if α == 2 then (if U % 4 == 1 then .E4_Pos else .E4_Neg)
    else (if U % 4 == 1 then .E8_Pos else .E8_Neg)
  let oc : OddCoreClass6 :=
    if U ≤ 1 then .U0_Neutral
    else
      let I := RSC_canonicalDefinitions.indexedRSC5Of U
      if I.j == 0 && I.ell == 0 then
        if I.k == 1 then .UP_Singleton else .UB_MultiPrime
      else if I.k == 0 && I.ell == 0 then .UQ_PureSquare
      else if I.k == 0 then .UC_CubeFamily
      else .UM_MixedCore
  (dc, oc)

def even36CellIndex (E : ℕ) : Fin 36 :=
  let (dc, oc) := classifyEven36Cell E
  let i : Fin 6 :=
    match dc with
    | .E2_Pos => ⟨0, by norm_num⟩
    | .E2_Neg => ⟨1, by norm_num⟩
    | .E4_Pos => ⟨2, by norm_num⟩
    | .E4_Neg => ⟨3, by norm_num⟩
    | .E8_Pos => ⟨4, by norm_num⟩
    | .E8_Neg => ⟨5, by norm_num⟩
  let j : Fin 6 :=
    match oc with
    | .U0_Neutral    => ⟨0, by norm_num⟩
    | .UP_Singleton  => ⟨1, by norm_num⟩
    | .UB_MultiPrime => ⟨2, by norm_num⟩
    | .UQ_PureSquare => ⟨3, by norm_num⟩
    | .UC_CubeFamily => ⟨4, by norm_num⟩
    | .UM_MixedCore  => ⟨5, by norm_num⟩
  ⟨6 * i.1 + j.1, by have hi := i.2; have hj := j.2; linarith⟩

theorem even_reconstruct_twoAdic_mul_oddCore {E : ℕ} (hE : 1 ≤ E) (_hEven : E % 2 = 0) :
    2 ^ evenTwoAdicDepth E * evenOddCore E = E ∧ evenOddCore E % 2 = 1 := by
  unfold evenOddCore evenTwoAdicDepth
  obtain ⟨hd, hnot⟩ :=
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hE (by norm_num : 2 ≤ 2)
  have hmul :
      2 ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec E 2 *
        (E / 2 ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec E 2) = E :=
    Nat.mul_div_cancel' hd
  refine ⟨hmul, ?_⟩
  set U := E / 2 ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec E 2
  have hlt : U % 2 < 2 := Nat.mod_lt U (by norm_num)
  rcases eq_or_lt_of_le (Nat.zero_le (U % 2)) with h0 | hpos
  · exfalso
    apply hnot
    rw [pow_succ]
    conv_rhs => rw [← hmul]
    exact mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero h0.symm)
  · exact le_antisymm (Nat.lt_succ_iff.mp hlt) (Nat.succ_le_of_lt hpos)

private theorem unit_rail_from_cop6 {x : ℕ} (hx6 : Nat.Coprime x 6) :
    ∃ r : Mod12PrimeRail,
      mod12PrimeRailOf x = some r ∧ x % 12 = FourRailPrimeSpecies.mod12RailResidue r := by
  have hmem := FourRailPrimeSpecies.rough_purePk_mod12_rail_determined_by_factors hx6
  unfold Topologies.PrimeModularSignatures.mod12UnitRailsFinset at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  unfold mod12PrimeRailOf FourRailPrimeSpecies.mod12RailResidue
  rcases hmem with h | h | h | h
  · exact ⟨.R1, by simp [h], h⟩
  · exact ⟨.R5, by simp [h], h⟩
  · exact ⟨.R7, by simp [h], h⟩
  · exact ⟨.R11, by simp [h], h⟩

/-- **Sound & Complete High-Scale 6-Rail Routing (`7 ≤ x ≤ y`, `x + y = E`, `Coprime x 6`, `Coprime y 6`):** -/
theorem evenRail_routing_sound_and_complete {E x y : ℕ}
    (hEven : E % 2 = 0) (hE6 : 6 ≤ E) (hsum : x + y = E)
    (_hx7 : 7 ≤ x) (_hy7 : 7 ≤ y) (hx6 : Nat.Coprime x 6) (hy6 : Nat.Coprime y 6) :
    ∃ c : EvenRailMod12, evenRailOf E = some c ∧
      ∃ ra rb : Mod12PrimeRail, mod12PrimeRailOf x = some ra ∧ mod12PrimeRailOf y = some rb ∧
        ((ra, rb) ∈ admissibleUnorderedRailPairs c ∨ (rb, ra) ∈ admissibleUnorderedRailPairs c) := by
  obtain ⟨ra, hra, hxa⟩ := unit_rail_from_cop6 hx6
  obtain ⟨rb, hrb, hyb⟩ := unit_rail_from_cop6 hy6
  have hE_mod : E % 12 = (FourRailPrimeSpecies.mod12RailResidue ra +
      FourRailPrimeSpecies.mod12RailResidue rb) % 12 := by
    rw [← hsum, Nat.add_mod, hxa, hyb]
  have hnot_lt6 : ¬ (E < 6) := by linarith
  have hne0 : (E == 0) = false := beq_false_of_ne (by linarith)
  have hmod2 : (E % 2 != 0) = false := by simp [hEven]
  cases ra <;> cases rb <;>
    simp only [FourRailPrimeSpecies.mod12RailResidue] at hE_mod <;>
    norm_num at hE_mod
  · refine ⟨.E_R2, ?_, .R1, .R1, hra, hrb, by simp [admissibleUnorderedRailPairs]⟩
    unfold evenRailOf; simp [hmod2, hne0, hnot_lt6, hE_mod]
  · refine ⟨.E_R6, ?_, .R1, .R5, hra, hrb, by simp [admissibleUnorderedRailPairs]⟩
    unfold evenRailOf; simp [hmod2, hne0, hnot_lt6, hE_mod]
  · refine ⟨.E_R8, ?_, .R1, .R7, hra, hrb, by simp [admissibleUnorderedRailPairs]⟩
    unfold evenRailOf; simp [hmod2, hne0, hnot_lt6, hE_mod]
  · refine ⟨.E_R0, ?_, .R1, .R11, hra, hrb, by simp [admissibleUnorderedRailPairs]⟩
    unfold evenRailOf; simp [hmod2, hne0, hnot_lt6, hE_mod]
  · refine ⟨.E_R6, ?_, .R5, .R1, hra, hrb, by simp [admissibleUnorderedRailPairs]⟩
    unfold evenRailOf; simp [hmod2, hne0, hnot_lt6, hE_mod]
  · refine ⟨.E_R10, ?_, .R5, .R5, hra, hrb, by simp [admissibleUnorderedRailPairs]⟩
    unfold evenRailOf; simp [hmod2, hne0, hnot_lt6, hE_mod]
  · refine ⟨.E_R0, ?_, .R5, .R7, hra, hrb, by simp [admissibleUnorderedRailPairs]⟩
    unfold evenRailOf; simp [hmod2, hne0, hnot_lt6, hE_mod]
  · refine ⟨.E_R4, ?_, .R5, .R11, hra, hrb, by simp [admissibleUnorderedRailPairs]⟩
    unfold evenRailOf; simp [hmod2, hne0, hnot_lt6, hE_mod]
  · refine ⟨.E_R8, ?_, .R7, .R1, hra, hrb, by simp [admissibleUnorderedRailPairs]⟩
    unfold evenRailOf; simp [hmod2, hne0, hnot_lt6, hE_mod]
  · refine ⟨.E_R0, ?_, .R7, .R5, hra, hrb, by simp [admissibleUnorderedRailPairs]⟩
    unfold evenRailOf; simp [hmod2, hne0, hnot_lt6, hE_mod]
  · refine ⟨.E_R2, ?_, .R7, .R7, hra, hrb, by simp [admissibleUnorderedRailPairs]⟩
    unfold evenRailOf; simp [hmod2, hne0, hnot_lt6, hE_mod]
  · refine ⟨.E_R6, ?_, .R7, .R11, hra, hrb, by simp [admissibleUnorderedRailPairs]⟩
    unfold evenRailOf; simp [hmod2, hne0, hnot_lt6, hE_mod]
  · refine ⟨.E_R0, ?_, .R11, .R1, hra, hrb, by simp [admissibleUnorderedRailPairs]⟩
    unfold evenRailOf; simp [hmod2, hne0, hnot_lt6, hE_mod]
  · refine ⟨.E_R4, ?_, .R11, .R5, hra, hrb, by simp [admissibleUnorderedRailPairs]⟩
    unfold evenRailOf; simp [hmod2, hne0, hnot_lt6, hE_mod]
  · refine ⟨.E_R6, ?_, .R11, .R7, hra, hrb, by simp [admissibleUnorderedRailPairs]⟩
    unfold evenRailOf; simp [hmod2, hne0, hnot_lt6, hE_mod]
  · refine ⟨.E_R10, ?_, .R11, .R11, hra, hrb, by simp [admissibleUnorderedRailPairs]⟩
    unfold evenRailOf; simp [hmod2, hne0, hnot_lt6, hE_mod]

private def chordSetGe7 (E : ℕ) : Finset ℕ :=
  (Finset.Icc 7 (E / 2)).filter (fun x => Nat.Coprime x 6 ∧ Nat.Coprime (E - x) 6)

private theorem coprime_six_iff_mod6 (z : ℕ) :
    Nat.Coprime z 6 ↔ (z % 6 = 1 ∨ z % 6 = 5) := by
  have hg : Nat.Coprime z 6 ↔ Nat.Coprime (z % 6) 6 := by
    rw [Nat.Coprime, Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec 6 z, Nat.gcd_comm]
  rw [hg]
  have hlt : z % 6 < 6 := Nat.mod_lt z (by norm_num)
  rcases eq_or_lt_of_le (Nat.zero_le (z % 6)) with h | h; · rw [← h]; simp [Nat.Coprime]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · rw [← h]; simp [Nat.Coprime]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · rw [← h]; simp [Nat.Coprime]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · rw [← h]; simp [Nat.Coprime]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · rw [← h]; simp [Nat.Coprime]
  have h5 : z % 6 = 5 := le_antisymm (Nat.lt_succ_iff.mp hlt) (Nat.succ_le_of_lt h)
  rw [h5]; simp [Nat.Coprime]

private def geSevenBool : ℕ → Bool
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => false
  | _ + 7 => true

private theorem geSevenBool_eq_true {x : ℕ} (hx : 7 ≤ x) : geSevenBool x = true := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, x = k + 7 := ⟨x - 7, (Nat.sub_add_cancel hx).symm⟩
  rfl

private theorem geSevenBool_eq_false {x : ℕ} (hx : x < 7) : geSevenBool x = false := by
  rcases eq_or_lt_of_le (Nat.zero_le x) with rfl | h; · rfl
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h; · rfl
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h; · rfl
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h; · rfl
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h; · rfl
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h; · rfl
  have hx6 : x = 6 := le_antisymm (Nat.lt_succ_iff.mp hx) (Nat.succ_le_of_lt h)
  subst hx6; rfl

private def chordMod6Pred (E x : ℕ) : Bool :=
  (x % 6 == 1 || x % 6 == 5) && ((E - x) % 6 == 1 || (E - x) % 6 == 5)

private theorem chordMod6Pred_iff (E x : ℕ) :
    chordMod6Pred E x = true ↔ Nat.Coprime x 6 ∧ Nat.Coprime (E - x) 6 := by
  unfold chordMod6Pred
  rw [coprime_six_iff_mod6, coprime_six_iff_mod6]
  simp [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]

private def chordCountUpTo (E : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => chordCountUpTo E n + if geSevenBool (n + 1) && chordMod6Pred E (n + 1) then 1 else 0

private theorem card_filter_icc_eq_chordCountUpTo (E : ℕ) :
    ∀ N : ℕ,
      ((Finset.Icc 7 N).filter (fun x => Nat.Coprime x 6 ∧ Nat.Coprime (E - x) 6)).card =
        chordCountUpTo E N
  | 0 => by
    have h0 : Finset.Icc 7 0 = ∅ := by simp
    rw [h0]; rfl
  | n + 1 => by
    rcases lt_or_ge (n + 1) 7 with hlt | hge
    · have h1 : Finset.Icc 7 (n + 1) = ∅ := Finset.Icc_eq_empty (Nat.not_le_of_gt hlt)
      have h2 : Finset.Icc 7 n = ∅ := Finset.Icc_eq_empty (Nat.not_le_of_gt (by linarith))
      have ih := card_filter_icc_eq_chordCountUpTo E n
      rw [h2, Finset.filter_empty, Finset.card_empty] at ih
      simp [chordCountUpTo, ← ih, h1, geSevenBool_eq_false hlt]
    · have hins : Finset.Icc 7 (n + 1) = insert (n + 1) (Finset.Icc 7 n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        constructor
        · rintro ⟨hx7, hxle⟩
          rcases eq_or_lt_of_le hxle with rfl | hlt'
          · exact Or.inl rfl
          · exact Or.inr ⟨hx7, Nat.lt_succ_iff.mp hlt'⟩
        · rintro (rfl | ⟨hx7, hxn⟩)
          · exact ⟨hge, le_rfl⟩
          · exact ⟨hx7, hxn.trans (Nat.le_succ n)⟩
      have hnot_f :
          n + 1 ∉ (Finset.Icc 7 n).filter (fun x => Nat.Coprime x 6 ∧ Nat.Coprime (E - x) 6) := by
        intro hf
        have hmem := (Finset.mem_filter.mp hf).1
        linarith [(Finset.mem_Icc.mp hmem).2]
      rw [hins, Finset.filter_insert]
      simp only [chordCountUpTo, ← card_filter_icc_eq_chordCountUpTo E n, geSevenBool_eq_true hge,
        Bool.true_and]
      cases hbool : chordMod6Pred E (n + 1) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        split_ifs with hc
        · exact absurd ((chordMod6Pred_iff E (n + 1)).mpr hc) (by simp [hbool])
        · rfl
      | true =>
        simp only [↓reduceIte]
        split_ifs with hc
        · exact Finset.card_insert_of_notMem hnot_f
        · exact absurd ((chordMod6Pred_iff E (n + 1)).mp hbool) hc

private theorem chordSetGe7_card_eq (E : ℕ) :
    (chordSetGe7 E).card = chordCountUpTo E (E / 2) :=
  card_filter_icc_eq_chordCountUpTo E (E / 2)

private theorem chordCountUpTo_shift_twelve {M : ℕ} :
    ∀ K : ℕ, K ≤ 2 * M → chordCountUpTo (2 * (M + 6)) K = chordCountUpTo (2 * M) K
  | 0, _ => rfl
  | n + 1, hle => by
    have hpred : chordMod6Pred (2 * (M + 6)) (n + 1) = chordMod6Pred (2 * M) (n + 1) := by
      have hsub : 2 * (M + 6) - (n + 1) = (2 * M - (n + 1)) + 2 * 6 := by
        have := Nat.sub_add_cancel hle
        have := Nat.sub_add_cancel (by linarith : n + 1 ≤ 2 * (M + 6))
        linarith
      unfold chordMod6Pred
      rw [hsub, Nat.add_mul_mod_self_right]
    simp only [chordCountUpTo, chordCountUpTo_shift_twelve n (by linarith), hpred]

private def step6BoolPred (rem i : ℕ) : Bool :=
  ((rem + 1 + i) % 6 == 1 || (rem + 1 + i) % 6 == 5) &&
  ((rem + 11 - i) % 6 == 1 || (rem + 11 - i) % 6 == 5)

private def step6BoolSum (rem : ℕ) : ℕ :=
  (if step6BoolPred rem 0 then 1 else 0) +
  (if step6BoolPred rem 1 then 1 else 0) +
  (if step6BoolPred rem 2 then 1 else 0) +
  (if step6BoolPred rem 3 then 1 else 0) +
  (if step6BoolPred rem 4 then 1 else 0) +
  (if step6BoolPred rem 5 then 1 else 0)

private theorem step6BoolSum_eq {rem : ℕ} (hlt6 : rem < 6) :
    step6BoolSum rem = if rem = 0 ∨ rem = 3 then 2 else 1 := by
  rcases eq_or_lt_of_le (Nat.zero_le rem) with h | h; · rw [← h]; rfl
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · rw [← h]; rfl
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · rw [← h]; rfl
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · rw [← h]; rfl
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · rw [← h]; rfl
  have h5 : rem = 5 := le_antisymm (Nat.lt_succ_iff.mp hlt6) (Nat.succ_le_of_lt h)
  rw [h5]; rfl

private theorem chord_step_plus_twelve {M : ℕ} (hM6 : 6 ≤ M) :
    (chordSetGe7 (2 * (M + 6))).card =
      (chordSetGe7 (2 * M)).card + (if M % 6 = 0 ∨ M % 6 = 3 then 2 else 1) := by
  have hdiv1 : (2 * (M + 6)) / 2 = M + 6 := Nat.mul_div_right (M + 6) (by norm_num)
  have hdiv0 : (2 * M) / 2 = M := Nat.mul_div_right M (by norm_num)
  rw [chordSetGe7_card_eq, chordSetGe7_card_eq, hdiv1, hdiv0]
  have h_iff_i : ∀ i : ℕ, i < 6 →
      chordMod6Pred (2 * (M + 6)) (M + 1 + i) = step6BoolPred (M % 6) i := by
    intro i hi6
    have hsub_i : 2 * (M + 6) - (M + 1 + i) = M + (11 - i) := by
      have hi11 : i ≤ 11 := by linarith
      have := Nat.sub_add_cancel hi11
      have := Nat.sub_add_cancel (by linarith : M + 1 + i ≤ 2 * (M + 6))
      linarith
    have hm1 : (M + 1 + i) % 6 = (M % 6 + 1 + i) % 6 := by
      have hdm : 6 * (M / 6) + M % 6 = M := Nat.div_add_mod M 6
      conv_lhs => rw [← hdm]
      have ha : 6 * (M / 6) + M % 6 + 1 + i = (M % 6 + 1 + i) + (M / 6) * 6 := by ring
      rw [ha, Nat.add_mul_mod_self_right]
    have hm2 : (M + (11 - i)) % 6 = (M % 6 + 11 - i) % 6 := by
      have hdm : 6 * (M / 6) + M % 6 = M := Nat.div_add_mod M 6
      have hi11 : i ≤ 11 := by linarith
      have hsub_assoc : M % 6 + (11 - i) = M % 6 + 11 - i := by
        have := Nat.sub_add_cancel hi11
        have := Nat.sub_add_cancel (hi11.trans (Nat.le_add_left 11 (M % 6)))
        linarith
      conv_lhs => rw [← hdm]
      have ha : 6 * (M / 6) + M % 6 + (11 - i) = (M % 6 + 11 - i) + (M / 6) * 6 := by
        rw [← hsub_assoc]; ring
      rw [ha, Nat.add_mul_mod_self_right]
    unfold step6BoolPred chordMod6Pred
    rw [hsub_i, hm1, hm2]
  have hg0 : geSevenBool (M + 1) = true := geSevenBool_eq_true (by linarith)
  have hg1 : geSevenBool (M + 2) = true := geSevenBool_eq_true (by linarith)
  have hg2 : geSevenBool (M + 3) = true := geSevenBool_eq_true (by linarith)
  have hg3 : geSevenBool (M + 4) = true := geSevenBool_eq_true (by linarith)
  have hg4 : geSevenBool (M + 5) = true := geSevenBool_eq_true (by linarith)
  have hg5 : geSevenBool (M + 6) = true := geSevenBool_eq_true (by linarith)
  have hp0 : chordMod6Pred (2 * (M + 6)) (M + 1) = step6BoolPred (M % 6) 0 := h_iff_i 0 (by norm_num)
  have hp1 : chordMod6Pred (2 * (M + 6)) (M + 2) = step6BoolPred (M % 6) 1 := h_iff_i 1 (by norm_num)
  have hp2 : chordMod6Pred (2 * (M + 6)) (M + 3) = step6BoolPred (M % 6) 2 := h_iff_i 2 (by norm_num)
  have hp3 : chordMod6Pred (2 * (M + 6)) (M + 4) = step6BoolPred (M % 6) 3 := h_iff_i 3 (by norm_num)
  have hp4 : chordMod6Pred (2 * (M + 6)) (M + 5) = step6BoolPred (M % 6) 4 := h_iff_i 4 (by norm_num)
  have hp5 : chordMod6Pred (2 * (M + 6)) (M + 6) = step6BoolPred (M % 6) 5 := h_iff_i 5 (by norm_num)
  change chordCountUpTo (2 * (M + 6)) ((((((M + 1) + 1) + 1) + 1) + 1) + 1) = _
  simp only [chordCountUpTo]
  change chordCountUpTo (2 * (M + 6)) M +
    (if geSevenBool (M + 1) && chordMod6Pred (2 * (M + 6)) (M + 1) then 1 else 0) +
    (if geSevenBool (M + 2) && chordMod6Pred (2 * (M + 6)) (M + 2) then 1 else 0) +
    (if geSevenBool (M + 3) && chordMod6Pred (2 * (M + 6)) (M + 3) then 1 else 0) +
    (if geSevenBool (M + 4) && chordMod6Pred (2 * (M + 6)) (M + 4) then 1 else 0) +
    (if geSevenBool (M + 5) && chordMod6Pred (2 * (M + 6)) (M + 5) then 1 else 0) +
    (if geSevenBool (M + 6) && chordMod6Pred (2 * (M + 6)) (M + 6) then 1 else 0) = _
  rw [chordCountUpTo_shift_twelve M (by linarith),
    hg0, hg1, hg2, hg3, hg4, hg5, hp0, hp1, hp2, hp3, hp4, hp5]
  simp only [Bool.true_and, ← step6BoolSum_eq (Nat.mod_lt M (by norm_num))]
  unfold step6BoolSum
  ring

private theorem chord_even_twelve_induction :
    ∀ k : ℕ, 1 ≤ k → ∀ r ∈ ({0, 1, 2, 3, 4, 5} : Finset ℕ),
      (chordSetGe7 (2 * (6 * k + r))).card = closedFormChordCountGe7 (2 * (6 * k + r)) := by
  intro k hk1
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
  induction d with
  | zero =>
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      { rw [chordSetGe7_card_eq]; rfl }
  | succ m ih =>
    intro r hr
    have ih_r := ih (Nat.succ_pos m) r hr
    have h_step : 6 * (m + 1 + 1) + r = (6 * (m + 1) + r) + 6 := by ring
    rw [h_step, chord_step_plus_twelve (by linarith : 6 ≤ 6 * (m + 1) + r), ih_r]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    unfold closedFormChordCountGe7
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · have hmod6 : (6 * (m + 1) + 0) % 6 = 0 := by
        have h1 : 6 * (m + 1) + 0 = 0 + (m + 1) * 6 := by ring
        rw [h1, Nat.add_mul_mod_self_right]
      have hdiv0 : (2 * (6 * (m + 1) + 0)) / 12 = m + 1 := by
        have h1 : 2 * (6 * (m + 1) + 0) = (m + 1) * 12 := by ring
        rw [h1, Nat.mul_div_left _ (by norm_num)]
      have hdiv1 : (2 * (6 * (m + 1) + 0 + 6)) / 12 = m + 2 := by
        have h1 : 2 * (6 * (m + 1) + 0 + 6) = (m + 2) * 12 := by ring
        rw [h1, Nat.mul_div_left _ (by norm_num)]
      have hm12_0 : (2 * (6 * (m + 1) + 0)) % 12 = 0 := by
        have h1 : 2 * (6 * (m + 1) + 0) = 0 + (m + 1) * 12 := by ring
        rw [h1, Nat.add_mul_mod_self_right]
      have hm12_1 : (2 * (6 * (m + 1) + 0 + 6)) % 12 = 0 := by
        have h1 : 2 * (6 * (m + 1) + 0 + 6) = 0 + (m + 2) * 12 := by ring
        rw [h1, Nat.add_mul_mod_self_right]
      have hm2_0 : (2 * (6 * (m + 1) + 0)) % 2 = 0 := Nat.mul_mod_right 2 _
      have hm2_1 : (2 * (6 * (m + 1) + 0 + 6)) % 2 = 0 := Nat.mul_mod_right 2 _
      have hhi : ¬ (2 * (6 * (m + 1) + 0 + 6) < 14) := by linarith
      rw [hmod6, hdiv0, hdiv1, hm12_0, hm12_1, hm2_0, hm2_1]
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · norm_num
      · have hsub2 : m + 2 - 1 = m + 1 := rfl
        simp [hhi, hsub2]
        split_ifs with hlt
        · exfalso; linarith
        · ring
    · have hmod6 : (6 * (m + 1) + 1) % 6 = 1 := by
        have h1 : 6 * (m + 1) + 1 = 1 + (m + 1) * 6 := by ring
        rw [h1, Nat.add_mul_mod_self_right]
      have hdiv0 : (2 * (6 * (m + 1) + 1)) / 12 = m + 1 := by
        have h1 : 2 * (6 * (m + 1) + 1) = 2 + (m + 1) * 12 := by ring
        rw [h1, Nat.add_mul_div_right _ _ (by norm_num)]; norm_num
      have hdiv1 : (2 * (6 * (m + 1) + 1 + 6)) / 12 = m + 2 := by
        have h1 : 2 * (6 * (m + 1) + 1 + 6) = 2 + (m + 2) * 12 := by ring
        rw [h1, Nat.add_mul_div_right _ _ (by norm_num)]; norm_num
      have hm12_0 : (2 * (6 * (m + 1) + 1)) % 12 = 2 := by
        have h1 : 2 * (6 * (m + 1) + 1) = 2 + (m + 1) * 12 := by ring
        rw [h1, Nat.add_mul_mod_self_right]
      have hm12_1 : (2 * (6 * (m + 1) + 1 + 6)) % 12 = 2 := by
        have h1 : 2 * (6 * (m + 1) + 1 + 6) = 2 + (m + 2) * 12 := by ring
        rw [h1, Nat.add_mul_mod_self_right]
      have hm2_0 : (2 * (6 * (m + 1) + 1)) % 2 = 0 := Nat.mul_mod_right 2 _
      have hm2_1 : (2 * (6 * (m + 1) + 1 + 6)) % 2 = 0 := Nat.mul_mod_right 2 _
      have hlo : ¬ (2 * (6 * (m + 1) + 1) < 14) := by linarith
      have hhi : ¬ (2 * (6 * (m + 1) + 1 + 6) < 14) := by linarith
      rw [hmod6, hdiv0, hdiv1, hm12_0, hm12_1, hm2_0, hm2_1]
      simp [hlo, hhi]
    · have hmod6 : (6 * (m + 1) + 2) % 6 = 2 := by
        have h1 : 6 * (m + 1) + 2 = 2 + (m + 1) * 6 := by ring
        rw [h1, Nat.add_mul_mod_self_right]
      have hdiv0 : (2 * (6 * (m + 1) + 2)) / 12 = m + 1 := by
        have h1 : 2 * (6 * (m + 1) + 2) = 4 + (m + 1) * 12 := by ring
        rw [h1, Nat.add_mul_div_right _ _ (by norm_num)]; norm_num
      have hdiv1 : (2 * (6 * (m + 1) + 2 + 6)) / 12 = m + 2 := by
        have h1 : 2 * (6 * (m + 1) + 2 + 6) = 4 + (m + 2) * 12 := by ring
        rw [h1, Nat.add_mul_div_right _ _ (by norm_num)]; norm_num
      have hm12_0 : (2 * (6 * (m + 1) + 2)) % 12 = 4 := by
        have h1 : 2 * (6 * (m + 1) + 2) = 4 + (m + 1) * 12 := by ring
        rw [h1, Nat.add_mul_mod_self_right]
      have hm12_1 : (2 * (6 * (m + 1) + 2 + 6)) % 12 = 4 := by
        have h1 : 2 * (6 * (m + 1) + 2 + 6) = 4 + (m + 2) * 12 := by ring
        rw [h1, Nat.add_mul_mod_self_right]
      have hm2_0 : (2 * (6 * (m + 1) + 2)) % 2 = 0 := Nat.mul_mod_right 2 _
      have hm2_1 : (2 * (6 * (m + 1) + 2 + 6)) % 2 = 0 := Nat.mul_mod_right 2 _
      have hlo : ¬ (2 * (6 * (m + 1) + 2) < 14) := by linarith
      have hhi : ¬ (2 * (6 * (m + 1) + 2 + 6) < 14) := by linarith
      rw [hmod6, hdiv0, hdiv1, hm12_0, hm12_1, hm2_0, hm2_1]
      simp [hlo, hhi]
    · have hmod6 : (6 * (m + 1) + 3) % 6 = 3 := by
        have h1 : 6 * (m + 1) + 3 = 3 + (m + 1) * 6 := by ring
        rw [h1, Nat.add_mul_mod_self_right]
      have hdiv0 : (2 * (6 * (m + 1) + 3)) / 12 = m + 1 := by
        have h1 : 2 * (6 * (m + 1) + 3) = 6 + (m + 1) * 12 := by ring
        rw [h1, Nat.add_mul_div_right _ _ (by norm_num)]; norm_num
      have hdiv1 : (2 * (6 * (m + 1) + 3 + 6)) / 12 = m + 2 := by
        have h1 : 2 * (6 * (m + 1) + 3 + 6) = 6 + (m + 2) * 12 := by ring
        rw [h1, Nat.add_mul_div_right _ _ (by norm_num)]; norm_num
      have hm12_0 : (2 * (6 * (m + 1) + 3)) % 12 = 6 := by
        have h1 : 2 * (6 * (m + 1) + 3) = 6 + (m + 1) * 12 := by ring
        rw [h1, Nat.add_mul_mod_self_right]
      have hm12_1 : (2 * (6 * (m + 1) + 3 + 6)) % 12 = 6 := by
        have h1 : 2 * (6 * (m + 1) + 3 + 6) = 6 + (m + 2) * 12 := by ring
        rw [h1, Nat.add_mul_mod_self_right]
      have hm2_0 : (2 * (6 * (m + 1) + 3)) % 2 = 0 := Nat.mul_mod_right 2 _
      have hm2_1 : (2 * (6 * (m + 1) + 3 + 6)) % 2 = 0 := Nat.mul_mod_right 2 _
      have hlo : ¬ (2 * (6 * (m + 1) + 3) < 14) := by linarith
      have hhi : ¬ (2 * (6 * (m + 1) + 3 + 6) < 14) := by linarith
      rw [hmod6, hdiv0, hdiv1, hm12_0, hm12_1, hm2_0, hm2_1]
      simp only [hlo, hhi, bne_self_eq_false, Bool.false_or, or_true, ↓reduceIte]
      have h_arith : 2 * (m + 1) - 1 + 2 = 2 * (m + 2) - 1 := by
        have hge : 1 ≤ 2 * (m + 1) := by linarith
        have hge2 : 1 ≤ 2 * (m + 2) := by linarith
        have := Nat.sub_add_cancel hge
        have := Nat.sub_add_cancel hge2
        linarith
      simpa using h_arith
    · have hmod6 : (6 * (m + 1) + 4) % 6 = 4 := by
        have h1 : 6 * (m + 1) + 4 = 4 + (m + 1) * 6 := by ring
        rw [h1, Nat.add_mul_mod_self_right]
      have hdiv0 : (2 * (6 * (m + 1) + 4)) / 12 = m + 1 := by
        have h1 : 2 * (6 * (m + 1) + 4) = 8 + (m + 1) * 12 := by ring
        rw [h1, Nat.add_mul_div_right _ _ (by norm_num)]; norm_num
      have hdiv1 : (2 * (6 * (m + 1) + 4 + 6)) / 12 = m + 2 := by
        have h1 : 2 * (6 * (m + 1) + 4 + 6) = 8 + (m + 2) * 12 := by ring
        rw [h1, Nat.add_mul_div_right _ _ (by norm_num)]; norm_num
      have hm12_0 : (2 * (6 * (m + 1) + 4)) % 12 = 8 := by
        have h1 : 2 * (6 * (m + 1) + 4) = 8 + (m + 1) * 12 := by ring
        rw [h1, Nat.add_mul_mod_self_right]
      have hm12_1 : (2 * (6 * (m + 1) + 4 + 6)) % 12 = 8 := by
        have h1 : 2 * (6 * (m + 1) + 4 + 6) = 8 + (m + 2) * 12 := by ring
        rw [h1, Nat.add_mul_mod_self_right]
      have hm2_0 : (2 * (6 * (m + 1) + 4)) % 2 = 0 := Nat.mul_mod_right 2 _
      have hm2_1 : (2 * (6 * (m + 1) + 4 + 6)) % 2 = 0 := Nat.mul_mod_right 2 _
      have hlo : ¬ (2 * (6 * (m + 1) + 4) < 14) := by linarith
      have hhi : ¬ (2 * (6 * (m + 1) + 4 + 6) < 14) := by linarith
      rw [hmod6, hdiv0, hdiv1, hm12_0, hm12_1, hm2_0, hm2_1]
      simp [hlo, hhi]
    · have hmod6 : (6 * (m + 1) + 5) % 6 = 5 := by
        have h1 : 6 * (m + 1) + 5 = 5 + (m + 1) * 6 := by ring
        rw [h1, Nat.add_mul_mod_self_right]
      have hdiv0 : (2 * (6 * (m + 1) + 5)) / 12 = m + 1 := by
        have h1 : 2 * (6 * (m + 1) + 5) = 10 + (m + 1) * 12 := by ring
        rw [h1, Nat.add_mul_div_right _ _ (by norm_num)]; norm_num
      have hdiv1 : (2 * (6 * (m + 1) + 5 + 6)) / 12 = m + 2 := by
        have h1 : 2 * (6 * (m + 1) + 5 + 6) = 10 + (m + 2) * 12 := by ring
        rw [h1, Nat.add_mul_div_right _ _ (by norm_num)]; norm_num
      have hm12_0 : (2 * (6 * (m + 1) + 5)) % 12 = 10 := by
        have h1 : 2 * (6 * (m + 1) + 5) = 10 + (m + 1) * 12 := by ring
        rw [h1, Nat.add_mul_mod_self_right]
      have hm12_1 : (2 * (6 * (m + 1) + 5 + 6)) % 12 = 10 := by
        have h1 : 2 * (6 * (m + 1) + 5 + 6) = 10 + (m + 2) * 12 := by ring
        rw [h1, Nat.add_mul_mod_self_right]
      have hm2_0 : (2 * (6 * (m + 1) + 5)) % 2 = 0 := Nat.mul_mod_right 2 _
      have hm2_1 : (2 * (6 * (m + 1) + 5 + 6)) % 2 = 0 := Nat.mul_mod_right 2 _
      have hlo : ¬ (2 * (6 * (m + 1) + 5) < 14) := by linarith
      have hhi : ¬ (2 * (6 * (m + 1) + 5 + 6) < 14) := by linarith
      rw [hmod6, hdiv0, hdiv1, hm12_0, hm12_1, hm2_0, hm2_1]
      simp [hlo, hhi]

theorem card_admissibleChordsGe7_eq_closedForm (E : ℕ) :
    ((Finset.Icc 7 (E / 2)).filter (fun x => Nat.Coprime x 6 ∧ Nat.Coprime (E - x) 6)).card =
      closedFormChordCountGe7 E := by
  change (chordSetGe7 E).card = closedFormChordCountGe7 E
  by_cases hEven : E % 2 = 0
  · rcases lt_or_ge E 12 with hlt12 | hge12
    · have hdiv_lt : E / 2 < 7 := by
        have hdm := Nat.div_add_mod E 2
        linarith
      have hemp : Finset.Icc 7 (E / 2) = ∅ := Finset.Icc_eq_empty (Nat.not_le_of_gt hdiv_lt)
      unfold chordSetGe7 closedFormChordCountGe7
      have hlt14 : E < 14 := by linarith
      rw [hemp]
      simp [hlt14]
    · set M := E / 2
      have hE_eq : E = 2 * M := by
        have hdm := Nat.div_add_mod E 2
        rw [hEven, add_zero] at hdm
        exact hdm.symm
      have hM6 : 6 ≤ M := by linarith
      set k := M / 6
      set r := M % 6
      have hk1 : 1 ≤ k := Nat.div_pos hM6 (by norm_num)
      have hM_eq : M = 6 * k + r := (Nat.div_add_mod M 6).symm
      have hr_mem : r ∈ ({0, 1, 2, 3, 4, 5} : Finset ℕ) := by
        have hlt : r < 6 := Nat.mod_lt M (by norm_num)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases eq_or_lt_of_le (Nat.zero_le r) with h | h; · exact Or.inl h.symm
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · exact Or.inr (Or.inl h.symm)
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · exact Or.inr (Or.inr (Or.inl h.symm))
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · exact Or.inr (Or.inr (Or.inr (Or.inl h.symm)))
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm))))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (le_antisymm (Nat.lt_succ_iff.mp hlt) (Nat.succ_le_of_lt h))))))
      rw [hE_eq, hM_eq]
      exact chord_even_twelve_induction k hk1 r hr_mem
  · have h_odd : E % 2 = 1 := by
      have hlt : E % 2 < 2 := Nat.mod_lt E (by norm_num)
      rcases eq_or_lt_of_le (Nat.zero_le (E % 2)) with h0 | hp
      · exact absurd h0.symm hEven
      · exact le_antisymm (Nat.lt_succ_iff.mp hlt) (Nat.succ_le_of_lt hp)
    have hemp : chordSetGe7 E = ∅ := by
      unfold chordSetGe7
      rw [Finset.filter_eq_empty_iff]
      intro x hx ⟨hx6, hy6⟩
      have hx_le : x ≤ E := (Finset.mem_Icc.mp hx).2.trans (Nat.div_le_self E 2)
      have hx_odd : x % 2 = 1 := by
        rcases (coprime_six_iff_mod6 x).mp hx6 with hm | hm
        · have hdm := Nat.div_add_mod x 6
          have h1 : x = 1 + (3 * (x / 6)) * 2 := by linarith
          rw [h1, Nat.add_mul_mod_self_right]
        · have hdm := Nat.div_add_mod x 6
          have h1 : x = 1 + (3 * (x / 6) + 2) * 2 := by linarith
          rw [h1, Nat.add_mul_mod_self_right]
      have hy_even : 2 ∣ (E - x) := by
        have hdmE := Nat.div_add_mod E 2
        have hdmx := Nat.div_add_mod x 2
        rw [h_odd] at hdmE
        rw [hx_odd] at hdmx
        have hq_le : x / 2 ≤ E / 2 := Nat.div_le_div_right hx_le
        refine ⟨E / 2 - x / 2, ?_⟩
        have := Nat.sub_add_cancel hq_le
        have := Nat.sub_add_cancel hx_le
        linarith
      exact (by norm_num : ¬ (2 ∣ 1)) (hy6 ▸ Nat.dvd_gcd hy_even (by norm_num))
    rw [hemp, Finset.card_empty]
    unfold closedFormChordCountGe7
    simp [h_odd]

/-- **Positive Chord Supply Above `P_Lower` Handoff (`E ≥ 28 → 1 ≤ A_ge7(E)`) & Threeven `2×` Chord Doubling:** -/
theorem closedFormChordCountGe7_pos_and_threeven_doubling {E k : ℕ}
    (hEven : E % 2 = 0) (h28 : 28 ≤ E) (hk2 : 2 ≤ k) :
    1 ≤ closedFormChordCountGe7 E ∧
    closedFormChordCountGe7 (12 * k) = 2 * closedFormChordCountGe7 (12 * k + 4) ∧
    closedFormChordCountGe7 (12 * k + 6) + 1 = 2 * closedFormChordCountGe7 (12 * k + 8) := by
  have h_pos : 1 ≤ closedFormChordCountGe7 E := by
    unfold closedFormChordCountGe7
    have hnot14 : ¬ (E < 14) := by linarith
    have hk2' : 2 ≤ E / 12 := Nat.div_le_div_right (c := 12) h28
    simp [hEven, hnot14]
    split_ifs <;> {
      have h1 : 1 ≤ E / 12 := by linarith
      have h21 : 1 ≤ 2 * (E / 12) := by linarith
      have := Nat.sub_add_cancel h1
      have := Nat.sub_add_cancel h21
      linarith
    }
  have h_d1 : closedFormChordCountGe7 (12 * k) = 2 * closedFormChordCountGe7 (12 * k + 4) := by
    unfold closedFormChordCountGe7
    have hm2_0 : (12 * k) % 2 = 0 := by
      have h1 : 12 * k = (6 * k) * 2 := by ring
      rw [h1, Nat.mul_mod_left]
    have hm2_4 : (12 * k + 4) % 2 = 0 := by
      have h1 : 12 * k + 4 = (6 * k + 2) * 2 := by ring
      rw [h1, Nat.mul_mod_left]
    have hlt0 : ¬ (12 * k < 14) := by linarith
    have hlt4 : ¬ (12 * k + 4 < 14) := by linarith
    have hdiv0 : (12 * k) / 12 = k := Nat.mul_div_right k (by norm_num)
    have hdiv4 : (12 * k + 4) / 12 = k := by
      rw [add_comm, mul_comm 12 k, Nat.add_mul_div_right _ _ (by norm_num)]; norm_num
    have hm12_0 : (12 * k) % 12 = 0 := Nat.mul_mod_right 12 k
    have hm12_4 : (12 * k + 4) % 12 = 4 := by
      rw [add_comm, mul_comm 12 k, Nat.add_mul_mod_self_right]
    rw [hm2_0, hm2_4, hdiv0, hdiv4, hm12_0, hm12_4]
    simp [hlt0, hlt4]
  have h_d2 : closedFormChordCountGe7 (12 * k + 6) + 1 = 2 * closedFormChordCountGe7 (12 * k + 8) := by
    unfold closedFormChordCountGe7
    have hm2_6 : (12 * k + 6) % 2 = 0 := by
      have h1 : 12 * k + 6 = (6 * k + 3) * 2 := by ring
      rw [h1, Nat.mul_mod_left]
    have hm2_8 : (12 * k + 8) % 2 = 0 := by
      have h1 : 12 * k + 8 = (6 * k + 4) * 2 := by ring
      rw [h1, Nat.mul_mod_left]
    have hlt6 : ¬ (12 * k + 6 < 14) := by linarith
    have hlt8 : ¬ (12 * k + 8 < 14) := by linarith
    have hdiv6 : (12 * k + 6) / 12 = k := by
      rw [add_comm, mul_comm 12 k, Nat.add_mul_div_right _ _ (by norm_num)]; norm_num
    have hdiv8 : (12 * k + 8) / 12 = k := by
      rw [add_comm, mul_comm 12 k, Nat.add_mul_div_right _ _ (by norm_num)]; norm_num
    have hm12_6 : (12 * k + 6) % 12 = 6 := by
      rw [add_comm, mul_comm 12 k, Nat.add_mul_mod_self_right]
    have hm12_8 : (12 * k + 8) % 12 = 8 := by
      rw [add_comm, mul_comm 12 k, Nat.add_mul_mod_self_right]
    rw [hm2_6, hm2_8, hdiv6, hdiv8, hm12_6, hm12_8]
    simp [hlt6, hlt8]
    have h1 : 1 ≤ 2 * k := by linarith
    simpa using Nat.sub_add_cancel h1
  exact ⟨h_pos, h_d1, h_d2⟩

/-- `SpecSheet 3.0` §6 worked crosswalk: `E = 72 = 2^3 * 9` routes to `(.E8_Pos, .UQ_PureSquare)` (cell `27`),
    and `E = 96 = 2^5 * 3` routes to `(.E8_Neg, .UP_Singleton)` (cell `31`). -/
theorem cc6_even36_cell_72_and_96 :
    classifyEven36Cell 72 = (.E8_Pos, .UQ_PureSquare) ∧
    classifyEven36Cell 96 = (.E8_Neg, .UP_Singleton) := by
  exact ⟨rfl, rfl⟩

/-- **`Step165` 36-Cell Mod-4 Parity Vacuity Theorem:**
    For every `E ≥ 1`, `(even36CellIndex E).1 ∉ {6, 9, 18, 21, 30, 33}` because odd neutral core `U = 1`
    and odd pure squares `U = m^2` satisfy `U % 4 = 1`, leaving all six `(Neg, U0_Neutral)` and `(Neg, UQ_PureSquare)` cells empty. -/
theorem even36CellIndex_not_mem_six_vacuous_cells {E : ℕ} (hE : 1 ≤ E) :
    (even36CellIndex E).1 ∉ ({6, 9, 18, 21, 30, 33} : Finset ℕ) := by
  set α := evenTwoAdicDepth E
  set U := evenOddCore E
  obtain ⟨hd, hnot⟩ :=
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hE (by norm_num : 2 ≤ 2)
  have hmul : 2 ^ α * U = E := Nat.mul_div_cancel' hd
  have hU1 : 1 ≤ U := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hmul
    linarith
  have hU_odd : U % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one U with h0 | h1
    · exfalso
      apply hnot
      rw [pow_succ]
      conv_rhs => rw [← hmul]
      exact mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero h0)
    · exact h1
  have h_u0_mod4 : U ≤ 1 → U % 4 = 1 := fun hle => by
    have hU_eq1 : U = 1 := le_antisymm hle hU1
    rw [hU_eq1]
  have h_sq_mod4 : ¬ (U ≤ 1) →
      (RSC_canonicalDefinitions.indexedRSC5Of U).k = 0 →
      (RSC_canonicalDefinitions.indexedRSC5Of U).ell = 0 → U % 4 = 1 := by
    intro _ hk0 hell0
    set D := PrimeEX.DehydratingPrimeEx.dehydrateNat U
    have hk_all : ∀ p ∈ D.support, D.linMap p = 0 := Finset.sum_eq_zero_iff.mp hk0
    have hl_all : ∀ p ∈ D.support, D.cbMap p = 0 := Finset.sum_eq_zero_iff.mp hell0
    have hR1 : PrimeEX.RehydratingPrimeEx.rehydrateR D = 1 :=
      Finset.prod_eq_one fun p hp => by rw [hk_all p hp, pow_zero]
    have hC1 : PrimeEX.RehydratingPrimeEx.rehydrateC D = 1 :=
      Finset.prod_eq_one fun p hp => by rw [hl_all p hp, pow_zero]
    have hreh := PrimeEX.RehydratingPrimeEx.rehydrateValue_dehydrateNat_eq hU1
    unfold PrimeEX.RehydratingPrimeEx.rehydrateValue at hreh
    rw [hR1, hC1, one_mul, one_pow, mul_one] at hreh
    set m := PrimeEX.RehydratingPrimeEx.rehydrateS D
    have hm_odd : m % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
      · exfalso
        have h0 : (m ^ 2) % 2 = 0 := by rw [sq, Nat.mul_mod, hm0]
        rw [hreh, hU_odd] at h0; norm_num at h0
      · exact hm1
    have hm_eq : m = 2 * (m / 2) + 1 := by
      have hdm := Nat.div_add_mod m 2; rw [hm_odd] at hdm; linarith
    have hsq4 : m ^ 2 = 1 + (m / 2 * (m / 2 + 1)) * 4 := by
      conv_lhs => rw [hm_eq]
      ring
    rw [← hreh, hsq4, Nat.add_mul_mod_self_right]
  have h_not_dead :
      let c := classifyEven36Cell E
      ¬ ((c.1 = .E2_Neg ∨ c.1 = .E4_Neg ∨ c.1 = .E8_Neg) ∧
         (c.2 = .U0_Neutral ∨ c.2 = .UQ_PureSquare)) := by
    dsimp only
    rintro ⟨hdc, hoc⟩
    have hm4 : U % 4 = 1 := by
      dsimp only [classifyEven36Cell] at hoc
      change (if U ≤ 1 then OddCoreClass6.U0_Neutral else _) = _ ∨ _ at hoc
      by_cases hu_le : U ≤ 1
      · exact h_u0_mod4 hu_le
      · rw [ite_eq_right hu_le] at hoc
        set I := RSC_canonicalDefinitions.indexedRSC5Of U
        change (if (I.j == 0 && I.ell == 0) = true then _ else _) = _ ∨ _ at hoc
        by_cases hje : (I.j == 0 && I.ell == 0) = true
        · rw [ite_eq_left hje] at hoc
          by_cases hk1 : (I.k == 1) = true
          · rw [ite_eq_left hk1] at hoc; rcases hoc with h | h <;> cases h
          · rw [ite_eq_right hk1] at hoc; rcases hoc with h | h <;> cases h
        · rw [ite_eq_right hje] at hoc
          by_cases hkl : (I.k == 0 && I.ell == 0) = true
          · rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hkl
            exact h_sq_mod4 hu_le hkl.1 hkl.2
          · rw [ite_eq_right hkl] at hoc
            by_cases hk0 : (I.k == 0) = true
            · rw [ite_eq_left hk0] at hoc; rcases hoc with h | h <;> cases h
            · rw [ite_eq_right hk0] at hoc; rcases hoc with h | h <;> cases h
    dsimp only [classifyEven36Cell] at hdc
    change (if (α == 1) = true then (if (U % 4 == 1) = true then DyadicChiral6.E2_Pos else .E2_Neg)
      else if (α == 2) = true then (if (U % 4 == 1) = true then .E4_Pos else .E4_Neg)
      else (if (U % 4 == 1) = true then .E8_Pos else .E8_Neg)) = _ ∨ _ at hdc
    have hm4b : (U % 4 == 1) = true := beq_iff_eq.mpr hm4
    rw [ite_eq_left hm4b, ite_eq_left hm4b, ite_eq_left hm4b] at hdc
    by_cases ha1 : (α == 1) = true
    · rw [ite_eq_left ha1] at hdc; rcases hdc with h | h | h <;> cases h
    · rw [ite_eq_right ha1] at hdc
      by_cases ha2 : (α == 2) = true
      · rw [ite_eq_left ha2] at hdc; rcases hdc with h | h | h <;> cases h
      · rw [ite_eq_right ha2] at hdc; rcases hdc with h | h | h <;> cases h
  dsimp only at h_not_dead
  unfold even36CellIndex
  generalize hcell : classifyEven36Cell E = cell at h_not_dead ⊢
  rcases cell with ⟨dc, oc⟩
  cases dc <;> cases oc <;> simp_all

end

end ExactFlickerTheorem.ExactSpecies.SixRail_EvenSpecies
