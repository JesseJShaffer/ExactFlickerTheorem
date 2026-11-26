module

public import FTDM_Orthogonal_WaveModulator.PseudoRSCBridge
public import FlickerWaveform.Evolution.PseudoLucasLimiters

set_option autoImplicit false

namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.PseudoFTDMWaveform

@[expose] public section

structure PseudoFTDMSample where
  n : ℕ
  rankA : ℕ
  rankB : ℕ
  pseudoSpecies : ExactSpecies.PseudoExactSpeciesDefinitions.PseudoSpecies9
  deriving DecidableEq, Repr

/-- Classifies `PseudoSpecies9` directly from FTDM triadic channel energies `(k, B, ell)` (`j = 0 ↔ B = 0`). -/
def classifyCoarse9FromTriadicTriple (k B ell : ℕ) :
    ExactSpecies.PseudoExactSpeciesDefinitions.PseudoSpecies9 :=
  if k == 0 && B == 0 && ell == 0 then .PS_UNIT
  else if B == 0 && ell == 0 then (if k == 1 then .PS_PA else .PS_PB)
  else if k == 0 && ell == 0 then .PS_SQ
  else if k == 0 && B == 0 then .PS_C
  else if ell == 0 then .PS_P_SQ
  else if B == 0 then .PS_P_C
  else if k == 0 then .PS_SQ_C
  else .PS_P_SQ_C

/-- Computable FTDM band-decoded `PseudoFTDMSample` constructor (`v1.5.5` Carrier Continuity Lock). -/
def decodePseudoFTDMSample (n : ℕ) : PseudoFTDMSample :=
  let (k, B, ell) := PseudoRSCBridge.ftdmTriadicRankTriple n
  { n := n
    rankA := k + B + 2 * ell
    rankB := k + ell + Topologies.Domains.NaturalNumbers.natMin 1 (B + ell)
    pseudoSpecies := classifyCoarse9FromTriadicTriple k B ell }

theorem pseudoFTDMSample_chain2_bounded_by_lucasCap {lo hi : ℕ} (hlo : 2 ≤ lo) :
    ((Finset.Icc lo hi).filter
      (fun n => ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ)).card ≤
    FlickerWaveform.Evolution.PseudoLucasLimiters.pseudoSquareIntervalCap lo hi :=
  FlickerWaveform.Evolution.PseudoLucasLimiters.chain2PseudoSquare_card_le_pseudoSquareIntervalCap hlo

private theorem sqInd_eq_zero_iff_sqExp_eq_zero (e : ℕ) :
    ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd e = 0 ↔
      ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp e = 0 := by
  unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd Topologies.Domains.NaturalNumbers.natMin
  rcases eq_or_lt_of_le (Nat.zero_le (ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp e)) with h0 | hpos
  · rw [← h0]
  · rw [Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt hpos), Nat.sub_zero]
    exact ⟨fun h => absurd h (by norm_num), fun h => absurd h (Nat.ne_of_gt hpos)⟩

theorem decodePseudoFTDMSample_sound {n : ℕ} (hn : 1 ≤ n) :
    let S := decodePseudoFTDMSample n
    let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
    S.rankA = ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelA I ∧
    S.rankB = ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB I ∧
    S.pseudoSpecies = ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n := by
  have hrec := PseudoRSCBridge.ftdmTriadicRankTriple_recovers_modelA_and_modelB hn
  dsimp only [decodePseudoFTDMSample] at hrec ⊢
  set t := PseudoRSCBridge.ftdmTriadicRankTriple n
  set I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
  have hk : t.1 = I.k := congrArg Prod.fst hrec.1
  have hB : t.2.1 = I.B := congrArg (fun p => p.2.1) hrec.1
  have hell : t.2.2 = I.ell := congrArg (fun p => p.2.2) hrec.1
  have hBj_iff : I.B = 0 ↔ I.j = 0 := by
    dsimp only [I, ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of]
    rw [Finset.sum_eq_zero_iff, Finset.sum_eq_zero_iff]
    exact forall₂_congr fun p _ => (sqInd_eq_zero_iff_sqExp_eq_zero _).symm
  have hBj_beq : (I.B == 0) = (I.j == 0) := by
    by_cases h0 : I.j = 0
    · simp [h0, hBj_iff.mpr h0]
    · have hB0 : I.B ≠ 0 := fun h => h0 (hBj_iff.mp h)
      simp [h0, hB0]
  refine ⟨hrec.2.1, hrec.2.2, ?_⟩
  rw [hk, hB, hell]
  unfold classifyCoarse9FromTriadicTriple
    ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf
    ExactSpecies.PseudoExactSpeciesDefinitions.presenceCoarse9Of
  change _ = (if I.k == 0 && I.j == 0 && I.ell == 0 then _ else _)
  rw [hBj_beq]

end

end ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.PseudoFTDMWaveform
