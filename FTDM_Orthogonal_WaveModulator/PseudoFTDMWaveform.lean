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

theorem pseudoFTDMSample_chain2_bounded_by_lucasCap {lo hi : ℕ} (hlo : 2 ≤ lo) :
    ((Finset.Icc lo hi).filter
      (fun n => ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ)).card ≤
    FlickerWaveform.Evolution.PseudoLucasLimiters.pseudoSquareIntervalCap lo hi :=
  FlickerWaveform.Evolution.PseudoLucasLimiters.chain2PseudoSquare_card_le_pseudoSquareIntervalCap hlo

end

end ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.PseudoFTDMWaveform
