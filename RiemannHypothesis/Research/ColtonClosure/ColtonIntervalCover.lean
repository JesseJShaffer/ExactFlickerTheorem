module

public import RiemannHypothesis.Research.ColtonClosure.CoreBalance

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoard
@[expose] public section


open LimitsAndBounds.GPFownershipRules
def interval0 : Band := ⟨1053070,1161009,10243,13867001,13868376,10315,13964475,13965850⟩
theorem tested0 : bandTest interval0 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval1 : Band := ⟨1161009,1331983,10315,13964475,13965850,10416,14101209,14102584⟩
theorem tested1 : bandTest interval1 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval2 : Band := ⟨1331983,1614362,10416,14101209,14102584,10558,14293449,14294824⟩
theorem tested2 : bandTest interval2 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval3 : Band := ⟨1614362,2135799,10558,14293449,14294824,10765,14573686,14575062⟩
theorem tested3 : bandTest interval3 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval4 : Band := ⟨2135799,2996612,10765,14573686,14575062,11015,14912137,14913513⟩
theorem tested4 : bandTest interval4 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval5 : Band := ⟨2996612,4677428,11015,14912137,14913513,11344,15357538,15358915⟩
theorem tested5 : bandTest interval5 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval6 : Band := ⟨4677428,7969681,11344,15357538,15358915,11738,15890936,15892314⟩
theorem tested6 : bandTest interval6 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval7 : Band := ⟨7969681,15365455,11738,15890936,15892314,12223,16547530,16548909⟩
theorem tested7 : bandTest interval7 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval8 : Band := ⟨15365455,31662087,12223,16547530,16548909,12757,17270461,17271841⟩
theorem tested8 : bandTest interval8 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval9 : Band := ⟨31662087,65242958,12757,17270461,17271841,13291,17993392,17994772⟩
theorem tested9 : bandTest interval9 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval10 : Band := ⟨65242958,117437324,13291,17993392,17994772,13725,18580942,18582324⟩
theorem tested10 : bandTest interval10 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval11 : Band := ⟨117437324,213501054,13725,18580942,18582324,14166,19177969,19179352⟩
theorem tested11 : bandTest interval11 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval12 : Band := ⟨213501054,353077368,14166,19177969,19179352,14538,19681584,19682967⟩
theorem tested12 : bandTest interval12 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval13 : Band := ⟨353077368,545663947,14538,19681584,19682967,14859,20116154,20117538⟩
theorem tested13 : bandTest interval13 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval14 : Band := ⟨545663947,785756083,14859,20116154,20117538,15129,20481681,20483065⟩
theorem tested14 : bandTest interval14 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval15 : Band := ⟨785756083,1081765407,15129,20481681,20483065,15365,20801179,20802563⟩
theorem tested15 : bandTest interval15 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval16 : Band := ⟨1081765407,1474541683,15365,20801179,20802563,15594,21111199,21112585⟩
theorem tested16 : bandTest interval16 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval17 : Band := ⟨1474541683,2030029701,15594,21111199,21112585,15830,21430697,21432083⟩
theorem tested17 : bandTest interval17 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval18 : Band := ⟨2030029701,2767109575,15830,21430697,21432083,16059,21740718,21742104⟩
theorem tested18 : bandTest interval18 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval19 : Band := ⟨2767109575,4576107459,16059,21740718,21742104,16430,22242978,22244365⟩
theorem tested19 : bandTest interval19 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval20 : Band := ⟨4576107459,8186900113,16430,22242978,22244365,16860,22825114,22826501⟩
theorem tested20 : bandTest interval20 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval21 : Band := ⟨8186900113,19144267689,16860,22825114,22826501,17487,23673948,23675337⟩
theorem tested21 : bandTest interval21 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval22 : Band := ⟨19144267689,65238314560,17487,23673948,23675337,18393,24900493,24901884⟩
theorem tested22 : bandTest interval22 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval23 : Band := ⟨65238314560,431551450814,18393,24900493,24901884,19789,26790402,26791795⟩
theorem tested23 : bandTest interval23 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval24 : Band := ⟨431551450814,7409723808931,19789,26790402,26791795,21889,29633388,29634785⟩
theorem tested24 : bandTest interval24 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval25 : Band := ⟨7409723808931,862669684730981,21889,29633388,29634785,25403,34390650,34392055⟩
theorem tested25 : bandTest interval25 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval26 : Band := ⟨862669684730981,6342403354124168100,25403,34390650,34392055,31979,43293257,43294674⟩
theorem tested26 : bandTest interval26 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval27 : Band := ⟨6342403354124168100,10056513843978413408819926704,31979,43293257,43294674,47627,64477562,64479010⟩
theorem tested27 : bandTest interval27 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval28 : Band := ⟨10056513843978413408819926704,131652671352977394042714975366754317821999095706538797264706374519259045259547155,47627,64477562,64479010,136269,184481344,184482965⟩
theorem tested28 : bandTest interval28 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
def interval29 : Band := ⟨131652671352977394042714975366754317821999095706538797264706374519259045259547155,0,136269,184481344,184482965,0,0,0⟩
theorem tested29 : bandTest interval29 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
theorem fromBand29 : ColtonFrom 131652671352977394042714975366754317821999095706538797264706374519259045259547155 := cover_last tested29 rfl
theorem fromBand28 : ColtonFrom 10056513843978413408819926704 := cover_step tested28 fromBand29
theorem fromBand27 : ColtonFrom 6342403354124168100 := cover_step tested27 fromBand28
theorem fromBand26 : ColtonFrom 862669684730981 := cover_step tested26 fromBand27
theorem fromBand25 : ColtonFrom 7409723808931 := cover_step tested25 fromBand26
theorem fromBand24 : ColtonFrom 431551450814 := cover_step tested24 fromBand25
theorem fromBand23 : ColtonFrom 65238314560 := cover_step tested23 fromBand24
theorem fromBand22 : ColtonFrom 19144267689 := cover_step tested22 fromBand23
theorem fromBand21 : ColtonFrom 8186900113 := cover_step tested21 fromBand22
theorem fromBand20 : ColtonFrom 4576107459 := cover_step tested20 fromBand21
theorem fromBand19 : ColtonFrom 2767109575 := cover_step tested19 fromBand20
theorem fromBand18 : ColtonFrom 2030029701 := cover_step tested18 fromBand19
theorem fromBand17 : ColtonFrom 1474541683 := cover_step tested17 fromBand18
theorem fromBand16 : ColtonFrom 1081765407 := cover_step tested16 fromBand17
theorem fromBand15 : ColtonFrom 785756083 := cover_step tested15 fromBand16
theorem fromBand14 : ColtonFrom 545663947 := cover_step tested14 fromBand15
theorem fromBand13 : ColtonFrom 353077368 := cover_step tested13 fromBand14
theorem fromBand12 : ColtonFrom 213501054 := cover_step tested12 fromBand13
theorem fromBand11 : ColtonFrom 117437324 := cover_step tested11 fromBand12
theorem fromBand10 : ColtonFrom 65242958 := cover_step tested10 fromBand11
theorem fromBand9 : ColtonFrom 31662087 := cover_step tested9 fromBand10
theorem fromBand8 : ColtonFrom 15365455 := cover_step tested8 fromBand9
theorem fromBand7 : ColtonFrom 7969681 := cover_step tested7 fromBand8
theorem fromBand6 : ColtonFrom 4677428 := cover_step tested6 fromBand7
theorem fromBand5 : ColtonFrom 2996612 := cover_step tested5 fromBand6
theorem fromBand4 : ColtonFrom 2135799 := cover_step tested4 fromBand5
theorem fromBand3 : ColtonFrom 1614362 := cover_step tested3 fromBand4
theorem fromBand2 : ColtonFrom 1331983 := cover_step tested2 fromBand3
theorem fromBand1 : ColtonFrom 1161009 := cover_step tested1 fromBand2
theorem fromBand0 : ColtonFrom 1053070 := cover_step tested0 fromBand1

theorem colton_tail_with_square_saving (n : ℕ) (hn : 1053070 ≤ n) :
    n.primeCounting + 2 * (∑ d ∈ cores3.keys,
      ((n/d).sqrt.primesLE \ (gpfOf d).primesLE).card) ≤ 2 * countRefactorableNat n :=
  fromBand0 n hn

end
end ExactFlickerTheorem.Research.PegBoard
