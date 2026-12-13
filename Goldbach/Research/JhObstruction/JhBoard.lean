module

public import FlickerWaveform.ExactFlicker
public import FlickerWaveform.PrefixCoset_Definition
public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
public import LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
public import LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
public import Topologies.CoordinateGridTopology
public import Operations.OMC.OMC5iBER_Definition
public import Operations.OMC.QuotientWaveShearCRT
public import Operations.OvercomingSelbergParity
public import LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge
public import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
public import LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
public import LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

open Topologies.ModularTopologies FlickerWaveform.PrefixCoset_Definition
open LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
open LimitsAndBounds.CompositeKnowledgeRules LimitsAndBounds.LPFownershipRules
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion PrimePulseGenerator.PrimeWavePulseGeneratorSource

/-- Half-open concatenation of h marked waves. The frozen prefix has index zero. -/
def spanW (W t h : ℕ) := Finset.Ico (t * W) ((t + h) * W)

def Blocked (W t h : ℕ) : Prop := ∀ x ∈ spanW W t h, ¬ Nat.Prime x

instance instBlocked (W t h : ℕ) : Decidable (Blocked W t h) := by
  unfold Blocked
  infer_instance

theorem blocked_iff_waves {W t h : ℕ} (hW : 0 < W) :
    Blocked W t h ↔ ∀ i < h, waveIsDead W 0 (t + i) := by
  constructor
  · intro hb i hi x hx
    simp only [waveInterval, add_zero, Finset.mem_Ico] at hx
    refine hb x (Finset.mem_Ico.mpr ⟨le_trans (Nat.mul_le_mul_right W
      (Nat.le_add_right t i)) hx.1, lt_of_lt_of_le hx.2 ?_⟩)
    exact Nat.mul_le_mul_right W (by linarith)
  · intro ha x hx
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hx
    have hlo := (Nat.le_div_iff_mul_le hW).mpr hl
    have hhi := (Nat.div_lt_iff_lt_mul hW).mpr hu
    have he : t + (x / W - t) = x / W := Nat.add_sub_of_le hlo
    apply ha (x / W - t) (by linarith) x
    simp only [waveInterval, add_zero, he, Finset.mem_Ico]
    exact ⟨Nat.div_mul_le_self x W, (Nat.div_lt_iff_lt_mul hW).mp (Nat.lt_succ_self _)⟩

/-- A factorial multiple forces a finite obstruction for every fixed ruler and height.
The offset starts at W, so the exceptional remainder 1 is never used. -/
theorem factorial_obstruction {W : ℕ} (hW : 2 ≤ W) (h : ℕ) :
    ∃ t, 1 ≤ t ∧ Blocked W t h := by
  let a := ((h + 1) * W).factorial
  refine ⟨a + 1, Nat.succ_pos _, ?_⟩
  intro x hx hp
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hx
  have ha : 0 < a := Nat.factorial_pos _
  have hpos : 0 < a * W := Nat.mul_pos ha (by linarith)
  have hlo : W ≤ x - a * W := Nat.le_sub_of_add_le (by nlinarith)
  have hid := Nat.sub_add_cancel (show a * W ≤ x by nlinarith)
  have hd : x - a * W ∣ a := Nat.dvd_factorial (by linarith) (by nlinarith)
  have hdx : x - a * W ∣ x := by
    have hh := dvd_add (dvd_refl (x - a * W)) (dvd_mul_of_dvd_left hd W)
    rwa [hid] at hh
  rcases hp.eq_one_or_self_of_dvd _ hdx with he | he <;> linarith

/-- First positive start. The value zero is reserved for invalid W or h. -/
def Jh (W h : ℕ) : ℕ :=
  if hw : 2 ≤ W ∧ 0 < h then Nat.find (factorial_obstruction hw.1 h) else 0

theorem first_obstruction {W h : ℕ} (hw : 2 ≤ W) (hh : 0 < h) :
    1 ≤ Jh W h ∧ Blocked W (Jh W h) h ∧
    ∀ t, 1 ≤ t → t < Jh W h → ¬ Blocked W t h := by
  rw [Jh, dite_eq_left ⟨hw, hh⟩]
  have he := factorial_obstruction hw h
  exact ⟨(Nat.find_spec he).1, (Nat.find_spec he).2,
    fun _ ht hlt hdead => Nat.find_min he hlt ⟨ht, hdead⟩⟩

theorem Jh_eq_of_first {W h t : ℕ} (hw : 2 ≤ W) (hh : 0 < h)
    (ht : 1 ≤ t) (hb : Blocked W t h)
    (hprev : ∀ j, 1 ≤ j → j < t → ¬ Blocked W j h) : Jh W h = t := by
  obtain ⟨hp, hd, hm⟩ := first_obstruction hw hh
  exact le_antisymm (le_of_not_gt (fun he => hm t ht he hb))
    (le_of_not_gt (fun he => hprev _ hp he hd))

def board (W t h : ℕ) : Finset ℕ := (spanW W t h).filter (fun x => x.Coprime W)

theorem board_grid {W t h x : ℕ} (hw : 0 < W) :
    x ∈ board W t h ↔ t ≤ x / W ∧ x / W < t + h ∧ x % W ∈ unitResidueFinset W := by
  have hc : x.Coprime W ↔ (x % W).Coprime W := by
    have he := coprime_add_mul_self (x % W) (x / W) W
    rwa [add_comm, mul_comm _ W, Nat.div_add_mod] at he
  simp only [board, spanW, Finset.mem_filter, Finset.mem_Ico, unitResidueFinset,
    Finset.mem_range, Nat.mod_lt _ hw, Nat.le_div_iff_mul_le hw, Nat.div_lt_iff_lt_mul hw,
    hc, true_and, and_assoc]

theorem address_mem {W t h i r : ℕ} (hi : i < h)
    (hr : r ∈ unitResidueFinset W) : (t + i) * W + r ∈ board W t h := by
  obtain ⟨hl, hc⟩ := Finset.mem_filter.mp hr
  have hlt := Finset.mem_range.mp hl
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by nlinarith, ?_⟩, ?_⟩
  · have hu := Nat.mul_le_mul_right W (show t + i + 1 ≤ t + h by linarith)
    nlinarith
  · rw [add_comm, coprime_add_mul_self]
    exact hc

theorem board_card {W : ℕ} (hw : 0 < W) (t h : ℕ) :
    (board W t h).card = h * W.totient := by
  let f : ℕ → ℕ × ℕ := fun x => (x / W, x % W)
  have hin : Function.Injective f := by
    intro x y he
    obtain ⟨hq, hr⟩ := Prod.mk.inj he
    have hd := Nat.div_add_mod x W
    rw [hq, hr, Nat.div_add_mod] at hd
    exact hd.symm
  have hi : (board W t h).image f = Finset.Ico t (t + h) ×ˢ unitResidueFinset W := by
    ext a
    rcases a with ⟨i,r⟩
    rw [Finset.mem_product, Finset.mem_Ico]
    constructor
    · intro ha
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ha
      obtain ⟨hq, hr⟩ := Prod.mk.inj he
      subst i r
      obtain ⟨h1,h2,h3⟩ := (board_grid hw).mp hx
      exact ⟨⟨h1,h2⟩,h3⟩
    · rintro ⟨⟨h1,h2⟩,hr⟩
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have he : f (W * i + r) = (i,r) := by
        simp only [f, Nat.mul_add_div hw, Nat.div_eq_of_lt hlt, add_zero, Nat.mul_add_mod,
          Nat.mod_eq_of_lt hlt]
      refine Finset.mem_image.mpr ⟨_, (board_grid hw).mpr ?_, he⟩
      obtain ⟨hq,hr'⟩ := Prod.mk.inj he
      rw [hq, hr']
      exact ⟨h1,h2,hr⟩
  rw [← Finset.card_image_of_injective _ hin, hi, Finset.card_product,
    unitResidueFinset_card_eq_totient, Nat.card_Ico, Nat.add_sub_cancel_left]

theorem board_lower {W t h x : ℕ} (hw : 2 ≤ W) (ht : 1 ≤ t) (hx : x ∈ board W t h) :
    W ≤ x ∧ 2 ≤ x := by
  have hl := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1
  have hb : W ≤ x := le_trans (by simpa using Nat.mul_le_mul_right W ht) hl
  exact ⟨hb, hw.trans hb⟩

/-- A composite ruler removes no prime inside the live waves. For W = 2 the
exceptional address 2 can instead be avoided by starting after the first mark. -/
theorem blocked_iff_board {W t h : ℕ} (hw : 2 ≤ W) (ht : 1 ≤ t)
    (hstart : ¬ Nat.Prime W ∨ 1 < t) :
    Blocked W t h ↔ ∀ x ∈ board W t h, IsProperComposite x := by
  constructor
  · exact fun hb x hx => ⟨(board_lower hw ht hx).2, hb x (Finset.mem_filter.mp hx).1⟩
  · intro ha x hx hp
    have hl := (Finset.mem_Ico.mp hx).1
    have hlt : W < x := by
      rcases hstart with h | h
      · have hle : W ≤ x := by nlinarith
        exact lt_of_le_of_ne hle (fun he => h (he.symm ▸ hp))
      · nlinarith
    exact (ha x (Finset.mem_filter.mpr ⟨hx, hp.coprime_iff_not_dvd.mpr
      (fun hd => (Nat.not_le_of_gt hlt) (Nat.le_of_dvd (by linarith) hd))⟩)).2 hp

end

end ExactFlickerTheorem.Research.FirstWave
