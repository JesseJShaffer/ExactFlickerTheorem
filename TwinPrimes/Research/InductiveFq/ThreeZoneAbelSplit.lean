module

public import TwinPrimes.Research.WakeBitmap.TwinWakePhiBetaCapstone
public import TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge
public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.TwinInductiveFqFloor

@[expose] public section

open Finset TwinWakeAndBitmapRuns PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge

/-- Tail thresholds are A = a + 1 and B = b + 1. -/
abbrev zoneS (p a b : ℕ) := a+b+2 < twinArcA p
abbrev zoneM (p a b : ℕ) := twinArcA p ≤ a+b+2 ∧ a+b+2 < twinArcB p
abbrev zoneR (p a b : ℕ) := twinArcB p ≤ a+b+2

variable {p : ℕ}

theorem zone_partition (hp : p.Prime) (h5 : 5 ≤ p) (a b : ℕ) :
    (zoneS p a b ∨ zoneM p a b ∨ zoneR p a b) ∧
    ¬ (zoneS p a b ∧ zoneM p a b) ∧ ¬ (zoneS p a b ∧ zoneR p a b) ∧
    ¬ (zoneM p a b ∧ zoneR p a b) := by
  have hab := (twin_arc_spans_exact_laws hp h5).2.2.2.1
  rcases lt_or_ge (a+b+2) (twinArcA p) with h|h
  · simp [zoneS,zoneM,zoneR,h,h.not_ge,(h.trans hab).not_ge]
  rcases lt_or_ge (a+b+2) (twinArcB p) with g|g
  · simp [zoneS,zoneM,zoneR,h.not_gt,h,g,g.not_ge]
  · simp [zoneS,zoneM,zoneR,h.not_gt,g,g.not_gt]

def zoneSum (D : GapCycle) (l : ℚ) (Z : ℕ → ℕ → Prop)
    [∀ a b, Decidable (Z a b)] (f : ℚ → ℚ) : ℚ :=
  ∑ a ∈ range D.K, ∑ b ∈ range D.K, if Z a b then f (cell D l a b) else 0

abbrev zoneSumS (D : GapCycle) (l : ℚ) (p : ℕ) := zoneSum D l (zoneS p)
abbrev zoneSumM (D : GapCycle) (l : ℚ) (p : ℕ) := zoneSum D l (zoneM p)
abbrev zoneSumR (D : GapCycle) (l : ℚ) (p : ℕ) := zoneSum D l (zoneR p)

theorem sum_split (hp : p.Prime) (h5 : 5 ≤ p) (D : GapCycle) (l : ℚ) (f : ℚ → ℚ) :
    (∑ a ∈ range D.K, ∑ b ∈ range D.K, f (cell D l a b)) =
      zoneSumS D l p f + zoneSumM D l p f + zoneSumR D l p f := by
  simp only [zoneSumS,zoneSumM,zoneSumR,zoneSum,← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  obtain ⟨h,hsm,hsr,hmr⟩ := zone_partition hp h5 a b
  rcases h with s|m|r
  · rw [ite_eq_left s,ite_eq_right (fun m => hsm ⟨s,m⟩),ite_eq_right (fun r => hsr ⟨s,r⟩)]
    simp
  · rw [ite_eq_right (fun s => hsm ⟨s,m⟩),ite_eq_left m,ite_eq_right (fun r => hmr ⟨m,r⟩)]
    simp
  · rw [ite_eq_right (fun s => hsr ⟨s,r⟩),ite_eq_right (fun m => hmr ⟨m,r⟩),ite_eq_left r]
    simp

def energy (D : GapCycle) (l : ℚ) := (moment D l - 1)^2
def betaS (D : GapCycle) (l : ℚ) (p : ℕ) (f : ℚ → ℚ) := zoneSumS D l p f / energy D l
def betaM (D : GapCycle) (l : ℚ) (p : ℕ) (f : ℚ → ℚ) := zoneSumM D l p f / energy D l
def betaR (D : GapCycle) (l : ℚ) (p : ℕ) (f : ℚ → ℚ) := zoneSumR D l p f / energy D l

theorem beta_eff_three_zone_split (hp : p.Prime) (h5 : 5 ≤ p) (D : GapCycle) (l : ℚ) :
    gapCov D l = zoneSumS D l p id + zoneSumM D l p id + zoneSumR D l p id ∧
    betaEff D l =
      (betaS D l p (min 0) + betaM D l p (min 0) + betaR D l p (min 0)) +
      (betaS D l p (max 0) + betaM D l p (max 0) + betaR D l p (max 0)) := by
  constructor
  · rw [survival_tail_abel]
    exact sum_split hp h5 D l id
  · rw [beta_eff_split]
    unfold betaPart betaS betaM betaR energy
    rw [sum_split hp h5 D l (min 0),sum_split hp h5 D l (max 0)]
    simp only [add_div]

/-- GUARD-01. Positive short cells of a cumulative cycle stay in this sum. -/
def signedRest (D : GapCycle) (l : ℚ) (p : ℕ) :=
  zoneSumS D l p id + zoneSumM D l p id + zoneSumR D l p (min 0)

def zoneRPos (D : GapCycle) (l : ℚ) (p : ℕ) := zoneSumR D l p (max 0)

theorem incoming_split (D : ℕ → GapCycle) (l : ℚ) (n : ℕ) (h5 : 5 ≤ genPrimeAt (n+1)) :
    let p := genPrimeAt (n+1)
    gapCov (D (n+1)) l = signedRest (D (n+1)) l p + zoneRPos (D (n+1)) l p := by
  dsimp only
  rw [(beta_eff_three_zone_split (genPrimeAt_prime (n+1)) h5 _ _).1]
  unfold signedRest zoneRPos
  rw [add_assoc (_ + _)]
  congr 1
  simp only [zoneSumR,zoneSum,← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split <;> simp [min_add_max]

end
end ExactFlickerTheorem.Research.TwinInductiveFqFloor
