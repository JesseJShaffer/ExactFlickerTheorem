module

public import TwinPrimes.Research.InductiveFq.QuantitativeFqFloor
public import TwinPrimes.Research.InductiveFq.ThreeZoneAbelSplit
public import TwinPrimes.Research.WakeBitmap.TwinWakePhiBetaCapstone
public import TwinPrimes.Research.WakeBitmap.AntiShadowWakeLockout
public import TwinPrimes.Research.WakeBitmap.UniversalWOrthLaplaceNegativity
public import TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge
public import TwinPrimes.TwinWaveFunctions
public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.TwinInductiveFqFloor

@[expose] public section

open TwinWakeAndBitmapRuns PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge
open TwinPrimes.TwinWaveFunctions

/-- The signed step needing proof on the physical lift. Both cycles use the same tilt.
    The first inequality retains every short and middle cell, plus the negative far tail.
    The second pays for the entire positive far tail AND the inherited covariance allowance.
    Both weights are positive even when the new energy vanishes. -/
def OneStep (X Y : GapCycle) (p : ℕ) (l β : ℚ) : Prop :=
  ∃ (u v : ℕ) (r γ a b : ℚ), 0 < u ∧ 0 < v ∧ u+v < twinArcA p ∧
    0 < r ∧ r < 1 ∧ 0 < γ ∧ 0 < a ∧ 0 < b ∧
    signedRest Y l p ≤ γ * gapCov X l +
      energy Y l * (a * (finiteF p p r / (1-r^p)) + b * shortCov p u v) ∧
    zoneRPos Y l p + γ * (β * energy X l) ≤ β * energy Y l +
      energy Y l * (a * floorMass p r + b * (4/(p-2:ℚ)^2))

variable {n₀ n : ℕ} {D : ℕ → GapCycle} {μ : ℕ → ℚ} {l β : ℚ}

theorem inductive_step (h17 : 17 ≤ genPrimeAt (n+1))
    (prev : gapCov (D n) l ≤ β * energy (D n) l)
    (step : OneStep (D n) (D (n+1)) (genPrimeAt (n+1)) l β) :
    gapCov (D (n+1)) l ≤ β * energy (D (n+1)) l := by
  let p := genPrimeAt (n+1)
  have hp : p.Prime := genPrimeAt_prime _
  have h5 : 5 ≤ p := le_trans (by norm_num : 5 ≤ (17:ℕ)) h17
  obtain ⟨u,v,r,γ,a,b,hu,hv,hs,hr,hr1,hγ,ha,hb,hmain,hpay⟩ := step
  have hf := finiteF_quantitative_floor hp h5 hr hr1
  rw [neg_mul] at hf
  change _ ≤ -floorMass p r at hf
  have hw : a * (finiteF p p r / (1-r^p)) + b * shortCov p u v ≤
      -(a * floorMass p r + b * (4/(p-2:ℚ)^2)) := by
    rw [(short_pair_laws hp h5 hu hv hs).1,neg_div,neg_add,← mul_neg,← mul_neg]
    exact add_le_add (mul_le_mul_of_nonneg_left hf ha.le) le_rfl
  have hE : 0 ≤ energy (D (n+1)) l := sq_nonneg _
  have hcost := mul_le_mul_of_nonneg_left hw hE
  have hold := mul_le_mul_of_nonneg_left prev hγ.le
  rw [incoming_split D l n h5]
  dsimp only [p] at hcost
  linarith only [hmain,hpay,hcost,hold]

/-- GUARD-02. The base is a separate assertion over the whole operating interval. -/
def BasePass (n₀ : ℕ) (D : ℕ → GapCycle) (μ : ℕ → ℚ) (β : ℚ) : Prop :=
  ∀ l : ℚ, 0 ≤ l → l * μ n₀ ≤ 13/20 → gapCov (D n₀) l ≤ β * energy (D n₀) l

/-- GUARD-03. The incoming prime acts on the transition to the next cycle. -/
def Transfer (n₀ : ℕ) (D : ℕ → GapCycle) (μ : ℕ → ℚ) (β : ℚ) : Prop :=
  ∀ n, n₀ ≤ n → ∀ l : ℚ, 0 ≤ l → l * μ (n+1) ≤ 13/20 →
    OneStep (D n) (D (n+1)) (genPrimeAt (n+1)) l β

theorem pass_of_inductive_transfer (anchor : 17 ≤ genPrimeAt n₀)
    (hm : ∀ i, n₀ ≤ i → μ i ≤ μ (i+1))
    (base : BasePass n₀ D μ β) (step : Transfer n₀ D μ β) :
    TwinSeamCNegativeAssocPass n₀ D μ β := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ i hi ih =>
    intro l hl ht
    have hold := (mul_le_mul_of_nonneg_left (hm i hi) hl).trans ht
    exact inductive_step (anchor.trans (genPrimeAt_strictMono.monotone (Nat.le.step hi)))
      (ih l hl hold) (step i hi l hl ht)

/-- The transfer may run at a stricter coefficient, in particular zero.
    The evolution and the readout still use the production coefficient. -/
theorem twin_of_inductive_transfer {α : ℚ} (anchor : 17 ≤ genPrimeAt n₀)
    (H : WakeEvolution n₀ D μ β) (window : WindowReadout n₀ D μ β)
    (budget : α ≤ β) (base : BasePass n₀ D μ α) (step : Transfer n₀ D μ α) :
    ∀ K : ℕ, ∃ k, K ≤ k ∧ IsTwinPrimeSlot k ∧ Nat.Coprime (TwinMinus k) (TwinPlus k) := by
  have hm (i : ℕ) (hi : n₀ ≤ i) : μ i ≤ μ (i+1) := by
    rw [H.next i hi]
    exact mul_le_of_le_one_left (H.pos _ (Nat.le.step hi)).le (sub_le_self _ (by positivity))
  have pass := pass_of_inductive_transfer anchor hm base step
  apply twin_wake_phi_beta_capstone H _ window
  intro n hn l hl ht
  exact (pass n hn l hl ht).trans (mul_le_mul_of_nonneg_right budget (sq_nonneg _))

end
end ExactFlickerTheorem.Research.TwinInductiveFqFloor
