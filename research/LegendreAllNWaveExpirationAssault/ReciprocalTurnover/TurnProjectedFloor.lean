import TurnRelative
import TurnGram
import TurnMoments
import TurnCompensation
import TurnHeadOnly

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar

variable {N W b : ℕ}

def projectedDebit (N W b : ℕ) :=
  strikeLinear (lowerSign N) (pulse1Survivors W N b) (gapPrimes b N.sqrt)

def triprimeReturn (N W b : ℕ) :=
  ∑ q ∈ gapPrimes b N.sqrt, strikeMass (singleReturn N q) (pulse1Survivors W N b) q

/-- Projecting all early strike prices to the lower bank loses
    exactly the singleton returns, with each late label counted once. -/
theorem projected_balance (hW : 2 ∣ W) (hb : N < (b+1)^3)
    (h1 : 1 ≤ b) (hc : b ≤ N.sqrt) :
    (((unitShell W N).filter Nat.Prime).card:ℤ) + projectedDebit N W b =
      turnSupply N W b + triprimeReturn N W b := by
  rw [turn_supply_exact hW hb h1 hc,add_assoc,projectedDebit,triprimeReturn,
    strikeLinear,strikeLinear,←sum_add_distrib]
  congr 1
  exact sum_congr rfl fun q hq => (single_return_exact (Subset.refl _) hb h1 hc hq).symm

theorem projected_floor (hW : 2 ∣ W) (hb : N < (b+1)^3)
    (h1 : 1 ≤ b) (hc : b ≤ N.sqrt) :
    turnSupply N W b - projectedDebit N W b ≤ (((unitShell W N).filter Nat.Prime).card:ℤ) := by
  have hp : 0 ≤ triprimeReturn N W b :=
    sum_nonneg fun q hq => (single_return_bound (Subset.refl _) hb hq).1
  linarith only [projected_balance hW hb h1 hc,hp]

/-- Only the supply requires late labels in this square test. The
    second moment uses the projected function before any column removal. -/
theorem projected_square_floor (hW : 2 ∣ W) (hb : N < (b+1)^3)
    (h1 : 1 ≤ b) (hc : b ≤ N.sqrt) {k : ℤ} (hk : 0 < k)
    (he : columnSquare (gapPrimes b N.sqrt)
        (strikeMass (lowerSign N) (pulse1Survivors W N b)) ≤ k^2) :
    turnSupply N W b - k < (((unitShell W N).filter Nat.Prime).card:ℤ) := by
  refine lt_of_lt_of_le (sub_lt_sub_left ?_ _) (projected_floor hW hb h1 hc)
  by_contra! h
  have hl := column_square_strict (Subset.refl _) hb h1 hc
    (strikeMass (lowerSign N) (pulse1Survivors W N b)) (hk.trans_le h).ne'
  exact (lt_of_lt_of_le hl he).not_ge (pow_le_pow_left₀ hk.le h 2)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
