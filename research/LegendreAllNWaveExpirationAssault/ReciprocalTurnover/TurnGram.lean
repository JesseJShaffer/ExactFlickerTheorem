import TurnAggregate
import TurnHarmonic
import TurnSplit
import TurnHeadOnly
import TurnCompensation
import TurnMoments
import Goldbach.Research.GoldbachCondX1RowSpaceAndBDHFano.GoldbachCondX1RowSpaceDualAndSignedCrossRoom

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar FirstWave GoldbachCondX1RowSpaceAndBDHFano

variable {S : Finset ℕ} {N b W : ℕ}

def columnSquare (S : Finset ℕ) (D : ℕ → ℤ) : ℤ := ∑ q ∈ S, (q:ℤ) * (D q)^2

/-- The price is integral even though both masses in the signed Gram
    estimate are rational. A zero price cannot hide a positive sum. -/
theorem column_square_strict (hs : S ⊆ gapPrimes b N.sqrt)
    (hb : N < (b+1)^3) (h1 : 1 ≤ b) (hc : b ≤ N.sqrt) (D : ℕ → ℤ)
    (hd : (∑ q ∈ S, D q) ≠ 0) : (∑ q ∈ S, D q)^2 < columnSquare S D := by
  let w := fun q : ℕ => (1:ℚ)/q
  let f := fun q : ℕ => (D q:ℚ)
  have hp (q : ℕ) (hq : q ∈ S) : 0 < w q := by
    have := (mem_filter.mp (hs hq)).2.pos
    unfold w
    positivity
  have hh := signed_mass_cs S f w (fun q hq => (hp q hq).le)
    (fun q hq he => False.elim ((hp q hq).ne' he))
  have he : ∑ q ∈ S, (f q)^2 / w q = (columnSquare S D:ℚ) := by
    rw [columnSquare,Int.cast_sum]
    apply sum_congr rfl
    intro q _
    simp only [w,f,Int.cast_mul,Int.cast_pow,Int.cast_natCast,div_div_eq_mul_div,div_one,mul_comm]
  have hl : signMass S f w < 1 := by
    apply max_lt
    · exact turnover_reciprocal_lt_one ((filter_subset _ _).trans hs) hb h1 hc
    · exact turnover_reciprocal_lt_one ((filter_subset _ _).trans hs) hb h1 hc
  have ht : ∑ q ∈ S, f q = ((∑ q ∈ S,D q:ℤ):ℚ) := by simp [f]
  rw [he,ht] at hh
  have hm : (0:ℚ) ≤ signMass S f w :=
    le_max_of_le_left (sum_nonneg fun q hq => (hp q (mem_filter.mp hq).1).le)
  have hpos : (0:ℚ) < (columnSquare S D:ℚ) := by
    by_contra! hz
    have hv : ((∑ q ∈ S,D q:ℤ):ℚ) ≠ 0 := by exact_mod_cast hd
    exact (sq_pos_of_ne_zero hv).not_ge (hh.trans (mul_nonpos_of_nonneg_of_nonpos hm hz))
  exact_mod_cast hh.trans_lt (mul_lt_of_lt_one_left hpos hl)

/-- A single carrier read plus correction from the bank through the
    shell cube root. No column has yet been removed. -/
def turnSupply (N W b : ℕ) : ℤ :=
  let A := pulse1Survivors W N b
  (∑ x ∈ A, lateValue N x) + (∑ x ∈ A, lowerRebate N b x) - (splitSlots N W b).card

theorem turn_supply_exact (hW : 2 ∣ W) (hb : N < (b+1)^3) (h1 : 1 ≤ b)
    (hc : b ≤ N.sqrt) :
    turnSupply N W b = (((unitShell W N).filter Nat.Prime).card:ℤ) +
      strikeLinear (lateValue N) (pulse1Survivors W N b) (gapPrimes b N.sqrt) := by
  have he := simultaneous_balance hW hb h1 hc
  dsimp only [simultaneousCorrection] at he
  rw [simultaneous_read _ _ _ (fun _ hq => (mem_filter.mp hq).2.pos),←Int.cast_sum] at he
  apply Int.cast_injective (α := ℚ)
  simp only [turnSupply,Int.cast_sub,Int.cast_add,Int.cast_natCast]
  linarith only [he]

def turnEnergy (N W b : ℕ) :=
  columnSquare (gapPrimes b N.sqrt) (strikeMass (lateValue N) (pulse1Survivors W N b))

theorem turn_energy_floor (hW : 2 ∣ W) (hb : N < (b+1)^3)
    (h1 : 1 ≤ b) (hc : b ≤ N.sqrt) {k : ℤ} (hk : 0 < k)
    (he : turnEnergy N W b ≤ k^2) :
    turnSupply N W b - k < (((unitShell W N).filter Nat.Prime).card:ℤ) := by
  rw [turn_supply_exact hW hb h1 hc,add_sub_assoc,add_lt_iff_neg_left,sub_neg]
  by_contra! h
  have hl := column_square_strict (Subset.refl _) hb h1 hc
    (strikeMass (lateValue N) (pulse1Survivors W N b)) (hk.trans_le h).ne'
  exact (lt_of_lt_of_le hl he).not_ge (pow_le_pow_left₀ hk.le h 2)

theorem turn_energy_survival (hb : N < (b+1)^3) (h1 : 1 ≤ b)
    (hc : b ≤ N.sqrt) (hs : 0 < turnSupply N 2 b)
    (he : turnEnergy N 2 b ≤ (turnSupply N 2 b)^2) : ShellPrime N := by
  have h := turn_energy_floor (dvd_refl 2) hb h1 hc hs he
  rw [sub_self, Nat.cast_pos] at h
  obtain ⟨x,hx⟩ := card_pos.mp h
  obtain ⟨hu,pr⟩ := mem_filter.mp hx
  obtain ⟨hl,hr⟩ := mem_Ioc.mp (mem_filter.mp hu).1
  exact ⟨x,pr,hl,by nlinarith⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
