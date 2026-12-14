module

public import MaskStrikeBoundary
public import StaticPowerWave
public import FlickerWaveform.PrimeFlicker_Definitions

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open Topologies.Domains.ExactExponentDomains_PrimeEx
open FlickerWaveform.PrimeFlicker_Definitions
open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge
open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse bPulse_eq_one_iff_dvd)

@[expose] public section

/-- A slot on the top clipped tier. The carrier is the cofactor of m. -/
def liftedSlot (p h a b t : ℕ) : ℕ := p^h*a*t + p^h*b

private theorem slot_pos {p b : ℕ} (hp : p.Prime) (hb : 1 ≤ b) (h a t : ℕ) :
    1 ≤ liftedSlot p h a b t :=
  (Nat.mul_le_mul (Nat.one_le_pow h p hp.pos) hb).trans (Nat.le_add_left _ _)

theorem lifted_slot_depth {p m b : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hn : ¬ p ∣ m)
    (hb : 1 ≤ b) (h a t : ℕ) :
    eDepthExec (m * liftedSlot p h a b t) p = h + eDepthExec (a*t+b) p := by
  have hmp : eDepthExec m p = 0 := Nat.eq_zero_of_not_pos (by
    intro he
    exact hn (by simpa using (wave_depth_iff hm hp.two_le 1).mp he))
  have hpow : eDepthExec (p^h) p = h := by
    have hpp := Nat.one_le_pow h p hp.pos
    refine le_antisymm (Nat.le_of_not_gt fun he => ?_) ((wave_depth_iff hpp hp.two_le h).mpr dvd_rfl)
    exact (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self h)).not_ge
      (Nat.le_of_dvd hpp ((wave_depth_iff hpp hp.two_le (h+1)).mp he))
  have hf : liftedSlot p h a b t = p^h*(a*t+b) := by unfold liftedSlot; ring
  rw [eDepthExec_mul hm (slot_pos hp hb h a t) hp,hmp,zero_add,hf,
      eDepthExec_mul (Nat.one_le_pow h p hp.pos) (hb.trans (Nat.le_add_left _ _)) hp,hpow]

/-- Exact depth on any interval, including a clip missing the next phase. -/
theorem lifted_depth_card {p m a b : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hn : ¬ p ∣ m)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h j t₀ J : ℕ) :
    ((Finset.Ico t₀ (t₀+J)).filter (fun t =>
      eDepthExec (m * liftedSlot p h a b t) p = h+j)).card =
      exactDepthFlickerCount a p j t₀ J (b : ℤ) := by
  rw [exactDepthFlickerCount_eq_card_exactDepth ha hp.two_le (hb.trans (Nat.le_add_left _ _))]
  simp_rw [lifted_slot_depth hp hm hn hb, Nat.add_left_cancel_iff]

private theorem complete_clock {p a : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (b t₀ j L : ℕ) :
    shiftedClockCountNat a (p^j) t₀ (p^j*L) (b : ℤ) = L := by
  have hc : a.gcd (p^j) = 1 := ((hp.coprime_iff_not_dvd.mpr ha).pow_left j).symm
  have ht : clockPeriod a (p^j) = p^j := by rw [clockPeriod,hc,Nat.div_one]
  have hpos : 0 < p^j := pow_pos hp.pos _
  have hph := clockPhaseNat_lt_period (A := a) (b : ℤ) hpos
  rw [ht] at hph
  unfold shiftedClockCountNat
  simp only [hc,ht,Nat.cast_one,one_dvd,ite_true]
  have hh : t₀+p^j*L+p^j-1-clockPhaseNat a (p^j) (b : ℤ) =
      t₀+p^j-1-clockPhaseNat a (p^j) (b : ℤ)+p^j*L := by
    rw [Nat.sub_sub, Nat.sub_sub, show t₀+p^j*L+p^j = t₀+p^j+p^j*L by ring,
        add_comm (t₀+p^j) _, Nat.add_sub_assoc (by linarith : 1+clockPhaseNat a (p^j) (b : ℤ) ≤ t₀+p^j),
        add_comm]
  rw [hh, Nat.add_mul_div_left _ _ hpos, Nat.add_sub_cancel_left]

/-- For any starting wave, each block of p successive lifts contains one
deeper copy and p-1 at the specified tier, in the reduced clock. -/
theorem lifted_depth_complete {p a : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (b j t₀ L : ℕ) :
    exactDepthFlickerCount a p j t₀ (p^(j+1)*L) (b : ℤ) = (p-1)*L := by
  rw [exactDepthFlickerCount, complete_clock hp ha, pow_succ, mul_assoc,
      complete_clock hp ha, Nat.sub_mul, one_mul]

/-- The physical pulse set retains all head labels, irrespective of
their depths. This is also valid with several simultaneous strikes. -/
theorem lifted_head_strikes {P : Finset ℕ} (hP : ∀ l ∈ P, l.Prime)
    {m p h a b : ℕ} (hm : 1 ≤ m) (hp : p.Prime) (hb : 1 ≤ b)
    (hA : ∀ l ∈ P, l ∣ p^h*a) (t : ℕ) :
    P.filter (fun l => bPulse (m*l) (m*(p^h*a)*t) (m*(p^h*b)) = 1) =
      P.filter (fun l => l ∣ p^h*b) := by
  refine Finset.filter_congr fun l hl => ?_
  have he : m*(p^h*a)*t + m*(p^h*b) = m*liftedSlot p h a b t := by
    rw [liftedSlot, mul_add, ← mul_assoc m (p^h*a) t]
  have hx : 1 ≤ m*(p^h*a)*t + m*(p^h*b) := by
    rw [he]
    exact Nat.mul_le_mul hm (slot_pos hp hb h a t)
  rw [bPulse_eq_one_iff_dvd (Nat.mul_pos hm (hP l hl).pos) hx, he,
      Nat.mul_dvd_mul_iff_left hm, liftedSlot]
  exact Nat.dvd_add_right ((hA l hl).trans (dvd_mul_right _ _))

/-- Count the actual one-label squares on a prescribed depth in a clipped
interval. Both the quotient test and the valuation use the same m and t. -/
theorem lifted_mask_tier_sum {P F : Finset ℕ} (hP : ∀ l ∈ P, l.Prime)
    {B H T p h m a b : ℕ} (hB : 1 ≤ B) (hH : 1 ≤ H) (hT : 1 ≤ T)
    (hp : p.Prime) (hm : 1 ≤ m) (hn : ¬ p ∣ m) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hA : ∀ l ∈ P, l ∣ p^h*a) (hs : P.filter (fun l => l ∣ p^h*b) = {p})
    (j t₀ J : ℕ) :
    let S := transferableMasks P F B H T
    (∑ t ∈ (Finset.Ico t₀ (t₀+J)).filter
        (fun t => eDepthExec (m * liftedSlot p h a b t) p = h+j),
      strikeAmplitude S (P.filter fun l => l ∣ liftedSlot p h a b t) ^ 2) =
      (exactDepthFlickerCount a p j t₀ J (b : ℤ) : ℚ) *
        (selbergG (blockedInsertions S p) / selbergG S)^2 := by
  intro S
  rw [← lifted_depth_card hp hm hn ha hb h, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun t _ => ?_
  have he : m*(p^h*a)*t + m*(p^h*b) = m*liftedSlot p h a b t := by
    rw [liftedSlot, mul_add, ← mul_assoc m (p^h*a) t]
  exact (placed_mask_boundary (F := F) hP hB hH hT hm (slot_pos hp hb h a t) he
    ((lifted_head_strikes hP hm hp hb hA t).trans hs)).2.2.2

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
