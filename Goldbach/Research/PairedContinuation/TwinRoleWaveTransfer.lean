import Goldbach.Research.PairedContinuation.PrimorialWaveSteps
import TwinPrimes.TwinMod24ParityExclusion

/-! Use the native directed twin predicate on the two physical Goldbach
summands. Replacing a lower twin member by its partner advances the sum by two. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TwinRoleWaveTransfer

open TwinPrimes.TwinWaveFunctions (TwinAt TwinMinus TwinPlus IsTwinPrimeSlot)
open ExactSpecies.FourRailPrimeSpecies (primeSubfamilyOf mod12PrimeRailOf)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource (IsNextPrimeAboveCutoff)
open Goldbach.Research.FlickerFTDMTransmission (frameWinners)
open Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)
open Goldbach.OtherLocalLawsAndLimits (isPrimeSqrtExec_eq_true_iff_prime)

/-- A gap wider than two allows true twin partners only outside its interior. -/
theorem gap_outward_twins {p q : ℕ} (hq : IsNextPrimeAboveCutoff p q) (h : p+2 < q) :
    ¬TwinAt p ∧ ¬TwinAt (q-2) :=
  ⟨fun t => hq.2.2 (p+2) (by omega) h t.2,
   fun t => hq.2.2 (q-2) (by omega) (by omega) t.1⟩

theorem twin_seeds :
    TwinAt 3 ∧ TwinAt 5 ∧ primeSubfamilyOf 5 = some .P_Lower ∧
      mod12PrimeRailOf 5 = some .R5 ∧ (TwinMinus 1, TwinPlus 1) = (5,7) := by
  change ((Nat.Prime 3 ∧ Nat.Prime 5) ∧ (Nat.Prime 5 ∧ Nat.Prime 7) ∧ _)
  decide

/-- The two endpoint roles across the native prime slots, beyond (5,7). -/
theorem twin_slot_families {k : ℕ} (hk : 2 ≤ k) (_hs : IsTwinPrimeSlot k) :
    (primeSubfamilyOf (TwinMinus k), primeSubfamilyOf (TwinPlus k)) =
      if k%2 = 0 then (some .P_R11,some .P_R1) else (some .P_R5,some .P_R7) := by
  have hm : 7 ≤ TwinMinus k := by unfold TwinMinus; omega
  have hp : 7 ≤ TwinPlus k := by unfold TwinPlus; omega
  have clean (p : ℕ) (h : 7 ≤ p) :
      (p == 2 || p == 3 || p == 5) = false := by simp; omega
  unfold primeSubfamilyOf
  rw [clean _ hm, clean _ hp]
  by_cases he : k%2=0
  · have h1 : TwinMinus k%12=11 := by unfold TwinMinus; omega
    have h2 : TwinPlus k%12=1 := by unfold TwinPlus; omega
    simp [he, mod12PrimeRailOf, h1, h2]
  · have h1 : TwinMinus k%12=5 := by unfold TwinMinus; omega
    have h2 : TwinPlus k%12=7 := by unfold TwinPlus; omega
    simp [he, mod12PrimeRailOf, h1, h2]

/-- Two slot indices determine the exact target rail for each choice of
lower and upper endpoints, before checking the four prime signals. -/
theorem twin_role_sum_rails {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (TwinMinus k + TwinMinus l)%12 = (if (k+l)%2 = 0 then 10 else 4) ∧
    (TwinPlus k + TwinPlus l)%12 = (if (k+l)%2 = 0 then 2 else 8) ∧
    (TwinMinus k + TwinPlus l)%12 = (if (k+l)%2 = 0 then 0 else 6) := by
  unfold TwinMinus TwinPlus
  split_ifs <;> omega

/-- Unit-rail arms on E4 and E10 both have the lower twin-slot geometry,
so the native pseudosquare channel is absent before either primality test. -/
theorem square_immune_pair {W E a : ℕ} (hW : 0 < W) (ha : a ≤ E) (he : E%6=4)
    (hl : a%6=1 ∨ a%6=5) (hu : (E-a)%6=1 ∨ (E-a)%6=5) :
    let s := FlickerFTDMTransmission.pairedRead W E
      (FTDM_Orthogonal_WaveModulator.BurauGapRepresentation.readTDMBurauState W a)
    s.1.pseudo9 ≠ .PS_SQ ∧ s.2.pseudo9 ≠ .PS_SQ := by
  dsimp only
  rw [FlickerFTDMTransmission.pairedRead_at hW ha]
  have immune (x : ℕ) (h : x%6=5) :
      (FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample W x).pseudo9 ≠ .PS_SQ := by
    have hx : TwinMinus ((x+1)/6) = x := by unfold TwinMinus; omega
    have hsq := (TwinPrimes.TwinMod24ParityExclusion.twinModulated_lower_6k_sub_1_pseudoSq_immune
      (A := W) (k := (x+1)/6) (by omega)).1
    rwa [hx] at hsq
  exact ⟨immune _ (by omega),immune _ (by omega)⟩

private theorem sum_winner {W a b : ℕ} (hW : 0 < W) (ha : a.Prime) (hb : b.Prime) :
    min a b ∈ frameWinners W (a+b) := by
  apply (mem_frameWinners hW).mpr
  have h₁ := ha.two_le
  have h₂ := hb.two_le
  by_cases h : a ≤ b
  · rw [min_eq_left h, show a+b-a=b by omega]
    exact ⟨⟨h₁,by omega⟩,ha,hb⟩
  · rw [min_eq_right (by omega : b ≤ a), show a+b-b=a by omega]
    exact ⟨⟨h₂,by omega⟩,hb,ha⟩

/-- Two independently certified twin starts give three consecutive even
targets. The middle target can be read in either placement. -/
theorem twin_rectangle {W a b : ℕ} (hW : 0 < W) (ha : TwinAt a) (hb : TwinAt b) :
    min a b ∈ frameWinners W (a+b) ∧
    min (a+2) b ∈ frameWinners W (a+b+2) ∧ min a (b+2) ∈ frameWinners W (a+b+2) ∧
    min (a+2) (b+2) ∈ frameWinners W (a+b+4) := by
  refine ⟨sum_winner hW ha.1 hb.1, ?_, ?_, ?_⟩
  · rw [show a+b+2=a+2+b by omega]; exact sum_winner hW ha.2 hb.1
  · rw [show a+b+2=a+(b+2) by omega]; exact sum_winner hW ha.1 hb.2
  · rw [show a+b+4=(a+2)+(b+2) by omega]; exact sum_winner hW ha.2 hb.2

set_option maxRecDepth 70000 in
/-- Two pairs of genuine twin starts on the held-out E4 targets. -/
theorem held_out_twin_starts :
    TwinAt 1721 ∧ TwinAt 317393471 ∧ 1721+317393471 = 317395192 ∧
    TwinAt 6761 ∧ TwinAt 361490651 ∧ 6761+361490651 = 361497412 := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,rfl,⟨?_,?_⟩,⟨?_,?_⟩,rfl⟩ <;>
    exact (isPrimeSqrtExec_eq_true_iff_prime _).mp (by decide +kernel)

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TwinRoleWaveTransfer
