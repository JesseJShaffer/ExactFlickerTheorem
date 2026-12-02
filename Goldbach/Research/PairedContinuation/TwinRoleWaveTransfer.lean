import Goldbach.Research.PairedContinuation.PrimorialWaveSteps
import TwinPrimes.TwinMod24ParityExclusion
import Mathlib.Tactic.Primality

/-! Use the native directed twin predicate on the two physical Goldbach
summands. Replacing a lower twin member by its partner advances the sum by two. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TwinRoleWaveTransfer

open TwinPrimes.TwinWaveFunctions (TwinAt TwinMinus TwinPlus IsTwinPrimeSlot)
open ExactSpecies.FourRailPrimeSpecies (primeSubfamilyOf mod12PrimeRailOf)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource (IsNextPrimeAboveCutoff)
open Goldbach.Research.FlickerFTDMTransmission (frameWinners)
open Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)

/-- A gap wider than two allows true twin partners only outside its interior. -/
theorem gap_outward_twins {p q : ℕ} (hq : IsNextPrimeAboveCutoff p q) (h : p+2 < q) :
    ¬TwinAt p ∧ ¬TwinAt (q-2) :=
  ⟨fun t => hq.2.2 (p+2) (Nat.lt_add_of_pos_right (by norm_num)) h t.2,
   fun t => hq.2.2 (q-2) (Nat.lt_sub_of_add_lt h) (Nat.sub_lt (by linarith) (by norm_num)) t.1⟩

theorem twin_seeds :
    TwinAt 3 ∧ TwinAt 5 ∧ primeSubfamilyOf 5 = some .P_Lower ∧
      mod12PrimeRailOf 5 = some .R5 ∧ (TwinMinus 1, TwinPlus 1) = (5,7) := by
  change (Nat.Prime 3 ∧ Nat.Prime 5) ∧ (Nat.Prime 5 ∧ Nat.Prime 7) ∧
    primeSubfamilyOf 5 = some .P_Lower ∧ mod12PrimeRailOf 5 = some .R5 ∧ (5, 7) = (5, 7)
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, rfl, rfl, rfl⟩

/-- The two endpoint roles across the native prime slots, beyond (5,7). -/
theorem twin_slot_families {k : ℕ} (hk : 2 ≤ k) (_hs : IsTwinPrimeSlot k) :
    (primeSubfamilyOf (TwinMinus k), primeSubfamilyOf (TwinPlus k)) =
      if k%2 = 0 then (some .P_R11,some .P_R1) else (some .P_R5,some .P_R7) := by
  have hm : 7 ≤ TwinMinus k := by
    unfold TwinMinus
    have h6 : 12 ≤ 6 * k := by linarith
    exact Nat.le_sub_of_add_le (by linarith)
  have hp : 7 ≤ TwinPlus k := by unfold TwinPlus; linarith
  have clean (p : ℕ) (h : 7 ≤ p) :
      (p == 2 || p == 3 || p == 5) = false := by
    simp [Nat.ne_of_gt (by linarith : 2 < p),
          Nat.ne_of_gt (by linarith : 3 < p),
          Nat.ne_of_gt (by linarith : 5 < p)]
  unfold primeSubfamilyOf
  rw [clean _ hm, clean _ hp]
  have hdiv := Nat.div_add_mod k 2
  have hmod : k % 2 < 2 := Nat.mod_lt k (by norm_num)
  by_cases he : k%2=0
  · rw [he, add_zero] at hdiv
    have hq : 1 ≤ k / 2 := by linarith
    have hm_eq : TwinMinus k = 12 * (k / 2 - 1) + 11 := by
      unfold TwinMinus
      have h12 : 12 * (k / 2 - 1) + 12 = 12 * (k / 2) := by
        calc 12 * (k / 2 - 1) + 12 = 12 * ((k / 2 - 1) + 1) := by ring
          _ = 12 * (k / 2) := by rw [Nat.sub_add_cancel hq]
      have h6 : 6 * k = 12 * (k / 2) := by linarith
      rw [h6]; exact Nat.sub_eq_of_eq_add (by linarith)
    have hp_eq : TwinPlus k = 12 * (k / 2) + 1 := by
      unfold TwinPlus
      have h6 : 6 * k = 12 * (k / 2) := by linarith
      rw [h6]
    have h1 : TwinMinus k % 12 = 11 := by
      rw [hm_eq, Nat.mul_add_mod]
    have h2 : TwinPlus k % 12 = 1 := by
      rw [hp_eq, Nat.mul_add_mod]
    simp [he, mod12PrimeRailOf, h1, h2]
  · have hmod1 : k % 2 = 1 := by
      interval_cases hr : k % 2
      · exact absurd rfl he
      · rfl
    rw [hmod1] at hdiv
    have hm_eq : TwinMinus k = 12 * (k / 2) + 5 := by
      unfold TwinMinus
      have h6 : 6 * k = 12 * (k / 2) + 6 := by linarith
      rw [h6]; exact Nat.sub_eq_of_eq_add (by linarith)
    have hp_eq : TwinPlus k = 12 * (k / 2) + 7 := by
      unfold TwinPlus
      have h6 : 6 * k = 12 * (k / 2) + 6 := by linarith
      rw [h6]
    have h1 : TwinMinus k % 12 = 5 := by
      rw [hm_eq, Nat.mul_add_mod]
    have h2 : TwinPlus k % 12 = 7 := by
      rw [hp_eq, Nat.mul_add_mod]
    simp [he, mod12PrimeRailOf, h1, h2]

/-- Two slot indices determine the exact target rail for each choice of
lower and upper endpoints, before checking the four prime signals. -/
theorem twin_role_sum_rails {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (TwinMinus k + TwinMinus l)%12 = (if (k+l)%2 = 0 then 10 else 4) ∧
    (TwinPlus k + TwinPlus l)%12 = (if (k+l)%2 = 0 then 2 else 8) ∧
    (TwinMinus k + TwinPlus l)%12 = (if (k+l)%2 = 0 then 0 else 6) := by
  unfold TwinMinus TwinPlus
  have hk_mod := Nat.div_add_mod k 2
  have hl_mod := Nat.div_add_mod l 2
  have hk_lt : k % 2 < 2 := Nat.mod_lt k (by norm_num)
  have hl_lt : l % 2 < 2 := Nat.mod_lt l (by norm_num)
  interval_cases hkm : k % 2 <;> interval_cases hlm : l % 2
  · have hk_eq : k = 2 * (k / 2) := by linarith
    have hl_eq : l = 2 * (l / 2) := by linarith
    have hkl : (k + l) % 2 = 0 := by rw [hk_eq, hl_eq]; norm_num [← mul_add]
    have hq1 : 1 ≤ k / 2 := by linarith
    have hq2 : 1 ≤ l / 2 := by linarith
    have hm1 : 6 * k - 1 = 12 * (k / 2 - 1) + 11 := by
      have : 12 * (k / 2 - 1) + 12 = 12 * (k / 2) := by
        calc 12 * (k / 2 - 1) + 12 = 12 * ((k / 2 - 1) + 1) := by ring
          _ = 12 * (k / 2) := by rw [Nat.sub_add_cancel hq1]
      exact Nat.sub_eq_of_eq_add (by linarith)
    have hm2 : 6 * l - 1 = 12 * (l / 2 - 1) + 11 := by
      have : 12 * (l / 2 - 1) + 12 = 12 * (l / 2) := by
        calc 12 * (l / 2 - 1) + 12 = 12 * ((l / 2 - 1) + 1) := by ring
          _ = 12 * (l / 2) := by rw [Nat.sub_add_cancel hq2]
      exact Nat.sub_eq_of_eq_add (by linarith)
    simp only [hkl, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [hm1, hm2, show 12 * (k / 2 - 1) + 11 + (12 * (l / 2 - 1) + 11) =
        12 * ((k / 2 - 1) + (l / 2 - 1) + 1) + 10 by ring, Nat.mul_add_mod]
    · rw [show 6 * k + 1 + (6 * l + 1) = 12 * (k / 2 + l / 2) + 2 by linarith, Nat.mul_add_mod]
    · rw [hm1, hl_eq, show 12 * (k / 2 - 1) + 11 + (6 * (2 * (l / 2)) + 1) =
        12 * ((k / 2 - 1) + l / 2 + 1) by ring, Nat.mul_mod_right]
  · have hk_eq : k = 2 * (k / 2) := by linarith
    have hl_eq : l = 2 * (l / 2) + 1 := by linarith
    have hkl : (k + l) % 2 = 1 := by
      rw [hk_eq, hl_eq, show 2 * (k / 2) + (2 * (l / 2) + 1) = 2 * (k / 2 + l / 2) + 1 by ring,
        Nat.mul_add_mod]
    have hq1 : 1 ≤ k / 2 := by linarith
    have hm1 : 6 * k - 1 = 12 * (k / 2 - 1) + 11 := by
      have : 12 * (k / 2 - 1) + 12 = 12 * (k / 2) := by
        calc 12 * (k / 2 - 1) + 12 = 12 * ((k / 2 - 1) + 1) := by ring
          _ = 12 * (k / 2) := by rw [Nat.sub_add_cancel hq1]
      exact Nat.sub_eq_of_eq_add (by linarith)
    have hm2 : 6 * l - 1 = 12 * (l / 2) + 5 := Nat.sub_eq_of_eq_add (by linarith)
    simp only [hkl, one_ne_zero, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [hm1, hm2, show 12 * (k / 2 - 1) + 11 + (12 * (l / 2) + 5) =
        12 * ((k / 2 - 1) + l / 2 + 1) + 4 by ring, Nat.mul_add_mod]
    · rw [show 6 * k + 1 + (6 * l + 1) = 12 * (k / 2 + l / 2) + 8 by linarith, Nat.mul_add_mod]
    · rw [hm1, hl_eq, show 12 * (k / 2 - 1) + 11 + (6 * (2 * (l / 2) + 1) + 1) =
        12 * ((k / 2 - 1) + l / 2 + 1) + 6 by ring, Nat.mul_add_mod]
  · have hk_eq : k = 2 * (k / 2) + 1 := by linarith
    have hl_eq : l = 2 * (l / 2) := by linarith
    have hkl : (k + l) % 2 = 1 := by
      rw [hk_eq, hl_eq, show 2 * (k / 2) + 1 + 2 * (l / 2) = 2 * (k / 2 + l / 2) + 1 by ring,
        Nat.mul_add_mod]
    have hq2 : 1 ≤ l / 2 := by linarith
    have hm1 : 6 * k - 1 = 12 * (k / 2) + 5 := Nat.sub_eq_of_eq_add (by linarith)
    have hm2 : 6 * l - 1 = 12 * (l / 2 - 1) + 11 := by
      have : 12 * (l / 2 - 1) + 12 = 12 * (l / 2) := by
        calc 12 * (l / 2 - 1) + 12 = 12 * ((l / 2 - 1) + 1) := by ring
          _ = 12 * (l / 2) := by rw [Nat.sub_add_cancel hq2]
      exact Nat.sub_eq_of_eq_add (by linarith)
    simp only [hkl, one_ne_zero, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [hm1, hm2, show 12 * (k / 2) + 5 + (12 * (l / 2 - 1) + 11) =
        12 * (k / 2 + (l / 2 - 1) + 1) + 4 by ring, Nat.mul_add_mod]
    · rw [show 6 * k + 1 + (6 * l + 1) = 12 * (k / 2 + l / 2) + 8 by linarith, Nat.mul_add_mod]
    · rw [hm1, hl_eq, show 12 * (k / 2) + 5 + (6 * (2 * (l / 2)) + 1) =
        12 * (k / 2 + l / 2) + 6 by ring, Nat.mul_add_mod]
  · have hk_eq : k = 2 * (k / 2) + 1 := by linarith
    have hl_eq : l = 2 * (l / 2) + 1 := by linarith
    have hkl : (k + l) % 2 = 0 := by
      rw [hk_eq, hl_eq, show 2 * (k / 2) + 1 + (2 * (l / 2) + 1) = 2 * (k / 2 + l / 2 + 1) by ring,
        Nat.mul_mod_right]
    have hm1 : 6 * k - 1 = 12 * (k / 2) + 5 := Nat.sub_eq_of_eq_add (by linarith)
    have hm2 : 6 * l - 1 = 12 * (l / 2) + 5 := Nat.sub_eq_of_eq_add (by linarith)
    simp only [hkl, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [hm1, hm2, show 12 * (k / 2) + 5 + (12 * (l / 2) + 5) =
        12 * (k / 2 + l / 2) + 10 by ring, Nat.mul_add_mod]
    · rw [show 6 * k + 1 + (6 * l + 1) = 12 * (k / 2 + l / 2 + 1) + 2 by linarith, Nat.mul_add_mod]
    · rw [hm1, hl_eq, show 12 * (k / 2) + 5 + (6 * (2 * (l / 2) + 1) + 1) =
        12 * (k / 2 + l / 2 + 1) by ring, Nat.mul_mod_right]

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
    have hdiv := Nat.div_add_mod x 6
    have hx_ge : 5 ≤ x := by linarith [Nat.zero_le (x / 6)]
    have hq : 1 ≤ (x + 1) / 6 := by
      have h6 : 6 * ((x + 1) / 6) = x + 1 := by
        have hsum : x + 1 = 6 * (x / 6 + 1) := by linarith
        rw [hsum, Nat.mul_div_right _ (by norm_num)]
      linarith
    have hx : TwinMinus ((x+1)/6) = x := by
      unfold TwinMinus
      have h6 : 6 * ((x + 1) / 6) = x + 1 := by
        have hsum : x + 1 = 6 * (x / 6 + 1) := by linarith
        rw [hsum, Nat.mul_div_right _ (by norm_num)]
      rw [h6]; exact Nat.add_sub_cancel x 1
    have hsq := (TwinPrimes.TwinMod24ParityExclusion.twinModulated_lower_6k_sub_1_pseudoSq_immune
      (A := W) (k := (x+1)/6) hq).1
    rwa [hx] at hsq
  have hsum_mod : (a % 6 + (E - a) % 6) % 6 = 4 := by
    rw [← Nat.add_mod, Nat.add_sub_of_le ha, he]
  rcases hl with ha1 | ha5 <;> rcases hu with hu1 | hu5
  · rw [ha1, hu1] at hsum_mod; norm_num at hsum_mod
  · rw [ha1, hu5] at hsum_mod; norm_num at hsum_mod
  · rw [ha5, hu1] at hsum_mod; norm_num at hsum_mod
  · exact ⟨immune _ ha5, immune _ hu5⟩

private theorem sum_winner {W a b : ℕ} (hW : 0 < W) (ha : a.Prime) (hb : b.Prime) :
    min a b ∈ frameWinners W (a+b) := by
  apply (mem_frameWinners hW).mpr
  have h₁ := ha.two_le
  have h₂ := hb.two_le
  by_cases h : a ≤ b
  · rw [min_eq_left h, Nat.add_sub_cancel_left]
    exact ⟨⟨h₁, Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by linarith)⟩, ha, hb⟩
  · have hle : b ≤ a := le_of_not_ge h
    rw [min_eq_right hle, Nat.add_sub_cancel]
    exact ⟨⟨h₂, Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by linarith)⟩, hb, ha⟩

/-- Two independently certified twin starts give three consecutive even
targets. The middle target can be read in either placement. -/
theorem twin_rectangle {W a b : ℕ} (hW : 0 < W) (ha : TwinAt a) (hb : TwinAt b) :
    min a b ∈ frameWinners W (a+b) ∧
    min (a+2) b ∈ frameWinners W (a+b+2) ∧ min a (b+2) ∈ frameWinners W (a+b+2) ∧
    min (a+2) (b+2) ∈ frameWinners W (a+b+4) := by
  refine ⟨sum_winner hW ha.1 hb.1, ?_, ?_, ?_⟩
  · rw [show a+b+2=a+2+b by ring]; exact sum_winner hW ha.2 hb.1
  · rw [show a+b+2=a+(b+2) by ring]; exact sum_winner hW ha.1 hb.2
  · rw [show a+b+4=(a+2)+(b+2) by ring]; exact sum_winner hW ha.2 hb.2

/-- Two pairs of genuine twin starts on the held-out E4 targets. -/
theorem held_out_twin_starts :
    TwinAt 1721 ∧ TwinAt 317393471 ∧ 1721+317393471 = 317395192 ∧
    TwinAt 6761 ∧ TwinAt 361490651 ∧ 6761+361490651 = 361497412 := by
  change (Nat.Prime 1721 ∧ Nat.Prime 1723) ∧
    (Nat.Prime 317393471 ∧ Nat.Prime 317393473) ∧
    1721 + 317393471 = 317395192 ∧
    (Nat.Prime 6761 ∧ Nat.Prime 6763) ∧
    (Nat.Prime 361490651 ∧ Nat.Prime 361490653) ∧
    6761 + 361490651 = 361497412
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨?_, ?_⟩, rfl, ⟨by norm_num, by norm_num⟩, ⟨?_, ?_⟩, rfl⟩
  all_goals
    primality (cert := .witnesses [
      .lucas {root := 11, primeFactors := [2, 37, 347]},
      .lucas {root := 6, primeFactors := [2, 3, 25679]},
      .lucas {root := 13, primeFactors := [2, 5, 103, 308149]},
      .lucas {root := 2, primeFactors := [2, 19, 59]},
      .lucas {root := 5, primeFactors := [2, 3, 11, 67, 2243]},
      .lucas {root := 2, primeFactors := [2, 5, 193]},
      .lucas {root := 5, primeFactors := [2, 13, 1931]},
      .lucas {root := 2, primeFactors := [2, 3, 50207]},
      .lucas {root := 2, primeFactors := [2, 1807453]},
      .lucas {root := 7, primeFactors := [2, 5, 7229813]},
      .lucas {root := 3, primeFactors := [2, 3, 7, 43]},
      .lucas {root := 2, primeFactors := [2, 3, 17, 109, 5419]}])

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TwinRoleWaveTransfer
