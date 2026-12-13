module

public import AllLaneCofactorCapacity
public import AdaptiveBankWaveShearBridge
public import NearSquarePhaseCarry

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

local instance (S : Finset ℕ) : DecidablePred (cofactorBankClear S) :=
  fun u => by unfold cofactorBankClear; infer_instance

/-- A complete predecessor period for one quotient cell. The shorter
square-onset bank reads the same support on the clipped cell. -/
def waveCofactorPrefixBank (W K p : ℕ) : Finset ℕ :=
  W.primeFactors ∪ ((Finset.Icc 2 (min K (p - 1))).filter Nat.Prime)

def waveCofactorLowerClip (L U p : ℕ) : ℕ :=
  min (U / p) (max (L / p) (p - 1))

theorem wave_cofactor_prefix_bank_period (W K p u : ℕ) :
    cofactorBankClear (waveCofactorPrefixBank W K p) (u + ∏ s ∈ waveCofactorPrefixBank W K p, s) ↔
      cofactorBankClear (waveCofactorPrefixBank W K p) u :=
  cofactorBankClear_wave_period _ _ _ (fun _ hs => Finset.dvd_prod_of_mem (fun r => r) hs)

/-- Tail 4's physical quotient cell is the clip of the complete
predecessor waveform after its square birth. -/
theorem wave_cofactor_cell_eq_prefix_filter {W K L U p : ℕ} (hW : 0 < W)
    (hp : p.Prime) :
    waveCofactorCell W K (L + 1) U p =
      (Finset.Ioc (waveCofactorLowerClip L U p) (U / p)).filter
        (cofactorBankClear (waveCofactorPrefixBank W K p)) := by
  ext u
  simp only [waveCofactorCell, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc,
    waveCofactorLowerClip]
  have hclip : (p ≤ u ∧ u ≤ U / p ∧ L + 1 ≤ p * u) ↔
      min (U / p) (max (L / p) (p - 1)) < u ∧ u ≤ U / p := by
    have hbirth : p - 1 < u ↔ p ≤ u := by
      rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.one_le_of_lt hp.pos)]
    have hquot : L / p < u ↔ L + 1 ≤ p * u := by
      rw [Nat.div_lt_iff_lt_mul hp.pos, Nat.succ_le_iff, mul_comm]
    rw [min_lt_iff, max_lt_iff, hbirth, hquot]
    constructor
    · rintro ⟨ha, hb, hc⟩
      exact ⟨Or.inr ⟨hc, ha⟩, hb⟩
    · rintro ⟨ha | ⟨hb, hc⟩, hu⟩
      · exact False.elim ((Nat.not_lt_of_ge hu) ha)
      · exact ⟨hc, hu, hb⟩
  have hclear (hpu : p ≤ u) (hu : u ≤ U / p) :
      (u.Coprime W ∧ ∀ s ∈ waveCofactorPredecessors K p U, ¬ s ∣ u) ↔
        cofactorBankClear (waveCofactorPrefixBank W K p) u := by
    have hprod : p * u ≤ U := by
      simpa only [mul_comm u p] using (Nat.le_div_iff_mul_le hp.pos).mp hu
    have hpre := wave_truncated_predecessor_iff (K := K) hp hpu hprod
    rw [waveCofactorPrefixBank, cofactorBankClear_union]
    constructor
    · rintro ⟨hc, hshort⟩
      refine ⟨?_, ?_⟩
      · intro s hs hd
        obtain ⟨hs', hsW, _⟩ := Nat.mem_primeFactors.mp hs
        exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨s, hs', hd, hsW⟩) hc
      · intro s hs hd
        obtain ⟨hspan, hs'⟩ := Finset.mem_filter.mp hs
        obtain ⟨hK, hlt⟩ := le_min_iff.mp (Finset.mem_Icc.mp hspan).2
        obtain ⟨r, hr, hru⟩ := hpre.mpr ⟨s, hs', hK,
          Nat.lt_of_le_pred hp.pos hlt, dvd_mul_of_dvd_right hd p⟩
        exact hshort r hr hru
    · rintro ⟨hhead, hfull⟩
      refine ⟨?_, ?_⟩
      · by_contra hc
        obtain ⟨s, hs, hsu, hsW⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
        exact hhead s (Nat.mem_primeFactors.mpr ⟨hs, hsW, hW.ne'⟩) hsu
      · intro s hs hsu
        obtain ⟨hspan, hs'⟩ := Finset.mem_filter.mp hs
        obtain ⟨h2, ht⟩ := Finset.mem_Icc.mp hspan
        obtain ⟨hK, ht'⟩ := le_min_iff.mp ht
        exact hfull s (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨h2, le_min hK (le_min_iff.mp ht').1⟩, hs'⟩) hsu
  constructor
  · rintro ⟨⟨hpu, hU⟩, hL, hcop, hno⟩
    exact ⟨hclip.mp ⟨hpu, hU, hL⟩, (hclear hpu hU).mp ⟨hcop, hno⟩⟩
  · rintro ⟨hwindow, hfull⟩
    obtain ⟨hpu, hU, hL⟩ := hclip.mpr hwindow
    exact ⟨⟨hpu, hU⟩, hL, (hclear hpu hU).mpr hfull⟩

/-- The square-birth floor removes a nonnegative part of the nominal
debit. The remaining carry is signed on the same physical endpoints. -/
theorem wave_cofactor_cell_signed_balance {W K L H p : ℕ}
    (hW : 0 < W) (hp : p.Prime) (density : ℚ) :
    let U := L + H
    let B := waveCofactorPrefixBank W K p
    let l := waveCofactorLowerClip L U p
    ((waveCofactorCell W K (L + 1) U p).card : ℚ) =
      density * (H : ℚ) / p - density * ((l : ℚ) - (L / p : ℕ)) +
        density * ((L % p : ℕ) - ((U % p : ℕ) : ℚ)) / p +
        cofactorBankCenteredPrefix B density (U / p) - cofactorBankCenteredPrefix B density l := by
  dsimp only
  let U := L + H
  let B := waveCofactorPrefixBank W K p
  let l := waveCofactorLowerClip L U p
  rw [wave_cofactor_cell_eq_prefix_filter hW hp]
  have hl : l ≤ U / p := min_le_left _ _
  have hsum : (∑ u ∈ Finset.Ioc l (U / p), cofactorBankPulse B u) =
      (((Finset.Ioc l (U / p)).filter (cofactorBankClear B)).card : ℚ) := by
    simpa only [cofactorBankPulse] using
      (Finset.sum_boole (R := ℚ) (cofactorBankClear B) (Finset.Ioc l (U / p)))
  have hprefix := source_cofactor_cell_density_prefix B l (U / p) 1 density hl
  simp only [Nat.div_one] at hprefix
  rw [hsum, Nat.cast_sub hl] at hprefix
  have hphase : (p : ℚ) * ((U / p : ℕ) : ℚ) - (p : ℚ) * ((L / p : ℕ) : ℚ) - (H : ℚ) =
      ((L % p : ℕ) : ℚ) - ((U % p : ℕ) : ℚ) := by
    exact_mod_cast quotient_window_signed_phase L H p
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  change (((Finset.Ioc l (U / p)).filter (cofactorBankClear B)).card : ℚ) = _
  rw [hprefix]
  field_simp
  linear_combination density * hphase

/-- The fraction of a complete predecessor wave retained after each
successive distinct prime. -/
def predecessorFraction : List ℕ → ℚ
  | [] => 1
  | p :: ps => (1 - (p : ℚ)⁻¹) * predecessorFraction ps

def predecessorDebitFraction : List ℕ → ℚ
  | [] => 0
  | p :: ps => (p : ℚ)⁻¹ + (1 - (p : ℚ)⁻¹) * predecessorDebitFraction ps

theorem predecessor_fraction_conservation (ps : List ℕ) :
    predecessorFraction ps + predecessorDebitFraction ps = 1 := by
  induction ps with
  | nil => simp [predecessorFraction, predecessorDebitFraction]
  | cons p ps ih =>
    simp only [predecessorFraction, predecessorDebitFraction]
    linear_combination (1 - (p : ℚ)⁻¹) * ih

/-- The early first-owner mean closes to the residual bank density. All
later sources share that density. The reciprocal sum keeps its sign. -/
theorem wave_nominal_debit_margin (mass reciprocal : ℚ) (ps : List ℕ) :
    mass - mass * (predecessorDebitFraction ps + predecessorFraction ps * reciprocal) =
      mass * predecessorFraction ps * (1 - reciprocal) := by
  linear_combination -mass * predecessor_fraction_conservation ps

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
