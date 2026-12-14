module

public import Goldbach.Research.LegendreCubeLPFGeode.StrictCubeHeadAdmissibility
public import Goldbach.Research.LegendreCubeLPFGeode.TransposedSingleQuotientLPF
public import Goldbach.Research.LegendreM7.LegendreM7AShieldBridgeCapstone
public import Goldbach.Research.JhObstruction.JhM6Frontier
public import Goldbach.Research.JhObstruction.JhHeadTurnover
public import Goldbach.Research.JhObstruction.JhM6Trough
public import Goldbach.Research.JhObstruction.JhM6Split
public import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
public import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock
public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
public import Topologies.Domains.ExactExponentDomains_PrimeEx
public import LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreCubeLPFGeode

@[expose] public section

open Finset FirstWave LegendreM7 PowerBitmapAndBackfillClock
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion Topologies.Domains.ExactExponentDomains_PrimeEx
open LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge

variable {W t h q z y a p b n : ℕ}

def bankOmega (B : Finset ℕ) (b : ℕ) := (B.filter fun d => d ∣ b).card

def midBankOmega (base y b : ℕ) := bankOmega ((Ioc base y).filter Nat.Prime) b

theorem unit_b_prime_indicator_le_even_bonfPoly {B : Finset ℕ}
    (hB : ∀ d ∈ B, Nat.Prime d ∧ d ≤ y) (hy : y < b) (m : ℕ) :
    (b.Prime → bankOmega B b = 0) ∧
    (if b.Prime then (1 : ℤ) else 0) ≤ bonfPoly (2*m) (bankOmega B b) := by
  have hz (hb : b.Prime) : bankOmega B b = 0 := by
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun d hd => ?_)
    obtain ⟨hm,hdv⟩ := mem_filter.mp hd
    obtain ⟨hp,hle⟩ := hB d hm
    exact hy.not_ge ((Nat.prime_dvd_prime_iff_eq hp hb).mp hdv ▸ hle)
  refine ⟨hz,?_⟩
  by_cases hp : b.Prime
  · rw [ite_eq_left hp,hz hp,bonfPoly_zero_right]
  · rw [ite_eq_right hp]
    exact (bonfPoly_even_nonneg_and_ge_ind m _).1

theorem mid_bank_majorant (base : ℕ) (hy : y < b) (m : ℕ) :
    (b.Prime → midBankOmega base y b = 0) ∧
    (if b.Prime then (1 : ℤ) else 0) ≤ bonfPoly (2*m) (midBankOmega base y b) :=
  unit_b_prime_indicator_le_even_bonfPoly (B := (Ioc base y).filter Nat.Prime)
    (fun _ hd => ⟨(mem_filter.mp hd).2,(mem_Ioc.mp (mem_filter.mp hd).1).2⟩) hy m

/-- The strict cube gives a square cutoff on the last quotient, including a = b. -/
theorem cap_bounds (hc : (t+h)*W-1 < (z+1)*(y+1)^3)
    (hx : ⟨a,⟨p,b⟩⟩ ∈ Cap2Set W t h q z y) :
    2 ≤ b ∧ y < b ∧ b.Coprime W ∧ b < (y+1)^2 := by
  obtain ⟨ha,hr⟩ := mem_sigma.mp hx
  obtain ⟨hp,hm⟩ := mem_sigma.mp hr
  have hs := (mem_filter.mp hp).1
  obtain ⟨hai,hap⟩ := mem_filter.mp ha
  have hy := (mem_Ioc.mp hai).1
  obtain ⟨⟨_,hu⟩,⟨ho,_⟩,hb⟩ := (mem_unitB hap.pos (trimmed_prime hs).pos).mp hm
  refine ⟨hap.two_le.trans ho,hy.trans_le ho,hb,Nat.lt_of_mul_lt_mul_left (a := (z+1)*(y+1)) ?_⟩
  calc
    _ ≤ p*a*b := Nat.mul_le_mul_right b (Nat.mul_le_mul (mem_filter.mp hs).2.1 hy)
    _ < (z+1)*(y+1)^3 := hu.trans_lt hc
    _ = _ := by ring

theorem spill_indicator_sum (hw : 0 < W) (ht : 1 ≤ t)
    (base : ∀ d : ℕ, d.Prime → d ∣ W → d ≤ y) (hc : (t+h)*W-1 < (z+1)*(y+1)^3) :
    (shieldSpill W t h q z y : ℤ) =
      ∑ v ∈ Cap2Set W t h q z y, if v.2.2.Prime then (1 : ℤ) else 0 := by
  rw [spill_eq_prime_cap_card hw ht base hc,sum_boole]

theorem shieldSpill_le_gem07c_even_geode_unit_b_majorant (hw : 0 < W) (ht : 1 ≤ t)
    (base : ∀ d : ℕ, d.Prime → d ∣ W → d ≤ y) (hc : (t+h)*W-1 < (z+1)*(y+1)^3)
    (p₀ m : ℕ) :
    (shieldSpill W t h q z y : ℤ) ≤
      ∑ v ∈ Cap2Set W t h q z y, bonfPoly (2*m) (midBankOmega p₀ y v.2.2) := by
  rw [spill_indicator_sum hw ht base hc]
  refine sum_le_sum ?_
  rintro ⟨a,⟨p,b⟩⟩ hx
  exact (mid_bank_majorant p₀ (cap_bounds hc hx).2.1 m).2

theorem shieldSpill_le_bonf2 (hw : 0 < W) (ht : 1 ≤ t)
    (base : ∀ d : ℕ, d.Prime → d ∣ W → d ≤ y) (hc : (t+h)*W-1 < (z+1)*(y+1)^3)
    (p₀ : ℕ) :
    (shieldSpill W t h q z y : ℤ) ≤
      ∑ v ∈ Cap2Set W t h q z y, bonfPoly 2 (midBankOmega p₀ y v.2.2) :=
  shieldSpill_le_gem07c_even_geode_unit_b_majorant hw ht base hc p₀ 1

theorem shieldSpill_le_bonf4 (hw : 0 < W) (ht : 1 ≤ t)
    (base : ∀ d : ℕ, d.Prime → d ∣ W → d ≤ y) (hc : (t+h)*W-1 < (z+1)*(y+1)^3)
    (p₀ : ℕ) :
    (shieldSpill W t h q z y : ℤ) ≤
      ∑ v ∈ Cap2Set W t h q z y, bonfPoly 4 (midBankOmega p₀ y v.2.2) :=
  shieldSpill_le_gem07c_even_geode_unit_b_majorant hw ht base hc p₀ 2

/-- A generated unit excludes the entire base bank. -/
theorem next_prime_floor (hb : b.Coprime (genPrimorial n)) {d : ℕ} (hp : d.Prime) (hd : d ∣ b) :
    genPrimeAt (n+1) ≤ d := by
  have h := genPrimeAt_and_genPrimorial_spec n
  have hn := hp.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_left hd hb)
  have hl := lt_of_not_ge fun he => hn ((h.2.2.2.1 d hp).mpr he)
  exact le_of_not_gt fun hh => h.2.2.2.2.2 d hl hh hp

theorem mid_bank_zero_iff_prime (hb : b.Coprime (genPrimorial n))
    (hl : 2 ≤ b) (hy : y < b) (hu : b < (y+1)^2) :
    midBankOmega (genPrimeAt n) y b = 0 ↔ b.Prime := by
  refine ⟨fun hz => Decidable.byContradiction fun hn => ?_,(mid_bank_majorant _ hy 1).1⟩
  have hp := Nat.minFac_prime (show b ≠ 1 by linarith)
  have hd := Nat.minFac_dvd b
  have hm := (genPrimeAt_and_genPrimorial_spec n).2.2.2.2.1.trans_le (next_prime_floor hb hp hd)
  have hs := (Nat.minFac_sq_le_self (by linarith) hn).trans_lt hu
  have hle : b.minFac ≤ y :=
    Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_left (by norm_num : (2:ℕ) ≠ 0)).mp hs)
  exact (card_pos.mpr ⟨b.minFac,mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hm,hle⟩,hp⟩,hd⟩⟩).ne' hz

/-- The exact excess charged by each struck candidate is a single binomial term. -/
theorem even_geode_excess (ht : 1 ≤ t) (hy : genPrimeAt n ≤ y)
    (hc : (t+h)*genPrimorial n-1 < (z+1)*(y+1)^3) (m : ℕ) :
    let C := Cap2Set (genPrimorial n) t h q z y
    let r := fun v : Σ _ : ℕ, Σ _ : ℕ, ℕ => midBankOmega (genPrimeAt n) y v.2.2
    (∑ v ∈ C, bonfPoly (2*m) (r v)) =
      (shieldSpill (genPrimorial n) t h q z y : ℤ) +
        ∑ v ∈ C, if r v = 0 then 0 else (Nat.choose (r v - 1) (2*m) : ℤ) := by
  have hw := lt_of_lt_of_le (by norm_num : 0 < 2) (genPrimorial_two_le n)
  have base := (genPrimeAt_and_genPrimorial_spec n).2.2.2.1
  dsimp only
  rw [spill_indicator_sum hw ht (fun d hp hd => ((base d hp).mp hd).trans hy) hc,
    ← sum_add_distrib]
  refine sum_congr rfl ?_
  rintro ⟨a,⟨p,b⟩⟩ hx
  obtain ⟨hl,hg,hb,hu⟩ := cap_bounds hc hx
  dsimp only
  simp only [← mid_bank_zero_iff_prime hb hl hg hu]
  rcases Nat.eq_zero_or_pos (midBankOmega (genPrimeAt n) y b) with hz | hr
  · simp only [hz,bonfPoly_zero_right,↓reduceIte,add_zero]
  · rw [bonfPoly_eq_signed_choose_pred _ _ hr,pow_mul,show (-1 : ℤ)^2 = 1 by norm_num,
      one_pow,one_mul,ite_eq_right hr.ne',ite_eq_right hr.ne',zero_add]

/-- Vertical multiplicity bounds the horizontal rank of the mid-bank. -/
theorem mid_bank_depth {k : ℕ} (hb : b.Coprime (genPrimorial n)) (hl : 1 ≤ b)
    (hu : b < genPrimeAt (n+1)^k) : midBankOmega (genPrimeAt n) y b < k := by
  have hq := (genPrimeAt_and_genPrimorial_spec (n+1)).2.1.pos
  have hr : bigOmega b < k := by
    apply power_stretch_reverse_backfill_omega_lt (z := genPrimeAt (n+1)-1) hl
    · apply above_bank_iff.mpr
      exact fun _ hp hd => (Nat.sub_lt hq (by norm_num : 0 < (1:ℕ))).trans_le
        (next_prime_floor hb hp hd)
    · rwa [Nat.sub_add_cancel hq]
  refine lt_of_le_of_lt (le_trans ?_ (clock_bounds hl)) hr
  unfold midBankOmega bankOmega smallOmega
  apply card_le_card
  intro d hd
  exact (mem_primeDivisorSupport_iff hl).mpr
    ⟨(mem_filter.mp (mem_filter.mp hd).1).2,(mem_filter.mp hd).2⟩

theorem shieldSpill_eq_geode_of_depth (ht : 1 ≤ t) (hy : genPrimeAt n ≤ y)
    (hc : (t+h)*genPrimorial n-1 < (z+1)*(y+1)^3) {D : ℕ}
    (hs : (y+1)^2 ≤ genPrimeAt (n+1)^(D+1)) :
    (shieldSpill (genPrimorial n) t h q z y : ℤ) =
      ∑ v ∈ Cap2Set (genPrimorial n) t h q z y, bonfPoly D (midBankOmega (genPrimeAt n) y v.2.2) := by
  have hw := lt_of_lt_of_le (by norm_num : 0 < 2) (genPrimorial_two_le n)
  have base := (genPrimeAt_and_genPrimorial_spec n).2.2.2.1
  rw [spill_indicator_sum hw ht (fun d hp hd => ((base d hp).mp hd).trans hy) hc]
  refine sum_congr rfl ?_
  rintro ⟨a,⟨p,b⟩⟩ hx
  obtain ⟨hl,hg,hb,hu⟩ := cap_bounds hc hx
  have hr := mid_bank_depth (y := y) hb (by linarith) (hu.trans_le hs)
  dsimp only
  simp only [bonfPoly_eq_zero_ind_of_le (Nat.le_of_lt_succ hr),mid_bank_zero_iff_prime hb hl hg hu]

/-- At sufficient depth the production split test is exactly the candidate sum test. -/
theorem geode_balance_iff_of_depth (ht : t ∈ freshGaps n h)
    (hy : genPrimeAt n ≤ y) (hz : y ≤ scanCut n h)
    (hc : (t+h)*genPrimorial n-1 < (scanCut n h+1)*(y+1)^3) {D : ℕ}
    (hs : (y+1)^2 ≤ genPrimeAt (n+1)^(D+1)) :
    let W := genPrimorial n
    let q := genPrimeAt (n+1)
    let z := scanCut n h
    (∑ v ∈ Cap2Set W t h q z y, bonfPoly D (midBankOmega (genPrimeAt n) y v.2.2)) <
      (blockPure W t h : ℤ) ↔ splitBill W t h q z y < headSupply W t h q z := by
  have hl := (mem_Icc.mp (mem_filter.mp ht).1).1
  dsimp only
  rw [← shieldSpill_eq_geode_of_depth hl hy hc hs,Int.ofNat_lt]
  exact shield_balance_iff ht hz

/-- Only production margin troughs require a strict comparison. -/
theorem shield_pass_of_geode_majorant_lt_blockPure (n h m : ℕ)
    (hn : 2 ≤ n) (hh : 1 ≤ h)
    (hs : scanTop n h < (scanCut n h+1)*(3*(genPrimorial n).sqrt+1)^3)
    (hcap :
      let W := genPrimorial n
      let q := genPrimeAt (n+1)
      let z := scanCut n h
      let y := yCubeAll z (scanTop n h)
      ∀ t ∈ freshGaps n h, marginTrough (freshGaps n h) (fun i => blockPure W i h)
        (fun i => shieldSpill W i h q z y) t →
        (∑ v ∈ Cap2Set W t h q z y, bonfPoly (2*m) (midBankOmega (genPrimeAt n) y v.2.2)) <
          (blockPure W t h : ℤ)) :
    ShieldPass n h := by
  have hb := scan_covers_base hn hh
  obtain ⟨ha,hz,hc⟩ := scan_head_admissible hs
  refine ⟨_,ha,hz,?_⟩
  dsimp only
  intro t ht hm
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp ht).1
  have hw := lt_of_lt_of_le (by norm_num : 0 < 2) (genPrimorial_two_le n)
  have base := (genPrimeAt_and_genPrimorial_spec n).2.2.2.1
  apply Int.ofNat_lt.mp
  exact lt_of_le_of_lt (shieldSpill_le_gem07c_even_geode_unit_b_majorant hw hl
    (fun d hp hd => ((base d hp).mp hd).trans hb) (hc t hu) _ m) (hcap t ht hm)

end
end ExactFlickerTheorem.Research.LegendreCubeLPFGeode
