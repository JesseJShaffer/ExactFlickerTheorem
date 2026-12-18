module

public import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
public import Goldbach.Research.FLogCurves.StageRulers
public import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock
public import Operations.OMC.NativeOmegaV4_OSPBridge
public import Topologies.Domains.ExactExponentDomains_PrimeEx
public import ExactSpecies.RSC_canonicalDefinitions
public import LimitsAndBounds.GPFownershipRules
public import Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
public import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.PowerBitmapAndBackfillClock

@[expose] public section


open Finset CubicRSCTrapezoidGrammar FLogPLogGLogCurves
open Operations.OMC.NativeOmegaV4_OSPBridge LimitsAndBounds.GPFownershipRules
open Topologies.Domains.ExactExponentDomains_PrimeEx ExactSpecies.RSC_canonicalDefinitions
open Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
  (nextPrimeAbove nextPrimeAbove_spec)

/-- The lower end is open. The upper end stops before the next possible k-fold hit. -/
def stretchSurvivors (z k : ℕ) :=
  (Ioo (z^(k-1)) ((z+1)^k)).filter (isZRough z)

def backfillLayer (z k i : ℕ) := (stretchSurvivors z k).filter fun x => bigOmega x = i
def belowLayer (z k i : ℕ) := (stretchSurvivors z k).filter fun x => bigOmega x < i

/-- Operational selector, independent of the multiplicity readout. -/
def pulseLayer (z k i : ℕ) :=
  (stretchSurvivors z k).filter fun x =>
    extraPulse z (i-1) x = true ∧ ¬extraPulse z i x = true

variable {z k x i j : ℕ}

theorem above_bank_iff : isZRough z x ↔ ∀ p : ℕ, p.Prime → p ∣ x → z < p := by
  constructor
  · intro h p hp hd
    exact lt_of_not_ge fun hle => h p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hle⟩,hp⟩) hd
  · intro h p hm hd
    obtain ⟨hi,hp⟩ := mem_filter.mp hm
    exact (h p hp hd).not_ge (mem_Icc.mp hi).2

/-- Valid even below the stretch and at the unit address. -/
theorem power_stretch_reverse_backfill_omega_lt (hx : 1 ≤ x)
    (hr : isZRough z x) (ht : x < (z+1)^k) : bigOmega x < k := by
  have hv : (z+1)^bigOmega x ≤ x := rough_lower_bound_pow_bigOmega hx (above_bank_iff.mp hr)
  exact lt_of_not_ge fun h => ht.not_ge
    ((Nat.pow_le_pow_right (Nat.succ_pos z) h).trans hv)

theorem stretch_bounds (hz : 1 ≤ z) (hk : 2 ≤ k) (h : x ∈ stretchSurvivors z k) :
    2 ≤ x ∧ 1 ≤ smallOmega x ∧ smallOmega x ≤ plog x ∧
    smallOmega x ≤ bigOmega x ∧ bigOmega x < k := by
  obtain ⟨hi,hr⟩ := mem_filter.mp h
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hi
  have hz' : z < x := (by
    simpa only [pow_one] using (Nat.pow_le_pow_right hz (Nat.le_sub_of_add_le hk : 1 ≤ k-1)).trans_lt hl)
  have hx : 2 ≤ x := hz.trans_lt hz'
  have hx1 : 1 ≤ x := by linarith
  exact ⟨hx,clock_nonunit hx,distinct_source_ceiling hx1,clock_bounds hx1,
    power_stretch_reverse_backfill_omega_lt hx1 hr hu⟩

/-- Both factors of every composite are below the previous upper power. -/
theorem reverse_factor_ceiling {d u : ℕ} (hk : 2 ≤ k) (hd : 1 < d) (hu : 1 < u)
    (h : d*u ∈ stretchSurvivors z k) :
    z < d ∧ d < (z+1)^(k-1) ∧ z < u ∧ u < (z+1)^(k-1) := by
  obtain ⟨hi,hr⟩ := mem_filter.mp h
  have ha : z < d := (above_head hd (bilateral_read.mp hr).1).trans_le
    (Nat.minFac_le (by linarith))
  have hb : z < u := (above_head hu (bilateral_read.mp hr).2).trans_le
    (Nat.minFac_le (by linarith))
  have ht : d*u < (z+1)^(k-1)*(z+1) := by
    rw [← pow_succ, Nat.sub_add_cancel (by linarith : 1 ≤ k)]
    exact (mem_Ioo.mp hi).2
  refine ⟨ha,lt_of_not_ge fun he => ht.not_ge (Nat.mul_le_mul he hb),hb,?_⟩
  rw [mul_comm ((z+1)^(k-1)) (z+1)] at ht
  exact lt_of_not_ge fun he => ht.not_ge (Nat.mul_le_mul ha he)

theorem stretch_partition (hz : 1 ≤ z) (hk : 2 ≤ k) :
    stretchSurvivors z k = (Ico 1 k).biUnion (backfillLayer z k) ∧
    ∀ i j, i ≠ j → Disjoint (backfillLayer z k i) (backfillLayer z k j) := by
  constructor
  · ext m
    constructor
    · intro h
      obtain ⟨_,h1,_,h2,h3⟩ := stretch_bounds hz hk h
      exact mem_biUnion.mpr ⟨_, mem_Ico.mpr ⟨h1.trans h2,h3⟩,mem_filter.mpr ⟨h,rfl⟩⟩
    · intro h
      obtain ⟨_,_,hm⟩ := mem_biUnion.mp h
      exact (mem_filter.mp hm).1
  · exact fun _ _ h => disjoint_left.mpr fun _ hi hj =>
      h ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

theorem reverse_start (hz : 1 ≤ z) (hk : 2 ≤ k) :
    belowLayer z k k = stretchSurvivors z k := by
  exact filter_eq_self.mpr fun _ h => (stretch_bounds hz hk h).2.2.2.2

theorem reverse_step (z k i : ℕ) :
    belowLayer z k (i+1) \ backfillLayer z k i = belowLayer z k i := by
  ext m
  simp only [belowLayer, backfillLayer, mem_sdiff, mem_filter]
  exact ⟨fun ⟨⟨hm,h⟩,hn⟩ => ⟨hm,lt_of_le_of_ne (Nat.le_of_lt_succ h)
    (fun he => hn ⟨hm,he⟩)⟩, fun ⟨hm,h⟩ => ⟨⟨hm,h.trans (Nat.lt_succ_self _)⟩,fun e => h.ne e.2⟩⟩

theorem reverse_terminal (hz : 1 ≤ z) (hk : 2 ≤ k) :
    belowLayer z k 2 = (stretchSurvivors z k).filter Nat.Prime := by
  ext m
  rw [belowLayer, mem_filter, mem_filter]
  refine and_congr_right fun h => ?_
  obtain ⟨h2,ha,_,hb,_⟩ := stretch_bounds hz hk h
  exact ⟨fun hv => bigOmega_eq_one_imp_prime h2 (by linarith),
    fun hp => by rw [bigOmega_prime_eq_one hp]; exact Nat.lt_succ_self 1⟩

theorem pulseLayer_eq (hz : 1 ≤ z) (hk : 2 ≤ k) (hi : 1 ≤ i) :
    pulseLayer z k i = backfillLayer z k i := by
  ext m
  rw [pulseLayer,backfillLayer,mem_filter,mem_filter]
  refine and_congr_right fun hm => ?_
  have hx : 1 ≤ m := (Nat.le_succ 1).trans (stretch_bounds hz hk hm).1
  have h := fun j => extraPulse_read hz j hx (above_bank_iff.mp (mem_filter.mp hm).2)
  rw [h,h,not_lt, ← Nat.succ_le_iff, Nat.succ_eq_add_one, Nat.sub_add_cancel hi]
  exact ⟨fun e => le_antisymm e.2 e.1,fun e => ⟨e.ge,e.le⟩⟩

theorem pulse_backfill_step (hz : 1 ≤ z) (hk : 2 ≤ k) (hi : 1 ≤ i) :
    belowLayer z k (i+1) \ pulseLayer z k i = belowLayer z k i := by
  rw [pulseLayer_eq hz hk hi,reverse_step]

theorem composite_backfill (hz : 1 ≤ z) (hk : 2 ≤ k) (h : x ∈ stretchSurvivors z k)
    (hc : ¬x.Prime) :
    bigOmega x ∈ Ico 2 k ∧ ∀ p : ℕ, p.Prime → p ∣ x → z < p := by
  obtain ⟨h2,h1,_,hb,ht⟩ := stretch_bounds hz hk h
  exact ⟨mem_Ico.mpr ⟨lt_of_le_of_ne (h1.trans hb)
    (fun he => hc (bigOmega_eq_one_imp_prime h2 he.symm)),ht⟩,above_bank_iff.mp (mem_filter.mp h).2⟩

/-- The index i is a pure P-i exactly on the zero-excess part of a layer. -/
theorem layer_purity (hz : 1 ≤ z) (hk : 2 ≤ k) (h : x ∈ backfillLayer z k i) :
    IsPurePk i x ↔ repeatIndexDelta x = 0 := by
  obtain ⟨hm,hi⟩ := mem_filter.mp h
  have hx := (stretch_bounds hz hk hm).1
  rw [clock_pure_iff (by linarith : 1 ≤ x), hi, eq_self, and_true]

theorem square_cutoff (hz : 1 ≤ z) (h : x ∈ stretchSurvivors z 2) :
    x.Prime ∧ IsPurePk 1 x := by
  have h2 := Nat.le_refl 2
  have hx := (stretch_bounds hz h2 h).1
  have he : x ∈ belowLayer z 2 2 := by rwa [reverse_start hz h2]
  rw [reverse_terminal hz h2] at he
  have hpr := (mem_filter.mp he).2
  exact ⟨hpr,(clock_pure_iff (by linarith : 1 ≤ x)).mpr
    ⟨((clock_prime_iff x).mpr hpr).1,bigOmega_prime_eq_one hpr⟩⟩

theorem cubic_cutoff (hz : 1 ≤ z) (h : x ∈ stretchSurvivors z 3) :
    IsPurePk 1 x ∨ IsPurePk 2 x ∨ (bigOmega x = 2 ∧ smallOmega x = 1) := by
  have hk : 2 ≤ 3 := Nat.le_succ _
  obtain ⟨h2,h1,_,hb,ht⟩ := stretch_bounds hz hk h
  have hx : 1 ≤ x := by linarith
  by_cases hp : x.Prime
  · exact Or.inl ((clock_pure_iff hx).mpr ⟨((clock_prime_iff x).mpr hp).1,bigOmega_prime_eq_one hp⟩)
  have hl := (mem_Ico.mp (composite_backfill hz hk h hp).1).1
  by_cases he : repeatIndexDelta x = 0
  · exact Or.inr (Or.inl ((clock_pure_iff hx).mpr ⟨he,by linarith⟩))
  have hlt := lt_of_not_ge fun hh => he (Nat.sub_eq_zero_of_le hh)
  exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem quartic_cutoff (hz : 1 ≤ z) (h : x ∈ stretchSurvivors z 4) :
    IsPurePk 1 x ∨ IsPurePk 2 x ∨ IsPurePk 3 x ∨
      (bigOmega x = 2 ∧ smallOmega x = 1) ∨
      (bigOmega x = 3 ∧ (smallOmega x = 1 ∨ smallOmega x = 2)) := by
  obtain ⟨h2,h1,_,hb,ht⟩ := stretch_bounds hz (by norm_num) h
  by_cases he : repeatIndexDelta x = 0
  · have hi := (clock_pure_iff (k := bigOmega x) (by linarith : 1 ≤ x)).mpr ⟨he,rfl⟩
    rcases Nat.eq_or_lt_of_le (h1.trans hb) with a | a
    · exact Or.inl (a.symm ▸ hi)
    rcases Nat.eq_or_lt_of_le (show 2 ≤ bigOmega x from a) with b | b
    · exact Or.inr (Or.inl (b.symm ▸ hi))
    have h3 : bigOmega x = 3 := by linarith
    exact Or.inr (Or.inr (Or.inl (h3 ▸ hi)))
  have hl : smallOmega x < bigOmega x := lt_of_not_ge fun hh => he (Nat.sub_eq_zero_of_le hh)
  right; right; right
  rcases (Nat.eq_or_lt_of_le (show 2 ≤ bigOmega x by linarith)) with h2 | h3
  · exact Or.inl ⟨h2.symm,by linarith⟩
  exact Or.inr ⟨by linarith, or_iff_not_imp_left.mpr fun hne =>
    by have := lt_of_le_of_ne h1 (Ne.symm hne); linarith⟩

/-- Inside the square procession the diagonal exception disappears. -/
theorem cube_shell_backfill {W N : ℕ} (hw : 2 ∣ W) (hu : N*N+2*N < (z+1)^3) :
    pulse2Image W N z = (pulse1Survivors W N z).filter (fun m => bigOmega m = 2) ∧
    ∀ m ∈ pulse2Image W N z, IsPurePk 2 m := by
  have hp := fun m => (pulse2Image_iff_P2t (x := m) hw hu)
  constructor
  · ext m
    rw [pulse2Image_eq hw, mem_filter, mem_filter]
    refine and_congr_right fun h => ?_
    constructor
    · intro hc
      have hi := (mem_filter.mp (mem_filter.mp h).1).1
      have hm := (shell_bounds hi).1
      have hs := (hp m).mp (by rw [pulse2Image_eq hw]; exact mem_filter.mpr ⟨h,hc⟩)
      exact ((clock_pure_iff (by linarith : 1 ≤ m)).mp hs.2).2
    · exact fun he ha => (by linarith [bigOmega_prime_eq_one ha] : False)
  · exact fun m h => ((hp m).mp h).2

/-! ## Cascade C6 (`v3.83.0`): Sharp `(nextPrimeAbove z)^k` Onset Horizon Upgrade

Striking primes `≤ z` already forces every surviving prime divisor `p` to satisfy
`nextPrimeAbove z ≤ p` (not merely `z + 1 ≤ p`). Replacing `(z + 1)^k` with
`(nextPrimeAbove z)^k` yields free zero-cost horizon coverage (e.g. `+17.42%` cubic
coverage at `z = 199 → 211`) without striking a single extra prime. -/

/-- Extended `z`-rough stretch up to the sharp `(nextPrimeAbove z)^k` onset horizon. -/
def nextPrimeStretchSurvivors (z k : ℕ) : Finset ℕ :=
  (Ioo (z ^ (k - 1)) ((nextPrimeAbove z) ^ k)).filter (isZRough z)

theorem nextPrimeAbove_ge_succ (z : ℕ) : z + 1 ≤ nextPrimeAbove z :=
  (nextPrimeAbove_spec z).1.2.1

theorem stretchSurvivors_subset_nextPrimeStretchSurvivors (z k : ℕ) :
    stretchSurvivors z k ⊆ nextPrimeStretchSurvivors z k := by
  intro m hm
  obtain ⟨hi, hr⟩ := mem_filter.mp hm
  obtain ⟨hl, hu⟩ := mem_Ioo.mp hi
  exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨hl,
    lt_of_lt_of_le hu (Nat.pow_le_pow_left (nextPrimeAbove_ge_succ z) k)⟩, hr⟩

/-- Sharp `#147` rough lower bound using `nextPrimeAbove z` instead of `z + 1`. -/
theorem rough_lower_bound_pow_nextPrimeAbove {z x : ℕ} (hx : 1 ≤ x) (hr : isZRough z x) :
    (nextPrimeAbove z) ^ bigOmega x ≤ x := by
  have hspec := nextPrimeAbove_spec z
  have hpos : 1 ≤ nextPrimeAbove z := le_trans (Nat.succ_le_succ (Nat.zero_le z)) hspec.1.2.1
  have hrough : ∀ p : ℕ, p.Prime → p ∣ x → nextPrimeAbove z - 1 < p := by
    intro p hp hd
    have hgt : z < p := above_bank_iff.mp hr p hp hd
    have hle : nextPrimeAbove z ≤ p := hspec.2.1 p hp hgt
    exact Nat.lt_of_lt_of_le (Nat.sub_lt hpos (Nat.zero_lt_one)) hle
  have hraw := rough_lower_bound_pow_bigOmega (n := x) (r0 := nextPrimeAbove z - 1) hx hrough
  rwa [Nat.sub_add_cancel hpos] at hraw

/-- Sharp reverse-backfill multiplicity ceiling `< k` up to `(nextPrimeAbove z)^k`. -/
theorem nextPrimeAbove_power_stretch_omega_lt {z k x : ℕ} (hx : 1 ≤ x)
    (hr : isZRough z x) (ht : x < (nextPrimeAbove z) ^ k) : bigOmega x < k := by
  have hv : (nextPrimeAbove z) ^ bigOmega x ≤ x := rough_lower_bound_pow_nextPrimeAbove hx hr
  have hpos : 0 < nextPrimeAbove z := lt_of_lt_of_le (Nat.succ_pos z) (nextPrimeAbove_ge_succ z)
  exact lt_of_not_ge fun h => ht.not_ge ((Nat.pow_le_pow_right hpos h).trans hv)

theorem nextPrimeStretch_bounds {z k x : ℕ} (hz : 1 ≤ z) (hk : 2 ≤ k)
    (h : x ∈ nextPrimeStretchSurvivors z k) :
    2 ≤ x ∧ 1 ≤ smallOmega x ∧ smallOmega x ≤ plog x ∧
    smallOmega x ≤ bigOmega x ∧ bigOmega x < k := by
  obtain ⟨hi, hr⟩ := mem_filter.mp h
  obtain ⟨hl, hu⟩ := mem_Ioo.mp hi
  have hz' : z < x := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right hz (Nat.le_sub_of_add_le hk : 1 ≤ k - 1)).trans_lt hl
  have hx : 2 ≤ x := hz.trans_lt hz'
  have hx1 : 1 ≤ x := by linarith
  exact ⟨hx, clock_nonunit hx, distinct_source_ceiling hx1, clock_bounds hx1,
    nextPrimeAbove_power_stretch_omega_lt hx1 hr hu⟩

/-- Sharp Square Cutoff: every `z`-rough survivor in `(z, (nextPrimeAbove z)^2)` is prime! -/
theorem nextPrimeAbove_square_cutoff {z x : ℕ} (hz : 1 ≤ z)
    (h : x ∈ nextPrimeStretchSurvivors z 2) : x.Prime ∧ IsPurePk 1 x := by
  obtain ⟨h2, h1, _, hb, ht⟩ := nextPrimeStretch_bounds hz (Nat.le_refl 2) h
  have hbo : bigOmega x = 1 := by linarith
  have hpr : x.Prime := bigOmega_eq_one_imp_prime h2 hbo
  exact ⟨hpr, (clock_pure_iff (by linarith : 1 ≤ x)).mpr
    ⟨((clock_prime_iff x).mpr hpr).1, bigOmega_prime_eq_one hpr⟩⟩

/-- Sharp Cubic Cutoff: every `z`-rough survivor in `(z^2, (nextPrimeAbove z)^3)` has `Ω ≤ 2`! -/
theorem nextPrimeAbove_cubic_cutoff {z x : ℕ} (hz : 1 ≤ z)
    (h : x ∈ nextPrimeStretchSurvivors z 3) :
    IsPurePk 1 x ∨ IsPurePk 2 x ∨ (bigOmega x = 2 ∧ smallOmega x = 1) := by
  obtain ⟨h2, h1, _, hb, ht⟩ := nextPrimeStretch_bounds hz (Nat.le_succ 2) h
  have hx : 1 ≤ x := by linarith
  by_cases hp : x.Prime
  · exact Or.inl ((clock_pure_iff hx).mpr ⟨((clock_prime_iff x).mpr hp).1, bigOmega_prime_eq_one hp⟩)
  have hbo2 : bigOmega x = 2 := by
    have hne1 : bigOmega x ≠ 1 := fun he => hp (bigOmega_eq_one_imp_prime h2 he)
    have hge2 : 2 ≤ bigOmega x := lt_of_le_of_ne (h1.trans hb) hne1.symm
    linarith
  by_cases he : repeatIndexDelta x = 0
  · exact Or.inr (Or.inl ((clock_pure_iff hx).mpr ⟨he, hbo2⟩))
  have hlt : smallOmega x < bigOmega x := lt_of_not_ge fun hh => he (Nat.sub_eq_zero_of_le hh)
  exact Or.inr (Or.inr ⟨hbo2, by linarith⟩)

/-- Concrete benchmark (`z = 199 → nextPrimeAbove 199 = 211`): cubic horizon grows strictly > 17%. -/
theorem nextPrimeAbove_199_cubic_gain_strict :
    (199 + 1 : ℕ) ^ 3 < 211 ^ 3 ∧ (211 ^ 3 - (199 + 1) ^ 3) * 100 > 17 * (199 + 1) ^ 3 := by
  constructor <;> norm_num

end

end ExactFlickerTheorem.Research.PowerBitmapAndBackfillClock
