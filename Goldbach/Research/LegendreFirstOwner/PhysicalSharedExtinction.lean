import Goldbach.Research.LegendreFirstOwner.BandwiseHarmonicInversion
import Goldbach.Research.LegendreFirstOwner.OwnerClip
import Goldbach.Research.LegendreFirstOwner.OwnerPacket
import Goldbach.Research.LegendreFirstOwner.OwnerReturn
import Goldbach.Research.LegendreFirstOwner.OwnerRung
import Goldbach.Research.LegendreFirstOwner.OwnerScale
import Goldbach.Research.LegendreFirstOwner.OwnerTelescope
import Goldbach.Research.LegendreKorialRows.KorialRows
import Goldbach.Research.LegendreKorialRows.KorialStep
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import LimitsAndBounds.LPFownershipRules

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset LimitsAndBounds.LPFownershipRules

variable {N b p x y a d P L M : ℕ}

/-!
# Physical Shared-Prime Extinction & Depleted-Column Open-Pair Extinction

Pure-discrete (`ℕ` / `ℚ` / `Finset`, zero `ℝ` / `ℂ` imports) upgrades to `OwnerClip` and `OwnerPacket`:

1. **Physically Restricted Shared-Prime Filter (`physSharedFilter` & `live_forward_cover_phys`):**
   Replaces `OwnerClip.foldedReturns`'s unscreened divisor filter `(gapPrimes b N).filter (· ∣ x)`
   with `(gapPrimes b N).filter (fun q => p ≤ q ∧ p * q < N ∧ q ∣ lpfCofactor x)`, preserving
   exact covering soundness for every forward return `y > x` in `liveFiber N b p`.
2. **Exact Shared-Prime Extinction on `p^2 ≥ N` (`phys_shared_filter_empty_of_sq_ge`):**
   Proves `physSharedFilter N b p x = ∅` and `p * (physFoldedReturns N b p L x).card ≤ p * L`
   identically whenever `N ≤ p^2` (eliminating `10 * (N / b)` completely on the upper/late bands).
3. **Sharp Early-Band Shared-Prime Price (`phys_folded_price_sharp`):**
   Replaces `5 * (N / b)` with `4 * (N / p)` on `p < √N` (and `3 * (N / p)` when `(N + 1)^2 ≤ p^5`).
4. **Depleted-Column Open-Pair Extinction (`open_returns_empty_of_large_prime`):**
   Directly answers Astra's `KURAMA_DEC16_RESTART` Question 1: proves `openReturns N b p L x = ∅`
   and `openCount N b p L = 0` identically for ALL `p` with `N ≤ p * (L + 1)` (e.g., `p ≥ N / 5`
   at `L = 4`), completely independently of the prime count `P`.
5. **Exact Bandwise Telescope Cost & Zero-Shared Upper Sleeve (`live_band_cost_exact` &
   `open_band_energy_bound_sq_ge`):** retains `65536 * (1 / liveCut d - 1 / liveCut a)` instead
   of collapsing to `16384 / M`, and drops the upper-band sleeve factor from `3 * L * P` to
   `(2 * L + 1) * d`.
-/

/-- Physically restricted shared-prime cofactor filter: only primes `q ∈ (b, N]` with
`p ≤ q`, `p * q < N`, and `q ∣ lpfCofactor x` can generate a shared-prime forward return. -/
def physSharedFilter (N b p x : ℕ) : Finset ℕ :=
  (gapPrimes b N).filter fun q => p ≤ q ∧ p * q < N ∧ q ∣ lpfCofactor x

/-- Physically restricted folded-return cover (upgrading `OwnerClip.foldedReturns`). -/
def physFoldedReturns (N b p L x : ℕ) : Finset ℕ :=
  returnGrid x (p * L) p ∪
    (physSharedFilter N b p x).biUnion fun q => returnGrid x N (p * q)

/-- Exact covering soundness of `openReturns ∪ physFoldedReturns` on `liveFiber N b p`. -/
theorem live_forward_cover_phys (hb : 2 ≤ b) (hn : N < (b + 1) ^ 3)
    (hp : p ∈ gapPrimes b N) (hx : x ∈ liveFiber N b p) (L : ℕ) :
    (liveFiber N b p).filter (x < ·) ⊆
      openReturns N b p L x ∪ physFoldedReturns N b p L x := by
  intro y hy
  obtain ⟨hy, hl⟩ := mem_filter.mp hy
  let g := (lpfCofactor x).gcd (lpfCofactor y)
  obtain ⟨he, hd, hs, ho⟩ := live_return hb hn hp hx hy hl
  rcases ho with ha | ⟨hq, hpq⟩
  · rw [ha, mul_one] at he hd
    by_cases h : x + 2 * p * L < y
    · exact mem_union_left _ (mem_filter.mpr ⟨hy, h, he⟩)
    refine mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, ?_⟩, hd⟩))
    rw [← mul_assoc]
    exact le_of_not_gt h
  refine mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨g, ?_, ?_⟩))
  · have hg : g ≤ p * g := Nat.le_mul_of_pos_left g (mem_filter.mp hp).2.pos
    have hgap : g ∈ gapPrimes b N :=
      mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨(mem_Ioc.mp (mem_filter.mp hp).1).1.trans_le hpq, hg.trans hs.le⟩, hq⟩
    exact mem_filter.mpr ⟨hgap, hpq, hs, Nat.gcd_dvd_left (lpfCofactor x) (lpfCofactor y)⟩
  have hh := (live_gap hb (live_fiber_owner hp hx).1 (live_fiber_owner hp hy).1 hl).2
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, by linarith [Nat.sub_add_cancel hl.le]⟩, hd⟩

/-- Total shared-prime filter extinction whenever `N ≤ p ^ 2`. -/
theorem phys_shared_filter_empty_of_sq_ge (hsq : N ≤ p ^ 2) :
    physSharedFilter N b p x = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro q hq
  obtain ⟨_, hpq, hlt, _⟩ := mem_filter.mp hq
  have h1 : p ^ 2 ≤ p * q := by rw [sq]; exact Nat.mul_le_mul_left p hpq
  linarith

/-- Sharp power-tower upper bound `p ^ ((physSharedFilter N b p x).card + 1) < (N + 1) ^ 2`. -/
theorem phys_shared_pow_lt (hp : p ∈ gapPrimes b N) (hx : x ∈ liveFiber N b p) :
    p ^ ((physSharedFilter N b p x).card + 1) < (N + 1) ^ 2 := by
  let S := physSharedFilter N b p x
  obtain ⟨hrow, _, hx_eq⟩ := live_fiber_owner hp hx
  have hx_Ioc := mem_Ioc.mp (mem_filter.mp hrow).1
  have hx_pos : 0 < x := lt_of_le_of_lt (Nat.zero_le _) hx_Ioc.1
  have hcof_pos : 0 < lpfCofactor x := by
    by_contra h0
    have hz : lpfCofactor x = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, mul_zero] at hx_eq
    linarith
  have hdvd : rayProduct S ∣ lpfCofactor x :=
    (ray_dvd_iff fun q hq => (mem_filter.mp (mem_filter.mp hq).1).2).mpr
      fun q hq => (mem_filter.mp hq).2.2.2
  have hle_cof : rayProduct S ≤ lpfCofactor x := Nat.le_of_dvd hcof_pos hdvd
  have hpow_le : p ^ S.card ≤ rayProduct S :=
    (prod_const (s := S) p).symm.trans_le (prod_le_prod fun q hq => (mem_filter.mp hq).2.1)
  have hmul : p ^ (S.card + 1) ≤ x := by
    rw [pow_succ', hx_eq]
    exact Nat.mul_le_mul_left p (hpow_le.trans hle_cof)
  have hx_lt : x < (N + 1) ^ 2 := by nlinarith [hx_Ioc.2]
  exact lt_of_le_of_lt hmul hx_lt

/-- Cardinality ceiling `≤ 4` on `physSharedFilter` whenever `N < (b + 1) ^ 3`. -/
theorem phys_shared_card_le_four (hn : N < (b + 1) ^ 3)
    (hp : p ∈ gapPrimes b N) (hx : x ∈ liveFiber N b p) :
    (physSharedFilter N b p x).card ≤ 4 := by
  have hpow := phys_shared_pow_lt hp hx
  have hbp : b + 1 ≤ p := (mem_Ioc.mp (mem_filter.mp hp).1).1
  have hN1 : N + 1 ≤ (b + 1) ^ 3 := hn
  by_contra! hgt
  have h6 : 6 ≤ (physSharedFilter N b p x).card + 1 := by linarith
  have h1 : (b + 1) ^ 6 ≤ p ^ ((physSharedFilter N b p x).card + 1) :=
    (Nat.pow_le_pow_right (Nat.succ_pos b) h6).trans (Nat.pow_le_pow_left hbp _)
  have h2 : (N + 1) ^ 2 ≤ (b + 1) ^ 6 := by
    calc (N + 1) ^ 2 ≤ ((b + 1) ^ 3) ^ 2 := Nat.pow_le_pow_left hN1 2
      _ = (b + 1) ^ 6 := by ring
  linarith

/-- Cardinality ceiling `≤ 3` on `physSharedFilter` whenever `(N + 1) ^ 2 ≤ p ^ 5`. -/
theorem phys_shared_card_le_three (hp5 : (N + 1) ^ 2 ≤ p ^ 5)
    (hp : p ∈ gapPrimes b N) (hx : x ∈ liveFiber N b p) :
    (physSharedFilter N b p x).card ≤ 3 := by
  have hpow := phys_shared_pow_lt hp hx
  have hp_pos : 0 < p := (mem_filter.mp hp).2.pos
  by_contra! hgt
  have h5 : 5 ≤ (physSharedFilter N b p x).card + 1 := by linarith
  have h1 : p ^ 5 ≤ p ^ ((physSharedFilter N b p x).card + 1) :=
    Nat.pow_le_pow_right hp_pos h5
  linarith

/-- General sharp folded-return price using the physical filter (`N / p` per prime, NOT `N / b`!). -/
theorem phys_folded_price_general (hp : p ∈ gapPrimes b N) :
    p * (physFoldedReturns N b p L x).card ≤
      p * L + (physSharedFilter N b p x).card * (N / p) := by
  have hp0 : 0 < p := (mem_filter.mp hp).2.pos
  unfold physFoldedReturns
  refine le_trans (Nat.mul_le_mul_left _ (card_union_le ..)) ?_
  rw [mul_add]
  refine Nat.add_le_add ?_ ?_
  · exact (Nat.mul_le_mul_left p (return_grid_card x (p * L) hp0)).trans (Nat.mul_div_le _ _)
  refine le_trans (Nat.mul_le_mul_left p card_biUnion_le) ?_
  rw [mul_sum]
  refine le_trans (sum_le_card_nsmul _ _ (N / p) ?_) (by simp)
  intro q hq
  have hpq : p ≤ q := (mem_filter.mp hq).2.1
  have hq0 : 0 < q := lt_of_lt_of_le hp0 hpq
  apply (Nat.mul_le_mul_left p (return_grid_card x N (Nat.mul_pos hp0 hq0))).trans
  rw [mul_comm p q, ← Nat.div_div_eq_div_mul]
  exact (Nat.mul_div_le ..).trans (Nat.div_le_div_left hpq hp0)

/-- Zero shared-prime folded-return price for all `p ^ 2 ≥ N`. -/
theorem phys_folded_price_of_sq_ge (hp : p ∈ gapPrimes b N) (hsq : N ≤ p ^ 2) :
    p * (physFoldedReturns N b p L x).card ≤ p * L := by
  have h := phys_folded_price_general (x := x) (L := L) hp
  rw [phys_shared_filter_empty_of_sq_ge hsq, card_empty, zero_mul, add_zero] at h
  exact h

/-- Sharp folded-return price `p * L + 4 * (N / p)` on `p < √N` (upgrading `p * L + 5 * (N / b)`). -/
theorem phys_folded_price_sharp (hn : N < (b + 1) ^ 3)
    (hp : p ∈ gapPrimes b N) (hx : x ∈ liveFiber N b p) :
    p * (physFoldedReturns N b p L x).card ≤ p * L + 4 * (N / p) := by
  exact (phys_folded_price_general (x := x) (L := L) hp).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (phys_shared_card_le_four hn hp hx)) _)

/-- **Direct Answer to Astra's `KURAMA_DEC16_RESTART` Question 1 (Depleted Columns):**
For every prime `p` with `N ≤ p * (L + 1)` (e.g., `p ≥ N / 5` at `L = 4`), `openReturns N b p L x`
is identically empty — completely independently of the shell's prime count `P`! -/
theorem open_returns_empty_of_large_prime (hb : 2 ≤ b)
    (hp : p ∈ gapPrimes b N) (hx : x ∈ liveFiber N b p) (hcut : N ≤ p * (L + 1)) :
    openReturns N b p L x = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨hyf, hgt, hgcd⟩ := mem_filter.mp hy
  have hlt : x < y := lt_of_le_of_lt (Nat.le_add_right x (2 * p * L)) hgt
  obtain ⟨hdvd, hwidth⟩ := live_gap hb (live_fiber_owner hp hx).1 (live_fiber_owner hp hyf).1 hlt
  rw [hgcd] at hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hpos : 0 < 2 * p := Nat.mul_pos Nat.two_pos (mem_filter.mp hp).2.pos
  have hk_gt : L < k := by
    have h1 : 2 * p * L < 2 * p * k := by
      have hsub : 2 * p * L < y - x := by linarith [Nat.sub_add_cancel hlt.le]
      linarith
    exact Nat.lt_of_mul_lt_mul_left h1
  have hk_ge : L + 1 ≤ k := hk_gt
  have hlow : 2 * p * (L + 1) ≤ y - x := by
    rw [hk]
    exact Nat.mul_le_mul_left (2 * p) hk_ge
  have h2N : 2 * N ≤ 2 * p * (L + 1) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left 2 hcut
  linarith

/-- Identical vanishing of `openCount N b p L` on all depleted columns `N ≤ p * (L + 1)`. -/
theorem open_count_zero_of_large_prime (hb : 2 ≤ b)
    (hp : p ∈ gapPrimes b N) (hcut : N ≤ p * (L + 1)) :
    openCount N b p L = 0 := by
  unfold openCount
  have hsum : ∑ x ∈ liveFiber N b p, (openReturns N b p L x).card = 0 :=
    sum_eq_zero fun x hx => by rw [open_returns_empty_of_large_prime hb hp hx hcut, card_empty]
  rw [hsum, mul_zero]

/-- Exact bandwise open-pair energy restricted to `gapPrimes a d`. -/
def openBandEnergy (N b a d L : ℕ) : ℚ :=
  ∑ p ∈ gapPrimes a d, liveGauge N (liveCount N b) p * ((p : ℚ) * (openCount N b p L : ℚ))

/-- Exact bandwise linear telescope cost `65536 * (1 / liveCut d - 1 / liveCut a)` — retaining the
full bandwise denominator instead of collapsing to `16384 / M`. -/
theorem live_band_cost_exact (hm : 0 < M) (hba : b ≤ a) (had : a ≤ d) (hdN : d ≤ N) :
    ∑ p ∈ gapPrimes a d, liveGauge N M p * ((liveFiber N b p).card : ℚ) =
      65536 * (1 / (liveCut N M d : ℚ) - 1 / (liveCut N M a : ℚ)) := by
  have h := live_telescope (N := N) had (fun t => -(1 / (liveRung M t : ℚ)))
  rw [neg_sub_neg] at h
  unfold liveCut
  rw [← h, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [neg_sub_neg]
  have hp_mem : p ∈ gapPrimes b N := by
    obtain ⟨hi, hpr⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hba.trans_lt h1, h2.trans hdN⟩, hpr⟩
  exact live_cost_tick hm (live_rung_tick hp_mem)

/-- Zero-shared per-column bound on every prime `p ∈ gapPrimes b N` with `N ≤ p ^ 2`. -/
theorem open_column_sq_ge (hb : 2 ≤ b) (hn : N < (b + 1) ^ 3)
    (hp : p ∈ gapPrimes b N) (hsq : N ≤ p ^ 2) (hu : p ≤ d) (L : ℕ) :
    p * (liveFiber N b p).card ^ 2 ≤
      p * openCount N b p L + d * (2 * L + 1) * (liveFiber N b p).card := by
  let S := liveFiber N b p
  have he (x : ℕ) (hx : x ∈ S) :
      p * (S.filter (x < ·)).card ≤ p * (openReturns N b p L x).card + d * L := by
    refine (Nat.mul_le_mul_left _ ((card_le_card (live_forward_cover_phys hb hn hp hx L)).trans
      (card_union_le ..))).trans ?_
    rw [mul_add]
    exact Nat.add_le_add_left
      ((phys_folded_price_of_sq_ge hp hsq).trans (Nat.mul_le_mul_right L hu)) _
  have h := sum_le_sum he
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul] at h
  rw [forward_balance, openCount]
  unfold S at h
  have h1 : p * (liveFiber N b p).card ≤ d * (liveFiber N b p).card :=
    Nat.mul_le_mul_right _ hu
  nlinarith

/-- Upgraded zero-shared bandwise `OwnerPacket` inequality on any upper band `[a, d]` with `N ≤ a^2`:
eliminates `10 * (N / b)` completely and keeps the exact bandwise telescope cost! -/
theorem open_band_energy_bound_sq_ge (hb : 2 ≤ b) (hn : N < (b + 1) ^ 3)
    (hm : 0 < liveCount N b) (hba : b ≤ a) (had : a ≤ d) (hdN : d ≤ N)
    (hsq : N ≤ a ^ 2) (L : ℕ) :
    liveBandEnergy N b a d ≤ openBandEnergy N b a d L +
      ((d * (2 * L + 1) : ℕ) : ℚ) *
        (65536 * (1 / (liveCut N (liveCount N b) d : ℚ) -
          1 / (liveCut N (liveCount N b) a : ℚ))) := by
  rw [← live_band_cost_exact hm hba had hdN, liveBandEnergy, openBandEnergy, mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hi, hpr⟩ := mem_filter.mp hp
  obtain ⟨h1, h2⟩ := mem_Ioc.mp hi
  have hp_mem : p ∈ gapPrimes b N :=
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨hba.trans_lt h1, h2.trans hdN⟩, hpr⟩
  have hp_sq : N ≤ p ^ 2 := hsq.trans (Nat.pow_le_pow_left h1.le 2)
  have hx := open_column_sq_ge hb hn hp_mem hp_sq h2 L
  have he : (p : ℚ) * ((liveFiber N b p).card : ℚ) ^ 2 ≤
      (p : ℚ) * (openCount N b p L : ℚ) +
      ((d * (2 * L + 1) : ℕ) : ℚ) * ((liveFiber N b p).card : ℚ) := by
    exact_mod_cast hx
  have hg : 0 ≤ liveGauge N (liveCount N b) p := live_weight_nn ..
  have hmul := mul_le_mul_of_nonneg_left he hg
  nlinarith

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
