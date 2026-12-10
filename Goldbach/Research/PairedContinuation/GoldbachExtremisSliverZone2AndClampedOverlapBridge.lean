module

public import Operations.ReciprocityRules.ModularComplementRules
public import LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge
public import PrimePulseGenerator.FactorialPrimorialGeneratorSource
public import Goldbach.ExactFlickerGeneralizedGoldbachBinary
public import Goldbach.Research.Support.PureNatBertrand
public import Goldbach.Research.PairedContinuation.BilateralM3CompulsoryOverlapDisjointSemiprimeAndBonferroniBridge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

open scoped BigOperators
open ExactFlickerTheorem.Operations.ReciprocityRules.ModularComplementRules (targetComplement omcDefect)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation (depthPulse depthBand)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge (mirroredGram)
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource (IsNextPrimeAboveCutoff)
open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
  (minDiv minDiv_spec minDiv_sq_le_of_lt constructive_coprime_of_prime_not_dvd)
open ExactFlickerTheorem.Goldbach.Research.Support.PureNatBertrand (exists_prime_lt_and_le_two_mul_pureNat)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BilateralM3CompulsoryOverlapDisjointSemiprimeAndBonferroniBridge
  (bilatHeadRough bilatHeadRough_iff genTailBank genPairBank genPairHit genCompMinus genCompPlus genGood
   genBilateral_four_way_conservation bilatCarrierV bilatCompMinus bilatCompPlus bilatGood
   bilatCarrierV_invariant semiprime_bilateral_lpf_pairs_disjoint bilateral_m3_overlap_certified_floor)
open ExactFlickerTheorem.Goldbach.limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open ExactFlickerTheorem.Goldbach.limits.EvenToMidpointRelationships
  (MidpointWaveActivationWitness midpointGenerationWave)
open ExactFlickerTheorem.Goldbach.ExactFlickerGeneralizedGoldbachBinary
  (MidpointWaveActivationAbove binary_goldbach_from_constructive_base_and_wave_activation)

@[expose] public section

/-!
# Goldbach `#084` Zone-2 Extinction, `#169` Rank-1 Gram, Clamped `ρ_eff` Overlap & `A.7` Extremis `L_cd = 0` Sliver Bridge
Pure discrete `ℕ / ℤ / ℚ` opt-in research bridge (pure discrete arithmetic only, zero nonconstructive choice,
zero forbidden tokens):
1. **Section 1 (`#084`):** Bilateral residual-0 disjointness (`q ∤ E ⇒ 0` simultaneous same-`q` hits,
   exact `omcDefect` phase lock) and Zone-2 lower extinction (`E / q < 2 * q ↔ E < 2 * q^2 ⇒ L_z2 = 0`).
2. **Section 2 (`#169`):** Rank-1 collapse of `mirroredGram S E p k l` to `(0, 0)` support whenever head prime `p`
   is cleared from both arms of `S`.
3. **Section 3 (`P2-P2` Geometry & `v3.27-GUARD-GB-01`):** Pure-`ℕ` Quarter-Circle Disk Law (`q_1^2 + q_2^2 ≤ E`),
   AM-GM CRT Period Law (`2 * q_1 * q_2 ≤ E`), coprime `q_1 ≠ q_2` vs. diagonal `q_1 = q_2 ∣ E` CRT split,
   exact clamped `ρ_eff = min ρ_ovl 1` 2D box-monotonicity theorem in pure `ℚ`, and overlap-credited receivers.
4. **Section 4 (`A.7` Flagship Pure-`ℕ` Extremis `L_cd = 0` Sliver):** Constructive `icbrtNat` and `nextPrimeAbove`
   via `PureNatBertrand`, unconditional `E < p_0(E)^3` zero-collision `P2-P2` (`∀ E ≥ 8`), unconditional `L_cd_ext = 0`
   on `[7, p_0^2)`, unconditional pure-`ℕ` `p_0(E)^2 ≤ E / 2` (`∀ E ≥ 50`, sharp at `E = 48`), zero moving-midpoint
   boundary `Bdry_ext = 0`, and single-arm Extremis Goldbach receivers wired directly into `#113`.
-/

/-! ## Section 1: `#084` Bilateral Residual-0 Disjointness & Zone-2 Lower Extinction -/

/-- **`#084` Bilateral Residual-0 Disjointness:** if `q ∤ E` and `x + y = E`, then `q` cannot divide both arms. -/
theorem bilateral_residual_zero_disjoint {E x y q : ℕ} (hsum : x + y = E) (hnd : ¬ (q ∣ E)) :
    ¬ (q ∣ x ∧ q ∣ y) := fun ⟨hx, hy⟩ => hnd (hsum ▸ dvd_add hx hy)

/-- **`#084` Unshielded `omcDefect` Phase Lock & Finset Arm Disjointness:**
When `q ∤ E`, a hit on either arm locks the opposite arm's remainder and `omcDefect` to `E`, making
lower and upper same-`q` hit slices on any carrier `S ⊆ [0, E]` strictly disjoint. -/
theorem bilateral_residual_zero_omcDefect_lock {E x q : ℕ} (S : Finset ℕ)
    (hx : x ≤ E) (_hq : 1 ≤ q) (hnd : ¬ (q ∣ E)) (hS : ∀ a ∈ S, a ≤ E) :
    (q ∣ x → targetComplement E x % q = E % q ∧ 0 < targetComplement E x % q ∧
      omcDefect (targetComplement E x) q = omcDefect E q) ∧
    (q ∣ targetComplement E x → x % q = E % q ∧ 0 < x % q ∧ omcDefect x q = omcDefect E q) ∧
    Disjoint (S.filter fun a => q ∣ a) (S.filter fun a => q ∣ targetComplement E a) := by
  have hEmod_pos : 0 < E % q := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hnd)
  refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨k, hk⟩ => ?_, Finset.disjoint_left.mpr fun a ha1 ha2 => ?_⟩
  · have hE_eq : E = targetComplement E x + k * q := by unfold targetComplement; linarith [Nat.sub_add_cancel hx]
    have hm : targetComplement E x % q = E % q := by conv_rhs => rw [hE_eq, Nat.add_mul_mod_self_right]
    exact ⟨hm, hm.symm ▸ hEmod_pos, by unfold omcDefect; rw [hm]⟩
  · have hE_eq : E = x + k * q := by unfold targetComplement at hk; linarith [Nat.sub_add_cancel hx]
    have hm : x % q = E % q := by conv_rhs => rw [hE_eq, Nat.add_mul_mod_self_right]
    exact ⟨hm, hm.symm ▸ hEmod_pos, by unfold omcDefect; rw [hm]⟩
  · obtain ⟨haS, hda⟩ := Finset.mem_filter.mp ha1; obtain ⟨_, hdb⟩ := Finset.mem_filter.mp ha2
    exact bilateral_residual_zero_disjoint (Nat.add_sub_of_le (hS a haS)) hnd ⟨hda, hdb⟩

/-- Exact Zone-2 integer equivalence: `Q_q = E / q < 2 * q ↔ E < 2 * q^2`. -/
theorem zone2_quotient_iff {E q : ℕ} (hq : 1 ≤ q) : E / q < 2 * q ↔ E < 2 * q ^ 2 := by
  rw [Nat.div_lt_iff_lt_mul hq, show 2 * q * q = 2 * q ^ 2 by ring]

/-- **Zone-2 Lower Extinction (`Q_q < 2 * q ⇒ L_z2 = 0`):** if `E < 2 * q^2` and `x ≤ E / 2`, then `x < q^2`. -/
theorem zone2_lower_extinction {E q x : ℕ} (hZ2 : E < 2 * q ^ 2) (hx : x ≤ E / 2) :
    x < q ^ 2 ∧ (q ∣ x → x < q ^ 2) ∧ ¬ (q * q ≤ x ∧ q ∣ x) := by
  have h2x : 2 * x < 2 * q ^ 2 := lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left 2 hx) (Nat.mul_div_le E 2)) hZ2
  have hlt : x < q ^ 2 := by linarith
  exact ⟨hlt, fun _ => hlt, fun ⟨hsq, _⟩ => Nat.not_le_of_gt hlt (by simpa only [pow_two] using hsq)⟩

/-- Finset corollary: Zone-2 primes give `0` lower square-onset hits and an empty `P2-P2` overlap row. -/
theorem zone2_lower_slice_and_p2p2_row_empty (E z q₁ q₂ : ℕ) (hq₁ : 1 ≤ q₁) (hZ2 : E / q₁ < 2 * q₁) :
    (bilatCarrierV E z).filter (fun x => q₁ ∣ x ∧ q₁ * q₁ ≤ x) = ∅ ∧
    genPairHit (bilatCarrierV E z) (fun x => E - x) (q₁, q₂) = ∅ := by
  have hZ2' : E < 2 * q₁ ^ 2 := (zone2_quotient_iff hq₁).mp hZ2
  constructor <;> rw [Finset.eq_empty_iff_forall_notMem] <;> intro x hx
  · obtain ⟨hxV, hd, hsq⟩ := Finset.mem_filter.mp hx
    exact (zone2_lower_extinction hZ2' (Finset.mem_Icc.mp (Finset.mem_filter.mp hxV).1).2).2.2 ⟨hsq, hd⟩
  · obtain ⟨hxV, hd, hsq, _, _⟩ := Finset.mem_filter.mp hx
    exact (zone2_lower_extinction hZ2' (Finset.mem_Icc.mp (Finset.mem_filter.mp hxV).1).2).2.2 ⟨hsq, hd⟩

/-! ## Section 2: `#169` Rank-1 `S_c` Mirrored Gram Collapse -/

private theorem depthBand_of_not_dvd {p k : ℕ} {x : ℤ} (hnd : ¬ ((p : ℤ) ∣ x)) :
    depthBand p k x = if k = 0 then -1 else 0 := by
  unfold depthBand depthPulse
  cases k with
  | zero => simp only [pow_zero, zero_add, pow_one, one_dvd, hnd, ↓reduceIte]; ring
  | succ m =>
    have h1 : ¬ ((p : ℤ) ^ (m + 1) ∣ x) := fun hd => hnd (dvd_trans (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero m)) hd)
    have h2 : ¬ ((p : ℤ) ^ (m + 1 + 1) ∣ x) := fun hd =>
      hnd (dvd_trans (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero (m + 1))) hd)
    simp only [h2, h1, Nat.succ_ne_zero, ↓reduceIte]; ring

/-- **`#169` Rank-1 Mirrored Gram Collapse:** if `p` divides neither `x` nor `E - x` for all `x ∈ S`,
then `mirroredGram S E p k l` is supported strictly on `(0, 0)` with value `(S.card : ℤ)`. -/
theorem mirroredGram_rank_one_collapse_of_cleared (S : Finset ℤ) (E : ℤ) (p : ℕ)
    (hclear : ∀ x ∈ S, ¬ ((p : ℤ) ∣ x) ∧ ¬ ((p : ℤ) ∣ E - x)) :
    mirroredGram S E p 0 0 = (S.card : ℤ) ∧
    (∀ k l : ℕ, (k ≠ 0 ∨ l ≠ 0) → mirroredGram S E p k l = 0) ∧
    (∀ k l : ℕ, mirroredGram S E p k l =
      (S.card : ℤ) * (if k = 0 then 1 else 0) * (if l = 0 then 1 else 0)) := by
  have hformula : ∀ k l : ℕ, mirroredGram S E p k l =
      (S.card : ℤ) * (if k = 0 then 1 else 0) * (if l = 0 then 1 else 0) := fun k l => by
    unfold mirroredGram
    have hterm : ∀ x ∈ S, depthBand p k x * depthBand p l (E - x) =
        (if k = 0 then 1 else 0) * (if l = 0 then 1 else 0) := fun x hx => by
      obtain ⟨h1, h2⟩ := hclear x hx
      rw [depthBand_of_not_dvd h1, depthBand_of_not_dvd h2]
      by_cases hk : k = 0 <;> by_cases hl : l = 0 <;> simp [hk, hl]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  refine ⟨by rw [hformula 0 0]; simp, fun k l hne => ?_, hformula⟩
  rw [hformula k l]; rcases hne with h | h <;> simp [h]

/-- Natural-number `C_3`-cleared carrier adapter for `#169` Rank-1 Mirrored Gram collapse. -/
theorem mirroredGram_rank_one_collapse_on_rough_carrier (S_c : Finset ℕ) (E C₃ p : ℕ)
    (hp : Nat.Prime p) (hpC : p ≤ C₃)
    (hS : ∀ x ∈ S_c, x ≤ E ∧ bilatHeadRough C₃ x ∧ bilatHeadRough C₃ (E - x)) :
    ∀ k l : ℕ, mirroredGram (S_c.image fun x : ℕ => (x : ℤ)) (E : ℤ) p k l =
      if k = 0 ∧ l = 0 then (S_c.card : ℤ) else 0 := by
  have hclear : ∀ z ∈ S_c.image (fun x : ℕ => (x : ℤ)), ¬ ((p : ℤ) ∣ z) ∧ ¬ ((p : ℤ) ∣ (E : ℤ) - z) := by
    intro z hz; obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hz; obtain ⟨hxE, hr1, hr2⟩ := hS x hxS
    refine ⟨fun hd => (bilatHeadRough_iff C₃ x).mp hr1 p hp hpC (Int.ofNat_dvd.mp hd), fun hd => ?_⟩
    rw [← Int.ofNat_sub hxE] at hd; exact (bilatHeadRough_iff C₃ (E - x)).mp hr2 p hp hpC (Int.ofNat_dvd.mp hd)
  have hcard : (S_c.image fun x : ℕ => (x : ℤ)).card = S_c.card :=
    Finset.card_image_of_injective S_c (fun _ _ h => Nat.cast_inj.mp h)
  intro k l
  rw [(mirroredGram_rank_one_collapse_of_cleared (S_c.image fun x : ℕ => (x : ℤ)) (E : ℤ) p hclear).2.2 k l, hcard]
  by_cases hk : k = 0 <;> by_cases hl : l = 0 <;> simp [hk, hl]

/-! ## Section 3: `P2-P2` Disk & AM-GM Laws, CRT Split & Clamped `ρ_eff = min(ρ, 1)` Receiver (`v3.27-GUARD-GB-01`) -/

/-- **Pure-`ℕ` `P2-P2` Quarter-Circle Disk Law & AM-GM CRT Period Law:**
`x + y = E`, `x = q_1 * u_1` (`q_1 ≤ u_1`), `y = q_2 * u_2` (`q_2 ≤ u_2`) imply
`q_1^2 + q_2^2 ≤ E`, `2 * q_1 * q_2 ≤ E`, and `q_1 * q_2 ≤ E / 2`. -/
theorem p2p2_quarter_circle_disk_and_amgm {E x y q₁ u₁ q₂ u₂ : ℕ}
    (hsum : x + y = E) (hx : x = q₁ * u₁) (hq₁ : q₁ ≤ u₁) (hy : y = q₂ * u₂) (hq₂ : q₂ ≤ u₂) :
    q₁ ^ 2 + q₂ ^ 2 ≤ E ∧ 2 * (q₁ * q₂) ≤ E ∧ q₁ * q₂ ≤ E / 2 := by
  have h1 : q₁ ^ 2 ≤ x := by rw [pow_two, hx]; exact Nat.mul_le_mul_left q₁ hq₁
  have h2 : q₂ ^ 2 ≤ y := by rw [pow_two, hy]; exact Nat.mul_le_mul_left q₂ hq₂
  have hdisk : q₁ ^ 2 + q₂ ^ 2 ≤ E := by linarith
  have hamgm_sq : 2 * (q₁ * q₂) ≤ q₁ ^ 2 + q₂ ^ 2 :=
    (Nat.cast_le (α := ℤ)).mp (by push_cast; nlinarith [sq_nonneg ((q₁ : ℤ) - (q₂ : ℤ))])
  have h2prod : 2 * (q₁ * q₂) ≤ E := le_trans hamgm_sq hdisk
  exact ⟨hdisk, h2prod, (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)⟩

/-- **`P2-P2` Pair-Hit Disk/AM-GM Law + Coprime `q₁ ≠ q₂` vs. Diagonal `q₁ = q₂ ∣ E` CRT Split:**
Every hit in `genPairHit (bilatCarrierV E z) (E - ·) (q₁, q₂)` obeys the disk/AM-GM bounds, splits into
diagonal `q₁ = q₂ ∧ q₁ ∣ E` vs. coprime `q₁ ≠ q₂`, and off-diagonal hits `x₁ ≤ x₂` satisfy `q₁ * q₂ ∣ x₂ - x₁`. -/
theorem p2p2_pairHit_disk_amgm_and_crt_split {E z q₁ q₂ : ℕ} (hpq : (q₁, q₂) ∈ genPairBank E z) :
    (∀ x ∈ genPairHit (bilatCarrierV E z) (fun t => E - t) (q₁, q₂),
      q₁ ^ 2 + q₂ ^ 2 ≤ E ∧ 2 * (q₁ * q₂) ≤ E ∧ q₁ * q₂ ≤ E / 2 ∧
      ((q₁ = q₂ ∧ q₁ ∣ E) ∨ (q₁ ≠ q₂ ∧ Nat.Coprime q₁ q₂))) ∧
    (q₁ ≠ q₂ → ∀ x₁ ∈ genPairHit (bilatCarrierV E z) (fun t => E - t) (q₁, q₂),
      ∀ x₂ ∈ genPairHit (bilatCarrierV E z) (fun t => E - t) (q₁, q₂),
      x₁ ≤ x₂ → q₁ * q₂ ∣ x₂ - x₁) := by
  obtain ⟨hq₁_mem, hq₂_mem⟩ := Finset.mem_product.mp hpq
  have hq₁_pr : Nat.Prime q₁ := (Finset.mem_filter.mp hq₁_mem).2
  have hq₂_pr : Nat.Prime q₂ := (Finset.mem_filter.mp hq₂_mem).2
  have hcop_of_ne : q₁ ≠ q₂ → Nat.Coprime q₁ q₂ := fun hne =>
    constructive_coprime_of_prime_not_dvd hq₁_pr fun hd =>
      (hq₂_pr.eq_one_or_self_of_dvd q₁ hd).elim hq₁_pr.ne_one hne
  refine ⟨fun x hx => ?_, fun hne x₁ hx₁ x₂ hx₂ hle => ?_⟩
  · obtain ⟨hxV, hd₁, hsq₁, hd₂, hsq₂⟩ := Finset.mem_filter.mp hx
    have hxE : x ≤ E := (bilatCarrierV_invariant E z x hxV).2.2.1
    obtain ⟨u₁, hu₁⟩ := hd₁; obtain ⟨u₂, hu₂⟩ := hd₂
    obtain ⟨hdisk, h2p, hhalf⟩ := p2p2_quarter_circle_disk_and_amgm (Nat.add_sub_of_le hxE) hu₁
      (le_of_mul_le_mul_left (hu₁ ▸ hsq₁) hq₁_pr.pos) hu₂ (le_of_mul_le_mul_left (hu₂ ▸ hsq₂) hq₂_pr.pos)
    refine ⟨hdisk, h2p, hhalf, ?_⟩
    by_cases heq : q₁ = q₂
    · exact Or.inl ⟨heq, by rw [← Nat.add_sub_of_le hxE]; exact dvd_add ⟨u₁, hu₁⟩ (heq.symm ▸ ⟨u₂, hu₂⟩)⟩
    · exact Or.inr ⟨heq, hcop_of_ne heq⟩
  · obtain ⟨hx₁V, hd₁₁, _, hd₂₁, _⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨hx₂V, hd₁₂, _, hd₂₂, _⟩ := Finset.mem_filter.mp hx₂
    have hx₁E : x₁ ≤ E := (bilatCarrierV_invariant E z x₁ hx₁V).2.2.1
    have hx₂E : x₂ ≤ E := (bilatCarrierV_invariant E z x₂ hx₂V).2.2.1
    have hsub_eq : (E - x₁) - (E - x₂) = x₂ - x₁ := by
      have := Nat.sub_add_cancel hx₁E; have := Nat.sub_add_cancel hx₂E
      have := Nat.sub_add_cancel hle; have := Nat.sub_add_cancel (Nat.sub_le_sub_left hle E); linarith
    exact (hcop_of_ne hne).mul_dvd_of_dvd_of_dvd (Nat.dvd_sub hd₁₂ hd₁₁) (hsub_eq ▸ Nat.dvd_sub hd₂₁ hd₂₂)

/-- **Clamped `ρ_eff = min(ρ, 1)` 2D Box-Monotonicity Theorem (`v3.27-GUARD-GB-01`, pure `ℚ`):**
Setting `ρ_eff := min ρ_ovl 1`, if `(K, K)` satisfies `K*lam_L + K*lam_U - ρ_eff*K^2*lam_L*lam_U < 1`
and `K * max lam_L lam_U < 1`, then `κ_L*lam_L + κ_U*lam_U - ρ_eff*κ_L*κ_U*lam_L*lam_U < 1` on all of `[0, K]^2`. -/
theorem clamped_rho_eff_box_monotonicity
    {lam_L lam_U ρ_ovl K κ_L κ_U : ℚ}
    (hlamL : 0 ≤ lam_L) (hlamU : 0 ≤ lam_U) (hρ : 0 ≤ ρ_ovl) (hK : 0 ≤ K)
    (_hκL0 : 0 ≤ κ_L) (hκLK : κ_L ≤ K) (hκU0 : 0 ≤ κ_U) (hκUK : κ_U ≤ K)
    (hcorner : K * lam_L + K * lam_U - min ρ_ovl 1 * K ^ 2 * lam_L * lam_U < 1)
    (hedge : K * max lam_L lam_U < 1) :
    0 ≤ min ρ_ovl 1 ∧ min ρ_ovl 1 ≤ 1 ∧
    κ_L * lam_L + κ_U * lam_U - min ρ_ovl 1 * κ_L * κ_U * lam_L * lam_U < 1 := by
  set ρ_eff : ℚ := min ρ_ovl 1
  have hρ0 : 0 ≤ ρ_eff := le_min hρ (by norm_num)
  have hρ1 : ρ_eff ≤ 1 := min_le_right ρ_ovl 1
  have hKL : K * lam_L < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) hK) hedge
  have hKU : K * lam_U < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right _ _) hK) hedge
  have h1 : ρ_eff * κ_U * lam_U ≤ 1 := by
    have h1a : ρ_eff * κ_U ≤ K := by have := mul_le_mul hρ1 hκUK hκU0 (by norm_num : (0 : ℚ) ≤ 1); rwa [one_mul] at this
    have h1b : ρ_eff * κ_U * lam_U ≤ K * lam_U := mul_le_mul_of_nonneg_right h1a hlamU
    linarith
  have h2 : ρ_eff * K * lam_L ≤ 1 := by
    have h2a : ρ_eff * K ≤ K := by have := mul_le_mul_of_nonneg_right hρ1 hK; rwa [one_mul] at this
    have h2b : ρ_eff * K * lam_L ≤ K * lam_L := mul_le_mul_of_nonneg_right h2a hlamL
    linarith
  have hstep1 : κ_L * lam_L + κ_U * lam_U - ρ_eff * κ_L * κ_U * lam_L * lam_U ≤
      K * lam_L + κ_U * lam_U - ρ_eff * K * κ_U * lam_L * lam_U := by
    have hdiff : (K * lam_L + κ_U * lam_U - ρ_eff * K * κ_U * lam_L * lam_U) -
        (κ_L * lam_L + κ_U * lam_U - ρ_eff * κ_L * κ_U * lam_L * lam_U) =
        (K - κ_L) * lam_L * (1 - ρ_eff * κ_U * lam_U) := by ring
    have hnn : 0 ≤ (K - κ_L) * lam_L * (1 - ρ_eff * κ_U * lam_U) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hκLK) hlamL) (sub_nonneg.mpr h1)
    linarith
  have hstep2 : K * lam_L + κ_U * lam_U - ρ_eff * K * κ_U * lam_L * lam_U ≤
      K * lam_L + K * lam_U - ρ_eff * K ^ 2 * lam_L * lam_U := by
    have hdiff : (K * lam_L + K * lam_U - ρ_eff * K ^ 2 * lam_L * lam_U) -
        (K * lam_L + κ_U * lam_U - ρ_eff * K * κ_U * lam_L * lam_U) =
        (K - κ_U) * lam_U * (1 - ρ_eff * K * lam_L) := by ring
    have hnn : 0 ≤ (K - κ_U) * lam_U * (1 - ρ_eff * K * lam_L) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hκUK) hlamU) (sub_nonneg.mpr h2)
    linarith
  exact ⟨hρ0, hρ1, by linarith⟩

/-- **Clamped Overlap Goldbach Receiver:** wires `clamped_rho_eff_box_monotonicity` into
`bilateral_m3_overlap_certified_floor`, yielding `0 < (bilatGood E z).card` and `GoldbachPrimePair E`. -/
theorem clamped_overlap_goldbach_receiver {E z : ℕ} (hVpos : 0 < (bilatCarrierV E z).card)
    {lam_L lam_U ρ_ovl K κ_L κ_U : ℚ}
    (hlamL : 0 ≤ lam_L) (hlamU : 0 ≤ lam_U) (hρ : 0 ≤ ρ_ovl) (hK : 0 ≤ K)
    (hκL0 : 0 ≤ κ_L) (hκLK : κ_L ≤ K) (hκU0 : 0 ≤ κ_U) (hκUK : κ_U ≤ K)
    (hcorner : K * lam_L + K * lam_U - min ρ_ovl 1 * K ^ 2 * lam_L * lam_U < 1)
    (hedge : K * max lam_L lam_U < 1)
    (hL : ((bilatCompMinus E z).card : ℚ) ≤ κ_L * lam_L * ((bilatCarrierV E z).card : ℚ))
    (hU : ((bilatCompPlus E z).card : ℚ) ≤ κ_U * lam_U * ((bilatCarrierV E z).card : ℚ))
    (hOvl : min ρ_ovl 1 * κ_L * κ_U * lam_L * lam_U * ((bilatCarrierV E z).card : ℚ) ≤
      ((bilatCompMinus E z ∩ bilatCompPlus E z).card : ℚ)) :
    0 < (bilatGood E z).card ∧ Nonempty (GoldbachPrimePair E) := by
  have hbox := (clamped_rho_eff_box_monotonicity hlamL hlamU hρ hK hκL0 hκLK hκU0 hκUK hcorner hedge).2.2
  have hstrictQ : ((bilatCompMinus E z).card : ℚ) + ((bilatCompPlus E z).card : ℚ) <
      ((bilatCarrierV E z).card : ℚ) + ((bilatCompMinus E z ∩ bilatCompPlus E z).card : ℚ) := by
    have hmul := mul_lt_mul_of_pos_right hbox ((Nat.cast_pos (α := ℚ)).mpr hVpos)
    have hexp : (κ_L * lam_L + κ_U * lam_U - min ρ_ovl 1 * κ_L * κ_U * lam_L * lam_U) *
        ((bilatCarrierV E z).card : ℚ) =
        κ_L * lam_L * ((bilatCarrierV E z).card : ℚ) + κ_U * lam_U * ((bilatCarrierV E z).card : ℚ) -
        min ρ_ovl 1 * κ_L * κ_U * lam_L * lam_U * ((bilatCarrierV E z).card : ℚ) := by ring
    rw [hexp, one_mul] at hmul; linarith
  have hstrictN : (bilatCompMinus E z).card + (bilatCompPlus E z).card <
      (bilatCarrierV E z).card + (bilatCompMinus E z ∩ bilatCompPlus E z).card :=
    (Nat.cast_lt (α := ℚ)).mp (by push_cast; exact hstrictQ)
  have hgood_pos : 0 < (bilatGood E z).card :=
    (bilateral_m3_overlap_certified_floor E z (bilatCompMinus E z ∩ bilatCompPlus E z).card
      (bilatCompMinus E z).card (bilatCompPlus E z).card le_rfl le_rfl le_rfl).2.2 hstrictN
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hgood_pos; obtain ⟨hxV, hpx, hqy⟩ := Finset.mem_filter.mp hx
  have hxhalf : x ≤ E / 2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hxV).1).2
  have hxE : x ≤ E := le_trans hxhalf (Nat.div_le_self E 2)
  have hx_le_y : x ≤ E - x := by
    have h2 := le_trans (Nat.mul_le_mul_left 2 hxhalf) (Nat.mul_div_le E 2); linarith [Nat.sub_add_cancel hxE]
  exact ⟨hgood_pos, ⟨{ p₁ := x, p₂ := E - x, hp₁ := hpx, hp₂ := hqy, h_le := hx_le_y, h_sum := Nat.add_sub_of_le hxE }⟩⟩

/-! ## Section 4: Flagship Pure-`ℕ` `A.7` Extremis `L_cd = 0` Sliver Theorem (`PureNatBertrand` + `#113`) -/

def icbrtSearch (E k fuel : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun j => j) (fun _ rec j => if (j + 1) ^ 3 ≤ E then rec (j + 1) else j) fuel k

/-- Constructive pure-`ℕ` integer cube root `C_3(E) = ⌊E^{1/3}⌋`. -/
def icbrtNat (E : ℕ) : ℕ := icbrtSearch E 0 E

private theorem icbrtSearch_zero (E k : ℕ) : icbrtSearch E k 0 = k := rfl
private theorem icbrtSearch_succ (E k fuel : ℕ) :
    icbrtSearch E k (fuel + 1) = if (k + 1) ^ 3 ≤ E then icbrtSearch E (k + 1) fuel else k := rfl

private theorem icbrtSearch_spec : ∀ fuel E k : ℕ, k ^ 3 ≤ E → E < (k + fuel + 1) ^ 3 →
    (icbrtSearch E k fuel) ^ 3 ≤ E ∧ E < (icbrtSearch E k fuel + 1) ^ 3
  | 0, E, k, hlo, hhi => by rw [icbrtSearch_zero]; exact ⟨hlo, by simpa only [add_zero] using hhi⟩
  | fuel + 1, E, k, hlo, hhi => by
    rw [icbrtSearch_succ]; by_cases hstep : (k + 1) ^ 3 ≤ E
    · simp only [hstep, ↓reduceIte]
      exact icbrtSearch_spec fuel E (k + 1) hstep (by rwa [show k + 1 + fuel + 1 = k + (fuel + 1) + 1 by ring])
    · simp only [hstep, ↓reduceIte]; exact ⟨hlo, Nat.lt_of_not_ge hstep⟩

/-- Exact bracketing specification of `C_3(E) = icbrtNat E`: `C_3(E)^3 ≤ E < (C_3(E) + 1)^3`. -/
theorem icbrtNat_spec (E : ℕ) : (icbrtNat E) ^ 3 ≤ E ∧ E < (icbrtNat E + 1) ^ 3 := by
  have h2 : E + 1 ≤ (E + 1) ^ 3 := by
    calc E + 1 = (E + 1) * 1 * 1 := by ring
      _ ≤ (E + 1) * (E + 1) * (E + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left (E + 1) (Nat.succ_pos E)) (Nat.succ_pos E)
      _ = (E + 1) ^ 3 := by ring
  exact icbrtSearch_spec E E 0 (by norm_num) (by simpa only [zero_add] using lt_of_lt_of_le (Nat.lt_succ_self E) h2)

theorem le_icbrtNat_of_cube_le {c E : ℕ} (h : c ^ 3 ≤ E) : c ≤ icbrtNat E := by
  by_contra hlt
  exact Nat.not_le_of_gt (icbrtNat_spec E).2 (le_trans (Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)) 3) h)

theorem icbrtNat_lt_of_lt_cube {E c : ℕ} (h : E < c ^ 3) : icbrtNat E < c := by
  by_contra hge
  exact Nat.not_le_of_gt h (le_trans (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 3) (icbrtNat_spec E).1)

theorem icbrtNat_eq_of_bounds {c E : ℕ} (hlo : c ^ 3 ≤ E) (hhi : E < (c + 1) ^ 3) : icbrtNat E = c :=
  le_antisymm (Nat.lt_succ_iff.mp (icbrtNat_lt_of_lt_cube hhi)) (le_icbrtNat_of_cube_le hlo)

def firstPrimeFrom (k fuel : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun j => j) (fun _ rec j => if Nat.Prime j then j else rec (j + 1)) fuel k

/-- Constructive least prime strictly exceeding `C`, bounded by `2 * C` via `PureNatBertrand`. -/
def nextPrimeAbove (C : ℕ) : ℕ := if C = 0 then 2 else firstPrimeFrom (C + 1) C

private theorem firstPrimeFrom_succ (k fuel : ℕ) :
    firstPrimeFrom k (fuel + 1) = if Nat.Prime k then k else firstPrimeFrom (k + 1) fuel := rfl

private theorem firstPrimeFrom_spec : ∀ fuel k : ℕ,
    (∃ p : ℕ, Nat.Prime p ∧ k ≤ p ∧ p < k + fuel) →
    Nat.Prime (firstPrimeFrom k fuel) ∧ k ≤ firstPrimeFrom k fuel ∧
      firstPrimeFrom k fuel < k + fuel ∧ ∀ m : ℕ, k ≤ m → m < firstPrimeFrom k fuel → ¬ Nat.Prime m
  | 0, k, ⟨_, _, h1, h2⟩ => False.elim (by linarith)
  | fuel + 1, k, hex => by
    rw [firstPrimeFrom_succ]; by_cases hk : Nat.Prime k
    · simp only [hk, ↓reduceIte]; exact ⟨trivial, le_rfl, by linarith, fun _ h1 h2 => False.elim (Nat.not_lt_of_ge h1 h2)⟩
    · simp only [hk, ↓reduceIte]; obtain ⟨p, hp, hkp, hplt⟩ := hex
      have hk1p : k + 1 ≤ p := Nat.succ_le_of_lt (lt_of_le_of_ne hkp (fun h => hk (h.symm ▸ hp)))
      obtain ⟨hrp, hrlo, hrhi, hno⟩ := firstPrimeFrom_spec fuel (k + 1) ⟨p, hp, hk1p, by linarith⟩
      exact ⟨hrp, le_trans (Nat.le_succ k) hrlo, by linarith, fun m hkm hmr =>
        (eq_or_lt_of_le hkm).elim (fun e => e ▸ hk) (fun hkm' => hno m (Nat.succ_le_of_lt hkm') hmr)⟩

/-- Exact specification of `nextPrimeAbove C` powered by `PureNatBertrand.exists_prime_lt_and_le_two_mul_pureNat`. -/
theorem nextPrimeAbove_spec (C : ℕ) :
    IsNextPrimeAboveCutoff C (nextPrimeAbove C) ∧
    (∀ p : ℕ, Nat.Prime p → C < p → nextPrimeAbove C ≤ p) ∧ (1 ≤ C → nextPrimeAbove C ≤ 2 * C) := by
  unfold nextPrimeAbove; by_cases hC0 : C = 0
  · simp only [hC0, ↓reduceIte]
    exact ⟨⟨Nat.prime_two, by linarith, fun _ _ h2 hmp => by linarith [hmp.two_le]⟩,
      fun _ hp _ => hp.two_le, fun h1 => by linarith⟩
  · simp only [hC0, ↓reduceIte]
    obtain ⟨p, hp, hCp, hp2C⟩ := exists_prime_lt_and_le_two_mul_pureNat C (Nat.pos_of_ne_zero hC0)
    obtain ⟨hrp, hrlo, hrhi, hno⟩ := firstPrimeFrom_spec C (C + 1) ⟨p, hp, Nat.succ_le_of_lt hCp, by linarith⟩
    refine ⟨⟨hrp, by linarith, fun m hCm hmr => hno m (Nat.succ_le_of_lt hCm) hmr⟩, ?_, fun _ => by linarith⟩
    intro q hq hCq; by_contra hlt; exact hno q (Nat.succ_le_of_lt hCq) (Nat.lt_of_not_ge hlt) hq

/-- Canonical Extremis first tail prime `p_0(E) := nextPrimeAbove (icbrtNat E)`. -/
def extremisP0 (E : ℕ) : ℕ := nextPrimeAbove (icbrtNat E)

theorem extremisP0_cube_gt (E : ℕ) : E < (extremisP0 E) ^ 3 :=
  lt_of_lt_of_le (icbrtNat_spec E).2 (Nat.pow_le_pow_left (Nat.succ_le_of_lt (nextPrimeAbove_spec (icbrtNat E)).1.2.1) 3)

/-- Unconditional instantiation of `semiprime_bilateral_lpf_pairs_disjoint` at `z = C_3(E), p_0 = extremisP0 E` (`∀ E ≥ 8`). -/
theorem c3_disjoint_p2p2_zero_bonferroni {E : ℕ} (hE : 8 ≤ E) :
    (∀ pq₁ ∈ genPairBank E (icbrtNat E), ∀ pq₂ ∈ genPairBank E (icbrtNat E), pq₁ ≠ pq₂ →
      Disjoint (genPairHit (bilatCarrierV E (icbrtNat E)) (fun x => E - x) pq₁)
        (genPairHit (bilatCarrierV E (icbrtNat E)) (fun x => E - x) pq₂)) ∧
    (∑ pq ∈ genPairBank E (icbrtNat E),
        (genPairHit (bilatCarrierV E (icbrtNat E)) (fun x => E - x) pq).card) =
      (bilatCompMinus E (icbrtNat E) ∩ bilatCompPlus E (icbrtNat E)).card := by
  have hspec := nextPrimeAbove_spec (icbrtNat E)
  exact semiprime_bilateral_lpf_pairs_disjoint E (icbrtNat E) (extremisP0 E)
    (le_icbrtNat_of_cube_le (le_trans (by norm_num : 2 ^ 3 ≤ 8) hE))
    hspec.1.1 hspec.1.2.1 hspec.2.1 (extremisP0_cube_gt E)

/-- **Flagship Pure-`ℕ` Extremis Below-Midpoint Bound (`∀ E ≥ 50`):**
Unconditional `p_0(E)^2 ≤ E / 2` via `p_0 ∈ {5, 7, 11}` on `[50, 512)` and `PureNatBertrand` on `[512, ∞)`. -/
theorem extremisP0_sq_le_half_of_ge_50 {E : ℕ} (hE : 50 ≤ E) : (extremisP0 E) ^ 2 ≤ E / 2 := by
  have h2le : 2 * (extremisP0 E) ^ 2 ≤ E := by
    rcases lt_or_ge E 512 with hlt512 | hge512
    · rcases lt_or_ge E 125 with hlt125 | hge125
      · have hp : extremisP0 E ≤ 5 := (nextPrimeAbove_spec (icbrtNat E)).2.1 5 (by norm_num)
          (icbrtNat_lt_of_lt_cube (lt_of_lt_of_le hlt125 (by norm_num : 125 ≤ 5 ^ 3)))
        exact le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hp 2)) (le_trans (by norm_num : 2 * 5 ^ 2 ≤ 50) hE)
      · rcases lt_or_ge E 343 with hlt343 | hge343
        · have hp : extremisP0 E ≤ 7 := (nextPrimeAbove_spec (icbrtNat E)).2.1 7 (by norm_num)
            (icbrtNat_lt_of_lt_cube (lt_of_lt_of_le hlt343 (by norm_num : 343 ≤ 7 ^ 3)))
          exact le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hp 2)) (le_trans (by norm_num : 2 * 7 ^ 2 ≤ 125) hge125)
        · have hC : icbrtNat E < 8 := icbrtNat_lt_of_lt_cube (lt_of_lt_of_le hlt512 (by norm_num : 512 ≤ 8 ^ 3))
          have hp : extremisP0 E ≤ 11 := (nextPrimeAbove_spec (icbrtNat E)).2.1 11 (by norm_num) (by linarith)
          exact le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hp 2)) (le_trans (by norm_num : 2 * 11 ^ 2 ≤ 343) hge343)
    · have hC8 : 8 ≤ icbrtNat E := le_icbrtNat_of_cube_le (le_trans (by norm_num : 8 ^ 3 ≤ 512) hge512)
      have hbert : extremisP0 E ≤ 2 * icbrtNat E := (nextPrimeAbove_spec (icbrtNat E)).2.2 (by linarith)
      have hcube : (icbrtNat E) ^ 3 ≤ E := (icbrtNat_spec E).1
      have hsq : (extremisP0 E) ^ 2 ≤ 4 * (icbrtNat E) ^ 2 :=
        calc (extremisP0 E) ^ 2 ≤ (2 * icbrtNat E) ^ 2 := Nat.pow_le_pow_left hbert 2
          _ = 4 * (icbrtNat E) ^ 2 := by ring
      have h8c : 8 * (icbrtNat E) ^ 2 ≤ (icbrtNat E) ^ 3 :=
        calc 8 * (icbrtNat E) ^ 2 ≤ (icbrtNat E) * (icbrtNat E) ^ 2 := Nat.mul_le_mul_right ((icbrtNat E) ^ 2) hC8
          _ = (icbrtNat E) ^ 3 := by ring
      linarith
  exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)

/-- Exact sharpness of threshold `E = 50`: `C_3(48) = 3`, `p_0(48) = 5`, and `48 / 2 = 24 < 25 = 5^2`. -/
theorem extremisP0_sharp_at_48 : icbrtNat 48 = 3 ∧ extremisP0 48 = 5 ∧ 48 / 2 < (extremisP0 48) ^ 2 := by
  have hc : icbrtNat 48 = 3 := icbrtNat_eq_of_bounds (by norm_num) (by norm_num)
  have hp : extremisP0 48 = 5 := by
    unfold extremisP0; rw [hc]; have hsp := nextPrimeAbove_spec 3
    have hle5 : nextPrimeAbove 3 ≤ 5 := hsp.2.1 5 (by norm_num) (by norm_num)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hsp.1.2.1) with h4 | hgt4
    · have h4' : nextPrimeAbove 3 = 4 := h4.symm
      rw [h4'] at hsp
      exact False.elim ((by norm_num : ¬ Nat.Prime 4) hsp.1.1)
    · exact le_antisymm hle5 (Nat.succ_le_of_lt hgt4)
  exact ⟨hc, hp, by rw [hp]; norm_num⟩

/-- **`A.7` Extremis `L_cd = 0` Sliver Carrier `S_c^{ext}(E) = S_c(E) ∩ [7, p_0(E)^2)`.** -/
def extremisCarrierV (E : ℕ) : Finset ℕ :=
  (Finset.Ico 7 ((extremisP0 E) ^ 2)).filter fun x =>
    2 ≤ E - x ∧ bilatHeadRough (icbrtNat E) x ∧ bilatHeadRough (icbrtNat E) (E - x)

/-- Moving-midpoint boundary spillover of the fixed `[7, p_0(E₀)^2)` sliver at `J1` step `j`. -/
def extremisBoundary (E₀ j : ℕ) : Finset ℕ :=
  (Finset.Ico 7 ((extremisP0 E₀) ^ 2)).filter fun x => (E₀ + 12 * j) / 2 < x

/-- **Unconditional `L_cd_ext = 0` Theorem:** every `C_3`-rough `x ∈ [2, p_0(E)^2)` is prime,
so every `x ∈ extremisCarrierV E` is prime and `genCompMinus (extremisCarrierV E) E (icbrtNat E) = ∅`. -/
theorem extremis_lower_prime_and_Lcd_eq_zero (E : ℕ) :
    (∀ x : ℕ, 2 ≤ x → x < (extremisP0 E) ^ 2 → bilatHeadRough (icbrtNat E) x → Nat.Prime x) ∧
    (∀ x ∈ extremisCarrierV E, Nat.Prime x) ∧
    genCompMinus (extremisCarrierV E) E (icbrtNat E) = ∅ := by
  have hprime : ∀ x : ℕ, 2 ≤ x → x < (extremisP0 E) ^ 2 → bilatHeadRough (icbrtNat E) x → Nat.Prime x := by
    intro x hx2 hxlt hrgh; by_contra hnp
    obtain ⟨_, hd_le, hd_dvd, hd_pr, _⟩ := minDiv_spec hx2
    have hsq : minDiv x * minDiv x ≤ x :=
      minDiv_sq_le_of_lt hx2 ((eq_or_lt_of_le hd_le).elim (fun h => absurd (h ▸ hd_pr) hnp) id)
    have hgtC : icbrtNat E < minDiv x := (lt_or_ge (icbrtNat E) (minDiv x)).elim id fun hle =>
      absurd hd_dvd ((bilatHeadRough_iff (icbrtNat E) x).mp hrgh (minDiv x) hd_pr hle)
    have hp0_le : extremisP0 E ≤ minDiv x := (nextPrimeAbove_spec (icbrtNat E)).2.1 (minDiv x) hd_pr hgtC
    exact Nat.not_le_of_gt hxlt (by rw [pow_two]; exact le_trans (Nat.mul_le_mul hp0_le hp0_le) hsq)
  have hmem_pr : ∀ x ∈ extremisCarrierV E, Nat.Prime x := fun x hx => by
    obtain ⟨hico, _, hr1, _⟩ := Finset.mem_filter.mp hx; obtain ⟨h7, hlt⟩ := Finset.mem_Ico.mp hico
    exact hprime x (by linarith) hlt hr1
  have hemp : genCompMinus (extremisCarrierV E) E (icbrtNat E) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
    obtain ⟨hxE, p, hp, hd, hsq⟩ := Finset.mem_filter.mp hx
    have hpp : Nat.Prime p := (Finset.mem_filter.mp hp).2
    rcases (hmem_pr x hxE).eq_one_or_self_of_dvd p hd with rfl | rfl
    · exact hpp.ne_one rfl
    · exact Nat.not_le_of_gt (by calc p = p * 1 := (Nat.mul_one p).symm
        _ < p * p := Nat.mul_lt_mul_of_pos_left hpp.one_lt hpp.pos) hsq
  exact ⟨hprime, hmem_pr, hemp⟩

/-- **Unconditional `Bdry_ext(E) = 0` Theorem (`∀ E ≥ 50`):** Extremis sliver lies strictly below `E / 2`,
embeds into `bilatCarrierV E (icbrtNat E)`, and has empty boundary `extremisBoundary E j = ∅` for all `j`. -/
theorem extremis_below_midpoint_and_zero_boundary {E : ℕ} (hE : 50 ≤ E) :
    (∀ x ∈ extremisCarrierV E, x < E / 2) ∧ extremisCarrierV E ⊆ bilatCarrierV E (icbrtNat E) ∧
    (∀ j : ℕ, extremisBoundary E j = ∅) := by
  have hsq : (extremisP0 E) ^ 2 ≤ E / 2 := extremisP0_sq_le_half_of_ge_50 hE
  refine ⟨fun x hx => lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).2 hsq, fun x hx => ?_, fun j => ?_⟩
  · obtain ⟨hico, h2sub, hr1, hr2⟩ := Finset.mem_filter.mp hx; obtain ⟨h7, hltp⟩ := Finset.mem_Ico.mp hico
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith, le_of_lt (lt_of_lt_of_le hltp hsq)⟩, h2sub, hr1, hr2⟩
  · rw [Finset.eq_empty_iff_forall_notMem]; intro x hx; obtain ⟨hico, hgt⟩ := Finset.mem_filter.mp hx
    exact Nat.not_lt_of_ge (le_trans (le_of_lt (lt_of_lt_of_le (Finset.mem_Ico.mp hico).2 hsq))
      (Nat.div_le_div_right (Nat.le_add_right E _))) hgt

/-- Exact single-arm Extremis conservation (`W_ext + U_cd_ext = S_c_ext`) for `E ≥ 50`. -/
theorem extremis_single_arm_conservation {E : ℕ} (hE : 50 ≤ E) :
    (genGood (extremisCarrierV E) (fun x => E - x)).card +
      (genCompPlus (extremisCarrierV E) (fun x => E - x) E (icbrtNat E)).card =
    (extremisCarrierV E).card := by
  have hcons := (genBilateral_four_way_conservation (extremisCarrierV E) (fun x => E - x) E (icbrtNat E)
    (fun x hx => bilatCarrierV_invariant E (icbrtNat E) x ((extremis_below_midpoint_and_zero_boundary hE).2.1 hx))).2.1
  rw [(extremis_lower_prime_and_Lcd_eq_zero E).2.2, Finset.empty_inter, Finset.card_empty, add_zero, add_zero] at hcons
  exact hcons

/-- **Single-Arm Extremis Goldbach & `#113` Wave-Activation Receiver (`+144%` margin, ZERO overlap needed!).** -/
theorem extremis_single_arm_goldbach_and_wave_activation_receiver {E : ℕ} (hE : 50 ≤ E) (hEven : E % 2 = 0)
    (hlt : (genCompPlus (extremisCarrierV E) (fun x => E - x) E (icbrtNat E)).card < (extremisCarrierV E).card) :
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ p + q = E) ∧
    Nonempty (GoldbachPrimePair E) ∧ Nonempty (MidpointWaveActivationWitness (E / 2)) := by
  have hcons := extremis_single_arm_conservation hE
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (genGood (extremisCarrierV E) (fun x => E - x)).card by linarith)
  obtain ⟨hpV, hpp, hpq⟩ := Finset.mem_filter.mp hp
  have hp7 : 7 ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hpV).1).1
  have hp_lt_half : p < E / 2 := (extremis_below_midpoint_and_zero_boundary hE).1 p hpV
  have h2half : 2 * (E / 2) = E := by linarith [Nat.div_add_mod E 2]
  have hsum : p + (E - p) = E := Nat.add_sub_of_le (by linarith)
  have hp_lt_q : p < E - p := by linarith
  have hact : MidpointWaveActivationWitness (E / 2) :=
    { q_next := E - p, prevOddPrimes := {p}, hq_prime := hpq, hq_ge3 := by linarith
      h_prev_primes := fun r hr => by have hrp : r = p := Finset.mem_singleton.mp hr; subst hrp; exact ⟨hpp, by linarith, hp_lt_q⟩
      h_mem_wave := by
        unfold midpointGenerationWave
        refine Finset.mem_image.mpr ⟨p, Finset.mem_insert_of_mem (Finset.mem_singleton_self p), ?_⟩
        rw [show E - p + p = 2 * (E / 2) by linarith, Nat.mul_div_right (E / 2) Nat.two_pos] }
  exact ⟨⟨p, E - p, hpp, hpq, hp_lt_q, hsum⟩,
    ⟨{ p₁ := p, p₂ := E - p, hp₁ := hpp, hp₂ := hpq, h_le := le_of_lt hp_lt_q, h_sum := hsum }⟩, ⟨hact⟩⟩

/-- Rational `κ_U^{ext} * λ_U^{ext} < 1` form of the single-arm Extremis Goldbach receiver. -/
theorem extremis_kappa_single_arm_receiver {E : ℕ} (hE : 50 ≤ E) (hEven : E % 2 = 0)
    {κ_U lam_U : ℚ} (hSpos : 0 < (extremisCarrierV E).card)
    (hU : ((genCompPlus (extremisCarrierV E) (fun x => E - x) E (icbrtNat E)).card : ℚ) ≤
      κ_U * lam_U * ((extremisCarrierV E).card : ℚ)) (hmargin : κ_U * lam_U < 1) :
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ p + q = E) ∧
    Nonempty (GoldbachPrimePair E) ∧ Nonempty (MidpointWaveActivationWitness (E / 2)) := by
  have hltQ : ((genCompPlus (extremisCarrierV E) (fun x => E - x) E (icbrtNat E)).card : ℚ) <
      ((extremisCarrierV E).card : ℚ) := by
    have hmul := mul_lt_mul_of_pos_right hmargin ((Nat.cast_pos (α := ℚ)).mpr hSpos)
    rw [one_mul] at hmul; linarith
  exact extremis_single_arm_goldbach_and_wave_activation_receiver hE hEven ((Nat.cast_lt (α := ℚ)).mp hltQ)

/-- **`#113` Global Binary Goldbach Capstone Hook from Extremis Single-Arm Margin Above `30,030`.** -/
theorem binary_goldbach_from_extremis_single_arm_margin_above_30030
    (h_ext : ∀ M : ℕ, 30030 < M →
      LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover.ResidualMidpoint M →
      (genCompPlus (extremisCarrierV (2 * M)) (fun x => 2 * M - x) (2 * M) (icbrtNat (2 * M))).card <
        (extremisCarrierV (2 * M)).card) :
    ∀ E : ℕ, 4 ≤ E → E % 2 = 0 → Nonempty (GoldbachPrimePair E) := by
  have hact : MidpointWaveActivationAbove 30030 := fun M hM hres => by
    have hrec := (extremis_single_arm_goldbach_and_wave_activation_receiver (E := 2 * M)
      (by linarith) (Nat.mul_mod_right 2 M) (h_ext M hM hres)).2.2
    rwa [Nat.mul_div_right M Nat.two_pos] at hrec
  exact binary_goldbach_from_constructive_base_and_wave_activation hact

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
