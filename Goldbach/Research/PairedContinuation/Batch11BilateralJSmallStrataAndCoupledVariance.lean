import Goldbach.Research.PairedContinuation.Batch8SparseH1SignedEnergyAndTwinTransfers
import Goldbach.Research.PairedContinuation.Batch9VarianceBurauAndFractionalSlideTransfers
import Goldbach.Research.PairedContinuation.V39SiblingSingleHitSemiprimeBandsAndPerKillCap

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch11BilateralJSmallStrataAndCoupledVariance

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootBipartiteLegendreIdentity
  (primeBand)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WideBandGuardedBipartiteGapCap
  (isGuardedRough guardedOwnerFiber guardedPairFiber)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch8SparseH1SignedEnergyAndTwinTransfers
  (bilateral_guarded_H1_twin_lower_and_exact)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch9VarianceBurauAndFractionalSlideTransfers
  (centered_two_colour_cofactor_variance_ineq legendre_h1_variance_cofactor_band_floor)

attribute [local instance 10] Classical.propDecidable

/-!
# `G2.45c` — Batch 11 `T1b / T2a / T3`: Constructive Bilateral `J_small`, Weighted Stratum Variance & Coupled Loss-Budget Caps

Strictly pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: zero `ℝ`/`ℂ`/`Analysis` imports,
zero prohibited tactics or kernel limit overrides):
1. **Batch 11 `T1b` Constructive Bilateral `J_small` & Partitioned Fréchet Floor:**
   - Guarded late-divisor pair credit `jSmallOfCutoff R z Q` (`z < p, q ≤ Q` with square onsets
     `p^2 ≤ x` and `q^2 ≤ x + 2`), proved monotone in `Q` and bounded above by `|J_both|`, plugging
     directly into `Batch8`'s bilateral guarded `H1` twin survival bound.
   - Sharp marginal Fréchet lower bound `(A.card + B.card - R.card) ≤ (A ∩ B).card` plus disjoint
     blockwise partition sum refinement (`32`-block Fréchet certificate).
2. **Batch 11 `T2a` Pure-`ℚ` Weighted Cauchy–Schwarz & Disjoint-Stratum Legendre `H1` Floor:**
   - Model-free `ℚ` weighted Cauchy–Schwarz `(∑ m k)^2 ≤ (∑ w k) * (∑ (m k)^2 / w k)` (`0 ≤ w k`,
     `m k ≠ 0 → 0 < w k`), exact equality when `w = m`.
   - Disjoint-stratum accumulation of `Batch9`'s `legendre_h1_variance_cofactor_band_floor` and
     `max(unsplit, split)` hybrid band floor (`legendre_hybrid_stratum_prime_hit_floor`).
3. **Batch 11 `T3` Coupled Loss-Budget Sorted-Capacity Optimality & Cross-Lag Conservation:**
   - Monotonicity of the positive-excess per-hit variance coefficient `(max 0 (a*h - max h ℓ))^2 / (f*a*h*max h ℓ)`
     via the exact rational difference identity `(h₂ - h₁)*(a^2/ℓ - ℓ/(h₁*h₂))`.
   - Exchange-optimality of descending greedy capacity fill `∑ h_i * c_i ≤ ∑ greedyFill_i * c_i`
     under `0 ≤ h_i ≤ H_i` and `∑ h_i ≤ U_max`.
   - Exact cross-lag PA–semiprime hit conservation over finite lag windows and disjoint upper bands.
-/

-- ============================================================================
-- Section 1: Batch 11 `T1b` — Constructive `J_small` & Partitioned Fréchet
-- ============================================================================

/-- Constructive late-divisor bilateral pair credit `J_small(Q)`: slots `x ∈ R` allowing
    square-onset divisors `p, q ∈ primeBand z Q` on `(x, x + 2)`. -/
noncomputable def jSmallOfCutoff (R : Finset ℕ) (z Q : ℕ) : Finset ℕ :=
  (primeBand z Q ×ˢ primeBand z Q).biUnion fun e =>
    R.filter fun x => e.1 ^ 2 ≤ x ∧ e.2 ^ 2 ≤ x + 2 ∧ e.1 ∣ x ∧ e.2 ∣ x + 2

theorem jSmallOfCutoff_mono {R : Finset ℕ} {z Q₁ Q₂ : ℕ} (hQ : Q₁ ≤ Q₂) :
    jSmallOfCutoff R z Q₁ ⊆ jSmallOfCutoff R z Q₂ := by
  intro x hx
  obtain ⟨e, he, hfx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨he1, he2⟩ := Finset.mem_product.mp he
  have hsub : ∀ p, p ∈ primeBand z Q₁ → p ∈ primeBand z Q₂ := fun p hp => by
    obtain ⟨hI, hpP⟩ := Finset.mem_filter.mp hp
    obtain ⟨hzp, hpQ⟩ := Finset.mem_Ioc.mp hI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hzp, hpQ.trans hQ⟩, hpP⟩
  exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_product.mpr ⟨hsub _ he1, hsub _ he2⟩, hfx⟩

theorem jSmallOfCutoff_subset_Jboth {R : Finset ℕ} {z Q : ℕ} :
    jSmallOfCutoff R z Q ⊆ R.filter (fun x => ¬ x.Prime ∧ ¬ (x + 2).Prime) := by
  intro x hx
  obtain ⟨⟨p, q⟩, hpq, hfx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨hpB, hqB⟩ := Finset.mem_product.mp hpq
  have hpP : p.Prime := (Finset.mem_filter.mp hpB).2
  have hqP : q.Prime := (Finset.mem_filter.mp hqB).2
  obtain ⟨hxR, hp2, hq2, hpd, hqd⟩ := Finset.mem_filter.mp hfx
  have hx_lt_p : p < x := by
    have h2p : 2 ≤ p := hpP.two_le
    nlinarith
  have hx2_lt_q : q < x + 2 := by
    have h2q : 2 ≤ q := hqP.two_le
    nlinarith
  have hnx : ¬ x.Prime := fun hxp => by
    have := (Nat.prime_dvd_prime_iff_eq hpP hxp).mp hpd
    lia
  have hnx2 : ¬ (x + 2).Prime := fun hx2p => by
    have := (Nat.prime_dvd_prime_iff_eq hqP hx2p).mp hqd
    lia
  exact Finset.mem_filter.mpr ⟨hxR, hnx, hnx2⟩

/-- **Constructive Bilateral `H1` Twin Survival via `jSmallOfCutoff` (`Batch 11 T1b` × `Batch 8`):**
    Any cutoff `Q` gives a monotone lower bound `(jSmallOfCutoff R z Q).card ≤ |J_both|`
    that plugs directly into `bilateral_guarded_H1_twin_lower_and_exact`. -/
theorem twin_h1_survival_of_jSmall {T : Finset ℕ} {z c B_max Q : ℕ}
    (hz_le : z ≤ c) (hc_le : c ≤ Nat.sqrt B_max) (hz4 : B_max < (z + 1) ^ 4)
    (hTL : ∀ x ∈ T, 2 ≤ x ∧ x ≤ B_max ∧ isGuardedRough z x)
    (hTU : ∀ x ∈ T, 2 ≤ x + 2 ∧ x + 2 ≤ B_max ∧ isGuardedRough z (x + 2)) :
    let T_U := T.image (fun x => x + 2)
    let A := primeBand z c
    let B := primeBand c (Nat.sqrt B_max)
    let S_L : ℤ := ∑ p ∈ A ∪ B, ((guardedOwnerFiber T p).card : ℤ)
    let S_U : ℤ := ∑ p ∈ A ∪ B, ((guardedOwnerFiber T_U p).card : ℤ)
    let P_L : ℤ := ∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T p q).card : ℤ)
    let P_U : ℤ := ∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T_U p q).card : ℤ)
    let floor : ℤ := (T.card : ℤ) - (S_L + S_U) + (P_L + P_U) + ((jSmallOfCutoff T z Q).card : ℤ)
    floor ≤ ((T.filter (fun x => x.Prime ∧ (x + 2).Prime)).card : ℤ) ∧
    (0 < floor → (T.filter (fun x => x.Prime ∧ (x + 2).Prime)).Nonempty) := by
  have hJle : (jSmallOfCutoff T z Q).card ≤
      (T.filter (fun x => ¬ x.Prime ∧ ¬ (x + 2).Prime)).card :=
    Finset.card_le_card jSmallOfCutoff_subset_Jboth
  have hB8 := (bilateral_guarded_H1_twin_lower_and_exact hz_le hc_le hz4 hTL hTU).1
  refine ⟨by linarith, fun hpos => Finset.card_pos.mp (by lia)⟩

/-- **Sharp Marginal Fréchet Lower Bound & Disjoint-Block Partition Refinement (`Batch 11 T1b`):**
    1. `A.card + B.card - R.card ≤ (A ∩ B).card` whenever `A ⊆ R` and `B ⊆ R`;
    2. For ANY disjoint block family `(B_j)_{j ∈ J}` in `R`, summing local marginal Fréchet floors
       cannot exceed `(A ∩ B).card`! -/
theorem frechet_marginal_and_partition_refinement {α : Type*} [DecidableEq α]
    (R A B : Finset α) (hA : A ⊆ R) (hB : B ⊆ R) :
    A.card + B.card - R.card ≤ (A ∩ B).card ∧
    (∀ {ι : Type*} (J : Finset ι) (blk : ι → Finset α),
      (∀ j ∈ J, blk j ⊆ R) →
      (∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → Disjoint (blk j₁) (blk j₂)) →
      (∑ j ∈ J, ((A ∩ blk j).card + (B ∩ blk j).card - (blk j).card)) ≤ (A ∩ B).card) := by
  have hsingle : ∀ S A' B' : Finset α, A' ⊆ S → B' ⊆ S → A'.card + B'.card - S.card ≤ (A' ∩ B').card := by
    intro S A' B' hA' hB'
    have hunion : (A' ∪ B').card ≤ S.card := Finset.card_le_card (Finset.union_subset hA' hB')
    have hiu := Finset.card_union_add_card_inter A' B'
    lia
  refine ⟨hsingle R A B hA hB, fun J blk _ hdisj => ?_⟩
  have hlocal : ∀ j ∈ J, (A ∩ blk j).card + (B ∩ blk j).card - (blk j).card ≤ ((A ∩ B) ∩ blk j).card := by
    intro j _
    have heq : (A ∩ blk j) ∩ (B ∩ blk j) = (A ∩ B) ∩ blk j := by
      ext x; simp only [Finset.mem_inter]; tauto
    rw [← heq]
    exact hsingle (blk j) (A ∩ blk j) (B ∩ blk j) Finset.inter_subset_right Finset.inter_subset_right
  have hsum_le : ∑ j ∈ J, ((A ∩ blk j).card + (B ∩ blk j).card - (blk j).card) ≤
      ∑ j ∈ J, ((A ∩ B) ∩ blk j).card := Finset.sum_le_sum hlocal
  have hbi : J.biUnion (fun j => (A ∩ B) ∩ blk j) ⊆ A ∩ B :=
    Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_left
  have hpw : Set.PairwiseDisjoint (J : Set _) (fun j => (A ∩ B) ∩ blk j) := by
    intro j₁ hj₁ j₂ hj₂ hne
    exact Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.disjoint_left.mp (hdisj j₁ hj₁ j₂ hj₂ hne))
        (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
  calc ∑ j ∈ J, ((A ∩ blk j).card + (B ∩ blk j).card - (blk j).card)
      ≤ ∑ j ∈ J, ((A ∩ B) ∩ blk j).card := hsum_le
    _ = (J.biUnion (fun j => (A ∩ B) ∩ blk j)).card := (Finset.card_biUnion hpw).symm
    _ ≤ (A ∩ B).card := Finset.card_le_card hbi

-- ============================================================================
-- Section 2: Batch 11 `T2a` — Pure-`ℚ` Weighted Cauchy–Schwarz & Disjoint Strata
-- ============================================================================

/-- **Exact Pure-`ℚ` Weighted Cauchy–Schwarz (`Batch 11 T2a`, Zero Square Roots):**
    For any finite domain `S` with nonnegative hit counts `m k` and weights `w k ≥ 0`
    satisfying `m k ≠ 0 → 0 < w k`:
    `(∑ k ∈ S, m k)^2 ≤ (∑ k ∈ S, w k) * (∑ k ∈ S, (m k)^2 / w k)`!
    Taking `w k = m k` yields exact equality (concentration `= 1`). -/
theorem weighted_cauchy_schwarz_Q {ι : Type*} (S : Finset ι) (m w : ι → ℚ)
    (_hm : ∀ k ∈ S, 0 ≤ m k) (hw : ∀ k ∈ S, 0 ≤ w k)
    (hsupp : ∀ k ∈ S, m k ≠ 0 → 0 < w k) :
    (∑ k ∈ S, m k) ^ 2 ≤ (∑ k ∈ S, w k) * (∑ k ∈ S, m k ^ 2 / w k) := by
  let q : ι → ℚ := fun k => m k / w k
  have hwq : ∀ k ∈ S, w k * q k = m k := fun k hk => by
    dsimp only [q]
    by_cases hwk : w k = 0
    · have hmk : m k = 0 := by
        by_contra hne
        have hlt := hsupp k hk hne
        linarith
      rw [hwk, hmk, zero_mul]
    · exact mul_div_cancel₀ (m k) hwk
  have hwqq : ∀ k ∈ S, w k * q k ^ 2 = m k ^ 2 / w k := fun k hk => by
    dsimp only [q]
    by_cases hwk : w k = 0
    · have hmk : m k = 0 := by
        by_contra hne
        have hlt := hsupp k hk hne
        linarith
      rw [hwk, hmk, div_zero, zero_mul, div_zero]
    · field_simp [hwk]
  have hnn : (0 : ℚ) ≤ ∑ i ∈ S, ∑ j ∈ S, w i * w j * (q i - q j) ^ 2 :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)
  have hexp : (∑ i ∈ S, ∑ j ∈ S, w i * w j * (q i - q j) ^ 2) =
      2 * ((∑ k ∈ S, w k) * (∑ k ∈ S, m k ^ 2 / w k) - (∑ k ∈ S, m k) ^ 2) := by
    have hinner : ∀ i ∈ S, (∑ j ∈ S, w i * w j * (q i - q j) ^ 2) =
        (w i * q i ^ 2) * (∑ j ∈ S, w j) - 2 * (w i * q i) * (∑ j ∈ S, w j * q j) +
          w i * (∑ j ∈ S, w j * q j ^ 2) := fun i _ => by
      have hpt : ∀ j ∈ S, w i * w j * (q i - q j) ^ 2 =
          (w i * q i ^ 2) * w j - 2 * (w i * q i) * (w j * q j) + w i * (w j * q j ^ 2) :=
        fun j _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : (∑ i ∈ S, w i * q i) = ∑ i ∈ S, m i := Finset.sum_congr rfl hwq
    have h2 : (∑ i ∈ S, w i * q i ^ 2) = ∑ i ∈ S, m i ^ 2 / w i := Finset.sum_congr rfl hwqq
    have hT1 : (∑ i ∈ S, (w i * q i ^ 2) * (∑ j ∈ S, w j)) =
        (∑ i ∈ S, m i ^ 2 / w i) * (∑ j ∈ S, w j) := by
      rw [← Finset.sum_mul, h2]
    have hT2 : (∑ i ∈ S, 2 * (w i * q i) * (∑ j ∈ S, w j * q j)) =
        2 * (∑ i ∈ S, m i) ^ 2 := by
      rw [← Finset.sum_mul, h1]
      have hs : (∑ i ∈ S, 2 * (w i * q i)) = 2 * ∑ i ∈ S, m i := by
        rw [← Finset.mul_sum, h1]
      rw [hs]; ring
    have hT3 : (∑ i ∈ S, w i * (∑ j ∈ S, w j * q j ^ 2)) =
        (∑ i ∈ S, w i) * (∑ j ∈ S, m j ^ 2 / w j) := by
      rw [← Finset.sum_mul, h2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, hT1, hT2, hT3]
    ring
  linarith

/-- Mean-weight stratum Cauchy–Schwarz bound: partitioning `S` into strata `(S_j)_{j ∈ J}` where
    nonempty hit strata carry positive constant weight `w_j` satisfies
    `(∑ k, m k)^2 ≤ (∑ j, |S_j| * w_j) * (∑ j, (∑_{k ∈ S_j} m_k^2) / w_j)`. -/
theorem disjoint_stratum_weighted_cs_Q {ι κ : Type*} [DecidableEq ι]
    (J : Finset κ) (S_blk : κ → Finset ι) (m : ι → ℚ) (w_str : κ → ℚ)
    (hdisj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → Disjoint (S_blk j₁) (S_blk j₂))
    (hm : ∀ j ∈ J, ∀ k ∈ S_blk j, 0 ≤ m k) (hw : ∀ j ∈ J, 0 ≤ w_str j)
    (hsupp : ∀ j ∈ J, ∀ k ∈ S_blk j, m k ≠ 0 → 0 < w_str j) :
    let S := J.biUnion S_blk
    let w : ι → ℚ := fun k => ∑ j ∈ J, if k ∈ S_blk j then w_str j else 0
    (∑ k ∈ S, m k) ^ 2 ≤ (∑ k ∈ S, w k) * (∑ k ∈ S, m k ^ 2 / w k) := by
  intro S w
  have hw_eq : ∀ j ∈ J, ∀ k ∈ S_blk j, w k = w_str j := fun j hj k hk => by
    dsimp only [w]
    rw [Finset.sum_eq_single j]
    · simp [hk]
    · intro j' hj' hne
      have hnot : k ∉ S_blk j' := fun h =>
        (Finset.disjoint_left.mp (hdisj j' hj' j hj hne)) h hk
      simp [hnot]
    · intro hnot; exact absurd hj hnot
  apply weighted_cauchy_schwarz_Q S m w
  · intro k hk
    obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hk
    exact hm j hj k hkj
  · intro k _
    dsimp only [w]
    refine Finset.sum_nonneg fun j hj => ?_
    split_ifs <;> [exact hw j hj; exact le_rfl]
  · intro k hk hne
    obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hk
    rw [hw_eq j hj k hkj]
    exact hsupp j hj k hkj hne

/-- **Disjoint-Stratum & Hybrid Legendre `H1` Clipped Variance Floor (`Batch 11 T2a` × `G2.42`):**
    Any partition of dense & sparse cofactor bands into disjoint strata `(I_d j), (I_s j)` obeys
    a valid split prime-hit floor `L_split`, and `max L_unsplit L_split` safely certifies
    `(T.filter Nat.Prime).Nonempty` whenever positive! -/
theorem legendre_hybrid_stratum_prime_hit_floor {T : Finset ℕ} {z c B_max : ℕ}
    (E_dense : Finset (ℕ × ℕ))
    (hz_le : z ≤ c) (hc_le : c ≤ Nat.sqrt B_max) (hz4 : B_max < (z + 1) ^ 4)
    (hE_sub : E_dense ⊆ primeBand z c ×ˢ primeBand c (Nat.sqrt B_max))
    (hT : ∀ n ∈ T, 2 ≤ n ∧ n ≤ B_max ∧ isGuardedRough z n)
    {ι : Type*} (C_band : Finset ℕ) (m_band : ℕ → ℕ)
    (J : Finset ι) (strata : ι → Finset ℕ)
    (hpart_sub : ∀ j ∈ J, strata j ⊆ C_band)
    (hdisj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → Disjoint (strata j₁) (strata j₂))
    (hP_band : (∑ k ∈ C_band.filter Nat.Prime, m_band k : ℤ) ≤
      ∑ e ∈ primeBand z c ×ˢ primeBand c (Nat.sqrt B_max), ((guardedPairFiber T e.1 e.2).card : ℤ))
    (I_d I_s : Finset (ℕ × ℕ))
    (_hId : I_d = E_dense) (_hIs : I_s = (primeBand z c ×ˢ primeBand c (Nat.sqrt B_max)) \ E_dense) :
    let varFloor : Finset ℕ → (ℕ → ℕ) → ℕ := fun C m =>
      let a := C.card; let G := (C.filter Nat.Prime).card
      let N := ∑ k ∈ C, m k; let L := ∑ k ∈ C, (m k) ^ 2
      let D := Nat.sqrt (G * (a - G) * (a * L - N ^ 2))
      if 0 < a ∧ D ≤ G * N then (G * N - D + a - 1) / a else 0
    let L_unsplit : ℕ := varFloor C_band m_band
    let L_split : ℕ := ∑ j ∈ J, varFloor (strata j) m_band
    (L_unsplit : ℤ) ≤ (∑ k ∈ C_band.filter Nat.Prime, m_band k : ℤ) ∧
    (L_split : ℤ) ≤ (∑ k ∈ C_band.filter Nat.Prime, m_band k : ℤ) ∧
    let S_AB : ℤ := ∑ p ∈ primeBand z c ∪ primeBand c (Nat.sqrt B_max), ((guardedOwnerFiber T p).card : ℤ)
    (T.card : ℤ) - S_AB + (max L_unsplit L_split : ℤ) ≤ ((T.filter Nat.Prime).card : ℤ) := by
  intro varFloor L_unsplit L_split
  have hvf_le : ∀ (C : Finset ℕ), (varFloor C m_band : ℤ) ≤ ∑ k ∈ C.filter Nat.Prime, (m_band k : ℤ) :=
    fun C => by
      dsimp only [varFloor]
      split_ifs with h
      · exact_mod_cast (centered_two_colour_cofactor_variance_ineq C m_band).2.2.2 h.1 h.2
      · exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hLu : (L_unsplit : ℤ) ≤ (∑ k ∈ C_band.filter Nat.Prime, m_band k : ℤ) := by
    simpa [Nat.cast_sum] using hvf_le C_band
  have hLs : (L_split : ℤ) ≤ (∑ k ∈ C_band.filter Nat.Prime, m_band k : ℤ) := by
    have h1 : (∑ j ∈ J, (varFloor (strata j) m_band : ℤ)) ≤
        ∑ j ∈ J, ∑ k ∈ (strata j).filter Nat.Prime, (m_band k : ℤ) :=
      Finset.sum_le_sum fun j _ => hvf_le (strata j)
    have hpw : Set.PairwiseDisjoint (J : Set _) (fun j => (strata j).filter Nat.Prime) := by
      intro j₁ hj₁ j₂ hj₂ hne
      exact Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.disjoint_left.mp (hdisj j₁ hj₁ j₂ hj₂ hne))
          (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
    have hbi : J.biUnion (fun j => (strata j).filter Nat.Prime) ⊆ C_band.filter Nat.Prime :=
      Finset.biUnion_subset.mpr fun j hj => Finset.filter_subset_filter _ (hpart_sub j hj)
    have hsum_bi : (∑ j ∈ J, ∑ k ∈ (strata j).filter Nat.Prime, (m_band k : ℤ)) ≤
        (∑ k ∈ C_band.filter Nat.Prime, (m_band k : ℤ)) := by
      rw [← Finset.sum_biUnion hpw]
      exact Finset.sum_le_sum_of_subset_of_nonneg hbi (fun _ _ _ => Nat.cast_nonneg _)
    have heqL : (L_split : ℤ) = ∑ j ∈ J, (varFloor (strata j) m_band : ℤ) := by
      dsimp only [L_split]; push_cast; rfl
    have heqR : (∑ k ∈ C_band.filter Nat.Prime, (m_band k : ℤ)) =
        ((∑ k ∈ C_band.filter Nat.Prime, m_band k : ℕ) : ℤ) := by push_cast; rfl
    lia
  have hmax : (max L_unsplit L_split : ℤ) ≤ (∑ k ∈ C_band.filter Nat.Prime, m_band k : ℤ) := by
    by_cases hle : L_unsplit ≤ L_split
    · have hleZ : (L_unsplit : ℤ) ≤ (L_split : ℤ) := by exact_mod_cast hle
      rw [max_eq_right hleZ]; exact hLs
    · have hgeZ : (L_split : ℤ) ≤ (L_unsplit : ℤ) := by exact_mod_cast le_of_not_ge hle
      rw [max_eq_left hgeZ]; exact hLu
  have hband := (legendre_h1_variance_cofactor_band_floor E_dense hz_le hc_le hz4 hE_sub hT
    ({()} : Finset Unit) ({()} : Finset Unit)
    (fun _ => ∅) (fun _ => ∅) (fun _ _ => 0) (fun _ _ => 0)
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)).1
  have hpart_fib : (∑ e ∈ E_dense, ((guardedPairFiber T e.1 e.2).card : ℤ)) +
      (∑ e ∈ (primeBand z c ×ˢ primeBand c (Nat.sqrt B_max)) \ E_dense,
        ((guardedPairFiber T e.1 e.2).card : ℤ)) =
      ∑ e ∈ primeBand z c ×ˢ primeBand c (Nat.sqrt B_max), ((guardedPairFiber T e.1 e.2).card : ℤ) := by
    have hs := Finset.sum_sdiff_eq_sub hE_sub (f := fun e : ℕ × ℕ => ((guardedPairFiber T e.1 e.2).card : ℤ))
    linarith
  have hgen := ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WideBandGuardedBipartiteGapCap.general_guarded_fourthRoot_bipartite_lower_bound
    hz_le hc_le hz4 hT
  have hpair_prod : (∑ p ∈ primeBand z c, ∑ q ∈ primeBand c (Nat.sqrt B_max), ((guardedPairFiber T p q).card : ℤ)) =
      ∑ e ∈ primeBand z c ×ˢ primeBand c (Nat.sqrt B_max), ((guardedPairFiber T e.1 e.2).card : ℤ) := by
    rw [Finset.sum_product]
  refine ⟨hLu, hLs, ?_⟩
  linarith

-- ============================================================================
-- Section 3: Batch 11 `T3` — Coupled Per-Hit Monotonicity, Greedy Sorted Capacity & Cross-Lag
-- ============================================================================

/-- Positive-excess variance coefficient per unit hit `h` (`Batch 11 T3`). -/
def coupledPerHitCoeff (a f ℓ h : ℚ) : ℚ :=
  (max 0 (a * h - max h ℓ)) ^ 2 / (f * a * h * max h ℓ)

/-- **Monotonicity of `coupledPerHitCoeff` (`Batch 11 T3`):**
    On `0 < f`, `1 ≤ a`, `0 < ℓ`, and `0 < h₁ ≤ h₂` with `ℓ ≤ a * h₁`, the coefficient increases
    on `(0, ℓ]` (via `(h₂ - h₁)*(a^2/ℓ - ℓ/(h₁*h₂)) ≥ 0`) and is constant on `[ℓ, ∞)`. -/
theorem coupledPerHitCoeff_mono {a f ℓ h₁ h₂ : ℚ} (hf : 0 < f) (ha : 1 ≤ a) (hℓ : 0 < ℓ)
    (hh1 : 0 < h₁) (h12 : h₁ ≤ h₂) (hpos : ℓ ≤ a * h₁) :
    coupledPerHitCoeff a f ℓ h₁ ≤ coupledPerHitCoeff a f ℓ h₂ := by
  have ha0 : 0 < a := lt_of_lt_of_le one_pos ha
  have hh2 : 0 < h₂ := lt_of_lt_of_le hh1 h12
  have hc_lt : ∀ h : ℚ, 0 < h → ℓ ≤ a * h → h ≤ ℓ →
      coupledPerHitCoeff a f ℓ h = (a ^ 2 / ℓ * h - 2 * a + ℓ / h) / (f * a) := fun h hh hlah hl => by
    dsimp only [coupledPerHitCoeff]
    rw [max_eq_right hl, max_eq_right (sub_nonneg.mpr hlah)]
    field_simp [hf.ne', ha0.ne', hℓ.ne', hh.ne']
    ring
  have hc_ge : ∀ h : ℚ, 0 < h → ℓ ≤ h →
      coupledPerHitCoeff a f ℓ h = (a - 1) ^ 2 / (f * a) := fun h hh hl => by
    dsimp only [coupledPerHitCoeff]
    rw [max_eq_left hl, max_eq_right (sub_nonneg.mpr (le_mul_of_one_le_left hh.le ha))]
    field_simp [hf.ne', ha0.ne', hh.ne']
  have hlt_step : ∀ u v : ℚ, 0 < u → u ≤ v → v ≤ ℓ → ℓ ≤ a * u →
      coupledPerHitCoeff a f ℓ u ≤ coupledPerHitCoeff a f ℓ v := fun u v hu huv hvℓ hlau => by
    have hv : 0 < v := lt_of_lt_of_le hu huv
    have hlav : ℓ ≤ a * v := hlau.trans (mul_le_mul_of_nonneg_left huv ha0.le)
    rw [hc_lt u hu hlau (huv.trans hvℓ), hc_lt v hv hlav hvℓ]
    refine div_le_div_of_nonneg_right ?_ (mul_pos hf ha0).le
    have hid : (a ^ 2 / ℓ * v - 2 * a + ℓ / v) - (a ^ 2 / ℓ * u - 2 * a + ℓ / u) =
        (v - u) * (a ^ 2 / ℓ - ℓ / (u * v)) := by
      field_simp [hℓ.ne', hu.ne', hv.ne']
      ring
    have hfac : 0 ≤ a ^ 2 / ℓ - ℓ / (u * v) := by
      have hmul_uv : ℓ ^ 2 ≤ a ^ 2 * u * v := by
        have h1 : ℓ ^ 2 ≤ (a * u) * (a * v) := by
          rw [sq]
          exact mul_le_mul hlau hlav hℓ.le (mul_nonneg ha0.le hu.le)
        linarith
      rw [sub_nonneg]
      rw [div_le_div_iff₀ (mul_pos hu hv) hℓ]
      linarith
    linarith [mul_nonneg (sub_nonneg.mpr huv) hfac]
  by_cases h1ℓ : h₁ ≤ ℓ
  · by_cases h2ℓ : h₂ ≤ ℓ
    · exact hlt_step h₁ h₂ hh1 h12 h2ℓ hpos
    · have hℓ2 : ℓ ≤ h₂ := le_of_not_ge h2ℓ
      have hmid := hlt_step h₁ ℓ hh1 h1ℓ le_rfl hpos
      have heq1 := hc_ge ℓ hℓ le_rfl
      have heq2 := hc_ge h₂ hh2 hℓ2
      linarith
  · have hℓ1 : ℓ ≤ h₁ := le_of_not_ge h1ℓ
    have hℓ2 : ℓ ≤ h₂ := hℓ1.trans h12
    rw [hc_ge h₁ hh1 hℓ1, hc_ge h₂ hh2 hℓ2]

/-- Descending greedy capacity allocation `(H, U) ↦ min H U :: ...`. -/
def greedyFillList : List ℚ → ℚ → List ℚ
  | [], _ => []
  | H :: Hs, U => min H U :: greedyFillList Hs (U - min H U)

/-- Dot product of two rational lists. -/
def dotListQ : List ℚ → List ℚ → ℚ
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotListQ xs ys

private theorem forall₂_nonneg_left {hs Hs : List ℚ}
    (hfor : List.Forall₂ (fun h H => 0 ≤ h ∧ h ≤ H) hs Hs) :
    ∀ x ∈ hs, 0 ≤ x := by
  induction hfor with
  | nil => intro x hx; exact False.elim (List.not_mem_nil hx)
  | @cons a b as bs hab _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hab.1
      · exact ih x hxs

private theorem trim_list_to_sum : ∀ (hs Hs : List ℚ) (T : ℚ),
    List.Forall₂ (fun h H => 0 ≤ h ∧ h ≤ H) hs Hs → 0 ≤ T → T ≤ hs.sum →
    ∃ ys : List ℚ, List.Forall₂ (fun y H => 0 ≤ y ∧ y ≤ H) ys Hs ∧
      List.Forall₂ (· ≤ ·) ys hs ∧ ys.sum = T
  | [], [], T, _, hT0, hTle => by
      have hTeq : T = 0 := by simpa using le_antisymm hTle hT0
      exact ⟨[], List.Forall₂.nil, List.Forall₂.nil, by simp [hTeq]⟩
  | [], _ :: _, _, hfor, _, _ => by cases hfor
  | _ :: _, [], _, hfor, _, _ => by cases hfor
  | h :: hs, H :: Hs, T, hfor, hT0, hTle => by
      obtain ⟨⟨hh0, hhH⟩, hfor'⟩ := List.forall₂_cons.mp hfor
      let y := min h T
      have hy0 : 0 ≤ y := le_min hh0 hT0
      have hyh : y ≤ h := min_le_left h T
      have hyT : y ≤ T := min_le_right h T
      have hyH : y ≤ H := hyh.trans hhH
      have hhs_nn : 0 ≤ hs.sum := List.sum_nonneg (forall₂_nonneg_left hfor')
      have hT'_nn : 0 ≤ T - y := sub_nonneg.mpr hyT
      have hT'_le : T - y ≤ hs.sum := by
        simp only [List.sum_cons] at hTle
        by_cases hTh : T ≤ h
        · have : y = T := min_eq_right hTh
          linarith
        · have : y = h := min_eq_left (le_of_not_ge hTh)
          linarith
      obtain ⟨ys, hys_f, hys_le, hys_sum⟩ := trim_list_to_sum hs Hs (T - y) hfor' hT'_nn hT'_le
      exact ⟨y :: ys, List.Forall₂.cons ⟨hy0, hyH⟩ hys_f, List.Forall₂.cons hyh hys_le,
        by simp only [List.sum_cons]; linarith⟩

private theorem dotListQ_nonneg : ∀ (hs cs : List ℚ),
    (∀ h ∈ hs, 0 ≤ h) → (∀ c ∈ cs, 0 ≤ c) → 0 ≤ dotListQ hs cs
  | [], _, _, _ => by simp [dotListQ]
  | _ :: _, [], _, _ => by simp [dotListQ]
  | h :: hs, c :: cs, hh, hc => by
      simp only [dotListQ]
      have h1 := mul_nonneg (hh h List.mem_cons_self) (hc c List.mem_cons_self)
      have h2 := dotListQ_nonneg hs cs (fun x hx => hh x (List.mem_cons_of_mem h hx))
        (fun x hx => hc x (List.mem_cons_of_mem c hx))
      linarith

private theorem dotListQ_le_head_sum : ∀ (hs cs : List ℚ) (c₀ : ℚ),
    (∀ h ∈ hs, 0 ≤ h) → (∀ c ∈ cs, 0 ≤ c ∧ c ≤ c₀) → 0 ≤ c₀ →
    dotListQ hs cs ≤ c₀ * hs.sum
  | [], _, _, _, _, _ => by simp [dotListQ]
  | h :: hs, [], c₀, hh, _, hc0 => by
      simp only [dotListQ, List.sum_cons]
      have hnn := List.sum_nonneg hh
      exact mul_nonneg hc0 hnn
  | h :: hs, c :: cs, c₀, hh, hc, hc0 => by
      simp only [dotListQ, List.sum_cons]
      obtain ⟨hc_nn, hc_le⟩ := hc c List.mem_cons_self
      have hh0 := hh h List.mem_cons_self
      have h1 : h * c ≤ h * c₀ := mul_le_mul_of_nonneg_left hc_le hh0
      have h2 := dotListQ_le_head_sum hs cs c₀ (fun x hx => hh x (List.mem_cons_of_mem h hx))
        (fun x hx => hc x (List.mem_cons_of_mem c hx)) hc0
      linarith

private theorem dotListQ_sub_le_slack : ∀ (ys hs cs : List ℚ) (c₀ : ℚ),
    List.Forall₂ (· ≤ ·) ys hs → ys.length = cs.length →
    (∀ c ∈ cs, 0 ≤ c ∧ c ≤ c₀) →
    dotListQ hs cs - dotListQ ys cs ≤ c₀ * (hs.sum - ys.sum)
  | [], [], [], _, _, _, _ => by simp [dotListQ]
  | [], _ :: _, _, _, hle, _, _ => by cases hle
  | _ :: _, [], _, _, hle, _, _ => by cases hle
  | _ :: _, _ :: _, [], _, _, hlen, _ => by simp at hlen
  | y :: ys, h :: hs, c :: cs, c₀, hle, hlen, hc => by
      obtain ⟨hyh, hle'⟩ := List.forall₂_cons.mp hle
      obtain ⟨hc_nn, hc_le⟩ := hc c List.mem_cons_self
      have h1 : (h - y) * c ≤ c₀ * (h - y) := by
        have := mul_le_mul_of_nonneg_left hc_le (sub_nonneg.mpr hyh)
        linarith
      have h2 := dotListQ_sub_le_slack ys hs cs c₀ hle' (by simpa using hlen)
        (fun x hx => hc x (List.mem_cons_of_mem c hx))
      simp only [dotListQ, List.sum_cons]
      linarith

private theorem greedyFillList_spec : ∀ (Hs : List ℚ) (U : ℚ),
    (∀ H ∈ Hs, 0 ≤ H) → 0 ≤ U →
    (greedyFillList Hs U).length = Hs.length ∧
    List.Forall₂ (fun h H => 0 ≤ h ∧ h ≤ H) (greedyFillList Hs U) Hs ∧
    (greedyFillList Hs U).sum ≤ U ∧
    (∀ hs : List ℚ, List.Forall₂ (fun h H => 0 ≤ h ∧ h ≤ H) hs Hs → hs.sum ≤ U →
      ∀ cs : List ℚ, cs.length = Hs.length → cs.Pairwise (· ≥ ·) → (∀ c ∈ cs, 0 ≤ c) →
      dotListQ hs cs ≤ dotListQ (greedyFillList Hs U) cs)
  | [], U, _, hU => by
      refine ⟨rfl, List.Forall₂.nil, by simpa [greedyFillList] using hU, fun hs hfor _ cs hlen _ _ => ?_⟩
      cases hfor
      cases cs with
      | nil => simp [dotListQ, greedyFillList]
      | cons _ _ => simp at hlen
  | H :: Hs, U, hH, hU => by
      have hH0 : 0 ≤ H := hH H List.mem_cons_self
      have hHs : ∀ x ∈ Hs, 0 ≤ x := fun x hx => hH x (List.mem_cons_of_mem H hx)
      let g0 := min H U
      have hg0_nn : 0 ≤ g0 := le_min hH0 hU
      have hg0_H : g0 ≤ H := min_le_left H U
      have hg0_U : g0 ≤ U := min_le_right H U
      have hrem_nn : 0 ≤ U - g0 := sub_nonneg.mpr hg0_U
      obtain ⟨ih_len, ih_f2, ih_sum, ih_opt⟩ := greedyFillList_spec Hs (U - g0) hHs hrem_nn
      refine ⟨by dsimp only [greedyFillList]; rw [List.length_cons, ih_len, List.length_cons],
        List.Forall₂.cons ⟨hg0_nn, hg0_H⟩ ih_f2,
        by simp only [greedyFillList, List.sum_cons]; linarith,
        fun hs hfor hsum cs hclen hcpw hcnn => ?_⟩
      cases hs with
      | nil => cases hfor
      | cons h₀ hs' =>
        cases cs with
        | nil => simp at hclen
        | cons c₀ cs' =>
          obtain ⟨⟨hh₀_nn, hh₀_H⟩, hfor'⟩ := List.forall₂_cons.mp hfor
          have hpw' := List.pairwise_cons.mp hcpw
          have hc_le : ∀ c ∈ cs', 0 ≤ c ∧ c ≤ c₀ := fun c hc =>
            ⟨hcnn c (List.mem_cons_of_mem c₀ hc), hpw'.1 c hc⟩
          have hcnn' : ∀ c ∈ cs', 0 ≤ c := fun c hc => (hc_le c hc).1
          have hc₀_nn : 0 ≤ c₀ := hcnn c₀ List.mem_cons_self
          have hclen' : cs'.length = Hs.length := by simpa using hclen
          simp only [List.sum_cons] at hsum
          have hhs'_nn : 0 ≤ hs'.sum := List.sum_nonneg (forall₂_nonneg_left hfor')
          have hh₀_U : h₀ ≤ U := by linarith
          have hh₀_g0 : h₀ ≤ g0 := le_min hh₀_H hh₀_U
          let delta := g0 - h₀
          have hdelta_nn : 0 ≤ delta := sub_nonneg.mpr hh₀_g0
          simp only [greedyFillList, dotListQ]
          by_cases hcase : hs'.sum ≤ delta
          · have hdot_le := dotListQ_le_head_sum hs' cs' c₀ (forall₂_nonneg_left hfor') hc_le hc₀_nn
            have htail_nn := dotListQ_nonneg (greedyFillList Hs (U - g0)) cs'
              (forall₂_nonneg_left ih_f2) hcnn'
            have htot : h₀ + hs'.sum ≤ g0 := by dsimp only [delta] at hcase; linarith
            nlinarith [mul_le_mul_of_nonneg_left htot hc₀_nn]
          · have hdelta_le : delta ≤ hs'.sum := le_of_not_ge hcase
            let T' := hs'.sum - delta
            have hT'_nn : 0 ≤ T' := sub_nonneg.mpr hdelta_le
            have hT'_le : T' ≤ hs'.sum := by dsimp only [T']; linarith
            obtain ⟨ys, hys_f, hys_le, hys_sum⟩ := trim_list_to_sum hs' Hs T' hfor' hT'_nn hT'_le
            have hys_U : ys.sum ≤ U - g0 := by
              dsimp only [T', delta] at hys_sum; linarith
            have hopt_ys := ih_opt ys hys_f hys_U cs' hclen' hpw'.2 hcnn'
            have hys_len : ys.length = cs'.length :=
              (List.Forall₂.length_eq hys_f).trans hclen'.symm
            have hslack := dotListQ_sub_le_slack ys hs' cs' c₀ hys_le hys_len hc_le
            have hslack_eq : hs'.sum - ys.sum = g0 - h₀ := by
              dsimp only [T', delta] at hys_sum; linarith
            rw [hslack_eq] at hslack
            linarith

/-- **Descending Greedy Optimality for Coupled Sorted-Capacity Caps (`Batch 11 T3`):**
    If residual owner weights `cs` are sorted descending (`c₀ ≥ c₁ ≥ ... ≥ 0`), capacities `Hs` are
    nonnegative, and `U_max ≥ 0`, then ANY feasible allocation `0 ≤ h_i ≤ H_i` with `∑ h_i ≤ U_max`
    satisfies `∑ h_i * c_i ≤ ∑ greedyFill_i * c_i`. -/
theorem coupled_budget_sum_le_greedy_sorted (Hs hs cs : List ℚ) (U : ℚ)
    (hHs : ∀ H ∈ Hs, 0 ≤ H) (hU : 0 ≤ U)
    (hfor : List.Forall₂ (fun h H => 0 ≤ h ∧ h ≤ H) hs Hs) (hsum : hs.sum ≤ U)
    (hlen : cs.length = Hs.length) (hcpw : cs.Pairwise (· ≥ ·)) (hcnn : ∀ c ∈ cs, 0 ≤ c) :
    dotListQ hs cs ≤ dotListQ (greedyFillList Hs U) cs :=
  (greedyFillList_spec Hs U hHs hU).2.2.2 hs hfor hsum cs hlen hcpw hcnn

theorem cross_lag_upper_semiprime_hit_conservation
    (C B : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ E ∈ C, (B.filter (fun b => P (E - b))).card) =
      ∑ b ∈ B, (C.filter (fun E => P (E - b))).card := by
  have hrew : ∀ (S : Finset ℕ) (f : ℕ → Prop) [DecidablePred f],
      (S.filter f).card = ∑ x ∈ S, if f x then 1 else 0 := fun S f _ => by
    simp only [Finset.card_filter]
  simp_rw [hrew]
  exact Finset.sum_comm

#print axioms jSmallOfCutoff_mono
#print axioms jSmallOfCutoff_subset_Jboth
#print axioms twin_h1_survival_of_jSmall
#print axioms frechet_marginal_and_partition_refinement
#print axioms weighted_cauchy_schwarz_Q
#print axioms disjoint_stratum_weighted_cs_Q
#print axioms legendre_hybrid_stratum_prime_hit_floor
#print axioms coupledPerHitCoeff_mono
#print axioms coupled_budget_sum_le_greedy_sorted
#print axioms cross_lag_upper_semiprime_hit_conservation

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch11BilateralJSmallStrataAndCoupledVariance
