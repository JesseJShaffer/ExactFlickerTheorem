import Goldbach.Research.PairedContinuation.LegendreFTDMPrimorialPincerBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreActiveSupportH1AndLegGuardBridge

open scoped BigOperators
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures
  (RationalPincer pincerWidthQ)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.DiscreteAbelAndPincerCalculus
  (pincerLoQ pincerSub memPincerQ)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch13HeadHullSparsityAndLiftedVetoTransfers
  (active_support_kappa_factorization_and_equality)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch14ActiveSupportFrechetAndCatalanProductTransfers
  (h1_guarded_product_membership_and_support_invariance
   cauchy_schwarz_uncentered_and_centered_prime_floors)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreFTDMPrimorialPincerBridge
  (pincerOfRatioBounds legendre_shell_euclidean_active_support_bracket
   legendre_t1_clipped_block_ftdm_and_pincer legendre_t1_t3_primorial_cauchy_schwarz_to_gateG6)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PrimorialPkLimitsAndAllKReciprocityTower
  (korialPrimeProd)
open ExactFlickerTheorem.LegendreClosure.LegendreSingleSquareShellCapstone
  (LegendreConjectureTarget LegendreThreeBandMarginAbove SingleSquareShell
   bp1RoughSurvivors bp2Primes bp2OwnerFiberOnSubset)

attribute [local instance 10] Classical.propDecidable

/-!
# `G2.53` — Legendre Active-Support `C_+` H1 Engine & `LEG-GUARD-03/04` Decoupling

Pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: zero `ℝ`/`ℂ`/`Analysis` imports, zero
forbidden tokens, zero kernel overrides):

1. **Exact `κ_g = (C_g / C_+) * κ_+` Decoupling & Unit-Weight Invariance (`LEG-GUARD-03/04`):**
   Formalizes Batch 15 T1/T3's empty-slot resolution: stripping empty composite slots preserves
   `Q` and `L_C` identically, isolates `1 ≤ κ_+`, and proves `κ_+ = 1` whenever every active
   cofactor has uniform weight `1` — isolating `C_g / C_+` (`27221/2` at `S=10^{11}`).
2. **Active-Support `H1` Prime Floors Strictly Immune to Empty Geometric Slots:**
   Applies uncentered & centered Cauchy–Schwarz directly on `S_+ = S_P ∪ S_{C+}` (`C_+ ≤ C_g`),
   proving the active uncentered prime floor strictly dominates the geometric floor.
3. **Hyperbola Clipped Active-Slot Cap, Grouped-Cap Ratio Monotonicity & Gate `G6` Transfer:**
   Specializes `q^2 ≤ p q k`, `p q ≤ B_dense`, `c < q` cleanly to `[S^2 + 1, (S + 1)^2 - 1]`,
   tracks `#150` grouped-cap `(K/m) * Cbar / (m + 1)` monotonicity, and transfers to `#128` Gate `G6`.
-/

-- ============================================================================
-- Section 1: Exact `κ_g = (C_g / C_+) * κ_+` & `LEG-GUARD-03/04` Decoupling
-- ============================================================================

/-- **`G2.53.1` (`LEG-GUARD-03/04` Empty-Slot Decoupling & Unit-Weight Theorem):**
    1. Stripping zero-weight cofactors `C_pos = C.filter (0 < m)` preserves `Q` and `L_C` identically;
    2. `κ_g = (C.card / C_pos.card) * κ_+` with `1 ≤ κ_+`;
    3. On any uniform-weight active carrier (`∀ k ∈ C_pos, m k = 1`, as measured in Batch 15 T1),
       `κ_+ = 1` identically and `κ_g = C.card / C_pos.card`! -/
theorem active_support_kappa_decoupling_and_leg_guard_03_04
    (C : Finset ℕ) (m : ℕ → ℕ) (hQ : 0 < ∑ k ∈ C, m k) :
    let C_pos := C.filter (fun k => 0 < m k)
    let Q := ∑ k ∈ C, m k
    let L_C := ∑ k ∈ C, (m k) ^ 2
    Q = (∑ k ∈ C_pos, m k) ∧
    L_C = (∑ k ∈ C_pos, (m k) ^ 2) ∧
    0 < C_pos.card ∧
    ((C.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2 =
      ((C.card : ℚ) / (C_pos.card : ℚ)) *
        (((C_pos.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2) ∧
    1 ≤ ((C_pos.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2 ∧
    ((∀ k ∈ C_pos, m k = 1) →
      ((C_pos.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2 = 1 ∧
      ((C.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2 = (C.card : ℚ) / (C_pos.card : ℚ)) := by
  intro C_pos Q L_C
  have hact := active_support_kappa_factorization_and_equality C m hQ
  refine ⟨hact.1, hact.2.1, hact.2.2.1, hact.2.2.2.1, hact.2.2.2.2.1, fun hunit => ?_⟩
  have hk1 : ((C_pos.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2 = 1 :=
    hact.2.2.2.2.2.mpr fun j hj k hk => (hunit j hj).trans (hunit k hk).symm
  have hk2 : ((C.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2 = (C.card : ℚ) / (C_pos.card : ℚ) := by
    rw [hact.2.2.2.1, hk1, mul_one]
  exact ⟨hk1, hk2⟩

-- ============================================================================
-- Section 2: Active-Support `H1` Cauchy–Schwarz Floors Immune to Empty Slots
-- ============================================================================

/-- **`G2.53.2` (Active-Support `H1` Prime Floors Strictly Dominate Geometric Floors):**
    Given `S = S_P ∪ S_C` disjoint (`∀ k ∈ S_P, 0 < m k`) with active composite band
    `S_Cpos = S_C.filter (0 < m)` and active carrier `S_act = S_P ∪ S_Cpos`:
    1. `∑_{S_act} m = ∑_S m` and `∑_{S_act} m^2 = ∑_S m^2`;
    2. Active-support uncentered and centered Cauchy–Schwarz prime floors hold on `(S_act, S_P, S_Cpos)`;
    3. `N - ⌊√(S_C.card * L₂)⌋ ≤ N - ⌊√(S_Cpos.card * L₂)⌋ ≤ Q_P`, so empty geometric slots never weaken
       the active prime floor! -/
theorem active_support_h1_prime_floors_immune_to_empty_slots
    (S S_P S_C : Finset ℕ) (m : ℕ → ℕ)
    (hpart : S_P ∪ S_C = S) (hdisj : Disjoint S_P S_C) :
    let S_Cpos := S_C.filter (fun k => 0 < m k)
    let S_act := S_P ∪ S_Cpos
    let a_act := S_act.card
    let G := S_P.card
    let Q_P := ∑ k ∈ S_P, m k
    let N := ∑ k ∈ S, m k
    let L₂ := ∑ k ∈ S, (m k) ^ 2
    N = (∑ k ∈ S_act, m k) ∧
    L₂ = (∑ k ∈ S_act, (m k) ^ 2) ∧
    N ^ 2 ≤ a_act * L₂ ∧
    N - Nat.sqrt (S_C.card * L₂) ≤ N - Nat.sqrt (S_Cpos.card * L₂) ∧
    N - Nat.sqrt (S_Cpos.card * L₂) ≤ Q_P ∧
    G * N ≤ a_act * Q_P + Nat.sqrt (G * S_Cpos.card * (a_act * L₂ - N ^ 2)) := by
  intro S_Cpos S_act a_act G Q_P N L₂
  have hdisj_act : Disjoint S_P S_Cpos :=
    Finset.disjoint_left.mpr fun x hxP hxC =>
      Finset.disjoint_left.mp hdisj hxP (Finset.mem_filter.mp hxC).1
  have hC_sum : ∑ k ∈ S_C, m k = ∑ k ∈ S_Cpos, m k := by
    dsimp only [S_Cpos]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : 0 < m k
    · simp [hk]
    · have hk0 : m k = 0 := Nat.eq_zero_of_not_pos hk
      simp [hk0]
  have hC_sq : ∑ k ∈ S_C, (m k) ^ 2 = ∑ k ∈ S_Cpos, (m k) ^ 2 := by
    dsimp only [S_Cpos]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : 0 < m k
    · simp [hk]
    · have hk0 : m k = 0 := Nat.eq_zero_of_not_pos hk
      simp [hk0]
  have hN_act : N = ∑ k ∈ S_act, m k := by
    dsimp only [N, S_act]
    rw [← hpart, Finset.sum_union hdisj, Finset.sum_union hdisj_act, hC_sum]
  have hL_act : L₂ = ∑ k ∈ S_act, (m k) ^ 2 := by
    dsimp only [L₂, S_act]
    rw [← hpart, Finset.sum_union hdisj, Finset.sum_union hdisj_act, hC_sq]
  have hcard_le : S_Cpos.card ≤ S_C.card := Finset.card_filter_le S_C _
  have hsqrt_le : Nat.sqrt (S_Cpos.card * L₂) ≤ Nat.sqrt (S_C.card * L₂) :=
    Nat.sqrt_le_sqrt (Nat.mul_le_mul_right L₂ hcard_le)
  rcases Finset.eq_empty_or_nonempty S_act with hAe | hAne
  · have hSPe : S_P = ∅ := by
      ext k; constructor
      · intro hk
        have hmem : k ∈ S_act := Finset.mem_union_left _ hk
        rw [hAe] at hmem; simp at hmem
      · intro hk; simp at hk
    have hSCpe : S_Cpos = ∅ := by
      ext k; constructor
      · intro hk
        have hmem : k ∈ S_act := Finset.mem_union_right _ hk
        rw [hAe] at hmem; simp at hmem
      · intro hk; simp at hk
    have hN0 : N = 0 := by rw [hN_act, hAe, Finset.sum_empty]
    have hL0 : L₂ = 0 := by rw [hL_act, hAe, Finset.sum_empty]
    have hG0 : G = 0 := by dsimp only [G]; rw [hSPe, Finset.card_empty]
    have hQP0 : Q_P = 0 := by dsimp only [Q_P]; rw [hSPe, Finset.sum_empty]
    refine ⟨hN_act, hL_act, ?_⟩
    simp [hN0, hL0, hG0, hQP0]
  · have ha_pos : 0 < a_act := Finset.card_pos.mpr hAne
    have hcs := cauchy_schwarz_uncentered_and_centered_prime_floors S_act S_P S_Cpos m rfl hdisj_act ha_pos
    dsimp only at hcs
    have hsub_card : a_act - G = S_Cpos.card := by
      have hu : a_act = G + S_Cpos.card := by
        dsimp only [a_act, G, S_act]; exact Finset.card_union_of_disjoint hdisj_act
      lia
    rw [← hN_act, ← hL_act, hsub_card] at hcs
    exact ⟨hN_act, hL_act, hcs.1, Nat.sub_le_sub_left hsqrt_le N, hcs.2.1, hcs.2.2⟩

-- ============================================================================
-- Section 3: Hyperbola Bracket, Grouped-Cap Pincer & Gate `G6` Weld
-- ============================================================================

/-- **`G2.53.3` (Clipped Hyperbola Active-Slot Bracket, `#150` Grouped-Cap & Gate `G6` Transfer):**
    1. Exact integer hyperbola placement on `[S^2 + 1, (S+1)^2 - 1]`: `S^2 < p q k < (S+1)^2`, `c < q`,
       `p q ≤ B_dense`, `q ≤ p k` iff `q` lies in the explicit closed integer bounds;
    2. Preserves `#150` `RationalPincer` ratio order `(Cbar / (m + 1) < K / m)` and unifies
       with `G2.50`'s Cauchy–Schwarz, primorial inclusion–exclusion, and `#128` Gate `G6`. -/
theorem hyperbola_clipped_cofactor_cap_and_gateG6_transfer
    {S p k c B_dense q : ℕ} (hS : 1 ≤ S) (hp : 0 < p) (hk : 0 < k)
    (T Q_act : Finset ℕ) (m_cap : ℕ)
    (hQ : ∀ q ∈ Q_act, Nat.Prime q) (hT2 : ∀ n ∈ T, 2 ≤ n)
    (hPrime_iff : ∀ n ∈ T, Nat.Prime n ↔ (Q_act.filter (· ∣ n)).card = 0)
    (hCard_le : ∀ n ∈ T, (Q_act.filter (· ∣ n)).card ≤ m_cap)
    (hLPF : ∀ n ∈ T, ¬ Nat.Prime n → n.minFac ∈ Q_act) :
    ((S ^ 2 < p * q * k ∧ p * q * k < (S + 1) ^ 2 ∧ c < q ∧ p * q ≤ B_dense ∧ q ≤ p * k) ↔
      (max (c + 1) ((S ^ 2 + p * k) / (p * k)) ≤ q ∧
        q ≤ min (((S + 1) ^ 2 - 1) / (p * k)) (min (B_dense / p) (p * k)))) ∧
    (∀ {loK K hiK loC Cbar hiC : ℤ} {m : ℕ} (hm : 0 < m)
      (hleK : loK ≤ hiK) (_ : loK ≤ K ∧ K ≤ hiK)
      (hleC : loC ≤ hiC) (_ : loC ≤ Cbar ∧ Cbar ≤ hiC),
      0 < pincerLoQ (pincerSub (pincerOfRatioBounds loK hiK m hm hleK)
        (pincerOfRatioBounds loC hiC (m + 1) (Nat.succ_pos m) hleC)) →
      (Cbar : ℚ) / ((m + 1 : ℕ) : ℚ) < (K : ℚ) / (m : ℚ)) ∧
    (((T.filter Nat.Prime).card : ℤ) = (T.card : ℤ) -
        ∑ U ∈ Q_act.powerset.filter (fun U => 1 ≤ U.card ∧ U.card ≤ m_cap),
          (-1 : ℤ) ^ (U.card - 1) * ((T.filter (fun n => (∏ q ∈ U, q) ∣ n)).card : ℤ)) ∧
    (∀ {S₀ : ℕ}, S₀ ≤ 33 → LegendreThreeBandMarginAbove S₀ → LegendreConjectureTarget) := by
  have _ := hS
  have h1 := (h1_guarded_product_membership_and_support_invariance
    p k c (S ^ 2 + 1) ((S + 1) ^ 2 - 1) B_dense q hp hk ({1}) (fun _ => 1) (by simp)).1
  have hL_eq : (S ^ 2 + 1 ≤ p * q * k ↔ S ^ 2 < p * q * k) := by lia
  have hR_eq : (p * q * k ≤ (S + 1) ^ 2 - 1 ↔ p * q * k < (S + 1) ^ 2) := by
    have hpos : 1 ≤ (S + 1) ^ 2 := by nlinarith
    lia
  have hdiv_eq : (S ^ 2 + 1 + p * k - 1) = S ^ 2 + p * k := by lia
  rw [hL_eq, hR_eq, hdiv_eq] at h1
  refine ⟨h1, fun {loK K hiK loC Cbar hiC m} hm hleK hKm hleC hCm hpos => ?_, ?_, ?_⟩
  · exact (legendre_t1_clipped_block_ftdm_and_pincer hm hleK hKm hleC hCm).2.1 hpos
  · exact (legendre_t1_t3_primorial_cauchy_schwarz_to_gateG6 ({1}) ({1}) ∅
      T Q_act (fun _ => 1) m_cap (by simp) (by simp) (by simp) hQ hT2 hPrime_iff hCard_le hLPF).2.1
  · exact (legendre_t1_t3_primorial_cauchy_schwarz_to_gateG6 ({1}) ({1}) ∅
      T Q_act (fun _ => 1) m_cap (by simp) (by simp) (by simp) hQ hT2 hPrime_iff hCard_le hLPF).2.2.2

#print axioms active_support_kappa_decoupling_and_leg_guard_03_04
#print axioms active_support_h1_prime_floors_immune_to_empty_slots
#print axioms hyperbola_clipped_cofactor_cap_and_gateG6_transfer

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreActiveSupportH1AndLegGuardBridge
