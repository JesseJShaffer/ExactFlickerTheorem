module

public import Goldbach.Research.PairedContinuation.Mod12CubeRoughAllStrike

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12BilateralWaveAndGram

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12CubeRoughAllStrike

@[expose] public section

/-!
# Bilateral WaveSet Count `C_{D_L, D_U}`, 4-Part Overlap Split, & `F7–F13` Mirrored Gram Law

Pure discrete (`ℕ`/`ℤ`, zero `ℝ`/`ℂ`) formalization of the unfolding-free Goldbach Flicker
architecture:
1. Complete 6-rail pure-square (`SQ_A`) elimination (`E00` `(R5, R7)`, `E06` `(R7, R11)`,
   `E08` `R7`, extending `E04`/`E10` `8/8` and `E02` `(R7, R7)`).
2. Exact resonant absorption (`F38–F40`) and the exact subtraction-free 4-part overlap split
   `∑ (m_pair - 1) + b_res = R_L_intra + R_U_intra + N_CC`, with `C_cop` (`b_res = 0`) and
   post-cube-root `V_z` parity-split (`|V_z| + |N_CC| = |G| + ∑ |H_p^pair|`) specializations.
3. Closed-form `ℕ`-safe bilateral WaveSet count `bilateralWaveCountNat` (`C_{D_L, D_U}`,
   `F3–F6`, `F40`), proved exact for arbitrary `(D_L, D_U)` (both incorporated and external
   primes, zero unfolding, zero `ℕ` underflow).
4. Exact Mirrored Orthogonal Depth-Band Gram Law (`F7–F13`) on arbitrary clipped wave windows
   and exact complete-period orthogonality (`0`, `+p(p-1)`, `-p`), Ramanujan sum `c_p(E)`,
   and local Goldbach survival count `p - ν_p^odd(E)`.
5. Unfolding-free `C_{D_L, D_U}` Disjoint-Matching Certificate (`UnfoldingFreeWaveMatchingCert`).
-/

-- ============================================================================
-- Section 1: Complete 6-Rail Pure-Square Immunity (`E00`, `E06`, `E08`)
-- ============================================================================

private theorem sq_mod12_ne_5_7_11 (T : ℕ) :
    (T * T) % 12 ≠ 5 ∧ (T * T) % 12 ≠ 7 ∧ (T * T) % 12 ≠ 11 := by
  have hlt : T % 12 < 12 := Nat.mod_lt T (by norm_num)
  rw [Nat.mul_mod]
  generalize hr : T % 12 = r at hlt ⊢
  interval_cases r <;> norm_num

private theorem sub_mod12_of_mod12 {E a rE ra : ℕ} (haE : a ≤ E)
    (hE : E % 12 = rE) (ha : a % 12 = ra) :
    (E - a) % 12 = (rE + 12 - ra) % 12 := by
  have hadd : (E - a) + a = E := Nat.sub_add_cancel haE
  have hm := congrArg (· % 12) hadd
  rw [Nat.add_mod, hE, ha] at hm
  have hlt : (E - a) % 12 < 12 := Nat.mod_lt _ (by norm_num)
  have hltE : rE < 12 := hE ▸ Nat.mod_lt E (by norm_num)
  have hlta : ra < 12 := ha ▸ Nat.mod_lt a (by norm_num)
  have hEq : (E - a) % 12 + ra = rE ∨ (E - a) % 12 + ra = rE + 12 := by
    set s := (E - a) % 12 + ra
    have hs_lt : s < 24 := by dsimp [s]; linarith
    by_cases h12 : s < 12
    · left; rw [Nat.mod_eq_of_lt h12] at hm; exact hm
    · right
      have hge12 : 12 ≤ s := Nat.le_of_not_gt h12
      have hsub_add : s - 12 + 12 = s := Nat.sub_add_cancel hge12
      have hsub : s - 12 < 12 := by linarith
      have hm2 : s % 12 = s - 12 := by
        rw [Nat.mod_eq_sub_mod hge12, Nat.mod_eq_of_lt hsub]
      rw [hm2] at hm; linarith
  have hra_le : ra ≤ rE + 12 := by linarith
  have hsub_ra : rE + 12 - ra + ra = rE + 12 := Nat.sub_add_cancel hra_le
  rcases hEq with h1 | h2
  · have hrew : rE + 12 - ra = (E - a) % 12 + 12 := by linarith
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  · have hrew : rE + 12 - ra = (E - a) % 12 := by linarith
    rw [hrew, Nat.mod_eq_of_lt hlt]

/-- `E00` `(R5, R7)` Bilateral Pure-Square Extinction: for `E ≡ 0 (mod 12)` and `a % 12 ∈ {5, 7}`,
    neither `a` nor `E - a` can be a pure square `T * T`. -/
theorem mod12_E00_R5R7_zero_pure_squares {E a T : ℕ}
    (hE : E % 12 = 0) (haE : a ≤ E) (hch : a % 12 = 5 ∨ a % 12 = 7) :
    a ≠ T * T ∧ E - a ≠ T * T := by
  have hsq := sq_mod12_ne_5_7_11 T
  rcases hch with h5 | h7
  · have hu : (E - a) % 12 = 7 := by
      have h := sub_mod12_of_mod12 haE hE h5; norm_num at h; exact h
    exact ⟨fun h => hsq.1 (h ▸ h5), fun h => hsq.2.1 (h ▸ hu)⟩
  · have hu : (E - a) % 12 = 5 := by
      have h := sub_mod12_of_mod12 haE hE h7; norm_num at h; exact h
    exact ⟨fun h => hsq.2.1 (h ▸ h7), fun h => hsq.1 (h ▸ hu)⟩

/-- `E06` `(R7, R11)` Bilateral Pure-Square Extinction: for `E ≡ 6 (mod 12)` and `a % 12 ∈ {7, 11}`,
    neither `a` nor `E - a` can be a pure square `T * T`. -/
theorem mod12_E06_R7R11_zero_pure_squares {E a T : ℕ}
    (hE : E % 12 = 6) (haE : a ≤ E) (hch : a % 12 = 7 ∨ a % 12 = 11) :
    a ≠ T * T ∧ E - a ≠ T * T := by
  have hsq := sq_mod12_ne_5_7_11 T
  rcases hch with h7 | h11
  · have hu : (E - a) % 12 = 11 := by
      have h := sub_mod12_of_mod12 haE hE h7; norm_num at h; exact h
    exact ⟨fun h => hsq.2.1 (h ▸ h7), fun h => hsq.2.2 (h ▸ hu)⟩
  · have hu : (E - a) % 12 = 7 := by
      have h := sub_mod12_of_mod12 haE hE h11; norm_num at h; exact h
    exact ⟨fun h => hsq.2.2 (h ▸ h11), fun h => hsq.2.1 (h ▸ hu)⟩

/-- `E08` `R7` Arm Pure-Square Extinction: for `E ≡ 8 (mod 12)`, any `R7` arm (`≡ 7 mod 12`)
    is strictly free of pure squares `T * T` (all pure squares on `E08` are trapped in `R1`). -/
theorem mod12_E08_R7_zero_pure_squares {E a T : ℕ}
    (hE : E % 12 = 8) (haE : a ≤ E) :
    (a % 12 = 7 → a ≠ T * T) ∧ (a % 12 = 1 → E - a ≠ T * T) := by
  have hsq := sq_mod12_ne_5_7_11 T
  refine ⟨fun h7 h => hsq.2.1 (h ▸ h7), fun h1 h => ?_⟩
  have hu : (E - a) % 12 = 7 := by
    have hs := sub_mod12_of_mod12 haE hE h1; norm_num at hs; exact hs
  exact hsq.2.1 (h ▸ hu)

-- ============================================================================
-- Section 2: Resonant Absorption (`F38–F40`) & Exact 4-Part Overlap Split
-- ============================================================================

/-- Lower square-onset strike predicate `δ_p^-(a)`. -/
abbrev lowerSqStrike (p a : ℕ) : Prop := p * p ≤ a ∧ p ∣ a

/-- Upper square-onset strike predicate `δ_p^+(a)`. -/
abbrev upperSqStrike (E p a : ℕ) : Prop := p * p ≤ E - a ∧ p ∣ (E - a)

/-- Resonant Absorption Lemma (`F38–F40`): for `a ≤ E / 2`, resonant primes `p ∣ E` absorb
    lower strikes into upper strikes (`δ_p^- ≤ δ_p^+`), while non-resonant primes `p ∤ E`
    have disjoint arm strikes (`δ_p^- ∧ δ_p^+` impossible). -/
theorem resonant_absorption_laws {E p a : ℕ} (haM : a ≤ E / 2) :
    (p ∣ E → lowerSqStrike p a → upperSqStrike E p a) ∧
    (¬ (p ∣ E) → ¬ (lowerSqStrike p a ∧ upperSqStrike E p a)) := by
  have haE : a ≤ E := Nat.le_trans haM (Nat.div_le_self E 2)
  have h2aE : 2 * a ≤ E := Nat.le_trans (Nat.mul_le_mul_left 2 haM) (Nat.mul_div_le E 2)
  have ha_le_u : a ≤ E - a := Nat.le_sub_of_add_le (by rw [← Nat.two_mul]; exact h2aE)
  refine ⟨fun hpE ⟨hsq, hdvd⟩ => ⟨Nat.le_trans hsq ha_le_u, dvd_sub_of_le haE hpE hdvd⟩, ?_⟩
  intro hndvd ⟨⟨_, hda⟩, ⟨_, hdu⟩⟩
  apply hndvd
  have hsum := dvd_add hda hdu
  rwa [Nat.add_sub_of_le haE] at hsum

/-- Lower-arm active multiplicity `m_L(a)`. -/
def lowerArmMult (P : Finset ℕ) (a : ℕ) : ℕ :=
  (P.filter (fun p => lowerSqStrike p a)).card

/-- Upper-arm active multiplicity `m_U(a)`. -/
def upperArmMult (E : ℕ) (P : Finset ℕ) (a : ℕ) : ℕ :=
  (P.filter (fun p => upperSqStrike E p a)).card

/-- Resonant absorbed lower multiplicity `b_res(a) = #{p ∈ P : p ∣ E ∧ δ_p^-(a)}`. -/
def resonantLowerMult (E : ℕ) (P : Finset ℕ) (a : ℕ) : ℕ :=
  (P.filter (fun p => p ∣ E ∧ lowerSqStrike p a)).card

/-- Both-arms-composite indicator predicate `N_CC(a)`. -/
abbrev isBothArmComposite (E : ℕ) (P : Finset ℕ) (a : ℕ) : Prop :=
  1 ≤ lowerArmMult P a ∧ 1 ≤ upperArmMult E P a

private theorem rowwise_merged_add_resonant {E a : ℕ} (P : Finset ℕ) (haM : a ≤ E / 2) :
    mergedHitMult E P a + resonantLowerMult E P a = lowerArmMult P a + upperArmMult E P a := by
  have hres := fun p => resonant_absorption_laws (E := E) (p := p) (a := a) haM
  unfold mergedHitMult resonantLowerMult lowerArmMult upperArmMult
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hpE : p ∣ E
  · by_cases hL : lowerSqStrike p a
    · have hU : upperSqStrike E p a := (hres p).1 hpE hL
      have hM : resonantMergedHit E p a := Or.inl ⟨hpE, hU.1, hU.2⟩
      rw [ite_eq_left hM, ite_eq_left ⟨hpE, hL⟩, ite_eq_left hL, ite_eq_left hU]
    · by_cases hU : upperSqStrike E p a
      · have hM : resonantMergedHit E p a := Or.inl ⟨hpE, hU.1, hU.2⟩
        rw [ite_eq_left hM, ite_eq_right (fun h => hL h.2), ite_eq_right hL, ite_eq_left hU]
      · have hM : ¬ resonantMergedHit E p a := by
          intro hm; rcases hm with ⟨_, h1, h2⟩ | ⟨hnd, _⟩
          · exact hU ⟨h1, h2⟩
          · exact hnd hpE
        rw [ite_eq_right hM, ite_eq_right (fun h => hL h.2), ite_eq_right hL, ite_eq_right hU]
  · by_cases hL : lowerSqStrike p a
    · have hU : ¬ upperSqStrike E p a := fun hu => (hres p).2 hpE ⟨hL, hu⟩
      have hM : resonantMergedHit E p a := Or.inr ⟨hpE, Or.inl hL⟩
      rw [ite_eq_left hM, ite_eq_right (fun h => hpE h.1), ite_eq_left hL, ite_eq_right hU]
    · by_cases hU : upperSqStrike E p a
      · have hM : resonantMergedHit E p a := Or.inr ⟨hpE, Or.inr hU⟩
        rw [ite_eq_left hM, ite_eq_right (fun h => hpE h.1), ite_eq_right hL, ite_eq_left hU]
      · have hM : ¬ resonantMergedHit E p a := by
          intro hm; rcases hm with ⟨hd, _, _⟩ | ⟨_, h1 | h2⟩
          · exact hpE hd
          · exact hL h1
          · exact hU h2
        rw [ite_eq_right hM, ite_eq_right (fun h => hpE h.1), ite_eq_right hL, ite_eq_right hU]

private theorem resonantLowerMult_le_arms {E a : ℕ} (P : Finset ℕ) (haM : a ≤ E / 2) :
    resonantLowerMult E P a ≤ lowerArmMult P a ∧
    resonantLowerMult E P a ≤ upperArmMult E P a := by
  refine ⟨Finset.card_le_card (fun p hp => ?_), Finset.card_le_card (fun p hp => ?_)⟩
  · have hm := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hm.1, hm.2.2⟩
  · have hm := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hm.1, (resonant_absorption_laws haM).1 hm.2.1 hm.2.2⟩

/-- Rowwise Exact 4-Part Overlap Split: subtraction-free `ℕ` identity holding at every `a ≤ E / 2`. -/
theorem rowwise_four_part_overlap_split {E a : ℕ} (P : Finset ℕ) (haM : a ≤ E / 2) :
    (mergedHitMult E P a - 1) + resonantLowerMult E P a =
      (lowerArmMult P a - 1) + (upperArmMult E P a - 1) +
        (if isBothArmComposite E P a then 1 else 0) := by
  have hsum := rowwise_merged_add_resonant P haM
  obtain ⟨hbL, hbU⟩ := resonantLowerMult_le_arms P haM
  set mP := mergedHitMult E P a
  set bR := resonantLowerMult E P a
  set mL := lowerArmMult P a
  set mU := upperArmMult E P a
  by_cases hL0 : mL = 0
  · have hb0 : bR = 0 := Nat.eq_zero_of_le_zero (hL0 ▸ hbL)
    have hnot : ¬ isBothArmComposite E P a := fun h => by
      have : 1 ≤ mL := h.1; linarith
    rw [ite_eq_right hnot, Nat.add_zero]
    change mP - 1 + bR = mL - 1 + (mU - 1)
    rw [hL0, hb0, Nat.add_zero, Nat.zero_add] at hsum ⊢
    rw [hsum]
  · by_cases hU0 : mU = 0
    · have hb0 : bR = 0 := Nat.eq_zero_of_le_zero (hU0 ▸ hbU)
      have hnot : ¬ isBothArmComposite E P a := fun h => by
        have : 1 ≤ mU := h.2; linarith
      rw [ite_eq_right hnot, Nat.add_zero]
      change mP - 1 + bR = mL - 1 + (mU - 1)
      rw [hU0, hb0, Nat.add_zero, Nat.add_zero] at hsum ⊢
      rw [hsum]
    · have hL1 : 1 ≤ mL := Nat.pos_of_ne_zero hL0
      have hU1 : 1 ≤ mU := Nat.pos_of_ne_zero hU0
      have hboth : isBothArmComposite E P a := ⟨hL1, hU1⟩
      have hmP1 : 1 ≤ mP := by linarith
      rw [ite_eq_left hboth]
      have h1 := Nat.sub_add_cancel hmP1
      have h2 := Nat.sub_add_cancel hL1
      have h3 := Nat.sub_add_cancel hU1
      linarith

/-- Exact Carrier-Level 4-Part Overlap Split (`F38–F40`):
    `∑ (m_pair - 1) + b_res = R_L_intra + R_U_intra + N_CC` on any carrier `C ⊆ [3, E / 2]`. -/
theorem exact_four_part_overlap_split {E : ℕ} (C P : Finset ℕ)
    (hC : ∀ a ∈ C, a ≤ E / 2) :
    (∑ a ∈ C, (mergedHitMult E P a - 1)) +
      (∑ p ∈ P.filter (· ∣ E), (C.filter (lowerSqStrike p)).card) =
    (∑ a ∈ C, (lowerArmMult P a - 1)) +
      (∑ a ∈ C, (upperArmMult E P a - 1)) +
      (C.filter (isBothArmComposite E P)).card := by
  have hb_swap :
      (∑ a ∈ C, resonantLowerMult E P a) =
        ∑ p ∈ P.filter (· ∣ E), (C.filter (lowerSqStrike p)).card := by
    calc
      ∑ a ∈ C, resonantLowerMult E P a
          = ∑ a ∈ C, ((P.filter (· ∣ E)).filter (fun p => lowerSqStrike p a)).card := by
              refine Finset.sum_congr rfl fun a _ => ?_
              unfold resonantLowerMult; rw [Finset.filter_filter]
      _ = ∑ a ∈ C, ∑ p ∈ P.filter (· ∣ E), (if lowerSqStrike p a then 1 else 0) :=
            Finset.sum_congr rfl fun a _ => Finset.card_filter _ _
      _ = ∑ p ∈ P.filter (· ∣ E), ∑ a ∈ C, (if lowerSqStrike p a then 1 else 0) := Finset.sum_comm
      _ = ∑ p ∈ P.filter (· ∣ E), (C.filter (lowerSqStrike p)).card :=
            Finset.sum_congr rfl fun p _ => (Finset.card_filter _ _).symm
  rw [← hb_swap, Finset.card_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a ha => rowwise_four_part_overlap_split P (hC a ha)

/-- Coprime Carrier (`C_cop`) Specialization: every resonant prime `p ∣ E` vanishes (`b_res = 0`). -/
theorem coprime_carrier_four_part_split {E : ℕ} (C P : Finset ℕ)
    (hC : ∀ a ∈ C, a ≤ E / 2 ∧ Nat.Coprime a E)
    (hP : ∀ p ∈ P, 2 ≤ p) :
    (∑ a ∈ C, (mergedHitMult E P a - 1)) =
      (∑ a ∈ C, (lowerArmMult P a - 1)) +
      (∑ a ∈ C, (upperArmMult E P a - 1)) +
      (C.filter (isBothArmComposite E P)).card := by
  have hbase := exact_four_part_overlap_split C P (fun a ha => (hC a ha).1)
  have hb0 : (∑ p ∈ P.filter (· ∣ E), (C.filter (lowerSqStrike p)).card) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hpm := Finset.mem_filter.mp hp
    have hp2 : 2 ≤ p := hP p hpm.1
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro a ha ⟨_, hpa⟩
    have hg := Nat.dvd_gcd hpa hpm.2
    rw [(hC a ha).2.gcd_eq_one] at hg
    have := Nat.le_of_dvd Nat.one_pos hg
    linarith
  rw [hb0, Nat.add_zero] at hbase
  exact hbase

/-- Post-Cube-Root `V_z` Exact Parity-Split Law:
    `|V_z| = N_{1,1} + N_{PC} + N_{2,2}`, `∑ |H_p^pair| = N_{PC} + 2 N_{2,2}`,
    and `|V_z| + N_{2,2} = N_{1,1} + ∑ |H_p^pair|` (so zero-credit surplus `= N_{1,1} - N_{2,2}`). -/
theorem cubeRoughVz_parity_split_identities {E z : ℕ}
    (V_z tailPrimes : Finset ℕ)
    (hCube : E - 3 < (z + 1) ^ 3)
    (hVz : ∀ a ∈ V_z, 3 ≤ a ∧ a ≤ E / 2 ∧ a % 2 = 1 ∧
      Nat.Coprime a E ∧ IsProperZRough z a ∧ IsProperZRough z (E - a))
    (hTail_prime : ∀ p ∈ tailPrimes, Nat.Prime p ∧ z < p ∧ ¬ (p ∣ E))
    (hTail_cover : ∀ p : ℕ, Nat.Prime p → z < p → ¬ (p ∣ E) → p * p ≤ E - 3 → p ∈ tailPrimes) :
    let N11 := (V_z.filter (fun a => mergedHitMult E tailPrimes a = 0)).card
    let NPC := (V_z.filter (fun a => mergedHitMult E tailPrimes a = 1)).card
    let N22 := (V_z.filter (fun a => 2 ≤ mergedHitMult E tailPrimes a)).card
    V_z.card = N11 + NPC + N22 ∧
    (∑ p ∈ tailPrimes, (mergedHitSet E V_z p).card) = NPC + 2 * N22 ∧
    V_z.card + N22 = N11 + (∑ p ∈ tailPrimes, (mergedHitSet E V_z p).card) := by
  dsimp only
  have hle2 : ∀ a ∈ V_z, mergedHitMult E tailPrimes a ≤ 2 := by
    intro a ha
    have hsum := rowwise_merged_add_resonant (E := E) (a := a) tailPrimes (hVz a ha).2.1
    have hL1 : lowerArmMult tailPrimes a ≤ 1 := by
      unfold lowerArmMult
      refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ => ?_
      have h1 := Finset.mem_filter.mp hp₁
      have h2 := Finset.mem_filter.mp hp₂
      have ha_le : a ≤ E - 3 := by
        have h2a := Nat.le_trans (Nat.mul_le_mul_left 2 (hVz a ha).2.1) (Nat.mul_div_le E 2)
        have ha3 := (hVz a ha).1
        have hsub : a ≤ E - a := Nat.le_sub_of_add_le (by linarith)
        exact Nat.le_trans hsub (Nat.sub_le_sub_left ha3 E)
      exact subcubic_proper_zRough_unique_sq_divisor (hVz a ha).2.2.2.2.1
        (Nat.lt_of_le_of_lt ha_le hCube) (hTail_prime p₁ h1.1).1 (hTail_prime p₂ h2.1).1
        h1.2.1 h2.2.1 h1.2.2 h2.2.2
    have hU1 : upperArmMult E tailPrimes a ≤ 1 := by
      unfold upperArmMult
      refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ => ?_
      have h1 := Finset.mem_filter.mp hp₁
      have h2 := Finset.mem_filter.mp hp₂
      have hu_le : E - a ≤ E - 3 := Nat.sub_le_sub_left (hVz a ha).1 E
      exact subcubic_proper_zRough_unique_sq_divisor (hVz a ha).2.2.2.2.2
        (Nat.lt_of_le_of_lt hu_le hCube) (hTail_prime p₁ h1.1).1 (hTail_prime p₂ h2.1).1
        h1.2.1 h2.2.1 h1.2.2 h2.2.2
    linarith
  have _ := hTail_cover
  have hpart : V_z.card =
      (V_z.filter (fun a => mergedHitMult E tailPrimes a = 0)).card +
      (V_z.filter (fun a => mergedHitMult E tailPrimes a = 1)).card +
      (V_z.filter (fun a => 2 ≤ mergedHitMult E tailPrimes a)).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have h1 : V_z.card = ∑ _a ∈ V_z, (1 : ℕ) := by
      simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one]
    rw [h1]
    refine Finset.sum_congr rfl fun a ha => ?_
    have h2 := hle2 a ha
    generalize hm : mergedHitMult E tailPrimes a = m at h2
    interval_cases m <;> norm_num
  have hswap : (∑ p ∈ tailPrimes, (mergedHitSet E V_z p).card) =
      ∑ a ∈ V_z, mergedHitMult E tailPrimes a := by
    calc
      ∑ p ∈ tailPrimes, (mergedHitSet E V_z p).card
          = ∑ p ∈ tailPrimes, ∑ a ∈ V_z, (if resonantMergedHit E p a then 1 else 0) :=
              Finset.sum_congr rfl fun p _ => Finset.card_filter _ _
      _ = ∑ a ∈ V_z, ∑ p ∈ tailPrimes, (if resonantMergedHit E p a then 1 else 0) := Finset.sum_comm
      _ = ∑ a ∈ V_z, mergedHitMult E tailPrimes a :=
            Finset.sum_congr rfl fun a _ => (Finset.card_filter _ _).symm
  have hhit_split : (∑ p ∈ tailPrimes, (mergedHitSet E V_z p).card) =
      (V_z.filter (fun a => mergedHitMult E tailPrimes a = 1)).card +
      2 * (V_z.filter (fun a => 2 ≤ mergedHitMult E tailPrimes a)).card := by
    rw [hswap, Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have h2 := hle2 a ha
    generalize hm : mergedHitMult E tailPrimes a = m at h2
    interval_cases m <;> norm_num
  exact ⟨hpart, hhit_split, by linarith⟩

-- ============================================================================
-- Section 3: Closed-Form `ℕ`-Safe Bilateral WaveSet Count `C_{D_L, D_U}` (`F3–F6`, `F40`)
-- ============================================================================

/-- Canonical CRT residue `α ∈ [0, lcm(D_L, D_U))` solving `D_L ∣ α` and `D_U ∣ (E - α)`
    whenever `gcd(D_L, D_U) ∣ E` (`F40`). Computed via Bezout's `Nat.gcdA`, zero `Classical`. -/
def bilateralCRTResidue (E D_L D_U : ℕ) : ℕ :=
  let gLU := Nat.gcd D_L D_U
  let L := Nat.lcm D_L D_U
  if gLU == 0 || L == 0 then 0
  else ((((E / gLU : ℕ) : ℤ) * Nat.gcdA D_L D_U * (D_L : ℤ)) % (L : ℤ)).toNat

/-- Closed-form `ℕ`-safe Bilateral WaveSet Count `C_{D_L, D_U}(A, E, r; tMin, J)` (`F3–F6`, `F40`):
    counts `{t ∈ [tMin, tMin + J) : D_L ∣ (A * t + r) ∧ D_U ∣ (E - (A * t + r))}` in `O(1)`
    pure integer arithmetic with zero unfolding and zero `ℕ` underflow. -/
def bilateralWaveCountNat (A E D_L D_U r tMin J : ℕ) : ℕ :=
  if D_L == 0 || D_U == 0 then 0
  else
    let gLU := Nat.gcd D_L D_U
    if !(E % gLU == 0) then 0
    else
      let L := Nat.lcm D_L D_U
      let alpha := bilateralCRTResidue E D_L D_U
      let gA := Nat.gcd A L
      let offsetZ : ℤ := (r : ℤ) - (alpha : ℤ)
      if !(offsetZ % (gA : ℤ) == 0) then 0
      else
        let T_L := FlickerWaveform.PrimeFlicker_Definitions.clockPeriod A L
        let beta := FlickerWaveform.PrimeFlicker_Definitions.clockPhaseNat A L offsetZ
        waveClockHitCountNat T_L beta tMin J

private theorem bilateralCRTResidue_spec {E D_L D_U : ℕ}
    (hDL : 0 < D_L) (hDU : 0 < D_U) (hg : Nat.gcd D_L D_U ∣ E) :
    let L := Nat.lcm D_L D_U
    let alpha := bilateralCRTResidue E D_L D_U
    alpha < L ∧
    ((D_L : ℤ) ∣ (alpha : ℤ)) ∧
    ((D_U : ℤ) ∣ (E : ℤ) - (alpha : ℤ)) := by
  dsimp only
  set gLU := Nat.gcd D_L D_U
  set L := Nat.lcm D_L D_U
  have hg_pos : 0 < gLU := Nat.gcd_pos_of_pos_left D_U hDL
  have hL_pos : 0 < L := Nat.lcm_pos hDL hDU
  have hne : (gLU == 0 || L == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨Nat.ne_of_gt hg_pos, Nat.ne_of_gt hL_pos⟩
  have hL_Zpos : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hL_pos
  set raw : ℤ := ((E / gLU : ℕ) : ℤ) * Nat.gcdA D_L D_U * (D_L : ℤ)
  have hmod_nn : 0 ≤ raw % (L : ℤ) := Int.emod_nonneg raw (ne_of_gt hL_Zpos)
  have hmod_lt : raw % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos raw hL_Zpos
  have halpha_def : bilateralCRTResidue E D_L D_U = (raw % (L : ℤ)).toNat := by
    unfold bilateralCRTResidue
    change (if gLU == 0 || L == 0 then 0 else (raw % (L : ℤ)).toNat) = _
    rw [hne]; rfl
  have halpha_Z : (bilateralCRTResidue E D_L D_U : ℤ) = raw % (L : ℤ) := by
    rw [halpha_def]; exact Int.toNat_of_nonneg hmod_nn
  have halpha_lt : bilateralCRTResidue E D_L D_U < L := by
    have : (bilateralCRTResidue E D_L D_U : ℤ) < (L : ℤ) := halpha_Z ▸ hmod_lt
    exact Int.ofNat_lt.mp this
  have hDL_L : (D_L : ℤ) ∣ (L : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left D_L D_U)
  have hDU_L : (D_U : ℤ) ∣ (L : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right D_L D_U)
  have hdiv_mod : raw = (L : ℤ) * (raw / (L : ℤ)) + raw % (L : ℤ) := (Int.mul_ediv_add_emod raw (L : ℤ)).symm
  have hDL_raw : (D_L : ℤ) ∣ raw :=
    ⟨((E / gLU : ℕ) : ℤ) * Nat.gcdA D_L D_U, by dsimp [raw]; ring⟩
  have hDL_alpha : (D_L : ℤ) ∣ (bilateralCRTResidue E D_L D_U : ℤ) := by
    rw [halpha_Z]
    have heq : raw % (L : ℤ) = raw - (L : ℤ) * (raw / (L : ℤ)) := by linarith
    rw [heq]
    exact Int.dvd_sub hDL_raw (dvd_mul_of_dvd_left hDL_L _)
  have hbez : (gLU : ℤ) = (D_L : ℤ) * Nat.gcdA D_L D_U + (D_U : ℤ) * Nat.gcdB D_L D_U :=
    Nat.gcd_eq_gcd_ab D_L D_U
  have hE_eq : (E : ℤ) = ((E / gLU : ℕ) : ℤ) * (gLU : ℤ) := by
    have hn : E / gLU * gLU = E := Nat.div_mul_cancel hg
    exact_mod_cast hn.symm
  have hDU_E_raw : (D_U : ℤ) ∣ (E : ℤ) - raw := by
    refine ⟨((E / gLU : ℕ) : ℤ) * Nat.gcdB D_L D_U, ?_⟩
    rw [hE_eq, hbez]; dsimp [raw]; ring
  have hDU_alpha : (D_U : ℤ) ∣ (E : ℤ) - (bilateralCRTResidue E D_L D_U : ℤ) := by
    rw [halpha_Z]
    have heq : (E : ℤ) - raw % (L : ℤ) = ((E : ℤ) - raw) + (L : ℤ) * (raw / (L : ℤ)) := by linarith
    rw [heq]
    exact dvd_add hDU_E_raw (dvd_mul_of_dvd_left hDU_L _)
  exact ⟨halpha_lt, hDL_alpha, hDU_alpha⟩

/-- Exact Soundness of `bilateralWaveCountNat` (`C_{D_L, D_U}`):
    proves exact equality with the `Finset` cardinality of simultaneous bilateral hits
    `{t ∈ [tMin, tMin + J) : D_L ∣ (A * t + r) ∧ D_U ∣ (E - (A * t + r))}` for all positive
    `D_L, D_U` (both incorporated and external primes, zero unfolding, zero underflow). -/
theorem bilateralWaveCountNat_eq_card_filter {A E D_L D_U r tMin J : ℕ}
    (hDL : 0 < D_L) (hDU : 0 < D_U)
    (hfit : ∀ t ∈ Finset.Ico tMin (tMin + J), A * t + r ≤ E) :
    bilateralWaveCountNat A E D_L D_U r tMin J =
      ((Finset.Ico tMin (tMin + J)).filter
        (fun t => D_L ∣ (A * t + r) ∧ D_U ∣ (E - (A * t + r)))).card := by
  have hne0 : (D_L == 0 || D_U == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨Nat.ne_of_gt hDL, Nat.ne_of_gt hDU⟩
  unfold bilateralWaveCountNat
  rw [hne0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  set gLU := Nat.gcd D_L D_U
  by_cases hgE : gLU ∣ E
  · have hmod0 : (E % gLU == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hgE)
    simp only [hmod0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set L := Nat.lcm D_L D_U
    set alpha := bilateralCRTResidue E D_L D_U
    set gA := Nat.gcd A L
    set offsetZ : ℤ := (r : ℤ) - (alpha : ℤ)
    have hL_pos : 0 < L := Nat.lcm_pos hDL hDU
    obtain ⟨_, hDL_a, hDU_a⟩ := bilateralCRTResidue_spec hDL hDU hgE
    have hiff_L : ∀ t ∈ Finset.Ico tMin (tMin + J),
        (D_L ∣ (A * t + r) ∧ D_U ∣ (E - (A * t + r))) ↔
          (L : ℤ) ∣ (A : ℤ) * (t : ℤ) + offsetZ := by
      intro t ht
      have hle := hfit t ht
      have hcast_u : ((E - (A * t + r) : ℕ) : ℤ) = (E : ℤ) - ((A : ℤ) * (t : ℤ) + (r : ℤ)) := by
        rw [Int.ofNat_sub hle]; push_cast; ring
      constructor
      · intro ⟨h1, h2⟩
        have h1Z : (D_L : ℤ) ∣ (A : ℤ) * (t : ℤ) + (r : ℤ) := by
          exact_mod_cast h1
        have h2Z : (D_U : ℤ) ∣ (E : ℤ) - ((A : ℤ) * (t : ℤ) + (r : ℤ)) := by
          rw [← hcast_u]; exact_mod_cast h2
        have hDL_d : (D_L : ℤ) ∣ (A : ℤ) * (t : ℤ) + offsetZ := by
          have heq : (A : ℤ) * (t : ℤ) + offsetZ = ((A : ℤ) * (t : ℤ) + (r : ℤ)) - (alpha : ℤ) := by
            dsimp [offsetZ]; ring
          rw [heq]; exact Int.dvd_sub h1Z hDL_a
        have hDU_d : (D_U : ℤ) ∣ (A : ℤ) * (t : ℤ) + offsetZ := by
          have heq : (A : ℤ) * (t : ℤ) + offsetZ =
              ((E : ℤ) - (alpha : ℤ)) - ((E : ℤ) - ((A : ℤ) * (t : ℤ) + (r : ℤ))) := by
            dsimp [offsetZ]; ring
          rw [heq]; exact Int.dvd_sub hDU_a h2Z
        have hlcm_nat : L ∣ ((A : ℤ) * (t : ℤ) + offsetZ).natAbs :=
          Nat.lcm_dvd (Int.natCast_dvd.mp hDL_d) (Int.natCast_dvd.mp hDU_d)
        exact Int.natCast_dvd.mpr hlcm_nat
      · intro hLd
        have hDL_d : (D_L : ℤ) ∣ (A : ℤ) * (t : ℤ) + offsetZ :=
          dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left D_L D_U)) hLd
        have hDU_d : (D_U : ℤ) ∣ (A : ℤ) * (t : ℤ) + offsetZ :=
          dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right D_L D_U)) hLd
        have h1Z : (D_L : ℤ) ∣ (A : ℤ) * (t : ℤ) + (r : ℤ) := by
          have heq : (A : ℤ) * (t : ℤ) + (r : ℤ) = ((A : ℤ) * (t : ℤ) + offsetZ) + (alpha : ℤ) := by
            dsimp [offsetZ]; ring
          rw [heq]; exact dvd_add hDL_d hDL_a
        have h2Z : (D_U : ℤ) ∣ (E : ℤ) - ((A : ℤ) * (t : ℤ) + (r : ℤ)) := by
          have heq : (E : ℤ) - ((A : ℤ) * (t : ℤ) + (r : ℤ)) =
              ((E : ℤ) - (alpha : ℤ)) - ((A : ℤ) * (t : ℤ) + offsetZ) := by
            dsimp [offsetZ]; ring
          rw [heq]; exact Int.dvd_sub hDU_a hDU_d
        exact ⟨by exact_mod_cast h1Z, by rw [← hcast_u] at h2Z; exact_mod_cast h2Z⟩
    by_cases hgA : (gA : ℤ) ∣ offsetZ
    · have hmodA : (offsetZ % (gA : ℤ) == 0) = true := beq_iff_eq.mpr (Int.emod_eq_zero_of_dvd hgA)
      simp only [hmodA, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      set T_L := FlickerWaveform.PrimeFlicker_Definitions.clockPeriod A L
      set beta := FlickerWaveform.PrimeFlicker_Definitions.clockPhaseNat A L offsetZ
      have hT_pos : 0 < T_L := by
        unfold T_L FlickerWaveform.PrimeFlicker_Definitions.clockPeriod
        exact Nat.div_pos (Nat.le_of_dvd hL_pos (Nat.gcd_dvd_right A L)) (Nat.gcd_pos_of_pos_right A hL_pos)
      have hb_lt : beta < T_L :=
        FlickerWaveform.PrimeFlicker_Definitions.clockPhaseNat_lt_period (A := A) (m := L) offsetZ hL_pos
      have hb_int : (beta : ℤ) = FlickerWaveform.PrimeFlicker_Definitions.clockPhaseInt A L offsetZ :=
        Int.toNat_of_nonneg
          (FlickerWaveform.PrimeFlicker_Definitions.clockPhaseInt_bounds (A := A) (m := L) offsetZ hL_pos).1
      rw [waveClockHitCountNat_eq_card_filter hT_pos hb_lt tMin J]
      congr 1
      refine Finset.filter_congr fun t ht => ?_
      rw [hiff_L t ht,
        FlickerWaveform.PrimeFlicker_Definitions.dvd_wave_iff_clock (A := A) (m := L) (t : ℤ) offsetZ hL_pos]
      change t % T_L = beta ↔ (gA : ℤ) ∣ offsetZ ∧ (t : ℤ) ≡ FlickerWaveform.PrimeFlicker_Definitions.clockPhaseInt A L offsetZ [ZMOD (T_L : ℤ)]
      rw [← hb_int]
      constructor
      · intro htm
        refine ⟨hgA, ?_⟩
        change (t : ℤ) % (T_L : ℤ) = (beta : ℤ) % (T_L : ℤ)
        rw [← Int.natCast_emod, ← Int.natCast_emod, htm, Nat.mod_eq_of_lt hb_lt]
      · intro ⟨_, hmod⟩
        change (t : ℤ) % (T_L : ℤ) = (beta : ℤ) % (T_L : ℤ) at hmod
        rw [← Int.natCast_emod, ← Int.natCast_emod] at hmod
        have hnat := Int.ofNat.inj hmod
        rwa [Nat.mod_eq_of_lt hb_lt] at hnat
    · have hmodA : (offsetZ % (gA : ℤ) == 0) = false :=
        beq_false_of_ne (fun h => hgA (Int.dvd_of_emod_eq_zero h))
      simp only [hmodA, Bool.not_false, ↓reduceIte]
      symm
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro t ht hpair
      have hLd := (hiff_L t ht).mp hpair
      have hclk := (FlickerWaveform.PrimeFlicker_Definitions.dvd_wave_iff_clock (A := A) (m := L) (t : ℤ) offsetZ hL_pos).mp hLd
      exact hgA hclk.1
  · have hmod0 : (E % gLU == 0) = false :=
      beq_false_of_ne (fun h => hgE (Nat.dvd_of_mod_eq_zero h))
    simp only [hmod0, Bool.not_false, ↓reduceIte]
    symm
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro t ht ⟨h1, h2⟩
    apply hgE
    have hsum := dvd_add (dvd_trans (Nat.gcd_dvd_left D_L D_U) h1) (dvd_trans (Nat.gcd_dvd_right D_L D_U) h2)
    rwa [Nat.add_sub_of_le (hfit t ht)] at hsum

/-- Complete-period exact count: `waveClockHitCountNat T β tMin (k * T) = k`. -/
theorem waveClockHitCountNat_mul_period {T beta : ℕ} (hT : 0 < T) (hb : beta < T) (tMin k : ℕ) :
    waveClockHitCountNat T beta tMin (k * T) = k := by
  have hTne : (T == 0) = false := beq_false_of_ne (Nat.ne_of_gt hT)
  unfold waveClockHitCountNat
  rw [hTne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h1 : beta + 1 ≤ tMin + T := by linarith
  have h2 : 1 ≤ tMin + T := by linarith
  have h3 : beta ≤ tMin + T - 1 := Nat.le_sub_of_add_le h1
  have hrew : tMin + k * T + T - 1 - beta = (tMin + T - 1 - beta) + k * T := by
    have ha : tMin + k * T + T - 1 = (tMin + T - 1) + k * T := by
      have hstep : tMin + k * T + T = (tMin + T) + k * T := by ring
      rw [hstep, Nat.sub_add_comm h2]
    rw [ha, Nat.sub_add_comm h3]
  rw [hrew, Nat.add_mul_div_right _ _ hT, Nat.add_sub_cancel_left]

-- ============================================================================
-- Section 4: Mirrored Orthogonal Depth-Band Gram Law (`F7–F13`)
-- ============================================================================

/-- Exact integer depth-band orthogonal wave `H_{p,e}(n) = p D_{p,e}(n) - D_{p,e-1}(n)` (`F7`). -/
def depthBandH (p e n : ℕ) : ℤ :=
  if e = 0 then 0
  else if p ^ e ∣ n then (p : ℤ) - 1
  else if p ^ (e - 1) ∣ n then -1
  else 0

theorem depthBandH_eq_diff {p e n : ℕ} (he : 1 ≤ e) :
    depthBandH p e n =
      (p : ℤ) * (if p ^ e ∣ n then 1 else 0) - (if p ^ (e - 1) ∣ n then 1 else 0) := by
  have he0 : e ≠ 0 := Nat.ne_of_gt he
  unfold depthBandH
  simp only [he0, ↓reduceIte]
  by_cases hpe : p ^ e ∣ n
  · have hpe1 : p ^ (e - 1) ∣ n := dvd_trans (pow_dvd_pow p (Nat.sub_le e 1)) hpe
    simp only [hpe, hpe1, ↓reduceIte, mul_one]
  · by_cases hpe1 : p ^ (e - 1) ∣ n
    · simp only [hpe, hpe1, ↓reduceIte, mul_zero, zero_sub]
    · simp only [hpe, hpe1, ↓reduceIte, mul_zero, sub_self]

/-- Exact Mirrored Depth-Band Gram Identity (`F7–F13`) on ANY finite clipped wave window
    `t ∈ [tMin, tMin + J)`: expresses the exact Gram inner product directly in terms of
    four `O(1)` closed-form `bilateralWaveCountNat` evaluations. -/
theorem mirrored_depthBand_gram_bilinear_identity {A E p e q f r tMin J : ℕ}
    (hp : 0 < p) (hq : 0 < q) (he : 1 ≤ e) (hf : 1 ≤ f)
    (hfit : ∀ t ∈ Finset.Ico tMin (tMin + J), A * t + r ≤ E) :
    (∑ t ∈ Finset.Ico tMin (tMin + J),
        depthBandH p e (A * t + r) * depthBandH q f (E - (A * t + r))) =
      (p : ℤ) * (q : ℤ) * (bilateralWaveCountNat A E (p ^ e) (q ^ f) r tMin J : ℤ) -
      (p : ℤ) * (bilateralWaveCountNat A E (p ^ e) (q ^ (f - 1)) r tMin J : ℤ) -
      (q : ℤ) * (bilateralWaveCountNat A E (p ^ (e - 1)) (q ^ f) r tMin J : ℤ) +
      (bilateralWaveCountNat A E (p ^ (e - 1)) (q ^ (f - 1)) r tMin J : ℤ) := by
  have hC : ∀ a b : ℕ, 0 < a → 0 < b →
      (bilateralWaveCountNat A E a b r tMin J : ℤ) =
        ∑ t ∈ Finset.Ico tMin (tMin + J),
          (if a ∣ (A * t + r) then (1 : ℤ) else 0) *
          (if b ∣ (E - (A * t + r)) then (1 : ℤ) else 0) := by
    intro a b ha hb
    rw [bilateralWaveCountNat_eq_card_filter ha hb hfit, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h1 : a ∣ (A * t + r) <;> by_cases h2 : b ∣ (E - (A * t + r)) <;> simp [h1, h2]
  rw [hC (p ^ e) (q ^ f) (Nat.pow_pos hp) (Nat.pow_pos hq),
    hC (p ^ e) (q ^ (f - 1)) (Nat.pow_pos hp) (Nat.pow_pos hq),
    hC (p ^ (e - 1)) (q ^ f) (Nat.pow_pos hp) (Nat.pow_pos hq),
    hC (p ^ (e - 1)) (q ^ (f - 1)) (Nat.pow_pos hp) (Nat.pow_pos hq)]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [depthBandH_eq_diff he, depthBandH_eq_diff hf]
  ring

private theorem bilateral_coprime_complete_period {A E D_L D_U r tMin k : ℕ}
    (hDL : 0 < D_L) (hDU : 0 < D_U) (hcop_LU : Nat.Coprime D_L D_U)
    (hcop_A : Nat.Coprime A (D_L * D_U)) :
    bilateralWaveCountNat A E D_L D_U r tMin (k * (D_L * D_U)) = k := by
  have hne0 : (D_L == 0 || D_U == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨Nat.ne_of_gt hDL, Nat.ne_of_gt hDU⟩
  have hg1 : Nat.gcd D_L D_U = 1 := hcop_LU
  have hL_eq : Nat.lcm D_L D_U = D_L * D_U := hcop_LU.lcm_eq_mul
  have hL_pos : 0 < D_L * D_U := Nat.mul_pos hDL hDU
  have hmod1 : (E % 1 == 0) = true := beq_iff_eq.mpr (Nat.mod_one E)
  have hgA1 : Nat.gcd A (D_L * D_U) = 1 := hcop_A
  have hT_eq : FlickerWaveform.PrimeFlicker_Definitions.clockPeriod A (D_L * D_U) = D_L * D_U := by
    unfold FlickerWaveform.PrimeFlicker_Definitions.clockPeriod; rw [hgA1, Nat.div_one]
  unfold bilateralWaveCountNat
  rw [hne0]
  simp only [Bool.false_eq_true, ↓reduceIte, hg1, hmod1, Bool.not_true, hL_eq, hgA1]
  have hmodZ1 : (((r : ℤ) - (bilateralCRTResidue E D_L D_U : ℤ)) % (1 : ℤ) == 0) = true :=
    beq_iff_eq.mpr (Int.emod_one _)
  simp only [Nat.cast_one, hmodZ1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hT_eq]
  have hb_lt : FlickerWaveform.PrimeFlicker_Definitions.clockPhaseNat A (D_L * D_U)
      ((r : ℤ) - (bilateralCRTResidue E D_L D_U : ℤ)) < D_L * D_U := by
    have h := FlickerWaveform.PrimeFlicker_Definitions.clockPhaseNat_lt_period
      (A := A) (m := D_L * D_U) ((r : ℤ) - (bilateralCRTResidue E D_L D_U : ℤ)) hL_pos
    rwa [hT_eq] at h
  exact waveClockHitCountNat_mul_period hL_pos hb_lt tMin k

private theorem bilateral_same_prime_complete_period {A E p r tMin : ℕ}
    (hp : Nat.Prime p) (hcop_A : Nat.Coprime A p) :
    bilateralWaveCountNat A E p p r tMin p = if p ∣ E then 1 else 0 := by
  have hne0 : (p == 0 || p == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨Nat.ne_of_gt hp.pos, Nat.ne_of_gt hp.pos⟩
  have hg : Nat.gcd p p = p := Nat.gcd_self p
  have hL : Nat.lcm p p = p := Nat.lcm_self p
  have hgA1 : Nat.gcd A p = 1 := hcop_A
  have hT_eq : FlickerWaveform.PrimeFlicker_Definitions.clockPeriod A p = p := by
    unfold FlickerWaveform.PrimeFlicker_Definitions.clockPeriod; rw [hgA1, Nat.div_one]
  unfold bilateralWaveCountNat
  rw [hne0]
  simp only [Bool.false_eq_true, ↓reduceIte, hg]
  by_cases hpE : p ∣ E
  · have hm0 : (E % p == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hpE)
    have hmodZ1 : (((r : ℤ) - (bilateralCRTResidue E p p : ℤ)) % (1 : ℤ) == 0) = true :=
      beq_iff_eq.mpr (Int.emod_one _)
    simp only [hm0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hL, hgA1,
      Nat.cast_one, hmodZ1, hT_eq, hpE]
    have hb_lt : FlickerWaveform.PrimeFlicker_Definitions.clockPhaseNat A p
        ((r : ℤ) - (bilateralCRTResidue E p p : ℤ)) < p := by
      have h := FlickerWaveform.PrimeFlicker_Definitions.clockPhaseNat_lt_period
        (A := A) (m := p) ((r : ℤ) - (bilateralCRTResidue E p p : ℤ)) hp.pos
      rwa [hT_eq] at h
    simpa only [Nat.one_mul] using waveClockHitCountNat_mul_period hp.pos hb_lt tMin 1
  · have hm0 : (E % p == 0) = false := beq_false_of_ne (fun h => hpE (Nat.dvd_of_mod_eq_zero h))
    simp only [hm0, Bool.not_false, ↓reduceIte, hpE]

/-- Exact Complete-Period Mirrored Gram Orthogonality (`F7–F13`, depth `e = f = 1`):
    1. Distinct primes `p ≠ q` (`p, q ∤ A`) over a `p * q`-period: exact cancellation `= 0`.
    2. Same prime `p` (`p ∤ A`) over a `p`-period: `+p(p - 1)` if `p ∣ E`, else `-p`. -/
theorem mirrored_gram_complete_period_orthogonality {A E p q r tMin : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hcop_p : Nat.Coprime A p) (hcop_q : Nat.Coprime A q) :
    (p ≠ q →
      (∀ t ∈ Finset.Ico tMin (tMin + p * q), A * t + r ≤ E) →
      (∑ t ∈ Finset.Ico tMin (tMin + p * q),
          depthBandH p 1 (A * t + r) * depthBandH q 1 (E - (A * t + r))) = 0) ∧
    ((∀ t ∈ Finset.Ico tMin (tMin + p), A * t + r ≤ E) →
      (∑ t ∈ Finset.Ico tMin (tMin + p),
          depthBandH p 1 (A * t + r) * depthBandH p 1 (E - (A * t + r))) =
        if p ∣ E then (p : ℤ) * ((p : ℤ) - 1) else -(p : ℤ)) := by
  refine ⟨fun hne hfit => ?_, fun hfit => ?_⟩
  · have hgram := mirrored_depthBand_gram_bilinear_identity (A := A) (E := E) (p := p) (e := 1)
      (q := q) (f := 1) (r := r) (tMin := tMin) (J := p * q) hp.pos hq.pos le_rfl le_rfl hfit
    simp only [pow_one, Nat.sub_self, pow_zero] at hgram
    have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
    have hCpq : bilateralWaveCountNat A E p q r tMin (p * q) = 1 := by
      have hc := bilateral_coprime_complete_period (A := A) (E := E) (r := r) (tMin := tMin) (k := 1)
        hp.pos hq.pos hcop_pq (hcop_p.mul_right hcop_q)
      rwa [Nat.one_mul] at hc
    have hCp1 : bilateralWaveCountNat A E p 1 r tMin (p * q) = q := by
      have hc := bilateral_coprime_complete_period (A := A) (E := E) (r := r) (tMin := tMin) (k := q)
        hp.pos Nat.one_pos (Nat.coprime_one_right p) (by rw [Nat.mul_one]; exact hcop_p)
      rw [Nat.mul_one, Nat.mul_comm] at hc; exact hc
    have hC1q : bilateralWaveCountNat A E 1 q r tMin (p * q) = p := by
      have hc := bilateral_coprime_complete_period (A := A) (E := E) (r := r) (tMin := tMin) (k := p)
        Nat.one_pos hq.pos (Nat.coprime_one_left q) (by rw [Nat.one_mul]; exact hcop_q)
      rw [Nat.one_mul] at hc; exact hc
    have hC11 : bilateralWaveCountNat A E 1 1 r tMin (p * q) = p * q := by
      have hc := bilateral_coprime_complete_period (A := A) (E := E) (r := r) (tMin := tMin) (k := p * q)
        Nat.one_pos Nat.one_pos (Nat.coprime_one_right 1) (by rw [Nat.mul_one]; exact Nat.coprime_one_right A)
      rw [Nat.mul_one] at hc; exact hc
    rw [hgram, hCpq, hCp1, hC1q, hC11]
    push_cast; ring
  · have hgram := mirrored_depthBand_gram_bilinear_identity (A := A) (E := E) (p := p) (e := 1)
      (q := p) (f := 1) (r := r) (tMin := tMin) (J := p) hp.pos hp.pos le_rfl le_rfl hfit
    simp only [pow_one, Nat.sub_self, pow_zero] at hgram
    have hCpp := bilateral_same_prime_complete_period (A := A) (E := E) (r := r) (tMin := tMin) hp hcop_p
    have hCp1 : bilateralWaveCountNat A E p 1 r tMin p = 1 := by
      have hc := bilateral_coprime_complete_period (A := A) (E := E) (r := r) (tMin := tMin) (k := 1)
        hp.pos Nat.one_pos (Nat.coprime_one_right p) (by rw [Nat.mul_one]; exact hcop_p)
      rw [Nat.mul_one, Nat.one_mul] at hc; exact hc
    have hC1p : bilateralWaveCountNat A E 1 p r tMin p = 1 := by
      have hc := bilateral_coprime_complete_period (A := A) (E := E) (r := r) (tMin := tMin) (k := 1)
        Nat.one_pos hp.pos (Nat.coprime_one_left p) (by rw [Nat.one_mul]; exact hcop_p)
      rw [Nat.one_mul, Nat.one_mul] at hc; exact hc
    have hC11 : bilateralWaveCountNat A E 1 1 r tMin p = p := by
      have hc := bilateral_coprime_complete_period (A := A) (E := E) (r := r) (tMin := tMin) (k := p)
        Nat.one_pos Nat.one_pos (Nat.coprime_one_right 1) (by rw [Nat.mul_one]; exact Nat.coprime_one_right A)
      rw [Nat.mul_one] at hc; exact hc
    rw [hgram, hCpp, hCp1, hC1p, hC11]
    by_cases hpE : p ∣ E
    · simp only [hpE, ↓reduceIte, Nat.cast_one]; ring
    · simp only [hpE, ↓reduceIte, Nat.cast_zero, Nat.cast_one]; ring

/-- Exact Integer Ramanujan Sum `c_p(E) = (p - 1)[p ∣ E] - [p ∤ E]`. -/
def ramanujanSumInt (p E : ℕ) : ℤ :=
  if p ∣ E then (p : ℤ) - 1 else -1

/-- Exact Complete-Period Local Goldbach Survival Count (`F7–F13` Hardy–Littlewood Local Factor):
    `p * #{t ∈ [tMin, tMin + p) : p ∤ (At+r) ∧ p ∤ (E - (At+r))} = (p - 1)^2 + c_p(E)`
    and `#{...} = p - (if p ∣ E then 1 else 2)`. -/
theorem mirrored_ramanujan_and_local_survival {A E p r tMin : ℕ}
    (hp : Nat.Prime p) (hcop_p : Nat.Coprime A p)
    (hfit : ∀ t ∈ Finset.Ico tMin (tMin + p), A * t + r ≤ E) :
    let surv := ((Finset.Ico tMin (tMin + p)).filter
      (fun t => ¬ (p ∣ (A * t + r)) ∧ ¬ (p ∣ (E - (A * t + r))))).card
    surv = p - (if p ∣ E then 1 else 2) ∧
    (p : ℤ) * (surv : ℤ) = ((p : ℤ) - 1) ^ 2 + ramanujanSumInt p E := by
  dsimp only
  set S := Finset.Ico tMin (tMin + p)
  set FL := S.filter (fun t => p ∣ (A * t + r))
  set FU := S.filter (fun t => p ∣ (E - (A * t + r)))
  have hcardS : S.card = p := by simp [S]
  have hFL : FL.card = 1 := by
    have h1 := bilateralWaveCountNat_eq_card_filter (A := A) (E := E) (D_L := p) (D_U := 1)
      (r := r) (tMin := tMin) (J := p) hp.pos Nat.one_pos hfit
    have h2 : bilateralWaveCountNat A E p 1 r tMin p = 1 := by
      have hc := bilateral_coprime_complete_period (A := A) (E := E) (r := r) (tMin := tMin) (k := 1)
        hp.pos Nat.one_pos (Nat.coprime_one_right p) (by rw [Nat.mul_one]; exact hcop_p)
      rw [Nat.mul_one, Nat.one_mul] at hc; exact hc
    rw [h2] at h1
    have heq : FL = S.filter (fun t => p ∣ (A * t + r) ∧ 1 ∣ (E - (A * t + r))) := by
      ext t; simp [FL]
    rw [heq]; exact h1.symm
  have hFU : FU.card = 1 := by
    have h1 := bilateralWaveCountNat_eq_card_filter (A := A) (E := E) (D_L := 1) (D_U := p)
      (r := r) (tMin := tMin) (J := p) Nat.one_pos hp.pos hfit
    have h2 : bilateralWaveCountNat A E 1 p r tMin p = 1 := by
      have hc := bilateral_coprime_complete_period (A := A) (E := E) (r := r) (tMin := tMin) (k := 1)
        Nat.one_pos hp.pos (Nat.coprime_one_left p) (by rw [Nat.one_mul]; exact hcop_p)
      rw [Nat.one_mul, Nat.one_mul] at hc; exact hc
    rw [h2] at h1
    have heq : FU = S.filter (fun t => 1 ∣ (A * t + r) ∧ p ∣ (E - (A * t + r))) := by
      ext t; simp [FU]
    rw [heq]; exact h1.symm
  have hFI : (FL ∩ FU).card = if p ∣ E then 1 else 0 := by
    have h1 := bilateralWaveCountNat_eq_card_filter (A := A) (E := E) (D_L := p) (D_U := p)
      (r := r) (tMin := tMin) (J := p) hp.pos hp.pos hfit
    have h2 := bilateral_same_prime_complete_period (A := A) (E := E) (r := r) (tMin := tMin) hp hcop_p
    rw [h2] at h1
    have heq : FL ∩ FU = S.filter (fun t => p ∣ (A * t + r) ∧ p ∣ (E - (A * t + r))) := by
      ext t; simp only [FL, FU, Finset.mem_inter, Finset.mem_filter]; tauto
    rw [heq]; exact h1.symm
  have hcomp : S.filter (fun t => ¬ (p ∣ (A * t + r)) ∧ ¬ (p ∣ (E - (A * t + r)))) =
      S \ (FL ∪ FU) := by
    ext t; simp only [FL, FU, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]; tauto
  have hsub : FL ∪ FU ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsd := Finset.card_sdiff_add_card_eq_card hsub
  have hun := Finset.card_union_add_card_inter FL FU
  have hp2 : 2 ≤ p := hp.two_le
  have hsurv : (S \ (FL ∪ FU)).card = p - (if p ∣ E then 1 else 2) := by
    by_cases hpE : p ∣ E
    · simp only [hpE, ↓reduceIte] at hFI ⊢
      have hu1 : (FL ∪ FU).card = 1 := by linarith
      have : (S \ (FL ∪ FU)).card + 1 = p := by linarith
      exact Nat.eq_sub_of_add_eq this
    · simp only [hpE, ↓reduceIte] at hFI ⊢
      have hu2 : (FL ∪ FU).card = 2 := by linarith
      have : (S \ (FL ∪ FU)).card + 2 = p := by linarith
      exact Nat.eq_sub_of_add_eq this
  rw [hcomp, hsurv]
  refine ⟨rfl, ?_⟩
  unfold ramanujanSumInt
  by_cases hpE : p ∣ E
  · simp only [hpE, ↓reduceIte]
    have h1 : 1 ≤ p := hp.pos
    rw [Int.ofNat_sub h1]; push_cast; ring
  · simp only [hpE, ↓reduceIte]
    rw [Int.ofNat_sub hp2]; push_cast; ring

end

#print axioms mod12_E00_R5R7_zero_pure_squares
#print axioms mod12_E06_R7R11_zero_pure_squares
#print axioms mod12_E08_R7_zero_pure_squares
#print axioms resonant_absorption_laws
#print axioms exact_four_part_overlap_split
#print axioms coprime_carrier_four_part_split
#print axioms cubeRoughVz_parity_split_identities
#print axioms bilateralWaveCountNat_eq_card_filter
#print axioms mirrored_depthBand_gram_bilinear_identity
#print axioms mirrored_gram_complete_period_orthogonality
#print axioms mirrored_ramanujan_and_local_survival

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12BilateralWaveAndGram
