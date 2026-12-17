import Goldbach.Research.LegendreFirstOwner.AnnulusSpeciesAnnihilatorAndScreenedLagBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open ExactFlickerTheorem.Research.LemniscateOuroboros
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.Klein4PrimeSubfamilyQuadraticImmunity

variable {N b m W L step u₀ Δ : ℕ}

/-!
# Dynamic Growing-Wheel Twin-Admissible Lag Bounds, Screened-Subset Soundness Guardrail (`v3.70-GUARD-LEG-01`), & Thin-Annulus Headroom Bridge (`v3.70.0`)

Pure discrete `ℕ` / `ℤ` / `Finset` (`0` `ℝ`/`ℂ` imports, `0` forbidden tokens, `0` `Classical.` syntax).

Promotes the verified Phase-1 Legendre winners from `Comprehensive4BurnerLab_v370/probe1`:
  1. **Exact Clipped-Wave Periodic Survival Bound (`periodic_filter_card_le_div_mul_add_min`):**
     For ANY modulus `W ≥ 1` and ANY `W`-periodic predicate `P : ℕ → Prop` with per-wave residue
     count `surv = ((range W).filter P).card`, proves unconditionally for EVERY `span : ℕ`:
       `((range span).filter P).card ≤ (span / W) * surv + min (span % W) surv`
     (certifying BOTH single-slot growing-wheel screening `m_w` AND per-lag twin-admissible
     screening `lagHitCount` in one unified `#010/#013` clipped-wave identity!).
  2. **Exact Per-Prime Twin-Admissible Residue Count (`twinAdmissibleModPrime_card`):**
     For ANY prime `q` not dividing `step`, proves that inside `range q` the number of slots `r < q`
     with `¬ q ∣ (u₀ + r * step)` and `¬ q ∣ (u₀ + (r + Δ) * step)` equals:
       `if q ∣ Δ then q - 1 else q - 2`.
  3. **Growing-Wheel Monotonicity, Triple Sound `openBandEnergy` Bound, & `v3.70-GUARD-LEG-01`:**
     - `wheelSlots_subset_of_dvd`: `W₁ ∣ W₂ → wheelSlots u₀ step W₂ m ⊆ wheelSlots u₀ step W₁ m`,
       giving monotone tightening `screenedOpenPairs2x L (wheelSlots ... W₂ m) ≤ screenedOpenPairs2x L (wheelSlots ... W₁ m)`.
     - `screenedOpenPairs2x_triple_sound_bound`: proves `screenedOpenPairs2x L S` is simultaneously
       bounded by `yTrimOpenPairs2x L m`, `S.card * (S.card - 1)`, and `2 * ∑ Δ ∈ Icc (L+1) (m-1), ub Δ`
       whenever `lagHitCount S Δ ≤ ub Δ`.
     - `guard_leg01_screened_ytrim_unsound`: formal Lean witness proving that naively applying
       `(S.card - 5) * (S.card - 4)` AFTER wheel screening is FALSE (`S = {0, 5, 10, 15, 20, 25}`
       gives `screenedOpenPairs2x 4 S = 30 > 2 = (6 - 5) * (6 - 4)`!).
  4. **Thin-Annulus Headroom Receiver (`legendre_prime_of_annulus_headroom`):**
     Links the empirical `C₁ / M ≈ 1.407` headroom inequality `C₁ + Q_pow < 2 * M` directly to
     `0 < ((shellSet N).filter Nat.Prime).card` via `legendre_prime_of_annulusLin_pos`.
-/

-- ============================================================================
-- Section 1: Exact Clipped-Wave Periodic Survival Bound (`#010/#013`)
-- ============================================================================

/-- Exact `#010/#013` periodic wave shift: translating a `[a, a + W)` block by `a` preserves
the filter cardinality of any `W`-periodic predicate `P`. -/
theorem periodic_Ico_card_eq_range (P : ℕ → Prop) [DecidablePred P]
    {W : ℕ} (hper : ∀ i, P (i + W) ↔ P i) (q : ℕ) :
    ((Finset.Ico (q * W) ((q + 1) * W)).filter P).card = ((Finset.range W).filter P).card := by
  have hper_mul : ∀ k i, P (i + k * W) ↔ P i := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [show i + (k + 1) * W = (i + k * W) + W by ring, hper, ih]
  refine Finset.card_nbij (fun x => x - q * W) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hIco, hPx⟩ := mem_filter.mp (mem_coe.mp hx)
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hIco
    have hlt : x - q * W < W := by
      have hsub : x - q * W + q * W = x := Nat.sub_add_cancel hlo
      have hmul : (q + 1) * W = W + q * W := by ring
      linarith
    have hPsub : P (x - q * W) := by
      have hadd : (x - q * W) + q * W = x := Nat.sub_add_cancel hlo
      exact (hper_mul q (x - q * W)).mp (hadd.symm ▸ hPx)
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr hlt, hPsub⟩)
  · intro x hx y hy hxy
    have hxlo := (mem_Ico.mp (mem_filter.mp (mem_coe.mp hx)).1).1
    have hylo := (mem_Ico.mp (mem_filter.mp (mem_coe.mp hy)).1).1
    have hx_eq : x - q * W + q * W = x := Nat.sub_add_cancel hxlo
    have hy_eq : y - q * W + q * W = y := Nat.sub_add_cancel hylo
    linarith
  · intro r hr
    obtain ⟨hrW, hPr⟩ := mem_filter.mp (mem_coe.mp hr)
    have hrlt : r < W := mem_range.mp hrW
    refine ⟨r + q * W, mem_coe.mpr (mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.le_add_left _ _, ?_⟩, ?_⟩), ?_⟩
    · have : (q + 1) * W = W + q * W := by ring
      linarith
    · exact (hper_mul q r).mpr hPr
    · exact Nat.add_sub_cancel r (q * W)

/-- Exact full-wave multiplicity: `((range (q * W)).filter P).card = q * ((range W).filter P).card`. -/
theorem periodic_full_waves_card (P : ℕ → Prop) [DecidablePred P]
    {W : ℕ} (hW : 0 < W) (hper : ∀ i, P (i + W) ↔ P i) (q : ℕ) :
    ((Finset.range (q * W)).filter P).card = q * ((Finset.range W).filter P).card := by
  induction q with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.range ((k + 1) * W) = Finset.range (k * W) ∪ Finset.Ico (k * W) ((k + 1) * W) := by
      ext x
      simp only [mem_range, mem_union, mem_Ico]
      constructor
      · intro hx
        by_cases hlt : x < k * W
        · exact Or.inl hlt
        · exact Or.inr ⟨Nat.le_of_not_lt hlt, hx⟩
      · rintro (h | ⟨_, h⟩)
        · have : k * W ≤ (k + 1) * W := Nat.mul_le_mul_right W (Nat.le_succ k)
          linarith
        · exact h
    have hdisj : Disjoint (Finset.range (k * W)) (Finset.Ico (k * W) ((k + 1) * W)) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have := mem_range.mp h1
      have := (mem_Ico.mp h2).1
      linarith
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
      ih, periodic_Ico_card_eq_range P hper k]
    ring

/-- **Exact Clipped-Wave Periodic Survival Upper Bound (`#010/#013`):**
for ANY `W > 0`, ANY `W`-periodic predicate `P`, and ANY window length `span : ℕ`:
  `((range span).filter P).card ≤ (span / W) * surv + min (span % W) surv`,
where `surv = ((range W).filter P).card`! -/
theorem periodic_filter_card_le_div_mul_add_min (P : ℕ → Prop) [DecidablePred P]
    {W : ℕ} (hW : 0 < W) (hper : ∀ i, P (i + W) ↔ P i) (span : ℕ) :
    ((Finset.range span).filter P).card ≤
      (span / W) * ((Finset.range W).filter P).card +
        min (span % W) ((Finset.range W).filter P).card := by
  set q := span / W
  set r := span % W
  have hdiv : q * W + r = span := by
    rw [mul_comm]
    exact Nat.div_add_mod span W
  have hdiv_r : span = r + q * W := by linarith
  have hsplit : Finset.range span = Finset.range (q * W) ∪ Finset.Ico (q * W) span := by
    ext x
    simp only [mem_range, mem_union, mem_Ico]
    constructor
    · intro hx
      by_cases hlt : x < q * W
      · exact Or.inl hlt
      · exact Or.inr ⟨Nat.le_of_not_lt hlt, hx⟩
    · rintro (h | ⟨_, h⟩)
      · linarith
      · exact h
  have hdisj : Disjoint (Finset.range (q * W)) (Finset.Ico (q * W) span) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have := mem_range.mp h1
    have := (mem_Ico.mp h2).1
    linarith
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
    periodic_full_waves_card P hW hper q]
  apply Nat.add_le_add_left
  apply le_min
  · calc ((Finset.Ico (q * W) span).filter P).card
        ≤ (Finset.Ico (q * W) span).card := Finset.card_filter_le _ _
      _ = span - q * W := Nat.card_Ico (q * W) span
      _ = r := Nat.sub_eq_of_eq_add hdiv_r
  · have hsub : Finset.Ico (q * W) span ⊆ Finset.Ico (q * W) ((q + 1) * W) := by
      intro x hx
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hx
      refine mem_Ico.mpr ⟨hlo, ?_⟩
      have hrlt : r < W := Nat.mod_lt span hW
      have : (q + 1) * W = q * W + W := by ring
      linarith
    calc ((Finset.Ico (q * W) span).filter P).card
        ≤ ((Finset.Ico (q * W) ((q + 1) * W)).filter P).card :=
          Finset.card_le_card (Finset.filter_subset_filter P hsub)
      _ = ((Finset.range W).filter P).card := periodic_Ico_card_eq_range P hper q

-- ============================================================================
-- Section 2: Exact Per-Prime Twin-Admissible Residue Count (`q - 1` vs `q - 2`)
-- ============================================================================

/-- Exact `#016`-pulse linear residue uniqueness mod prime `q ∤ step`:
inside `range q`, there is a UNIQUE residue `r < q` satisfying `q ∣ (a + r * step)`. -/
theorem card_linear_zero_mod_prime {q step a : ℕ} (hq : q.Prime) (hndvd : ¬ q ∣ step) :
    ((Finset.range q).filter fun r => q ∣ (a + r * step)).card = 1 := by
  set f : ℕ → ℕ := fun r => (a + r * step) % q
  have hinj_le : ∀ r₁ r₂, r₁ < q → r₂ < q → r₁ ≤ r₂ → f r₁ = f r₂ → r₁ = r₂ := by
    intro r₁ r₂ _ h2 hle heq
    have hsub : (a + r₂ * step) - (a + r₁ * step) = (r₂ - r₁) * step := by
      have hsub1 : (a + r₂ * step) - (a + r₁ * step) = r₂ * step - r₁ * step :=
        Nat.add_sub_add_left a (r₂ * step) (r₁ * step)
      rw [hsub1, ← Nat.sub_mul]
    have hdvd_diff : q ∣ (r₂ - r₁) * step := by
      rw [← hsub]
      have hmul : a + r₁ * step ≤ a + r₂ * step :=
        Nat.add_le_add_left (Nat.mul_le_mul_right step hle) a
      exact (Nat.modEq_iff_dvd' hmul).mp heq
    have hdvd_r : q ∣ (r₂ - r₁) := (hq.dvd_mul.mp hdvd_diff).resolve_right hndvd
    have hlt : r₂ - r₁ < q := lt_of_le_of_lt (Nat.sub_le r₂ r₁) h2
    have hzero : r₂ - r₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_r hlt
    exact le_antisymm hle (Nat.sub_eq_zero_iff_le.mp hzero)
  have hinj : Set.InjOn f (↑(Finset.range q)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 : r₁ < q := mem_range.mp (mem_coe.mp hr₁)
    have h2 : r₂ < q := mem_range.mp (mem_coe.mp hr₂)
    rcases le_total r₁ r₂ with hle | hge
    · exact hinj_le r₁ r₂ h1 h2 hle heq
    · exact (hinj_le r₂ r₁ h2 h1 hge heq.symm).symm
  have himg_sub : (Finset.range q).image f ⊆ Finset.range q := by
    intro y hy
    obtain ⟨r, _, rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (Nat.mod_lt _ hq.pos)
  have himg_card : ((Finset.range q).image f).card = (Finset.range q).card :=
    Finset.card_image_of_injOn hinj
  have himg_eq : (Finset.range q).image f = Finset.range q :=
    Finset.eq_of_subset_of_card_le himg_sub (le_of_eq himg_card.symm)
  have h0_mem : 0 ∈ (Finset.range q).image f := by
    rw [himg_eq]
    exact mem_range.mpr hq.pos
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := mem_image.mp h0_mem
  have hfilter_eq : ((Finset.range q).filter fun r => q ∣ (a + r * step)) = {r₀} := by
    ext r
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hr, hdvd⟩
      have hfr : f r = 0 := Nat.mod_eq_zero_of_dvd hdvd
      exact hinj (mem_coe.mpr hr) (mem_coe.mpr hr₀_mem) (hfr.trans hr₀_eq.symm)
    · rintro rfl
      exact ⟨hr₀_mem, Nat.dvd_of_mod_eq_zero hr₀_eq⟩
  rw [hfilter_eq, Finset.card_singleton]

/-- **Exact Per-Prime Twin-Admissible Residue Count (`q - 1` when `q ∣ Δ`, `q - 2` when `q ∤ Δ`):**
for ANY prime `q` with `¬ q ∣ step` and ANY shift `u₀, Δ : ℕ`, the number of residues `r < q`
surviving BOTH `#016` pulses `¬ q ∣ (u₀ + r * step)` and `¬ q ∣ (u₀ + (r + Δ) * step)` equals:
  `if q ∣ Δ then q - 1 else q - 2`! -/
theorem twinAdmissibleModPrime_card {q step u₀ Δ : ℕ} (hq : q.Prime) (hndvd : ¬ q ∣ step) :
    ((Finset.range q).filter fun r =>
      ¬ q ∣ (u₀ + r * step) ∧ ¬ q ∣ (u₀ + (r + Δ) * step)).card =
      if q ∣ Δ then q - 1 else q - 2 := by
  set A := (Finset.range q).filter fun r => q ∣ (u₀ + r * step)
  set B := (Finset.range q).filter fun r => q ∣ (u₀ + (r + Δ) * step)
  have hA : A.card = 1 := card_linear_zero_mod_prime hq hndvd
  have hB : B.card = 1 := by
    have hBeq : B = (Finset.range q).filter fun r => q ∣ ((u₀ + Δ * step) + r * step) := by
      ext r; simp only [B, mem_filter]
      have hrew : u₀ + (r + Δ) * step = (u₀ + Δ * step) + r * step := by ring
      rw [hrew]
    rw [hBeq]
    exact card_linear_zero_mod_prime hq hndvd
  have hcomp :
      ((Finset.range q).filter fun r => ¬ q ∣ (u₀ + r * step) ∧ ¬ q ∣ (u₀ + (r + Δ) * step)) =
        Finset.range q \ (A ∪ B) := by
    ext r
    simp only [A, B, mem_filter, mem_sdiff, mem_union]
    tauto
  have hsub : A ∪ B ⊆ Finset.range q :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hcomp, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_range]
  by_cases hqΔ : q ∣ Δ
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hqΔ)]
    have hAB : A = B := by
      ext r
      simp only [A, B, mem_filter]
      constructor <;> rintro ⟨hr, hd⟩ <;> refine ⟨hr, ?_⟩
      · have hrew : u₀ + (r + Δ) * step = (u₀ + r * step) + Δ * step := by ring
        rw [hrew]
        exact dvd_add hd (dvd_mul_of_dvd_left hqΔ step)
      · have hrew : u₀ + (r + Δ) * step = (u₀ + r * step) + Δ * step := by ring
        rw [hrew] at hd
        exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hqΔ step)).mp hd
    rw [hAB, Finset.union_self, hB]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hqΔ)]
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro r hrA hrB
      have h1 := (mem_filter.mp hrA).2
      have h2 := (mem_filter.mp hrB).2
      have hrew : u₀ + (r + Δ) * step = (u₀ + r * step) + Δ * step := by ring
      rw [hrew] at h2
      have hd_prod : q ∣ Δ * step := (Nat.dvd_add_right h1).mp h2
      exact hqΔ ((hq.dvd_mul.mp hd_prod).resolve_right hndvd)
    rw [Finset.card_union_of_disjoint hdisj, hA, hB]

-- ============================================================================
-- Section 3: Growing-Wheel Monotonicity, Triple Sound Bound & `v3.70-GUARD-LEG-01`
-- ============================================================================

/-- Slot indices `i < m` whose physical cofactor `u₀ + i * step` is coprime to wheel `W`. -/
def wheelSlots (u₀ step W m : ℕ) : Finset ℕ :=
  (Finset.range m).filter fun i => Nat.Coprime (u₀ + i * step) W

/-- **Growing-Wheel Monotonicity (`W₁ ∣ W₂`):**
refining a wheel from `W₁` to any multiple `W₂` (e.g., `13# → 17# → 19#`) shrinks the surviving
slot set (`wheelSlots ... W₂ m ⊆ wheelSlots ... W₁ m`) and monotonically tightens
`screenedOpenPairs2x L`! -/
theorem wheelSlots_subset_of_dvd {W₁ W₂ : ℕ} (hdvd : W₁ ∣ W₂) :
    wheelSlots u₀ step W₂ m ⊆ wheelSlots u₀ step W₁ m := by
  intro i hi
  obtain ⟨him, hcop⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨him, hcop.coprime_dvd_right hdvd⟩

theorem screenedOpenPairs2x_wheel_antitone {W₁ W₂ : ℕ} (hdvd : W₁ ∣ W₂) (L : ℕ) :
    screenedOpenPairs2x L (wheelSlots u₀ step W₂ m) ≤
      screenedOpenPairs2x L (wheelSlots u₀ step W₁ m) :=
  screenedOpenPairs2x_mono (wheelSlots_subset_of_dvd hdvd) L

/-- **Triple Sound `openBandEnergy` Upper Bound (`v3.70`):**
for ANY screened slot subset `S ⊆ range m`, ANY lag cutoff `L`, and ANY per-lag upper bound
`lagUb : ℕ → ℕ` satisfying `∀ Δ ∈ Icc (L + 1) (m - 1), lagHitCount S Δ ≤ lagUb Δ`:
  `screenedOpenPairs2x L S ≤ min (yTrimOpenPairs2x L m) (min (S.card * (S.card - 1)) (2 * ∑ Δ ∈ Icc (L+1) (m-1), lagUb Δ))`. -/
theorem screenedOpenPairs2x_triple_sound_bound {S : Finset ℕ} (hsub : S ⊆ Finset.range m) (L : ℕ)
    (lagUb : ℕ → ℕ)
    (hlag : ∀ Δ ∈ Finset.Icc (L + 1) (m - 1), lagHitCount S Δ ≤ lagUb Δ) :
    screenedOpenPairs2x L S ≤
      min (yTrimOpenPairs2x L m)
        (min (S.card * (S.card - 1))
          (2 * ∑ Δ ∈ Finset.Icc (L + 1) (m - 1), lagUb Δ)) := by
  obtain ⟨hoff, hytrim⟩ := screenedOpenPairs2x_le_offDiag_and_yTrim hsub L
  apply le_min hytrim
  apply le_min hoff
  rw [screenedOpenPairs2x_eq_two_mul_sum_lagHits hsub L]
  exact Nat.mul_le_mul_left 2 (Finset.sum_le_sum hlag)

/-- **Formal Lean Proof of `v3.70-GUARD-LEG-01` (Screened-Subset Lag-Shift Soundness Trap):**
applying raw `yTrim` `(S.card - 5) * (S.card - 4)` AFTER wheel screening is UNSOUND!
Witness: `S = {0, 5, 10, 15, 20, 25} ⊆ range 26` has `S.card = 6`, every distinct pair has
gap `≥ 5 > 4` so `screenedOpenPairs2x 4 S = 30`, whereas `(6 - 5) * (6 - 4) = 2 < 30`! -/
theorem guard_leg01_screened_ytrim_unsound :
    let S : Finset ℕ := {0, 5, 10, 15, 20, 25}
    S ⊆ Finset.range 26 ∧
      (S.card - 5) * (S.card - 4) < screenedOpenPairs2x 4 S := by
  intro S
  constructor
  · intro x hx
    simp only [S, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact mem_range.mpr (by norm_num)
  · have hcard : S.card = 6 := by
      simp [S]
    have hoff_sub : S.offDiag ⊆ (S ×ˢ S).filter (fun p => p.1 + 4 < p.2 ∨ p.2 + 4 < p.1) := by
      rintro ⟨a, b⟩ hp
      obtain ⟨h1, h2, hne⟩ := mem_offDiag.mp hp
      refine mem_filter.mpr ⟨mem_product.mpr ⟨h1, h2⟩, ?_⟩
      simp only [S, mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | norm_num
    have hge : S.offDiag.card ≤ screenedOpenPairs2x 4 S := card_le_card hoff_sub
    have hoff_val : S.offDiag.card = 30 := by
      rw [Finset.offDiag_card, hcard]
    rw [hcard]
    linarith

-- ============================================================================
-- Section 4: Thin-Annulus Headroom Equivalence (`C₁ + Q_pow < 2 * M`)
-- ============================================================================

/-- **Thin-Annulus Headroom Equivalence (`v3.70`):**
on ANY `quadCarrier P_acc N b` (`1 ≤ N`), the empirical headroom inequality `C₁ + Q_pow < 2 * M`
(measured at `C₁ / M ≈ 1.407`, `0.593 M` headroom through `N = 510,510`) directly yields a
Legendre prime `0 < ((shellSet N).filter Nat.Prime).card`! -/
theorem legendre_prime_of_annulus_headroom (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hN : 1 ≤ N)
    (hhead :
      (∑ x ∈ quadCarrier P_acc N b, (splitFullCount P_acc x : ℤ)) +
        (∑ x ∈ quadCarrier P_acc N b, annulusPowGuard P_acc x) <
      2 * ((quadCarrier P_acc N b).card : ℤ)) :
    0 < ((shellSet N).filter Nat.Prime).card :=
  legendre_prime_of_annulusLin_pos P_acc hN (by linarith)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
