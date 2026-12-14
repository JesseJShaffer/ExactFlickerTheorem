module

public import Goldbach.Research.PairedContinuation.Batch22PhysicalBankClipAndLegendreDispersion
public import Mathlib.NumberTheory.LucasPrimality

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch23GoldbachGeneralGcdF37AndTwoBankRatchet

open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains.PvenDomains
open ExactFlickerTheorem.FlickerWaveform.PrimeFlicker_Definitions
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch20BucketReserveW10AntiShieldAndLegendreH1
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch22PhysicalBankClipAndLegendreDispersion

@[expose] public section

/-!
# `G2.62` — Batch 23 Generalized `gcd(A, m)` `F37`, All-`M` Wheel/Singular-Series Ratio,
  `4 W_N` `2^{-s}` Halving, Two-Bank Ratchet, Chiral Void Collapse, `LucasCert` & `GB-GUARD-21`

Pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: `module` line 1, only `public import`,
zero real/complex/analysis imports, zero forbidden tokens, zero kernel overrides).
-/

-- ============================================================================
-- SECTION 1: GENERALIZED `g = gcd(A, m)` `F37` & WAVE-BORROW CONSERVATION
-- ============================================================================

private lemma modEq_iff_dvd_wave_sub {A m t r E : ℕ} :
    A * t + r ≡ E [MOD m] ↔ (m : ℤ) ∣ (A : ℤ) * (t : ℤ) + ((r : ℤ) - (E : ℤ)) := by
  rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
  have hrew : (E : ℤ) - ((A * t + r : ℕ) : ℤ) = -((A : ℤ) * (t : ℤ) + ((r : ℤ) - (E : ℤ))) := by
    push_cast; ring
  rw [hrew, dvd_neg]

private lemma dvd_sub_iff_natAbs_dvd {g r E : ℕ} :
    (g : ℤ) ∣ (r : ℤ) - (E : ℤ) ↔ g ∣ Int.natAbs ((E : ℤ) - (r : ℤ)) := by
  rw [Int.natCast_dvd, show (r : ℤ) - (E : ℤ) = -((E : ℤ) - (r : ℤ)) by ring, Int.natAbs_neg]

/-- **Generalized `g = gcd(A, m)` `F37` Upper-Pulse Existence, Reduced Period `T = m / g`,
    `ZMod T` Inversion & Reflected Wave-Borrow Conservation (`G2.62.1`):** -/
theorem goldbach_generalGcd_f37_period_and_waveBorrow_conservation :
    (∀ (A F a : ℕ), 0 < A → a ≤ F →
      let borrow := if F % A < a % A then 1 else 0
      let rem := if F % A < a % A then A + F % A - a % A else F % A - a % A
      (F - a) / A = F / A - a / A - borrow ∧ (F - a) % A = rem ∧
      F - a = A * (F / A - a / A - borrow) + rem) ∧
    (∀ (A m r E : ℕ), 0 < m →
      let g := Nat.gcd A m
      let T := m / g
      ((∃ t : ℕ, A * t + r ≡ E [MOD m]) ↔ g ∣ Int.natAbs ((E : ℤ) - (r : ℤ))) ∧
      ((∃ t : ℕ, A * t + r ≡ E [MOD m]) ↔ (r : ZMod g) = (E : ZMod g)) ∧
      (∀ t : ℕ, A * t + r ≡ E [MOD m] ↔
        g ∣ Int.natAbs ((E : ℤ) - (r : ℤ)) ∧ t % T = clockPhaseNat A m ((r : ℤ) - (E : ℤ))) ∧
      (g ∣ Int.natAbs ((E : ℤ) - (r : ℤ)) → ∀ t : ℕ,
        A * t + r ≡ E [MOD m] ↔
          (t : ZMod T) = ((((E : ℤ) - (r : ℤ)) / (g : ℤ) : ℤ) : ZMod T) * ((A / g : ℕ) : ZMod T)⁻¹) ∧
      (∀ t₁ t₂ : ℕ, A * t₁ + r ≡ E [MOD m] → A * t₂ + r ≡ E [MOD m] → t₁ ≡ t₂ [MOD T]) ∧
      (∀ t₁ t₂ : ℕ, A * t₁ + r ≡ E [MOD m] → t₁ ≡ t₂ [MOD T] → A * t₂ + r ≡ E [MOD m])) ∧
    (∀ (A m r E : ℕ), 0 < m → m ∣ A →
      clockPeriod A m = 1 ∧ clockPhaseNat A m ((r : ℤ) - (E : ℤ)) = 0 ∧
      (∀ t : ℕ, A * t + r ≡ E [MOD m] ↔ r ≡ E [MOD m])) ∧
    (∀ (A m r E : ℕ), 0 < m → Nat.Coprime A m →
      clockPeriod A m = m ∧ (∃ t : ℕ, A * t + r ≡ E [MOD m]) ∧
      (∀ t : ℕ, A * t + r ≡ E [MOD m] ↔
        (t : ZMod m) = ((E : ZMod m) - (r : ZMod m)) * (A : ZMod m)⁻¹)) := by
  refine ⟨fun A F a hA haF => ?_, fun A m r E hm => ?_, fun A m r E hm hmA => ?_, fun A m r E hm hcop => ?_⟩
  · dsimp only
    have hdiv := (goldbach_bankIntersection_cellSurvival_and_shortClip_subHalf_guard20.{0, 0}).2.1 A F a hA haF
    have hF_eq : A * (F / A) + F % A = F := Nat.div_add_mod F A
    have ha_eq : A * (a / A) + a % A = a := Nat.div_add_mod a A
    have hF_lt : F % A < A := Nat.mod_lt F hA; have ha_lt : a % A < A := Nat.mod_lt a hA
    have hrecon : F - a = A * (F / A - a / A - if F % A < a % A then 1 else 0) +
        (if F % A < a % A then A + F % A - a % A else F % A - a % A) := by
      by_cases hlt : F % A < a % A
      · simp only [hlt, ↓reduceIte]
        have hq : a / A + 1 ≤ F / A := by
          by_contra hle; have hmul_le := Nat.mul_le_mul_left A (Nat.le_of_lt_succ (Nat.lt_of_not_le hle)); linarith
        have hmul : A * (F / A - a / A - 1) + A * (a / A) + A = A * (F / A) := by
          calc A * (F / A - a / A - 1) + A * (a / A) + A = A * ((F / A - a / A - 1) + a / A + 1) := by ring
            _ = A * (F / A) := by congr 1; rw [Nat.sub_sub, Nat.add_assoc, Nat.sub_add_cancel hq]
        apply Nat.sub_eq_of_eq_add
        have hle_rem : a % A ≤ A + F % A := ha_lt.le.trans (Nat.le_add_right _ _)
        have hsub_rem : A + F % A - a % A + a % A = A + F % A := Nat.sub_add_cancel hle_rem
        calc F = A * (F / A) + F % A := hF_eq.symm
          _ = (A * (F / A - a / A - 1) + A * (a / A) + A) + F % A := by rw [hmul]
          _ = A * (F / A - a / A - 1) + (A + F % A) + A * (a / A) := by ring
          _ = A * (F / A - a / A - 1) + (A + F % A - a % A + a % A) + A * (a / A) := by rw [hsub_rem]
          _ = A * (F / A - a / A - 1) + (A + F % A - a % A) + (A * (a / A) + a % A) := by ring
          _ = A * (F / A - a / A - 1) + (A + F % A - a % A) + a := by rw [ha_eq]
      · simp only [hlt, ↓reduceIte]
        have hle_rem : a % A ≤ F % A := Nat.le_of_not_lt hlt
        have hq : a / A ≤ F / A := by
          by_contra hle; have hmul_le := Nat.mul_le_mul_left A (Nat.succ_le_of_lt (Nat.lt_of_not_le hle))
          rw [Nat.succ_eq_add_one, mul_add, mul_one] at hmul_le
          have hlt_Fa : F < a := by
            calc F = A * (F / A) + F % A := hF_eq.symm
              _ < A * (F / A) + A := Nat.add_lt_add_left hF_lt _
              _ ≤ A * (a / A) := hmul_le
              _ ≤ A * (a / A) + a % A := Nat.le_add_right _ _
              _ = a := ha_eq
          exact Nat.not_le_of_lt hlt_Fa haF
        have hmul : A * (F / A - a / A) + A * (a / A) = A * (F / A) := by
          rw [← mul_add, Nat.sub_add_cancel hq]
        apply Nat.sub_eq_of_eq_add
        have hsub_rem : F % A - a % A + a % A = F % A := Nat.sub_add_cancel hle_rem
        calc F = A * (F / A) + F % A := hF_eq.symm
          _ = A * (F / A - a / A) + A * (a / A) + F % A := by rw [hmul]
          _ = A * (F / A - a / A) + A * (a / A) + (F % A - a % A + a % A) := by rw [hsub_rem]
          _ = A * (F / A - a / A) + (F % A - a % A) + (A * (a / A) + a % A) := by ring
          _ = A * (F / A - a / A) + (F % A - a % A) + a := by rw [ha_eq]
    have hrem_lt : (if F % A < a % A then A + F % A - a % A else F % A - a % A) < A := by
      by_cases hlt : F % A < a % A
      · simp only [hlt, ↓reduceIte]
        exact Nat.sub_lt_left_of_lt_add (ha_lt.le.trans (Nat.le_add_right _ _))
          (by rw [Nat.add_comm A (F % A)]; exact Nat.add_lt_add_right hlt A)
      · simp only [hlt, ↓reduceIte]; exact lt_of_le_of_lt (Nat.sub_le _ _) hF_lt
    exact ⟨hdiv, by conv_lhs => rw [hrecon, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt], hrecon⟩
  · intro g T
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right A hm
    have hb_lt : clockPhaseNat A m ((r : ℤ) - (E : ℤ)) < T := clockPhaseNat_lt_period (A := A) _ hm
    obtain ⟨hb_lo, hb_hi⟩ := clockPhaseInt_bounds (A := A) ((r : ℤ) - (E : ℤ)) hm
    change clockPhaseInt A m ((r : ℤ) - (E : ℤ)) < (T : ℤ) at hb_hi
    have hb_cast : (clockPhaseNat A m ((r : ℤ) - (E : ℤ)) : ℤ) = clockPhaseInt A m ((r : ℤ) - (E : ℤ)) :=
      Int.toNat_of_nonneg hb_lo
    have hchar : ∀ t : ℕ, A * t + r ≡ E [MOD m] ↔
        g ∣ Int.natAbs ((E : ℤ) - (r : ℤ)) ∧ t % T = clockPhaseNat A m ((r : ℤ) - (E : ℤ)) := fun t => by
      rw [modEq_iff_dvd_wave_sub, dvd_wave_iff_clock (t : ℤ) ((r : ℤ) - (E : ℤ)) hm, dvd_sub_iff_natAbs_dvd]
      refine and_congr_right fun _ => ?_
      change (t : ℤ) % (T : ℤ) = clockPhaseInt A m ((r : ℤ) - (E : ℤ)) % (T : ℤ) ↔ _
      rw [Int.emod_eq_of_lt hb_lo hb_hi, ← hb_cast, ← Int.natCast_emod]
      exact ⟨fun h => Int.ofNat.inj h, fun h => congrArg (fun n : ℕ => (n : ℤ)) h⟩
    have hexist : (∃ t : ℕ, A * t + r ≡ E [MOD m]) ↔ g ∣ Int.natAbs ((E : ℤ) - (r : ℤ)) :=
      ⟨fun ⟨t, ht⟩ => ((hchar t).mp ht).1,
       fun hdvd => ⟨clockPhaseNat A m ((r : ℤ) - (E : ℤ)), (hchar _).mpr ⟨hdvd, Nat.mod_eq_of_lt hb_lt⟩⟩⟩
    have hzmod : (∃ t : ℕ, A * t + r ≡ E [MOD m]) ↔ (r : ZMod g) = (E : ZMod g) := by
      rw [hexist, ← dvd_sub_iff_natAbs_dvd]
      have hiff := ZMod.intCast_eq_intCast_iff_dvd_sub (E : ℤ) (r : ℤ) g
      simp only [Int.cast_natCast] at hiff; rw [eq_comm]; exact hiff.symm
    have hinv_form : g ∣ Int.natAbs ((E : ℤ) - (r : ℤ)) → ∀ t : ℕ, A * t + r ≡ E [MOD m] ↔
        (t : ZMod T) = ((((E : ℤ) - (r : ℤ)) / (g : ℤ) : ℤ) : ZMod T) * ((A / g : ℕ) : ZMod T)⁻¹ := fun hdvd t => by
      have hdvdZ : (g : ℤ) ∣ (E : ℤ) - (r : ℤ) := by rw [← dvd_neg, neg_sub]; exact dvd_sub_iff_natAbs_dvd.mpr hdvd
      have hgA : (g : ℤ) * ((A / g : ℕ) : ℤ) = (A : ℤ) := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left A m)
      have hgM : (g : ℤ) * (T : ℤ) = (m : ℤ) := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right A m)
      have hgd : (g : ℤ) * (((E : ℤ) - (r : ℤ)) / (g : ℤ)) = (E : ℤ) - (r : ℤ) := Int.mul_ediv_cancel' hdvdZ
      rw [modEq_iff_dvd_wave_sub, show (A : ℤ) * (t : ℤ) + ((r : ℤ) - (E : ℤ)) =
          (g : ℤ) * (((A / g : ℕ) : ℤ) * (t : ℤ) - ((E : ℤ) - (r : ℤ)) / (g : ℤ)) by
        rw [mul_sub, ← mul_assoc, hgA, hgd]; ring, ← hgM, mul_dvd_mul_iff_left (by exact_mod_cast hg_pos.ne')]
      have hsub := ZMod.intCast_eq_intCast_iff_dvd_sub (((E : ℤ) - (r : ℤ)) / (g : ℤ)) (((A / g : ℕ) : ℤ) * (t : ℤ)) T
      rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at hsub
      rw [← hsub]
      have hinv1 : ((A / g : ℕ) : ZMod T) * ((A / g : ℕ) : ZMod T)⁻¹ = 1 :=
        ZMod.coe_mul_inv_eq_one _ (Nat.coprime_div_gcd_div_gcd hg_pos)
      have hinv2 : ((A / g : ℕ) : ZMod T)⁻¹ * ((A / g : ℕ) : ZMod T) = 1 := by rw [mul_comm, hinv1]
      exact ⟨fun heq => by have h1 := congrArg (((A / g : ℕ) : ZMod T)⁻¹ * ·) heq.symm; rw [← mul_assoc, hinv2, one_mul, mul_comm] at h1; exact h1,
        fun heq => by rw [heq, mul_comm (((((E : ℤ) - (r : ℤ)) / (g : ℤ)) : ℤ) : ZMod T) _, ← mul_assoc, hinv1, one_mul]⟩
    exact ⟨hexist, hzmod, hchar, hinv_form,
      fun _ _ h1 h2 => ((hchar _).mp h1).2.trans ((hchar _).mp h2).2.symm,
      fun _ _ h1 hm' => by change _ % T = _ % T at hm'; exact (hchar _).mpr ⟨((hchar _).mp h1).1, hm'.symm.trans ((hchar _).mp h1).2⟩⟩
  · have hT : clockPeriod A m = 1 := by unfold clockPeriod; rw [Nat.gcd_eq_right hmA, Nat.div_self hm]
    have hph : clockPhaseNat A m ((r : ℤ) - (E : ℤ)) = 0 := by
      have hlt := clockPhaseNat_lt_period (A := A) ((r : ℤ) - (E : ℤ)) hm; rw [hT] at hlt; exact Nat.lt_one_iff.mp hlt
    refine ⟨hT, hph, fun t => ?_⟩
    change (A * t + r) % m = E % m ↔ r % m = E % m
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hmA t), zero_add, Nat.mod_mod]
  · have hT : clockPeriod A m = m := by unfold clockPeriod; rw [hcop, Nat.div_one]
    refine ⟨hT, ⟨clockPhaseNat A m ((r : ℤ) - (E : ℤ)), by
        rw [modEq_iff_dvd_wave_sub, dvd_wave_iff_clock _ _ hm, hcop]
        refine ⟨one_dvd _, ?_⟩
        unfold clockPhaseNat; rw [Int.toNat_of_nonneg (clockPhaseInt_bounds (A := A) _ hm).1]⟩,
      fun t => ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff]; push_cast
    have hinv1 : (A : ZMod m) * (A : ZMod m)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one A hcop
    have hinv2 : (A : ZMod m)⁻¹ * (A : ZMod m) = 1 := by rw [mul_comm, hinv1]
    exact ⟨fun heq => by have hm1 := congrArg ((A : ZMod m)⁻¹ * ·) (eq_sub_of_add_eq heq); rw [← mul_assoc, hinv2, one_mul, mul_comm] at hm1; exact hm1,
      fun heq => by rw [heq, mul_comm ((E : ZMod m) - (r : ZMod m)) _, ← mul_assoc, hinv1, one_mul]; ring⟩

-- ============================================================================
-- SECTION 2: ALL-`M` WHEEL/SINGULAR-SERIES RATIO & `4 W_N` `2^{-s}` HALVING
-- ============================================================================

def goldbachWheelEta (P : Finset ℕ) (M : ℕ) : ℚ :=
  ∏ p ∈ P.filter (fun p => ¬ p ∣ M), ((p - 2 : ℕ) : ℚ) / ((p - 1 : ℕ) : ℚ)

def singularSeriesOdd (P_M : Finset ℕ) : ℚ :=
  ∏ p ∈ P_M, ((p - 1 : ℕ) : ℚ) / ((p - 2 : ℕ) : ℚ)

private lemma rat_prod_le_one (S : Finset ℕ) (f : ℕ → ℚ)
    (h0 : ∀ x ∈ S, 0 ≤ f x) (h1 : ∀ x ∈ S, f x ≤ 1) : ∏ x ∈ S, f x ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have hs0 : ∀ y ∈ s, 0 ≤ f y := fun y hy => h0 y (Finset.mem_insert_of_mem hy)
    have hs1 : ∀ y ∈ s, f y ≤ 1 := fun y hy => h1 y (Finset.mem_insert_of_mem hy)
    calc f x * ∏ y ∈ s, f y ≤ 1 * 1 :=
        mul_le_mul (h1 x (Finset.mem_insert_self x s)) (ih hs0 hs1) (Finset.prod_nonneg hs0) zero_le_one
      _ = 1 := one_mul 1

/-- **All-`M` Wheel Cancellation & Singular-Series Factorization (`G2.62.2a`):** -/
theorem goldbach_allM_wheel_cancellation_and_singularSeries_ratio :
    (∀ (P : Finset ℕ) (M : ℕ) [∀ p : P, NeZero p.1], (∀ p ∈ P, p.Prime ∧ 3 ≤ p) →
      Fintype.card { f : ∀ p : P, ZMod p.1 // ∀ p : P, f p ≠ 0 ∧ f p ≠ (2 * M : ZMod p.1) } =
        ∏ p : P, (if p.1 ∣ M then p.1 - 1 else p.1 - 2) ∧
      ((Fintype.card { f : ∀ p : P, ZMod p.1 // ∀ p : P, f p ≠ 0 ∧ f p ≠ (2 * M : ZMod p.1) } : ℚ) /
        (Fintype.card { f : ∀ p : P, ZMod p.1 // ∀ p : P, f p ≠ 0 } : ℚ) = goldbachWheelEta P M)) ∧
    (∀ (P_s P_M : Finset ℕ) (M : ℕ),
      (∀ p ∈ P_s, 3 ≤ p) → (∀ p ∈ P_M, 3 ≤ p) → (∀ p ∈ P_s, p ∈ P_M ↔ p ∣ M) →
      goldbachWheelEta P_s M / singularSeriesOdd P_M = goldbachRailFactor P_s * goldbachRailFactor (P_M \ P_s) ∧
      0 ≤ goldbachWheelEta P_s M / singularSeriesOdd P_M ∧
      goldbachWheelEta P_s M / singularSeriesOdd P_M ≤ goldbachRailFactor P_s) := by
  refine ⟨fun P M _ hP => ?_, fun P_s P_M M hPs hPM hmem => ?_⟩
  · have hcard2 : Fintype.card { f : ∀ p : P, ZMod p.1 // ∀ p : P, f p ≠ 0 ∧ f p ≠ (2 * M : ZMod p.1) } =
        ∏ p : P, (if p.1 ∣ M then p.1 - 1 else p.1 - 2) := by
      rw [Fintype.card_congr (Equiv.subtypePiEquivPi
        (p := fun p : P => fun x : ZMod p.1 => x ≠ 0 ∧ x ≠ (2 * M : ZMod p.1))), Fintype.card_pi]
      refine Finset.prod_congr rfl fun p _ => ?_
      have h2M_cast : (2 * M : ZMod p.1) = ((2 * M : ℕ) : ZMod p.1) := by push_cast; rfl
      by_cases hpM : p.1 ∣ M
      · have h2M0 : (2 * M : ZMod p.1) = 0 := by rw [h2M_cast, ZMod.natCast_eq_zero_iff]; exact dvd_mul_of_dvd_right hpM 2
        let eSub : { x : ZMod p.1 // x ≠ 0 ∧ x ≠ (2 * M : ZMod p.1) } ≃ { x : ZMod p.1 // x ∉ ({0} : Finset (ZMod p.1)) } :=
          Equiv.subtypeEquivRight fun x => by simp [h2M0]
        simp only [hpM, ↓reduceIte]
        rw [Fintype.card_congr eSub, Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_singleton, ZMod.card]
      · have h2M_ne : (2 * M : ZMod p.1) ≠ 0 := fun h0 => by
          rw [h2M_cast, ZMod.natCast_eq_zero_iff] at h0
          rcases (hP p.1 p.2).1.dvd_mul.mp h0 with h2 | hM
          · have hp2 := Nat.le_of_dvd (by norm_num) h2; have hp3 := (hP p.1 p.2).2; linarith
          · exact hpM hM
        let eSub : { x : ZMod p.1 // x ≠ 0 ∧ x ≠ (2 * M : ZMod p.1) } ≃
            { x : ZMod p.1 // x ∉ ({0, (2 * M : ZMod p.1)} : Finset (ZMod p.1)) } :=
          Equiv.subtypeEquivRight fun x => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        simp only [hpM, ↓reduceIte]
        rw [Fintype.card_congr eSub, Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair h2M_ne.symm, ZMod.card]
    have hcard1 : Fintype.card { f : ∀ p : P, ZMod p.1 // ∀ p : P, f p ≠ 0 } = ∏ p : P, (p.1 - 1) := by
      rw [Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun p : P => fun x : ZMod p.1 => x ≠ 0)), Fintype.card_pi]
      exact Finset.prod_congr rfl fun p _ => by
        let eSub : { x : ZMod p.1 // x ≠ 0 } ≃ { x : ZMod p.1 // x ∉ ({0} : Finset (ZMod p.1)) } :=
          Equiv.subtypeEquivRight fun x => by simp
        rw [Fintype.card_congr eSub, Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_singleton, ZMod.card]
    refine ⟨hcard2, ?_⟩
    rw [hcard2, hcard1,
      show ((∏ p : P, (if p.1 ∣ M then p.1 - 1 else p.1 - 2) : ℕ) : ℚ) =
        ∏ p ∈ P, ((if p ∣ M then p - 1 else p - 2 : ℕ) : ℚ) from by
        rw [Nat.cast_prod, ← Finset.prod_coe_sort P (fun p => ((if p ∣ M then p - 1 else p - 2 : ℕ) : ℚ))],
      show ((∏ p : P, (p.1 - 1) : ℕ) : ℚ) = ∏ p ∈ P, ((p - 1 : ℕ) : ℚ) from by
        rw [Nat.cast_prod, ← Finset.prod_coe_sort P (fun p => ((p - 1 : ℕ) : ℚ))],
      ← Finset.prod_div_distrib, ← Finset.prod_filter_mul_prod_filter_not P (fun p => p ∣ M)]
    have h1 : (∏ p ∈ P.filter (fun p => p ∣ M),
        ((if p ∣ M then p - 1 else p - 2 : ℕ) : ℚ) / ((p - 1 : ℕ) : ℚ)) = 1 :=
      Finset.prod_eq_one fun p hp => by
        have hp3 : 3 ≤ p := (hP p (Finset.mem_filter.mp hp).1).2
        simp [(Finset.mem_filter.mp hp).2, div_self (by exact_mod_cast Nat.sub_ne_zero_of_lt (by linarith : 1 < p) : ((p - 1 : ℕ) : ℚ) ≠ 0)]
    rw [h1, one_mul]; exact Finset.prod_congr rfl fun p hp => by simp [(Finset.mem_filter.mp hp).2]
  · have hf_pos : ∀ p : ℕ, 3 ≤ p → (0 : ℚ) < ((p - 2 : ℕ) : ℚ) / ((p - 1 : ℕ) : ℚ) ∧
        ((p - 2 : ℕ) : ℚ) / ((p - 1 : ℕ) : ℚ) ≤ 1 := fun p hp =>
      ⟨div_pos (by exact_mod_cast Nat.sub_pos_of_lt (by linarith : 2 < p)) (by exact_mod_cast Nat.sub_pos_of_lt (by linarith : 1 < p)),
       (div_le_one (by exact_mod_cast Nat.sub_pos_of_lt (by linarith : 1 < p))).mpr (by exact_mod_cast Nat.sub_le_sub_left (by norm_num : 1 ≤ 2) p)⟩
    have hsing_eq : (singularSeriesOdd P_M)⁻¹ = goldbachRailFactor P_M := by
      unfold singularSeriesOdd goldbachRailFactor; rw [← Finset.prod_inv_distrib]; exact Finset.prod_congr rfl fun _ _ => inv_div _ _
    have hfil_eq : P_s.filter (fun p => ¬ p ∣ M) = P_s \ P_M := by
      ext p; simp only [Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun ⟨hp, h⟩ => ⟨hp, fun h' => h ((hmem p hp).mp h')⟩, fun ⟨hp, h⟩ => ⟨hp, fun h' => h ((hmem p hp).mpr h')⟩⟩
    have hsplit_PM : goldbachRailFactor P_M = goldbachRailFactor (P_s ∩ P_M) * goldbachRailFactor (P_M \ P_s) := by
      unfold goldbachRailFactor; rw [← Finset.prod_sdiff Finset.inter_subset_right, mul_comm,
        show P_M \ (P_s ∩ P_M) = P_M \ P_s from by ext p; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto]
    have hsplit_Ps : goldbachRailFactor P_s = goldbachRailFactor (P_s \ P_M) * goldbachRailFactor (P_s ∩ P_M) := by
      unfold goldbachRailFactor; rw [← Finset.prod_sdiff Finset.inter_subset_left,
        show P_s \ (P_s ∩ P_M) = P_s \ P_M from by ext p; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto]
    have hfac : goldbachWheelEta P_s M / singularSeriesOdd P_M = goldbachRailFactor P_s * goldbachRailFactor (P_M \ P_s) := by
      have heta : goldbachWheelEta P_s M = goldbachRailFactor (P_s \ P_M) := by unfold goldbachWheelEta goldbachRailFactor; rw [hfil_eq]
      rw [div_eq_mul_inv, hsing_eq, heta, hsplit_PM, hsplit_Ps]; ring
    have hPs_nn : 0 ≤ goldbachRailFactor P_s := Finset.prod_nonneg fun p hp => (hf_pos p (hPs p hp)).1.le
    have htail_le1 : goldbachRailFactor (P_M \ P_s) ≤ 1 :=
      rat_prod_le_one (P_M \ P_s) _ (fun p hp => (hf_pos p (hPM p (Finset.mem_sdiff.mp hp).1)).1.le)
        (fun p hp => (hf_pos p (hPM p (Finset.mem_sdiff.mp hp).1)).2)
    exact ⟨hfac, by rw [hfac]; exact mul_nonneg hPs_nn (Finset.prod_nonneg fun p hp =>
        (hf_pos p (hPM p (Finset.mem_sdiff.mp hp).1)).1.le),
      by rw [hfac]; exact mul_le_of_le_one_right hPs_nn htail_le1⟩

def isUnit1Mod6 (M : ℕ) (x : ZMod M) : Prop := IsUnit x ∧ x.val % 6 = 1
def isSqUnit1Mod6 (M : ℕ) (x : ZMod M) : Prop := IsUnit x ∧ x.val % 6 = 1 ∧ IsSquare x

private lemma prime_unit_and_sqUnit_card {q : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q) :
    Nat.card { y : ZMod q // IsUnit y } = q - 1 ∧
    2 * Nat.card { y : ZMod q // IsUnit y ∧ IsSquare y } = q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hU : Nat.card { y : ZMod q // IsUnit y } = q - 1 := by
    classical
    rw [Nat.card_eq_fintype_card]
    let eSub : { y : ZMod q // IsUnit y } ≃ { y : ZMod q // y ∉ ({0} : Finset (ZMod q)) } :=
      Equiv.subtypeEquivRight fun y => by simp [isUnit_iff_ne_zero]
    rw [Fintype.card_congr eSub, Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_singleton, ZMod.card]
  have hodd : Odd q := Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left (by linarith))
  let sqMap : { y : ZMod q // IsUnit y } → { y : ZMod q // IsUnit y ∧ IsSquare y } :=
    fun y => ⟨y.1 * y.1, y.2.mul y.2, ⟨y.1, rfl⟩⟩
  have hfiber : ∀ z : { y : ZMod q // IsUnit y ∧ IsSquare y }, Nonempty ({ y // sqMap y = z } ≃ Bool) := by
    rintro ⟨z, hz_u, ⟨t, rfl⟩⟩
    have ht0 : t ≠ 0 := fun h0 => by rw [h0, mul_zero] at hz_u; exact not_isUnit_zero hz_u
    have htu : IsUnit t := isUnit_iff_ne_zero.mpr ht0
    have hne : t ≠ -t := ZMod.ne_neg_self hodd ht0
    refine ⟨⟨fun y => if y.1.1 = t then true else false,
      fun b => if b then ⟨⟨t, htu⟩, rfl⟩ else ⟨⟨-t, htu.neg⟩, Subtype.ext (by simp [sqMap])⟩,
      fun ⟨⟨y, _⟩, hy⟩ => ?_, fun b => by cases b <;> simp [hne.symm]⟩⟩
    rcases mul_eq_zero.mp (by linear_combination congrArg Subtype.val hy : (y - t) * (y + t) = 0) with hs | ha
    · have hyt : y = t := sub_eq_zero.mp hs
      simp [hyt]
    · have hynt : y = -t := eq_neg_of_add_eq_zero_left ha
      simp [hynt, hne.symm]
  have hcard_prod : Nat.card { y : ZMod q // IsUnit y } =
      Nat.card { y : ZMod q // IsUnit y ∧ IsSquare y } * 2 := by
    rw [Nat.card_congr ((Equiv.sigmaFiberEquiv sqMap).symm.trans
      (Equiv.sigmaEquivProdOfEquiv fun z => Classical.choice (hfiber z))), Nat.card_prod,
      show Nat.card Bool = 2 from by rw [Nat.card_eq_fintype_card, Fintype.card_bool]]
  exact ⟨hU, by linarith⟩

private lemma crt_unit1Mod6_step {M q : ℕ} (hM : 0 < M) (h6M : 6 ∣ M)
    (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hqM : ¬ q ∣ M) :
    Nat.card { x : ZMod (M * q) // isUnit1Mod6 (M * q) x } =
      (q - 1) * Nat.card { x : ZMod M // isUnit1Mod6 M x } ∧
    Nat.card { x : ZMod (M * q) // isSqUnit1Mod6 (M * q) x } =
      ((q - 1) / 2) * Nat.card { x : ZMod M // isSqUnit1Mod6 M x } := by
  have : NeZero M := ⟨hM.ne'⟩
  have : NeZero q := ⟨hq.pos.ne'⟩
  have : NeZero (M * q) := ⟨(Nat.mul_pos hM hq.pos).ne'⟩
  let e := ZMod.chineseRemainder (hq.coprime_iff_not_dvd.mpr hqM).symm
  have he_mod6 : ∀ x : ZMod (M * q), (e x).1.val % 6 = x.val % 6 := fun x => by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
    change ((x.val : ZMod M)).val % 6 = x.val % 6; rw [ZMod.val_natCast, Nat.mod_mod_of_dvd x.val h6M]
  have he_unit : ∀ x : ZMod (M * q), IsUnit x ↔ IsUnit (e x).1 ∧ IsUnit (e x).2 := fun x =>
    ⟨fun ⟨u, hu⟩ =>
      ⟨⟨⟨(e u.1).1, (e u⁻¹.1).1,
          by have h := congrArg (fun z => (e z).1) u.val_inv; rw [map_mul, map_one] at h; exact h,
          by have h := congrArg (fun z => (e z).1) u.inv_val; rw [map_mul, map_one] at h; exact h⟩, congrArg (fun z => (e z).1) hu⟩,
       ⟨⟨(e u.1).2, (e u⁻¹.1).2,
          by have h := congrArg (fun z => (e z).2) u.val_inv; rw [map_mul, map_one] at h; exact h,
          by have h := congrArg (fun z => (e z).2) u.inv_val; rw [map_mul, map_one] at h; exact h⟩, congrArg (fun z => (e z).2) hu⟩⟩,
     fun ⟨⟨u₁, h₁⟩, ⟨u₂, h₂⟩⟩ =>
      ⟨⟨e.symm (u₁.1, u₂.1), e.symm (u₁⁻¹.1, u₂⁻¹.1),
          by have hpr : (u₁.1, u₂.1) * (u₁⁻¹.1, u₂⁻¹.1) = 1 := Prod.ext u₁.val_inv u₂.val_inv
             rw [← map_mul, hpr, map_one],
          by have hpr : (u₁⁻¹.1, u₂⁻¹.1) * (u₁.1, u₂.1) = 1 := Prod.ext u₁.inv_val u₂.inv_val
             rw [← map_mul, hpr, map_one]⟩,
        by apply e.injective; rw [e.apply_symm_apply]; exact Prod.ext h₁ h₂⟩⟩
  have he_sq : ∀ x : ZMod (M * q), IsSquare x ↔ IsSquare (e x).1 ∧ IsSquare (e x).2 := fun x =>
    ⟨fun ⟨t, ht⟩ => ⟨⟨(e t).1, by rw [ht, map_mul]; rfl⟩, ⟨(e t).2, by rw [ht, map_mul]; rfl⟩⟩,
     fun ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ => ⟨e.symm (t₁, t₂), e.injective (by rw [map_mul, e.apply_symm_apply]; exact Prod.ext ht₁ ht₂)⟩⟩
  have heqU : { x : ZMod (M * q) // isUnit1Mod6 (M * q) x } ≃
      { a : ZMod M // isUnit1Mod6 M a } × { b : ZMod q // IsUnit b } :=
    { toFun := fun x => ⟨⟨(e x.1).1, ((he_unit x.1).mp x.2.1).1, (he_mod6 x.1).trans x.2.2⟩, ⟨(e x.1).2, ((he_unit x.1).mp x.2.1).2⟩⟩
      invFun := fun ab => ⟨e.symm (ab.1.1, ab.2.1), (he_unit _).mpr (by rw [e.apply_symm_apply]; exact ⟨ab.1.2.1, ab.2.2⟩),
        by rw [← he_mod6, e.apply_symm_apply]; exact ab.1.2.2⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun _ => Prod.ext (Subtype.ext (congrArg Prod.fst (e.apply_symm_apply _))) (Subtype.ext (congrArg Prod.snd (e.apply_symm_apply _))) }
  have heqSQ : { x : ZMod (M * q) // isSqUnit1Mod6 (M * q) x } ≃
      { a : ZMod M // isSqUnit1Mod6 M a } × { b : ZMod q // IsUnit b ∧ IsSquare b } :=
    { toFun := fun x => ⟨⟨(e x.1).1, ((he_unit x.1).mp x.2.1).1, (he_mod6 x.1).trans x.2.2.1, ((he_sq x.1).mp x.2.2.2).1⟩,
        ⟨(e x.1).2, ((he_unit x.1).mp x.2.1).2, ((he_sq x.1).mp x.2.2.2).2⟩⟩
      invFun := fun ab => ⟨e.symm (ab.1.1, ab.2.1), (he_unit _).mpr (by rw [e.apply_symm_apply]; exact ⟨ab.1.2.1, ab.2.2.1⟩),
        by rw [← he_mod6, e.apply_symm_apply]; exact ab.1.2.2.1, (he_sq _).mpr (by rw [e.apply_symm_apply]; exact ⟨ab.1.2.2.2, ab.2.2.2⟩)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun _ => Prod.ext (Subtype.ext (congrArg Prod.fst (e.apply_symm_apply _))) (Subtype.ext (congrArg Prod.snd (e.apply_symm_apply _))) }
  obtain ⟨hUq, hSQq⟩ := prime_unit_and_sqUnit_card hq hq3
  have hodd_q : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by linarith)
  have h2dvd_q : 2 ∣ q - 1 := ⟨q / 2, Nat.sub_eq_of_eq_add (by have := Nat.div_add_mod q 2; linarith)⟩
  have hSQq_val : Nat.card { b : ZMod q // IsUnit b ∧ IsSquare b } = (q - 1) / 2 :=
    Nat.eq_of_mul_eq_mul_left (by norm_num) (hSQq.trans (Nat.mul_div_cancel' h2dvd_q).symm)
  rw [Nat.card_congr heqU, Nat.card_prod, hUq, Nat.card_congr heqSQ, Nat.card_prod, hSQq_val]
  exact ⟨mul_comm _ _, mul_comm _ _⟩

private lemma mod24_unit1Mod6_counts :
    Nat.card { x : ZMod 24 // isUnit1Mod6 24 x } = 4 ∧ Nat.card { x : ZMod 24 // isSqUnit1Mod6 24 x } = 1 := by
  have h_mem : ∀ x : ZMod 24, x.val % 6 = 1 → x = 1 ∨ x = 7 ∨ x = 13 ∨ x = 19 := fun x hx => by
    have hlt := ZMod.val_lt x; have hdm := Nat.div_add_mod x.val 6; have hxv : x = (x.val : ZMod 24) := (ZMod.natCast_zmod_val x).symm
    have hq_lt : x.val / 6 < 4 := Nat.div_lt_of_lt_mul (by linarith)
    rcases Nat.eq_or_lt_of_le (Nat.zero_le (x.val / 6)) with h0 | hpos
    · left; rw [hxv, show x.val = 1 by linarith]; rfl
    · rcases Nat.eq_or_lt_of_le hpos with h1 | hgt1
      · right; left; rw [hxv, show x.val = 7 by linarith]; rfl
      · rcases Nat.eq_or_lt_of_le hgt1 with h2 | hgt2
        · right; right; left; rw [hxv, show x.val = 13 by linarith]; rfl
        · right; right; right; rw [hxv, show x.val = 19 by linarith]; rfl
  let fU : Fin 4 → { x : ZMod 24 // isUnit1Mod6 24 x } := fun i => match i with
    | ⟨0, _⟩ => ⟨1, isUnit_one, rfl⟩ | ⟨1, _⟩ => ⟨7, ⟨⟨7, 7, rfl, rfl⟩, rfl⟩, rfl⟩
    | ⟨2, _⟩ => ⟨13, ⟨⟨13, 13, rfl, rfl⟩, rfl⟩, rfl⟩ | ⟨3, _⟩ => ⟨19, ⟨⟨19, 19, rfl, rfl⟩, rfl⟩, rfl⟩
  have hfU_bij : Function.Bijective fU := by
    have hlt4 : ∀ k : ℕ, k < 4 → k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := fun k hk => by
      rcases k with _ | _ | _ | _ | k
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact False.elim (not_lt_of_ge (Nat.le_add_left 4 k) hk)
    refine ⟨fun ⟨i, hi⟩ ⟨j, hj⟩ hij => ?_, fun ⟨x, _, hx6⟩ => ?_⟩
    · have hv := congrArg (fun z : { x : ZMod 24 // isUnit1Mod6 24 x } => z.1.val) hij
      rcases hlt4 i hi with rfl | rfl | rfl | rfl <;>
        rcases hlt4 j hj with rfl | rfl | rfl | rfl <;>
        (try exact rfl) <;>
        (try exact False.elim ((by norm_num : (1 : ℕ) ≠ 7) (show (1 : ℕ) = 7 from hv))) <;> (try exact False.elim ((by norm_num : (1 : ℕ) ≠ 13) (show (1 : ℕ) = 13 from hv))) <;> (try exact False.elim ((by norm_num : (1 : ℕ) ≠ 19) (show (1 : ℕ) = 19 from hv))) <;>
        (try exact False.elim ((by norm_num : (7 : ℕ) ≠ 1) (show (7 : ℕ) = 1 from hv))) <;> (try exact False.elim ((by norm_num : (7 : ℕ) ≠ 13) (show (7 : ℕ) = 13 from hv))) <;> (try exact False.elim ((by norm_num : (7 : ℕ) ≠ 19) (show (7 : ℕ) = 19 from hv))) <;>
        (try exact False.elim ((by norm_num : (13 : ℕ) ≠ 1) (show (13 : ℕ) = 1 from hv))) <;> (try exact False.elim ((by norm_num : (13 : ℕ) ≠ 7) (show (13 : ℕ) = 7 from hv))) <;> (try exact False.elim ((by norm_num : (13 : ℕ) ≠ 19) (show (13 : ℕ) = 19 from hv))) <;>
        (try exact False.elim ((by norm_num : (19 : ℕ) ≠ 1) (show (19 : ℕ) = 1 from hv))) <;> (try exact False.elim ((by norm_num : (19 : ℕ) ≠ 7) (show (19 : ℕ) = 7 from hv))); exact False.elim ((by norm_num : (19 : ℕ) ≠ 13) (show (19 : ℕ) = 13 from hv))
    · rcases h_mem x hx6 with rfl | rfl | rfl | rfl
      · exact ⟨⟨0, by norm_num⟩, rfl⟩
      · exact ⟨⟨1, by norm_num⟩, rfl⟩
      · exact ⟨⟨2, by norm_num⟩, rfl⟩
      · exact ⟨⟨3, by norm_num⟩, rfl⟩
  have hnot_sq : ∀ r : ℕ, (r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7) → ¬ IsSquare (r : ZMod 24) := by
    rintro r hr ⟨t, ht⟩
    have ht_eq : ((t.val * t.val : ℕ) : ZMod 24) = (r : ZMod 24) := by push_cast; rw [ZMod.natCast_zmod_val, ← ht]
    have hmod8 : (t.val * t.val) % 8 = r % 8 := by
      rw [← Nat.mod_mod_of_dvd (t.val * t.val) (⟨3, rfl⟩ : 8 ∣ 24),
        (ZMod.natCast_eq_natCast_iff' _ _ 24).mp ht_eq, Nat.mod_mod_of_dvd r (⟨3, rfl⟩ : 8 ∣ 24)]
    rw [Nat.mul_mod] at hmod8; have hlt8 := Nat.mod_lt t.val (by norm_num : 0 < 8)
    generalize hk : t.val % 8 = k at hlt8 hmod8
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
    · rcases hr with h3 | h5 | h7 <;> [rw [h3] at hmod8; rw [h5] at hmod8; rw [h7] at hmod8] <;> norm_num at hmod8
    · rcases hr with h3 | h5 | h7 <;> [rw [h3] at hmod8; rw [h5] at hmod8; rw [h7] at hmod8] <;> norm_num at hmod8
    · rcases hr with h3 | h5 | h7 <;> [rw [h3] at hmod8; rw [h5] at hmod8; rw [h7] at hmod8] <;> norm_num at hmod8
    · rcases hr with h3 | h5 | h7 <;> [rw [h3] at hmod8; rw [h5] at hmod8; rw [h7] at hmod8] <;> norm_num at hmod8
    · rcases hr with h3 | h5 | h7 <;> [rw [h3] at hmod8; rw [h5] at hmod8; rw [h7] at hmod8] <;> norm_num at hmod8
    · rcases hr with h3 | h5 | h7 <;> [rw [h3] at hmod8; rw [h5] at hmod8; rw [h7] at hmod8] <;> norm_num at hmod8
    · rcases hr with h3 | h5 | h7 <;> [rw [h3] at hmod8; rw [h5] at hmod8; rw [h7] at hmod8] <;> norm_num at hmod8
    · rcases hr with h3 | h5 | h7 <;> [rw [h3] at hmod8; rw [h5] at hmod8; rw [h7] at hmod8] <;> norm_num at hmod8
    · exact absurd hlt8 (not_lt_of_ge (Nat.le_add_left 8 k))
  let : Unique { x : ZMod 24 // isSqUnit1Mod6 24 x } :=
    { default := ⟨1, isUnit_one, rfl, ⟨1, rfl⟩⟩
      uniq := fun ⟨x, _, hx6, hxsq⟩ => by
        rcases h_mem x hx6 with rfl | rfl | rfl | rfl
        · rfl
        · exact absurd hxsq (hnot_sq 7 (Or.inr (Or.inr rfl)))
        · exact absurd hxsq (hnot_sq 13 (Or.inr (Or.inl rfl)))
        · exact absurd hxsq (hnot_sq 19 (Or.inl rfl)) }
  exact ⟨by rw [← show Nat.card (Fin 4) = 4 from by rw [Nat.card_eq_fintype_card, Fintype.card_fin]]; exact (Nat.card_congr (Equiv.ofBijective fU hfU_bij)).symm, Nat.card_unique⟩

/-- **Progressive `M_N = 4 W_N` Square-Extinction `2^{-s}` Halving on the `1 mod 6` Rail (`G2.62.2b`):** -/
theorem progressive_4WN_unit1Mod6_squareExtinction_halving :
    (∀ (M q : ℕ), 0 < M → 6 ∣ M → Nat.Prime q → 3 ≤ q → ¬ q ∣ M →
      let U_M := Nat.card { x : ZMod M // isUnit1Mod6 M x }
      let SQ_M := Nat.card { x : ZMod M // isSqUnit1Mod6 M x }
      let U_Mq := Nat.card { x : ZMod (M * q) // isUnit1Mod6 (M * q) x }
      let SQ_Mq := Nat.card { x : ZMod (M * q) // isSqUnit1Mod6 (M * q) x }
      U_Mq = (q - 1) * U_M ∧ SQ_Mq = ((q - 1) / 2) * SQ_M ∧ 2 * SQ_Mq * U_M = U_Mq * SQ_M ∧
      (0 < U_M → (SQ_Mq : ℚ) / (U_Mq : ℚ) = (1 / 2 : ℚ) * ((SQ_M : ℚ) / (U_M : ℚ)))) ∧
    (∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ 5 ≤ p) →
      let M_P := 4 * (6 * ∏ p ∈ P, p)
      let U_P := Nat.card { x : ZMod M_P // isUnit1Mod6 M_P x }
      let SQ_P := Nat.card { x : ZMod M_P // isSqUnit1Mod6 M_P x }
      0 < U_P ∧ 2 ^ (P.card + 2) * SQ_P = U_P ∧ (SQ_P : ℚ) / (U_P : ℚ) = 1 / ((2 : ℚ) ^ (P.card + 2))) := by
  refine ⟨fun M q hM h6M hq hq3 hqM => ?_, fun P hP => ?_⟩
  · dsimp only; obtain ⟨hU, hSQ⟩ := crt_unit1Mod6_step hM h6M hq hq3 hqM
    have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by linarith)
    have h2dvd : 2 ∣ q - 1 := ⟨q / 2, Nat.sub_eq_of_eq_add (by have := Nat.div_add_mod q 2; linarith)⟩
    have h2div : 2 * ((q - 1) / 2) = q - 1 := Nat.mul_div_cancel' h2dvd
    have hbal : 2 * Nat.card { x : ZMod (M * q) // isSqUnit1Mod6 (M * q) x } *
          Nat.card { x : ZMod M // isUnit1Mod6 M x } =
        Nat.card { x : ZMod (M * q) // isUnit1Mod6 (M * q) x } *
          Nat.card { x : ZMod M // isSqUnit1Mod6 M x } := by
      rw [hU, hSQ, show 2 * ((q - 1) / 2 * Nat.card { x : ZMod M // isSqUnit1Mod6 M x }) * Nat.card { x : ZMod M // isUnit1Mod6 M x } = (2 * ((q - 1) / 2)) * (Nat.card { x : ZMod M // isSqUnit1Mod6 M x } * Nat.card { x : ZMod M // isUnit1Mod6 M x }) by ring, h2div]; ring
    refine ⟨hU, hSQ, hbal, fun hpos => ?_⟩
    have hU_ne : (Nat.card { x : ZMod M // isUnit1Mod6 M x } : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hUMq_ne : (Nat.card { x : ZMod (M * q) // isUnit1Mod6 (M * q) x } : ℚ) ≠ 0 := by
      rw [hU]; exact_mod_cast (Nat.mul_pos (Nat.sub_pos_of_lt (by linarith : 1 < q)) hpos).ne'
    have hbalQ : 2 * (Nat.card { x : ZMod (M * q) // isSqUnit1Mod6 (M * q) x } : ℚ) *
          (Nat.card { x : ZMod M // isUnit1Mod6 M x } : ℚ) =
        (Nat.card { x : ZMod (M * q) // isUnit1Mod6 (M * q) x } : ℚ) *
          (Nat.card { x : ZMod M // isSqUnit1Mod6 M x } : ℚ) := by exact_mod_cast hbal
    field_simp [hU_ne, hUMq_ne]; linarith
  · induction P using Finset.induction_on with
    | empty =>
      dsimp only; rw [show 4 * (6 * ∏ p ∈ (∅ : Finset ℕ), p) = 24 from by simp,
        Finset.card_empty, mod24_unit1Mod6_counts.1, mod24_unit1Mod6_counts.2]; norm_num
    | @insert q s hqs ih =>
      have hs : ∀ p ∈ s, p.Prime ∧ 5 ≤ p := fun p hp => hP p (Finset.mem_insert_of_mem hp)
      obtain ⟨hU_pos, hpow_s, _⟩ := ih hs; obtain ⟨hq_pr, hq5⟩ := hP q (Finset.mem_insert_self q s)
      have hMs_pos : 0 < 4 * (6 * ∏ p ∈ s, p) :=
        Nat.mul_pos (by norm_num) (Nat.mul_pos (by norm_num) (Finset.prod_pos fun p hp => (hs p hp).1.pos))
      have h6Ms : 6 ∣ 4 * (6 * ∏ p ∈ s, p) := ⟨4 * ∏ p ∈ s, p, by ring⟩
      have hq_ndvd : ¬ q ∣ 4 * (6 * ∏ p ∈ s, p) := fun hdvd => by
        rcases hq_pr.dvd_mul.mp hdvd with h4 | h6p
        · have : q ≤ 4 := Nat.le_of_dvd (by norm_num) h4; linarith
        · rcases hq_pr.dvd_mul.mp h6p with h6 | hp
          · have hq_le6 : q ≤ 6 := Nat.le_of_dvd (by norm_num) h6
            rcases Nat.eq_or_lt_of_le hq5 with rfl | hq6
            · exact absurd h6 (by norm_num)
            · have : q = 6 := by linarith
              subst this; exact absurd hq_pr (by norm_num)
          · obtain ⟨p, hps, hqp⟩ := (hq_pr.prime.dvd_finsetProd_iff id).mp hp
            exact hqs (((Nat.prime_dvd_prime_iff_eq hq_pr (hs p hps).1).mp hqp) ▸ hps)
      have hM_ins : 4 * (6 * ∏ p ∈ insert q s, p) = (4 * (6 * ∏ p ∈ s, p)) * q := by rw [Finset.prod_insert hqs]; ring
      obtain ⟨hU_step, hSQ_step⟩ := crt_unit1Mod6_step hMs_pos h6Ms hq_pr (by linarith) hq_ndvd
      dsimp only; rw [hM_ins, hU_step, hSQ_step, Finset.card_insert_of_notMem hqs]
      have hU_ins_pos := Nat.mul_pos (Nat.sub_pos_of_lt (by linarith : 1 < q)) hU_pos
      have hodd : q % 2 = 1 := hq_pr.eq_two_or_odd.resolve_left (by linarith)
      have h2dvd : 2 ∣ q - 1 := ⟨q / 2, Nat.sub_eq_of_eq_add (by have := Nat.div_add_mod q 2; linarith)⟩
      have h2div : 2 * ((q - 1) / 2) = q - 1 := Nat.mul_div_cancel' h2dvd
      have hpow_ins : 2 ^ (s.card + 1 + 2) * (((q - 1) / 2) * Nat.card { x : ZMod (4 * (6 * ∏ p ∈ s, p)) // isSqUnit1Mod6 _ x }) =
          (q - 1) * Nat.card { x : ZMod (4 * (6 * ∏ p ∈ s, p)) // isUnit1Mod6 _ x } := by
        rw [show s.card + 1 + 2 = (s.card + 2) + 1 by ring, pow_succ]
        set sqCard := Nat.card { x : ZMod (4 * (6 * ∏ p ∈ s, p)) // isSqUnit1Mod6 _ x }; set uCard := Nat.card { x : ZMod (4 * (6 * ∏ p ∈ s, p)) // isUnit1Mod6 _ x }
        rw [show (2 ^ (s.card + 2) * 2) * (((q - 1) / 2) * sqCard) = (2 * ((q - 1) / 2)) * (2 ^ (s.card + 2) * sqCard) by ring, h2div]
        dsimp only [sqCard, uCard]; rw [hpow_s]
      refine ⟨hU_ins_pos, hpow_ins, ?_⟩
      have hU_ne : (((q - 1) * Nat.card { x : ZMod (4 * (6 * ∏ p ∈ s, p)) // isUnit1Mod6 _ x } : ℕ) : ℚ) ≠ 0 := by
        exact_mod_cast hU_ins_pos.ne'
      rw [div_eq_div_iff hU_ne (by positivity : (2 : ℚ) ^ (s.card + 1 + 2) ≠ 0), one_mul, mul_comm]; exact_mod_cast hpow_ins

-- ============================================================================
-- SECTION 3: TWO-BANK RATCHET, COARSE-RESERVE IFF & CHIRAL VOID COLLAPSE
-- ============================================================================

def inHeldBank (E a : ℕ) : Prop := Nat.Prime a ∧ Nat.Prime (E - a)
def inReleasedBank (E d a : ℕ) : Prop := Nat.Prime a ∧ ¬ Nat.Prime (E - a) ∧ Nat.Coprime (E - a) d
def chiralSign4Z (a : ℕ) : ℤ := if a % 4 = 1 then 1 else if a % 4 = 3 then -1 else 0
def upperFirstOwnerCount (E a : ℕ) : ℕ :=
  if a ≤ E ∧ 2 ≤ E - a then ((Finset.Icc 2 (Nat.sqrt (E - a))).filter (fun q => IsFirstOwner (E - a) q)).card else 0

private lemma upperFirstOwnerCount_dichotomy {E a : ℕ} (haE : a ≤ E) (h2 : 2 ≤ E - a) :
    (upperFirstOwnerCount E a = 0 ↔ Nat.Prime (E - a)) ∧
    (upperFirstOwnerCount E a = 1 ↔ ¬ Nat.Prime (E - a)) ∧
    (upperFirstOwnerCount E a = 0 ∨ upperFirstOwnerCount E a = 1) := by
  set n := E - a
  have hunf : upperFirstOwnerCount E a = ((Finset.Icc 2 (Nat.sqrt n)).filter (fun q => IsFirstOwner n q)).card := by
    unfold upperFirstOwnerCount; simp [haE, h2, n]
  rw [hunf]; by_cases hpr : Nat.Prime n
  · have hempty : (Finset.Icc 2 (Nat.sqrt n)).filter (fun q => IsFirstOwner n q) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro q hq hfo
      have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
      have hsq := Nat.le_sqrt.mp (Finset.mem_Icc.mp hq).2
      rcases hpr.eq_one_or_self_of_dvd q hfo.2.1 with rfl | rfl
      · linarith
      · have : 2 * n ≤ n * n := Nat.mul_le_mul_right n h2; linarith
    rw [hempty, Finset.card_empty]; simp [hpr]
  · have hsing : (Finset.Icc 2 (Nat.sqrt n)).filter (fun q => IsFirstOwner n q) = {n.minFac} := by
      ext q; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hq2, _⟩, hfo⟩
        have hle1 : n.minFac ≤ q := Nat.minFac_le_of_dvd hq2 hfo.2.1
        have hle2 : q ≤ n.minFac := by
          by_contra hlt; exact hfo.2.2 n.minFac (Nat.minFac_prime (by linarith)).two_le (Nat.lt_of_not_le hlt) (Nat.minFac_dvd n)
        exact le_antisymm hle2 hle1
      · rintro rfl; have hp_mf : n.minFac.Prime := Nat.minFac_prime (by linarith)
        exact ⟨⟨hp_mf.two_le, Nat.le_sqrt.mpr (by rw [← sq]; exact Nat.minFac_sq_le_self (by linarith) hpr)⟩,
          ⟨hp_mf.two_le, Nat.minFac_dvd n, fun j hj hlt hd => by have := Nat.minFac_le_of_dvd hj hd; linarith⟩⟩
    rw [hsing, Finset.card_singleton]; simp [hpr]

/-- **Two-Bank (`Held ∪ Released`) Ratchet Completeness, Coarse-Reserve `iff`,
    Partition-Refinement Monotonicity & Degree-`{0,1}` Chiral Void Collapse (`G2.62.3`):** -/
theorem goldbach_twoBank_ratchet_coarseReserve_iff_refinement_and_chiralVoid_collapse :
    (∀ (E d a : ℕ), a ≤ E → Nat.Prime a → Nat.Prime (E + d - a) →
      (∀ p : ℕ, p.Prime → p ∣ d → p < E + d - a) →
      Nat.Coprime (E - a) d ∧ (inHeldBank E a ∨ inReleasedBank E d a) ∧
      ¬ (inHeldBank E a ∧ inReleasedBank E d a)) ∧
    (∀ (W_old W_new Exit Enter : Finset ℕ),
      Exit ⊆ W_old → Disjoint (W_old \ Exit) Enter → W_new = (W_old \ Exit) ∪ Enter →
      W_new.card + Exit.card = W_old.card + Enter.card) ∧
    (∀ {β : Type*} (Buckets : Finset β) (h v : β → ℕ),
      (0 < ∑ b ∈ Buckets, (h b - v b) ↔ ∃ b ∈ Buckets, v b < h b)) ∧
    (∀ {β γ : Type*} (Buckets : Finset β) (Sub : β → Finset γ) (h_c v_c : β → ℕ) (h_f v_f : γ → ℕ),
      (∀ b ∈ Buckets, h_c b ≤ ∑ s ∈ Sub b, h_f s) → (∀ b ∈ Buckets, ∑ s ∈ Sub b, v_f s ≤ v_c b) →
      ∑ b ∈ Buckets, (h_c b - v_c b) ≤ ∑ b ∈ Buckets, ∑ s ∈ Sub b, (h_f s - v_f s)) ∧
    (∀ (E : ℕ) (P_E : Finset ℕ) (u : ℤ), (∀ a ∈ P_E, a ≤ E ∧ 2 ≤ E - a) →
      (∀ a ∈ P_E, upperFirstOwnerCount E a = 0 ∨ upperFirstOwnerCount E a = 1) ∧
      ∑ a ∈ P_E, chiralSign4Z a * u ^ (upperFirstOwnerCount E a) =
        (∑ a ∈ P_E.filter (fun a => Nat.Prime (E - a)), chiralSign4Z a) +
        (∑ a ∈ P_E.filter (fun a => ¬ Nat.Prime (E - a)), chiralSign4Z a) * u) ∧
    (∀ (s_L s_U : ℤ), (s_L = 0 ∨ s_L = 1) → (s_U = 0 ∨ s_U = 1) →
      (s_L + s_U - s_L * s_U = if (s_L = 1 ∨ s_U = 1) then 1 else 0) ∧
      ((1 - s_L) * (1 - s_U) = 1 - (s_L + s_U - s_L * s_U))) := by
  refine ⟨fun E d a haE ha_pr hF_pr hpd => ?_, fun W_old W_new Exit Enter hEx hDisj hEq => ?_,
    fun Buckets h v => ?_, fun Buckets Sub h_c v_c h_f v_f hhc hvc => ?_, fun E P_E u hPE => ?_, fun s_L s_U hsL hsU => ?_⟩
  · have hcop : Nat.Coprime (E - a) d := by
      unfold Nat.Coprime; set g := Nat.gcd (E - a) d
      have hg_F : g ∣ E + d - a := by rw [Nat.sub_add_comm haE]; exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      rcases hF_pr.eq_one_or_self_of_dvd g hg_F with h1 | hF
      · exact h1
      · exfalso; exact lt_irrefl _ (hpd (E + d - a) hF_pr (hF ▸ Nat.gcd_dvd_right _ _))
    refine ⟨hcop, ?_, fun ⟨h1, h2⟩ => h2.2.1 h1.2⟩
    by_cases hEa : Nat.Prime (E - a)
    · exact Or.inl ⟨ha_pr, hEa⟩
    · exact Or.inr ⟨ha_pr, hEa, hcop⟩
  · have h1 := Finset.card_sdiff_add_card_inter W_old Exit
    rw [Finset.inter_eq_right.mpr hEx] at h1; rw [hEq, Finset.card_union_of_disjoint hDisj]; linarith
  · exact ⟨fun hpos => by
        by_contra hnone
        have h0 : ∑ b ∈ Buckets, (h b - v b) = 0 := Finset.sum_eq_zero fun b hb => by
          have : ¬ v b < h b := fun hlt => hnone ⟨b, hb, hlt⟩
          exact Nat.sub_eq_zero_of_le (Nat.le_of_not_lt this)
        linarith,
      fun ⟨b, hb, hlt⟩ => Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨b, hb, Nat.sub_pos_of_lt hlt⟩⟩
  · refine Finset.sum_le_sum fun b hb => ?_
    have h1 := hhc b hb; have h2 := hvc b hb
    have hZ : ((∑ s ∈ Sub b, h_f s : ℕ) : ℤ) - ((∑ s ∈ Sub b, v_f s : ℕ) : ℤ) ≤
        ((∑ s ∈ Sub b, (h_f s - v_f s) : ℕ) : ℤ) := by
      push_cast; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      by_cases hle : v_f s ≤ h_f s
      · rw [Nat.cast_sub hle]
      · have h0 : h_f s - v_f s = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_le hle))
        have hleZ : (h_f s : ℤ) ≤ (v_f s : ℤ) := by exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_le hle)
        rw [h0, Nat.cast_zero]; linarith
    refine Nat.sub_le_iff_le_add.mpr ?_
    have h1Z : (h_c b : ℤ) ≤ ((∑ s ∈ Sub b, h_f s : ℕ) : ℤ) := by exact_mod_cast h1
    have h2Z : ((∑ s ∈ Sub b, v_f s : ℕ) : ℤ) ≤ (v_c b : ℤ) := by exact_mod_cast h2
    have hleZ : (h_c b : ℤ) ≤ ((∑ s ∈ Sub b, (h_f s - v_f s) : ℕ) : ℤ) + (v_c b : ℤ) := by linarith
    exact_mod_cast hleZ
  · refine ⟨fun a ha => (upperFirstOwnerCount_dichotomy (hPE a ha).1 (hPE a ha).2).2.2, ?_⟩
    have h0 : ∑ a ∈ P_E.filter (fun a => Nat.Prime (E - a)), chiralSign4Z a * u ^ upperFirstOwnerCount E a =
        ∑ a ∈ P_E.filter (fun a => Nat.Prime (E - a)), chiralSign4Z a :=
      Finset.sum_congr rfl fun a ha => by
        have haP := Finset.mem_filter.mp ha
        rw [(upperFirstOwnerCount_dichotomy (hPE a haP.1).1 (hPE a haP.1).2).1.mpr haP.2, pow_zero, mul_one]
    have h1 : ∑ a ∈ P_E.filter (fun a => ¬ Nat.Prime (E - a)), chiralSign4Z a * u ^ upperFirstOwnerCount E a =
        (∑ a ∈ P_E.filter (fun a => ¬ Nat.Prime (E - a)), chiralSign4Z a) * u := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a ha => by
        have haP := Finset.mem_filter.mp ha
        rw [(upperFirstOwnerCount_dichotomy (hPE a haP.1).1 (hPE a haP.1).2).2.1.mpr haP.2, pow_one]
    rw [← Finset.sum_filter_add_sum_filter_not P_E (fun a => Nat.Prime (E - a)), h0, h1]
  · rcases hsL with rfl | rfl <;> rcases hsU with rfl | rfl <;> simp

-- ============================================================================
-- SECTION 4: PURE-`ℕ` RECURSIVE `LucasCert` RECEIVER & BATCH 23 `GB-GUARD-21`
-- ============================================================================

def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | k + 1, a, e, m =>
    if e == 0 then 1 % m
    else let half := powModAux k ((a * a) % m) (e / 2) m
         if e % 2 == 0 then half else (a * half) % m

def powMod (a e m : ℕ) : ℕ := powModAux e a e m

private lemma powModAux_eq : ∀ (k a e m : ℕ), e ≤ k → powModAux k a e m = (a ^ e) % m
  | 0, a, e, m, h => by rcases Nat.le_zero.mp h with rfl; simp [powModAux]
  | k + 1, a, e, m, h => by
    unfold powModAux; by_cases he : e = 0
    · simp [he]
    · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]
      have hpow_sq : ((a * a) % m) ^ (e / 2) % m = (a ^ (2 * (e / 2))) % m := by
        rw [← Nat.pow_mod, ← pow_two, ← pow_mul]
      rw [powModAux_eq k ((a * a) % m) (e / 2) m (Nat.le_of_lt_succ ((Nat.div_lt_self (Nat.pos_of_ne_zero he) (by norm_num : 1 < 2)).trans_le h)), hpow_sq]
      by_cases hev : e % 2 = 0
      · simp only [beq_iff_eq.mpr hev, ↓reduceIte]; rw [show 2 * (e / 2) = e from Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hev)]
      · simp only [beq_false_of_ne hev, Bool.false_eq_true, ↓reduceIte]
        have hdiv := Nat.div_add_mod e 2
        have hmod1 : e % 2 = 1 := (Nat.mod_two_eq_zero_or_one e).resolve_left hev
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ', show 2 * (e / 2) + 1 = e by linarith]

theorem powMod_eq_pow_mod (a e m : ℕ) : powMod a e m = (a ^ e) % m :=
  powModAux_eq e a e m le_rfl

inductive LucasCert : Type
  | two : LucasCert
  | node (p g : ℕ) (factors : List (LucasCert × ℕ)) : LucasCert
  deriving Repr

def LucasCert.target : LucasCert → ℕ
  | .two => 2
  | .node p _ _ => p

mutual
  def LucasCert.verify : LucasCert → Bool
    | .two => true
    | .node p g factors =>
      !(p == 0 || p == 1) && ((factors.map (fun ce => ce.1.target ^ ce.2)).prod == p - 1) &&
      verifyFactors factors && (powMod g (p - 1) p == 1) &&
      factors.all (fun ce => !(powMod g ((p - 1) / ce.1.target) p == 1))

  def verifyFactors : List (LucasCert × ℕ) → Bool
    | [] => true
    | (c, e) :: rest => !(e == 0) && c.verify && verifyFactors rest
end

private lemma verifyFactors_sound : ∀ (factors : List (LucasCert × ℕ)),
    (∀ ce ∈ factors, Nat.Prime ce.1.target) → ∀ q : ℕ, q.Prime →
    q ∣ (factors.map (fun ce => ce.1.target ^ ce.2)).prod → ∃ ce ∈ factors, ce.1.target = q := by
  intro factors hpr q hq hdvd; induction factors with
  | nil => simp only [List.map_nil, List.prod_nil] at hdvd; exact absurd hdvd hq.not_dvd_one
  | cons ce rest ih =>
    rcases ce with ⟨c, e⟩; simp only [List.map_cons, List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with hleft | hright
    · exact ⟨(c, e), List.mem_cons_self .., ((Nat.prime_dvd_prime_iff_eq hq (hpr _ (List.mem_cons_self ..))).mp (hq.dvd_of_dvd_pow hleft)).symm⟩
    · obtain ⟨ce', hmem', heq'⟩ := ih (fun x hx => hpr x (List.mem_cons_of_mem _ hx)) hright
      exact ⟨ce', List.mem_cons_of_mem _ hmem', heq'⟩

private lemma sizeOf_mem_list_lt {α : Type*} [SizeOf α] {a : α} : ∀ {l : List α}, a ∈ l → sizeOf a < sizeOf l
  | [], h => by cases h
  | x :: xs, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · have hxs0 := Nat.zero_le (sizeOf xs); simp; linarith
    · have := sizeOf_mem_list_lt hmem; have hx0 := Nat.zero_le (sizeOf x); simp; linarith

private lemma lucasCert_verify_prime_aux : ∀ (n : ℕ) (cert : LucasCert),
    sizeOf cert ≤ n → cert.verify = true → Nat.Prime cert.target := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro cert hsz h; cases cert with
    | two => exact Nat.prime_two
    | node p g factors =>
      unfold LucasCert.verify at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne,
        beq_iff_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨⟨hp0, hp1_ne⟩, hprod⟩, hvf⟩, hfermat⟩, hord⟩ := h
      have hp1 : 1 < p := by
        rcases p with _ | _ | p
        · exact absurd rfl hp0
        · exact absurd rfl hp1_ne
        · exact Nat.succ_lt_succ (Nat.succ_pos _)
      have : NeZero p := ⟨hp0⟩
      have hsub_pr : ∀ ce ∈ factors, Nat.Prime ce.1.target := by
        have aux : ∀ (fs : List (LucasCert × ℕ)), (∀ x ∈ fs, x ∈ factors) → verifyFactors fs = true → ∀ x ∈ fs, Nat.Prime x.1.target := by
          intro fs hmem_fs hfs x hx; induction fs with
          | nil => cases hx
          | cons y ys ihy =>
            rcases y with ⟨yc, ye⟩; simp only [verifyFactors, Bool.and_eq_true] at hfs
            rcases List.mem_cons.mp hx with rfl | hmem_ys
            · have hm := sizeOf_mem_list_lt (hmem_fs (yc, ye) (List.mem_cons_self ..))
              have hp0' := Nat.zero_le (sizeOf p); have hg0 := Nat.zero_le (sizeOf g)
              have hye0 := Nat.zero_le (sizeOf ye)
              exact ih (sizeOf yc) (by simp at hsz hm; linarith) yc le_rfl hfs.1.2
            · exact ihy (fun z hz => hmem_fs z (List.mem_cons_of_mem _ hz)) hfs.2 hmem_ys
        exact aux factors (fun _ hx => hx) hvf
      have ha : (g : ZMod p) ^ (p - 1) = 1 := by
        rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp1, ← powMod_eq_pow_mod]; exact hfermat
      have hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → (g : ZMod p) ^ ((p - 1) / q) ≠ 1 := by
        intro q hq hqdvd; rw [← hprod] at hqdvd
        obtain ⟨ce, hmem, hceq⟩ := verifyFactors_sound factors hsub_pr q hq hqdvd
        have hne1 : powMod g ((p - 1) / ce.1.target) p ≠ 1 := hord ce hmem
        rw [powMod_eq_pow_mod, hceq] at hne1
        intro h1; rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp1] at h1; exact hne1 h1
      exact lucas_primality p (g : ZMod p) ha hd

/-- **Pure-`ℕ` Recursive Lucas Primality Receiver Soundness (`G2.62.4a`):** -/
theorem lucasCert_verify_prime (cert : LucasCert) (h : cert.verify = true) : Nat.Prime cert.target :=
  lucasCert_verify_prime_aux (sizeOf cert) cert le_rfl h

def cert727 : LucasCert :=
  let c3 := LucasCert.node 3 2 [(LucasCert.two, 1)]
  let c5 := LucasCert.node 5 2 [(LucasCert.two, 2)]
  let c11 := LucasCert.node 11 2 [(LucasCert.two, 1), (c5, 1)]
  LucasCert.node 727 5 [(LucasCert.two, 1), (c3, 1), (c11, 2)]

theorem prime_727_via_lucasCert : Nat.Prime 727 := lucasCert_verify_prime cert727 rfl

/-- **Batch 23 `GB-GUARD-21` (`25!` Stock Loss `2/3 > 15/23` vs Cell Saturation `2/3 < 15/22`):** -/
theorem goldbach_batch23_guard21_stockLoss_vs_cellSaturation :
    (∃ (Buckets : Finset ℕ) (B : ℕ → Finset ℕ) (H D : Finset ℕ),
      (Buckets : Set ℕ).PairwiseDisjoint B ∧ H ⊆ Buckets.biUnion B ∧
      (∀ b ∈ Buckets, (H ∩ B b).Nonempty) ∧ Buckets.card = 3 ∧
      H.card = 24 ∧ (H ∩ D).card = 16 ∧ (H \ D).card = 8 ∧
      (let sat := Buckets.filter (fun b => (H ∩ B b).card = (H ∩ B b ∩ D).card)
       sat.card = 2 ∧ (sat.card : ℚ) / (Buckets.card : ℚ) = 2 / 3 ∧
       (sat.card : ℚ) / (Buckets.card : ℚ) < 15 / 22 ∧
       ((H ∩ D).card : ℚ) / (H.card : ℚ) = 2 / 3 ∧
       (15 : ℚ) / 23 < ((H ∩ D).card : ℚ) / (H.card : ℚ))) ∧
    ((2 : ℚ) / 3 < 15 / 22 ∧ (15 : ℚ) / 23 < 2 / 3 ∧
      (61 : ℚ) / 110 < 15 / 22 ∧ (61 : ℚ) / 111 < 15 / 23 ∧
      (3 : ℚ) / 5 < 15 / 22 ∧ (10 : ℚ) / 17 < 15 / 23 ∧
      (64 : ℚ) / 129 < 15 / 22 ∧ (64 : ℚ) / 129 < 15 / 23 ∧
      (12 : ℚ) / 19 < 15 / 22 ∧ (12 : ℚ) / 19 < 15 / 23 ∧
      (164 : ℚ) / 375 < 15 / 22 ∧ (165 : ℚ) / 379 < 15 / 23 ∧
      min 38 (min 3 (min 44 (min 7 (min 58 5)))) = 3 ∧ 0 < 3) := by
  refine ⟨⟨{0, 1, 2}, fun b => Finset.Ico (8 * b) (8 * b + 8), Finset.range 24, Finset.range 16,
      fun b₁ _ b₂ _ hne => by
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_Ico] at h1 h2
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have : 8 * b₁ + 8 ≤ 8 * b₂ := by linarith
          linarith
        · have : 8 * b₂ + 8 ≤ 8 * b₁ := by linarith
          linarith,
      fun x hx => by
        simp only [Finset.mem_range] at hx
        refine Finset.mem_biUnion.mpr ⟨x / 8, ?_, Finset.mem_Ico.mpr ⟨Nat.mul_div_le x 8, ?_⟩⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          have hq : x / 8 < 3 := Nat.div_lt_of_lt_mul (by linarith)
          rcases Nat.eq_or_lt_of_le (Nat.zero_le (x / 8)) with h0 | hpos
          · exact Or.inl h0.symm
          · rcases Nat.eq_or_lt_of_le hpos with h1 | _
            · exact Or.inr (Or.inl h1.symm)
            · exact Or.inr (Or.inr (by linarith))
        · have := Nat.div_add_mod x 8; have := Nat.mod_lt x (by norm_num : 0 < 8); linarith,
      fun b hb => by
        rcases (by simpa using hb : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl
        · exact ⟨0, Finset.mem_inter.mpr ⟨Finset.mem_range.mpr (by norm_num), Finset.mem_Ico.mpr ⟨le_rfl, by norm_num⟩⟩⟩
        · exact ⟨8, Finset.mem_inter.mpr ⟨Finset.mem_range.mpr (by norm_num), Finset.mem_Ico.mpr ⟨le_rfl, by norm_num⟩⟩⟩
        · exact ⟨16, Finset.mem_inter.mpr ⟨Finset.mem_range.mpr (by norm_num), Finset.mem_Ico.mpr ⟨le_rfl, by norm_num⟩⟩⟩,
      rfl, Finset.card_range 24,
      by rw [show Finset.range 24 ∩ Finset.range 16 = Finset.range 16 from by
        ext x; simp only [Finset.mem_inter, Finset.mem_range]; exact ⟨fun h => h.2, fun h => ⟨by linarith, h⟩⟩, Finset.card_range],
      by rw [show Finset.range 24 \ Finset.range 16 = Finset.Ico 16 24 from by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]
        exact ⟨fun ⟨h24, h16⟩ => ⟨Nat.le_of_not_lt h16, h24⟩, fun ⟨h16, h24⟩ => ⟨h24, Nat.not_lt_of_ge h16⟩⟩, Nat.card_Ico], ?_⟩, by norm_num⟩
  dsimp only
  have hsat_eq : ({0, 1, 2} : Finset ℕ).filter (fun b =>
      (Finset.range 24 ∩ Finset.Ico (8 * b) (8 * b + 8)).card =
      (Finset.range 24 ∩ Finset.Ico (8 * b) (8 * b + 8) ∩ Finset.range 16).card) = {0, 1} := by
    ext b; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | rfl, heq⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso
        rw [show Finset.range 24 ∩ Finset.Ico 16 24 = Finset.Ico 16 24 from by
            ext x; simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_Ico]; exact ⟨fun h => h.2, fun h => ⟨by linarith, h⟩⟩,
          show Finset.Ico 16 24 ∩ Finset.range 16 = ∅ from by
            ext x; simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_Ico, Finset.notMem_empty]
            exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => absurd h2 (not_lt_of_ge h1), False.elim⟩,
          Nat.card_Ico, Finset.card_empty] at heq; linarith
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, congrArg Finset.card (by
          ext x; simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_Ico]
          exact ⟨fun h => ⟨h, by linarith⟩, fun h => h.1⟩)⟩
      · exact ⟨Or.inr (Or.inl rfl), congrArg Finset.card (by
          ext x; simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_Ico]
          exact ⟨fun h => ⟨h, by linarith⟩, fun h => h.1⟩)⟩
  rw [hsat_eq, show ({0, 1} : Finset ℕ).card = 2 from rfl, show ({0, 1, 2} : Finset ℕ).card = 3 from rfl,
    Finset.card_range 24, show (Finset.range 24 ∩ Finset.range 16).card = 16 from by
      rw [show Finset.range 24 ∩ Finset.range 16 = Finset.range 16 from by
        ext x; simp only [Finset.mem_inter, Finset.mem_range]; exact ⟨fun h => h.2, fun h => ⟨by linarith, h⟩⟩, Finset.card_range]]
  norm_num

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch23GoldbachGeneralGcdF37AndTwoBankRatchet
