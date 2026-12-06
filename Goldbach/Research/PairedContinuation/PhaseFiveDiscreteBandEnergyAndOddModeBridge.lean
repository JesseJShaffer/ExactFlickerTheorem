module

public import Goldbach.Research.PairedContinuation.SharedCofactorPolytopeSignedGramAndRun38Tail9Bridge

/-!
# `29-M1a` — Phase 5 Discrete Band Energy & Odd-Mode Detector Bridge

Pure-discrete (`ℕ`/`ℚ`, zero analytic imports, `LAW-4` / `LAW-5` clean) promotion of Astra's
sealed Phase 5 discrete band-energy and odd-mode visibility module:
1. Rational reversal involution (`bandReverse`), even/odd projectors (`bandEven`, `bandOdd`),
   exact reconstruction, reversal parities, zero DC on odd vectors, and even/odd inner-product
   orthogonality;
2. Cosine/sine band functionals (`bandCos`, `bandSin`), nonnegative `bandEnergy`, additivity,
   and exact even/odd band-energy decoupling (direct and projected);
3. Sine-separated strict odd-mode visibility (`0 < bandEnergy B C S o`), two-sided contraction
   `(0 < D + R ∧ 0 < D - R) ↔ |R| < D`, and the master bundle `PhaseFiveDiscreteBandEnergyBundle`.
-/

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PhaseFiveDiscreteBandEnergyAndOddModeBridge

open scoped BigOperators

set_option autoImplicit false
@[expose] public section

-- SECTION 1: RATIONAL REVERSAL INVOLUTION, EVEN/ODD DECOMPOSITION & ZERO-DC ORTHOGONALITY

/-- Physical index reversal `i ↦ i.rev` on rational length-`M` band vectors. -/
def bandReverse (M : ℕ) (v : Fin M → ℚ) : Fin M → ℚ :=
  fun i => v i.rev

/-- Reversal-even projection `i ↦ (v i + v i.rev) / 2` on `Fin M → ℚ`. -/
def bandEven (M : ℕ) (v : Fin M → ℚ) : Fin M → ℚ :=
  fun i => (v i + v i.rev) / 2

/-- Reversal-odd projection `i ↦ (v i - v i.rev) / 2` on `Fin M → ℚ`. -/
def bandOdd (M : ℕ) (v : Fin M → ℚ) : Fin M → ℚ :=
  fun i => (v i - v i.rev) / 2

theorem band_reverse_involutive (M : ℕ) (v : Fin M → ℚ) :
    bandReverse M (bandReverse M v) = v := by
  funext i
  dsimp only [bandReverse]
  rw [Fin.rev_rev]

theorem band_even_odd_reconstruct (M : ℕ) (v : Fin M → ℚ) :
    (fun i => bandEven M v i + bandOdd M v i) = v := by
  funext i
  dsimp only [bandEven, bandOdd]
  ring

theorem band_even_reversal (M : ℕ) (v : Fin M → ℚ) (i : Fin M) :
    bandEven M v i.rev = bandEven M v i := by
  dsimp only [bandEven]
  rw [Fin.rev_rev]
  ring

theorem band_odd_reversal (M : ℕ) (v : Fin M → ℚ) (i : Fin M) :
    bandOdd M v i.rev = -bandOdd M v i := by
  dsimp only [bandOdd]
  rw [Fin.rev_rev]
  ring

/-- Reindexing by the physical reversal cancels every odd DC mode. -/
theorem band_odd_dc_zero (M : ℕ) (v : Fin M → ℚ)
    (hv : ∀ i, v i.rev = -v i) :
    ∑ i, v i = 0 := by
  have hreindex : (∑ i : Fin M, v i.rev) = ∑ i, v i :=
    Equiv.sum_comp Fin.revPerm v
  have hneg : (∑ i : Fin M, v i.rev) = -(∑ i, v i) := by
    simp_rw [hv, Finset.sum_neg_distrib]
  linarith

theorem band_weight_odd_zero (M : ℕ) (w v : Fin M → ℚ)
    (hw : ∀ i, w i.rev = w i)
    (hv : ∀ i, v i.rev = -v i) :
    ∑ i, w i * v i = 0 := by
  have hreindex : (∑ i : Fin M, w i.rev * v i.rev) = ∑ i, w i * v i :=
    Equiv.sum_comp Fin.revPerm (fun i => w i * v i)
  have hneg : (∑ i : Fin M, w i.rev * v i.rev) = -(∑ i, w i * v i) := by
    simp_rw [hw, hv, mul_neg, Finset.sum_neg_distrib]
  linarith

theorem band_weight_even_zero (M : ℕ) (w v : Fin M → ℚ)
    (hw : ∀ i, w i.rev = -w i)
    (hv : ∀ i, v i.rev = v i) :
    ∑ i, w i * v i = 0 := by
  have hreindex : (∑ i : Fin M, w i.rev * v i.rev) = ∑ i, w i * v i :=
    Equiv.sum_comp Fin.revPerm (fun i => w i * v i)
  have hneg : (∑ i : Fin M, w i.rev * v i.rev) = -(∑ i, w i * v i) := by
    simp_rw [hw, hv, neg_mul, Finset.sum_neg_distrib]
  linarith

-- SECTION 2: DISCRETE BAND ENERGY, EVEN/ODD DECOUPLING & STRICT ODD-MODE VISIBILITY

/-- Discrete rational cosine-channel inner product at band index `b`. -/
def bandCos {M : ℕ} {β : Type*} (C : β → Fin M → ℚ)
    (v : Fin M → ℚ) (b : β) : ℚ := ∑ i, C b i * v i

/-- Discrete rational sine-channel inner product at band index `b`. -/
def bandSin {M : ℕ} {β : Type*} (S : β → Fin M → ℚ)
    (v : Fin M → ℚ) (b : β) : ℚ := ∑ i, S b i * v i

/-- Discrete rational two-channel band energy over a finite band set `B`. -/
def bandEnergy {M : ℕ} {β : Type*} (B : Finset β)
    (C S : β → Fin M → ℚ) (v : Fin M → ℚ) : ℚ :=
  ∑ b ∈ B, ((bandCos C v b) ^ 2 + (bandSin S v b) ^ 2)

theorem band_energy_nonneg {M : ℕ} {β : Type*} (B : Finset β)
    (C S : β → Fin M → ℚ) (v : Fin M → ℚ) :
    0 ≤ bandEnergy B C S v := by
  unfold bandEnergy
  exact Finset.sum_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem band_cos_add {M : ℕ} {β : Type*} (C : β → Fin M → ℚ)
    (v w : Fin M → ℚ) (b : β) :
    bandCos C (fun i => v i + w i) b =
      bandCos C v b + bandCos C w b := by
  simp only [bandCos, mul_add, Finset.sum_add_distrib]

theorem band_sin_add {M : ℕ} {β : Type*} (S : β → Fin M → ℚ)
    (v w : Fin M → ℚ) (b : β) :
    bandSin S (fun i => v i + w i) b =
      bandSin S v b + bandSin S w b := by
  simp only [bandSin, mul_add, Finset.sum_add_distrib]

theorem band_energy_even_odd_decouple {M : ℕ} {β : Type*}
    (B : Finset β) (C S : β → Fin M → ℚ)
    (hC : ∀ b i, C b i.rev = C b i)
    (hS : ∀ b i, S b i.rev = -S b i)
    (e o : Fin M → ℚ)
    (he : ∀ i, e i.rev = e i)
    (ho : ∀ i, o i.rev = -o i) :
    bandEnergy B C S (fun i => e i + o i) =
      bandEnergy B C S e + bandEnergy B C S o := by
  have hco (b : β) : bandCos C o b = 0 :=
    band_weight_odd_zero M (C b) o (hC b) ho
  have hse (b : β) : bandSin S e b = 0 :=
    band_weight_even_zero M (S b) e (hS b) he
  unfold bandEnergy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [band_cos_add, band_sin_add, hco, hse]
  ring

theorem band_energy_projected_decouple {M : ℕ} {β : Type*}
    (B : Finset β) (C S : β → Fin M → ℚ)
    (hC : ∀ b i, C b i.rev = C b i)
    (hS : ∀ b i, S b i.rev = -S b i)
    (v : Fin M → ℚ) :
    bandEnergy B C S v =
      bandEnergy B C S (bandEven M v) +
      bandEnergy B C S (bandOdd M v) := by
  conv_lhs => rw [← band_even_odd_reconstruct M v]
  exact band_energy_even_odd_decouple B C S hC hS
    (bandEven M v) (bandOdd M v)
    (band_even_reversal M v) (band_odd_reversal M v)

/-- A separating odd sine family detects every nonzero odd vector. -/
theorem band_odd_strict_visibility {M : ℕ} {β : Type*}
    (B : Finset β) (C S : β → Fin M → ℚ) (o : Fin M → ℚ)
    (ho : ∀ i, o i.rev = -o i)
    (hsep : ∀ w : Fin M → ℚ,
      (∀ i, w i.rev = -w i) → w ≠ 0 →
        ∃ b ∈ B, bandSin S w b ≠ 0)
    (hne : o ≠ 0) : 0 < bandEnergy B C S o := by
  obtain ⟨b, hb, hs⟩ := hsep o ho hne
  have hterm : 0 < (bandCos C o b) ^ 2 + (bandSin S o b) ^ 2 := by
    linarith [sq_nonneg (bandCos C o b), sq_pos_of_ne_zero hs]
  have hle := Finset.single_le_sum
    (s := B) (f := fun k => (bandCos C o k) ^ 2 + (bandSin S o k) ^ 2)
    (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) hb
  unfold bandEnergy
  exact lt_of_lt_of_le hterm hle

theorem band_two_sided_contraction (D R : ℚ) :
    (0 < D + R ∧ 0 < D - R) ↔ |R| < D := by
  rw [abs_lt]
  exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩

-- SECTION 3: MASTER BUNDLE (`def`, NOT `abbrev`, FOR `.olean` BUDGET)

/-- Compact `29-M1a` master summary bundle (`def`, not `abbrev`, zero universe parameters)
    packaging all `14` Phase 5 discrete band-energy and odd-mode visibility theorems. -/
def PhaseFiveDiscreteBandEnergyBundle : Prop :=
  (∀ (M : ℕ) (v : Fin M → ℚ),
    bandReverse M (bandReverse M v) = v ∧
    (fun i => bandEven M v i + bandOdd M v i) = v ∧
    (∀ i, bandEven M v i.rev = bandEven M v i) ∧
    (∀ i, bandOdd M v i.rev = -bandOdd M v i) ∧
    ((∀ i, v i.rev = -v i) → ∑ i, v i = 0)) ∧
  (∀ (M : ℕ) (w v : Fin M → ℚ),
    ((∀ i, w i.rev = w i) → (∀ i, v i.rev = -v i) → ∑ i, w i * v i = 0) ∧
    ((∀ i, w i.rev = -w i) → (∀ i, v i.rev = v i) → ∑ i, w i * v i = 0)) ∧
  (∀ (M : ℕ) (B : Finset ℕ) (C S : ℕ → Fin M → ℚ) (v w : Fin M → ℚ) (b : ℕ),
    0 ≤ bandEnergy B C S v ∧
    bandCos C (fun i => v i + w i) b = bandCos C v b + bandCos C w b ∧
    bandSin S (fun i => v i + w i) b = bandSin S v b + bandSin S w b ∧
    ((∀ k i, C k i.rev = C k i) → (∀ k i, S k i.rev = -S k i) →
      bandEnergy B C S v =
        bandEnergy B C S (bandEven M v) + bandEnergy B C S (bandOdd M v))) ∧
  (∀ (M : ℕ) (B : Finset ℕ) (C S : ℕ → Fin M → ℚ) (e o : Fin M → ℚ),
    (∀ k i, C k i.rev = C k i) → (∀ k i, S k i.rev = -S k i) →
    (∀ i, e i.rev = e i) → (∀ i, o i.rev = -o i) →
    bandEnergy B C S (fun i => e i + o i) = bandEnergy B C S e + bandEnergy B C S o) ∧
  (∀ (M : ℕ) (B : Finset ℕ) (C S : ℕ → Fin M → ℚ) (o : Fin M → ℚ),
    (∀ i, o i.rev = -o i) →
    (∀ w : Fin M → ℚ, (∀ i, w i.rev = -w i) → w ≠ 0 → ∃ b ∈ B, bandSin S w b ≠ 0) →
    o ≠ 0 → 0 < bandEnergy B C S o) ∧
  (∀ D R : ℚ, (0 < D + R ∧ 0 < D - R) ↔ |R| < D)

/-- Unconditional proof of `PhaseFiveDiscreteBandEnergyBundle`. -/
theorem phase_five_discrete_band_energy_bundle : PhaseFiveDiscreteBandEnergyBundle :=
  ⟨fun M v =>
      ⟨band_reverse_involutive M v, band_even_odd_reconstruct M v,
       band_even_reversal M v, band_odd_reversal M v, band_odd_dc_zero M v⟩,
   fun M w v => ⟨band_weight_odd_zero M w v, band_weight_even_zero M w v⟩,
   fun _ B C S v w b =>
      ⟨band_energy_nonneg B C S v, band_cos_add C v w b, band_sin_add S v w b,
       fun hC hS => band_energy_projected_decouple B C S hC hS v⟩,
   fun _ B C S e o hC hS he ho => band_energy_even_odd_decouple B C S hC hS e o he ho,
   fun _ B C S o ho hsep hne => band_odd_strict_visibility B C S o ho hsep hne,
   band_two_sided_contraction⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PhaseFiveDiscreteBandEnergyAndOddModeBridge
