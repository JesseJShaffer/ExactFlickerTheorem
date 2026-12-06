module

public import PhaseFourGramPSD

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT

set_option autoImplicit false
@[expose] public section

def bandReverse (M : ℕ) (v : Fin M → ℚ) : Fin M → ℚ :=
  fun i => v i.rev

def bandEven (M : ℕ) (v : Fin M → ℚ) : Fin M → ℚ :=
  fun i => (v i + v i.rev) / 2

def bandOdd (M : ℕ) (v : Fin M → ℚ) : Fin M → ℚ :=
  fun i => (v i - v i.rev) / 2

theorem band_reverse_involutive (M : ℕ) (v : Fin M → ℚ) :
    bandReverse M (bandReverse M v) = v := by
  funext i
  simp [bandReverse]

theorem band_even_odd_reconstruct (M : ℕ) (v : Fin M → ℚ) :
    (fun i => bandEven M v i + bandOdd M v i) = v := by
  funext i
  dsimp [bandEven, bandOdd]
  ring

theorem band_even_reversal (M : ℕ) (v : Fin M → ℚ) (i : Fin M) :
    bandEven M v i.rev = bandEven M v i := by
  simp [bandEven, Fin.rev_rev, add_comm]

theorem band_odd_reversal (M : ℕ) (v : Fin M → ℚ) (i : Fin M) :
    bandOdd M v i.rev = -bandOdd M v i := by
  simp [bandOdd, Fin.rev_rev]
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

def bandCos {M : ℕ} {β : Type*} (C : β → Fin M → ℚ)
    (v : Fin M → ℚ) (b : β) : ℚ := ∑ i, C b i * v i

def bandSin {M : ℕ} {β : Type*} (S : β → Fin M → ℚ)
    (v : Fin M → ℚ) (b : β) : ℚ := ∑ i, S b i * v i

def bandEnergy {M : ℕ} {β : Type*} (B : Finset β)
    (C S : β → Fin M → ℚ) (v : Fin M → ℚ) : ℚ :=
  ∑ b ∈ B, ((bandCos C v b)^2 + (bandSin S v b)^2)

theorem band_energy_nonneg {M : ℕ} {β : Type*} (B : Finset β)
    (C S : β → Fin M → ℚ) (v : Fin M → ℚ) :
    0 ≤ bandEnergy B C S v := by
  unfold bandEnergy
  exact Finset.sum_nonneg (fun b hb => add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem band_cos_add {M : ℕ} {β : Type*} (C : β → Fin M → ℚ)
    (v w : Fin M → ℚ) (b : β) :
    bandCos C (fun i => v i + w i) b =
      bandCos C v b + bandCos C w b := by
  simp [bandCos, mul_add, Finset.sum_add_distrib]

theorem band_sin_add {M : ℕ} {β : Type*} (S : β → Fin M → ℚ)
    (v w : Fin M → ℚ) (b : β) :
    bandSin S (fun i => v i + w i) b =
      bandSin S v b + bandSin S w b := by
  simp [bandSin, mul_add, Finset.sum_add_distrib]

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
  intro b hb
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
  have hterm : 0 < (bandCos C o b)^2 + (bandSin S o b)^2 := by
    nlinarith [sq_nonneg (bandCos C o b), sq_pos_of_ne_zero hs]
  have hle := Finset.single_le_sum
    (s := B) (f := fun b => (bandCos C o b)^2 + (bandSin S o b)^2)
    (fun x hx => add_nonneg (sq_nonneg _) (sq_nonneg _)) hb
  unfold bandEnergy
  exact lt_of_lt_of_le hterm hle

theorem band_two_sided_contraction (D R : ℚ) :
    (0 < D + R ∧ 0 < D - R) ↔ |R| < D := by
  rw [abs_lt]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT
