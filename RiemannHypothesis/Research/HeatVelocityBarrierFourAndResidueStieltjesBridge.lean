module

public import RiemannHypothesis.Research.RiemannPhiLogConcavityAndShiftZeroInductionBridge
public import RiemannHypothesis.Research.WeilBandpassChannelAndHeatFlowDerivativeBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.HeatVelocityBarrierFourAndResidueStieltjesBridge

@[expose] public section
noncomputable section

open scoped BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.Riemann1859RealRootAndMellinChannelBridge
  (jensenPoly jensenPoly_succ_deg_recurrence)
open ExactFlickerTheorem.RiemannHypothesis.Research.RiemannPhiLogConcavityAndShiftZeroInductionBridge
  (nextMomentWall jensenPoly_shiftOne_split jensenPoly_succ_interlacing_roots_of_walls
    jensenPoly_pred_deg_roots_of_reciprocal_rolle)
open ExactFlickerTheorem.RiemannHypothesis.Research.WeilBandpassChannelAndHeatFlowDerivativeBridge
  (jensenHeatDeriv jensenPoly_heat_threeTerm_at_root)

/-!
# Run 21 `22-M1` — Universal Heat-Velocity Barrier `≡ 4`, Transport PDE & Residue Stieltjes Bridge
Quarantined pure-`ℝ` bridge reusing `21-M1` and `21-M3`: (1) universal heat-velocity barrier `≡ 4`;
(2) all-`(d, n)` 1st- & 2nd-order transport PDEs, velocity-gap-to-residue law (`v < 4 ↔ r > 0`) and
interlacing root propagation; (3) residue Hankel positivity, bidiagonal Cholesky positivity,
centered-variance ceiling, and reciprocal-Rolle off-seam persistence.
-/

/-! ## Section 1: Universal Heat-Velocity Barrier `≡ 4` (`Run 27 A1`) -/

/-- Pascal predecessor identity relating `J^{d-1, 0}` to `J^{d, 0}` and `J^{d-1, 1}` (`d ≥ 1`). -/
theorem pascal_jensenPoly_pred_eq (γ : ℕ → ℝ) (d : ℕ) (hd : 1 ≤ d) (x : ℝ) :
    (d : ℝ) * jensenPoly γ (d - 1) 0 x =
      (d : ℝ) * jensenPoly γ d 0 x - x * ((d : ℝ) * jensenPoly γ (d - 1) 1 x) := by
  cases d with
  | zero => exact absurd hd (Nat.not_succ_le_zero 0)
  | succ k =>
    simp only [Nat.add_sub_cancel]
    linear_combination -((k + 1 : ℕ) : ℝ) * jensenPoly_succ_deg_recurrence γ k 0 x

/-- Universal heat-velocity barrier `≡ 4` at every negative simple root `s < 0` of `J^{d, 0}`. -/
theorem heat_velocity_barrier_eq_four (γ : ℕ → ℝ) (d : ℕ) (hd : 1 ≤ d) (s : ℝ)
    (hs : s < 0) (hroot : jensenPoly γ d 0 s = 0) (hderiv : jensenPoly γ (d - 1) 1 s ≠ 0) :
    4 * (d : ℝ) * |jensenPoly γ (d - 1) 0 s| / ((-s) * |(d : ℝ) * jensenPoly γ (d - 1) 1 s|) = 4 := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hnspos : 0 < -s := neg_pos.mpr hs
  have hpas : (d : ℝ) * jensenPoly γ (d - 1) 0 s = (-s) * ((d : ℝ) * jensenPoly γ (d - 1) 1 s) := by
    have h := pascal_jensenPoly_pred_eq γ d hd s; rw [hroot] at h; linarith
  have habs : (d : ℝ) * |jensenPoly γ (d - 1) 0 s| = (-s) * |(d : ℝ) * jensenPoly γ (d - 1) 1 s| := by
    have h := congrArg abs hpas; rwa [abs_mul, abs_mul, abs_of_pos hdpos, abs_of_pos hnspos] at h
  have hden : (-s) * |(d : ℝ) * jensenPoly γ (d - 1) 1 s| ≠ 0 :=
    mul_ne_zero (ne_of_gt hnspos) (abs_ne_zero.mpr (mul_ne_zero (ne_of_gt hdpos) hderiv))
  rw [mul_assoc, habs, mul_div_cancel_right₀ 4 hden]

/-! ## Section 2: All-`(d, n)` Exact 1st- & 2nd-Order Transport PDE & Pole-Residue Interlacing -/

/-- Shifted first-order heat derivative polynomial `D_heat J^{d, n}(x)`. -/
def jensenHeatDerivShift (γ : ℕ → ℝ) (d n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1),
    (Nat.choose d j : ℝ) * ((4 * ((n + j : ℕ) : ℝ) + 2) * γ (n + j + 1)) * x ^ j

/-- At shift `n = 0`, `jensenHeatDerivShift` coincides with `21-M3.jensenHeatDeriv`. -/
theorem jensenHeatDerivShift_zero (γ : ℕ → ℝ) (d : ℕ) (x : ℝ) :
    jensenHeatDerivShift γ d 0 x = jensenHeatDeriv γ d x := by
  unfold jensenHeatDerivShift jensenHeatDeriv
  exact Finset.sum_congr rfl fun j _ => by simp

private theorem succ_mul_choose_pred (k j : ℕ) (hj : j ≤ k + 1) :
    ((k + 1 : ℕ) : ℝ) * (Nat.choose k j : ℝ) =
      (((k + 1 : ℕ) : ℝ) - (j : ℝ)) * (Nat.choose (k + 1) j : ℝ) := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · simp
  · have hle : j ≤ k := Nat.lt_succ_iff.mp hlt
    have h1 : (k + 1) * Nat.choose k j = (k + 1 - j) * Nat.choose (k + 1) j := by
      calc (k + 1) * Nat.choose k j = (k + 1) * Nat.choose k (k - j) := by rw [Nat.choose_symm hle]
        _ = Nat.choose (k + 1) (k - j + 1) * (k - j + 1) := Nat.add_one_mul_choose_eq k (k - j)
        _ = (k + 1 - j) * Nat.choose (k + 1) (k + 1 - j) := by rw [← Nat.sub_add_comm hle, mul_comm]
        _ = (k + 1 - j) * Nat.choose (k + 1) j := by rw [Nat.choose_symm hj]
    have h1R : ((k + 1 : ℕ) : ℝ) * (Nat.choose k j : ℝ) =
        ((k + 1 - j : ℕ) : ℝ) * (Nat.choose (k + 1) j : ℝ) := by exact_mod_cast h1
    rwa [Nat.cast_sub hj] at h1R

/-- Exact all-`(d, n)` first-order heat transport PDE (`d ≥ 1`). -/
theorem jensenPoly_transport_pde (γ : ℕ → ℝ) (d n : ℕ) (hd : 1 ≤ d) (x : ℝ) :
    jensenHeatDerivShift γ d n x + 4 * (d : ℝ) * jensenPoly γ (d - 1) (n + 1) x =
      (4 * (d : ℝ) + 4 * (n : ℝ) + 2) * jensenPoly γ d (n + 1) x := by
  cases d with
  | zero => exact absurd hd (Nat.not_succ_le_zero 0)
  | succ k =>
    unfold jensenHeatDerivShift jensenPoly; simp only [Nat.add_sub_cancel]
    have hpad : ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * γ (n + 1 + j) * x ^ j =
        ∑ j ∈ Finset.range (k + 2), (Nat.choose k j : ℝ) * γ (n + 1 + j) * x ^ j := by
      symm; rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]; simp
    rw [hpad, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hch := succ_mul_choose_pred k j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    rw [show n + j + 1 = n + 1 + j by ring]; push_cast at hch ⊢
    linear_combination (4 * γ (n + 1 + j) * x ^ j) * hch

/-- Exact second-order shift-`0` heat derivative polynomial `D_heat² J^{d, 0}(x)`. -/
def jensenHeatDeriv2 (γ : ℕ → ℝ) (d : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1),
    (Nat.choose d j : ℝ) * ((4 * (j : ℝ) + 2) * (4 * (j : ℝ) + 6) * γ (j + 2)) * x ^ j

/-- Exact all-`d` second-order heat transport PDE (`d ≥ 2`). -/
theorem jensenPoly_transport_pde_order2 (γ : ℕ → ℝ) (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    jensenHeatDeriv2 γ d x + 8 * (d : ℝ) * jensenHeatDerivShift γ (d - 1) 1 x +
      16 * (d : ℝ) * ((d : ℝ) - 1) * jensenPoly γ (d - 2) 2 x =
      (4 * (d : ℝ) + 2) * (4 * (d : ℝ) + 6) * jensenPoly γ d 2 x := by
  rcases d with _ | _ | k
  · exact absurd hd (by norm_num)
  · exact absurd hd (by norm_num)
  · unfold jensenHeatDeriv2 jensenHeatDerivShift jensenPoly
    simp only [show k + 1 + 1 - 1 = k + 1 from rfl, show k + 1 + 1 - 2 = k from rfl]
    have hpad1 : ∑ j ∈ Finset.range (k + 2),
        (Nat.choose (k + 1) j : ℝ) * ((4 * ((1 + j : ℕ) : ℝ) + 2) * γ (1 + j + 1)) * x ^ j =
        ∑ j ∈ Finset.range (k + 3),
        (Nat.choose (k + 1) j : ℝ) * ((4 * ((1 + j : ℕ) : ℝ) + 2) * γ (1 + j + 1)) * x ^ j := by
      symm; rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self (k + 1))]; simp
    have hpad2 : ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * γ (2 + j) * x ^ j =
        ∑ j ∈ Finset.range (k + 3), (Nat.choose k j : ℝ) * γ (2 + j) * x ^ j := by
      symm; rw [Finset.sum_range_succ, Finset.sum_range_succ,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k),
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self k))]; simp
    rw [hpad1, hpad2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hle2 : j ≤ k + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch1 := succ_mul_choose_pred (k + 1) j hle2
    have hch2 : ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * (Nat.choose k j : ℝ) =
        (((k + 2 : ℕ) : ℝ) - (j : ℝ)) * ((((k + 2 : ℕ) : ℝ) - 1) - (j : ℝ)) *
          (Nat.choose (k + 2) j : ℝ) := by
      rcases eq_or_lt_of_le hle2 with rfl | hlt2
      · rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self k))]; simp
      · have ha := succ_mul_choose_pred k j (Nat.lt_succ_iff.mp hlt2)
        rw [show (((k + 2 : ℕ) : ℝ) - 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring]
        linear_combination ((k + 2 : ℕ) : ℝ) * ha + (((k + 1 : ℕ) : ℝ) - (j : ℝ)) * hch1
    rw [show 1 + j + 1 = j + 2 by ring, show 2 + j = j + 2 by ring]; push_cast at hch1 hch2 ⊢
    linear_combination
      (8 * (4 * (j : ℝ) + 6) * γ (j + 2) * x ^ j) * hch1 + (16 * γ (j + 2) * x ^ j) * hch2

/-- Root heat-flow speed `v_k = -D_heat J^{d, 0}(s) / (d J^{d-1, 1}(s))`. -/
def rootHeatSpeed (γ : ℕ → ℝ) (d : ℕ) (s : ℝ) : ℝ :=
  -jensenHeatDeriv γ d s / ((d : ℝ) * jensenPoly γ (d - 1) 1 s)

/-- Pole residue `r_k = J^{d, 1}(s) / (d J^{d-1, 1}(s))` of `J^{d, 1} / J^{d, 0}` at a root `s`. -/
def rootResidue (γ : ℕ → ℝ) (d : ℕ) (s : ℝ) : ℝ :=
  jensenPoly γ d 1 s / ((d : ℝ) * jensenPoly γ (d - 1) 1 s)

/-- Exact velocity-gap-to-residue identity: `1 - v / 4 = (d + 1/2) * r`. -/
theorem velocity_gap_eq_residue (γ : ℕ → ℝ) (d : ℕ) (hd : 1 ≤ d) (s : ℝ)
    (hderiv : jensenPoly γ (d - 1) 1 s ≠ 0) :
    1 - rootHeatSpeed γ d s / 4 = ((d : ℝ) + 1 / 2) * rootResidue γ d s := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hden : (d : ℝ) * jensenPoly γ (d - 1) 1 s ≠ 0 := mul_ne_zero (ne_of_gt hdpos) hderiv
  have hpde := jensenPoly_transport_pde γ d 0 hd s
  rw [jensenHeatDerivShift_zero, Nat.cast_zero, mul_zero, add_zero, Nat.zero_add] at hpde
  unfold rootHeatSpeed rootResidue; field_simp [hden]; linarith

/-- Exact equivalence `rootHeatSpeed < 4 ↔ 0 < rootResidue` (no positivity requirement on speed). -/
theorem rootHeatSpeed_lt_four_iff_pos_residue (γ : ℕ → ℝ) (d : ℕ) (hd : 1 ≤ d) (s : ℝ)
    (hderiv : jensenPoly γ (d - 1) 1 s ≠ 0) :
    rootHeatSpeed γ d s < 4 ↔ 0 < rootResidue γ d s := by
  have hdpos : (0 : ℝ) < (d : ℝ) + 1 / 2 := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    linarith
  have hgap := velocity_gap_eq_residue γ d hd s hderiv
  exact ⟨fun hv => pos_of_mul_pos_right (by linarith) (le_of_lt hdpos),
    fun hr => by linarith [mul_pos hdpos hr]⟩

/-- Exact heat-three-term evaluation of `J^{d+1, 0}` at a root `s` of `J^{d, 0}` via `4 - v`. -/
theorem jensenPoly_succ_at_root_eq_heatSpeed_gap (γ : ℕ → ℝ) (d : ℕ) (hd : 1 ≤ d) (s : ℝ)
    (hroot : jensenPoly γ d 0 s = 0) (hderiv : jensenPoly γ (d - 1) 1 s ≠ 0) :
    (2 * (d : ℝ) + 1) * jensenPoly γ (d + 1) 0 s =
      (s / 2) * ((d : ℝ) * jensenPoly γ (d - 1) 1 s) * (4 - rootHeatSpeed γ d s) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hden : (d : ℝ) * jensenPoly γ (d - 1) 1 s ≠ 0 := mul_ne_zero (ne_of_gt hdpos) hderiv
  have h3 := jensenPoly_heat_threeTerm_at_root γ d hd s hroot
  have hpas := pascal_jensenPoly_pred_eq γ d hd s; rw [hroot] at hpas
  have hv : ((d : ℝ) * jensenPoly γ (d - 1) 1 s) * rootHeatSpeed γ d s = -jensenHeatDeriv γ d s :=
    mul_div_cancel₀ _ hden
  linear_combination h3 - 2 * hpas + (s / 2) * hv

private theorem neg_one_pow_pred_sub_mul {d i : ℕ} (hi : i < d) :
    (-1 : ℝ) ^ (d - 1 - i) * (-1 : ℝ) ^ d = (-1 : ℝ) ^ (i + 1) := by
  have h1 : (d - 1 - i) + i = d - 1 := Nat.sub_add_cancel (Nat.le_sub_one_of_lt hi)
  have h2 : (d - 1) + 1 = d := Nat.sub_add_cancel (Nat.zero_lt_of_lt hi)
  rw [← pow_add, show (d - 1 - i) + d = (i + 1) + 2 * (d - 1 - i) by linarith, pow_add, pow_mul]
  norm_num

/-- Positive residues at simple negative roots propagate `d + 1` interlacing negative roots to `J^{d+1, 0}`. -/
theorem jensenPoly_succ_interlacing_of_pos_residues {γ : ℕ → ℝ} {d : ℕ} (hd : 1 ≤ d)
    {s : Fin d → ℝ} (hmono : StrictMono s) (hneg : ∀ i, s i < 0)
    (hroots : ∀ i, jensenPoly γ d 0 (s i) = 0) (hγ0 : 0 < γ 0) (hlead : 0 < γ (d + 1))
    (hderivSign : ∀ i : Fin d, 0 < (-1 : ℝ) ^ (d - 1 - i.val) * ((d : ℝ) * jensenPoly γ (d - 1) 1 (s i)))
    (hres : ∀ i : Fin d, 0 < rootResidue γ d (s i)) :
    ∃ t : Fin (d + 1) → ℝ, StrictMono t ∧ (∀ j, t j < 0) ∧
      (∀ j, jensenPoly γ (d + 1) 0 (t j) = 0) ∧ (∀ i : Fin d, t i.castSucc < s i ∧ s i < t i.succ) := by
  have hwall_sign : ∀ i : Fin d,
      0 < (-1 : ℝ) ^ (i.val + 1) * (γ (d + 1) - nextMomentWall γ d (s i)) := fun i => by
    have hds := hderivSign i
    have hden_ne : (d : ℝ) * jensenPoly γ (d - 1) 1 (s i) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hds; exact lt_irrefl 0 hds
    have hpos1 : 0 < (-1 : ℝ) ^ (d - 1 - i.val) * jensenPoly γ d 1 (s i) := by
      rw [show jensenPoly γ d 1 (s i) = rootResidue γ d (s i) * ((d : ℝ) * jensenPoly γ (d - 1) 1 (s i)) from
        (div_mul_cancel₀ _ hden_ne).symm, mul_left_comm]
      exact mul_pos (hres i) hds
    have hsplit : jensenPoly γ d 1 (s i) = (s i) ^ d * (γ (d + 1) - nextMomentWall γ d (s i)) := by
      rw [jensenPoly_shiftOne_split, nextMomentWall]
      have hsd : (s i) ^ d ≠ 0 := pow_ne_zero d (ne_of_lt (hneg i)); field_simp [hsd]; ring
    have hpow : (s i) ^ d = (-1 : ℝ) ^ d * (-s i) ^ d := by rw [← mul_pow]; congr 1; ring
    rw [hsplit, hpow, ← mul_assoc, ← mul_assoc, neg_one_pow_pred_sub_mul i.isLt,
      mul_assoc, mul_left_comm] at hpos1
    exact pos_of_mul_pos_right hpos1 (le_of_lt (pow_pos (neg_pos.mpr (hneg i)) d))
  exact jensenPoly_succ_interlacing_roots_of_walls hd hmono hneg hroots hγ0 hlead
    (fun i hev => by have h := hwall_sign i; rw [pow_succ, hev.neg_one_pow] at h; linarith)
    (fun i hodd => by have h := hwall_sign i; rw [pow_succ, hodd.neg_one_pow] at h; linarith)

/-- Heat-velocity corollary: `rootHeatSpeed < 4` at every root of `J^{d, 0}` propagates `d + 1` interlacing roots. -/
theorem jensenPoly_succ_interlacing_of_heatSpeed_lt_four {γ : ℕ → ℝ} {d : ℕ} (hd : 1 ≤ d)
    {s : Fin d → ℝ} (hmono : StrictMono s) (hneg : ∀ i, s i < 0)
    (hroots : ∀ i, jensenPoly γ d 0 (s i) = 0) (hγ0 : 0 < γ 0) (hlead : 0 < γ (d + 1))
    (hderivSign : ∀ i : Fin d, 0 < (-1 : ℝ) ^ (d - 1 - i.val) * ((d : ℝ) * jensenPoly γ (d - 1) 1 (s i)))
    (hvel : ∀ i : Fin d, rootHeatSpeed γ d (s i) < 4) :
    ∃ t : Fin (d + 1) → ℝ, StrictMono t ∧ (∀ j, t j < 0) ∧
      (∀ j, jensenPoly γ (d + 1) 0 (t j) = 0) ∧ (∀ i : Fin d, t i.castSucc < s i ∧ s i < t i.succ) :=
  jensenPoly_succ_interlacing_of_pos_residues hd hmono hneg hroots hγ0 hlead hderivSign fun i =>
    (rootHeatSpeed_lt_four_iff_pos_residue γ d hd (s i) fun h0 => by
      have hds := hderivSign i; rw [h0, mul_zero, mul_zero] at hds; exact lt_irrefl 0 hds).mp (hvel i)

/-! ## Section 3: Root-Free Hankel, Bidiagonal Cholesky Stieltjes, Variance Ceiling & Persistence -/

/-- Exact Stieltjes–Hankel quadratic form factorization for weighted moment matrices. -/
theorem residue_hankel_quadForm_eq {d : ℕ} (s w v : Fin d → ℝ) :
    ∑ i : Fin d, ∑ j : Fin d, v i * (∑ k : Fin d, w k * (-s k) ^ (i.val + j.val)) * v j =
      ∑ k : Fin d, w k * (∑ i : Fin d, v i * (-s k) ^ i.val) ^ 2 := by
  calc ∑ i : Fin d, ∑ j : Fin d, v i * (∑ k : Fin d, w k * (-s k) ^ (i.val + j.val)) * v j
      = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, w k * (v i * (-s k) ^ i.val) * (v j * (-s k) ^ j.val) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by rw [pow_add]; ring
    _ = ∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin d, w k * (v i * (-s k) ^ i.val) * (v j * (-s k) ^ j.val) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, w k * (v i * (-s k) ^ i.val) * (v j * (-s k) ^ j.val) :=
        Finset.sum_comm
    _ = ∑ k : Fin d, w k * (∑ i : Fin d, v i * (-s k) ^ i.val) ^ 2 :=
        Finset.sum_congr rfl fun k _ => by
          have h1 : ∀ i : Fin d,
              ∑ j : Fin d, w k * (v i * (-s k) ^ i.val) * (v j * (-s k) ^ j.val) =
                w k * (v i * (-s k) ^ i.val) * ∑ j : Fin d, v j * (-s k) ^ j.val :=
            fun i => (Finset.mul_sum _ _ _).symm
          simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum, sq, mul_assoc]

private def polyFromRoots : List ℝ → ℕ → ℝ
  | [], i => if i = 0 then 1 else 0
  | r :: l, i => (if i = 0 then 0 else polyFromRoots l (i - 1)) - r * polyFromRoots l i

private theorem polyFromRoots_eq_zero_of_gt : ∀ (l : List ℝ) (i : ℕ), l.length < i → polyFromRoots l i = 0
  | [], i, hi => by simp only [List.length_nil] at hi; simp [polyFromRoots, Nat.ne_of_gt hi]
  | r :: l, i, hi => by
    cases i with
    | zero => exact absurd hi (Nat.not_lt_zero _)
    | succ j =>
      simp only [polyFromRoots, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have h1 : l.length < j := Nat.lt_of_succ_lt_succ hi
      rw [polyFromRoots_eq_zero_of_gt l j h1, polyFromRoots_eq_zero_of_gt l (j + 1) (Nat.lt_succ_of_lt h1)]; ring

private theorem polyFromRoots_eval (l : List ℝ) (x : ℝ) :
    ∑ i ∈ Finset.range (l.length + 1), polyFromRoots l i * x ^ i = (l.map (fun r => x - r)).prod := by
  induction l with
  | nil => simp [polyFromRoots]
  | cons r l ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons, ← ih]
    have hsub : ∑ i ∈ Finset.range (l.length + 2), polyFromRoots (r :: l) i * x ^ i =
        (∑ i ∈ Finset.range (l.length + 2), (if i = 0 then 0 else polyFromRoots l (i - 1)) * x ^ i) -
          r * (∑ i ∈ Finset.range (l.length + 2), polyFromRoots l i * x ^ i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [polyFromRoots]; ring
    rw [hsub, Finset.sum_range_succ' (fun i => (if i = 0 then 0 else polyFromRoots l (i - 1)) * x ^ i)
        (l.length + 1), Finset.sum_range_succ (fun i => polyFromRoots l i * x ^ i) (l.length + 1),
      polyFromRoots_eq_zero_of_gt l (l.length + 1) (Nat.lt_succ_self _)]
    simp only [↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
    have hshift : ∑ i ∈ Finset.range (l.length + 1), polyFromRoots l i * x ^ (i + 1) =
        x * ∑ i ∈ Finset.range (l.length + 1), polyFromRoots l i * x ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
    rw [hshift]; ring

private theorem list_prod_ne_zero_of_forall_ne : ∀ (l : List ℝ), (∀ y ∈ l, y ≠ 0) → l.prod ≠ 0
  | [], _ => by simp
  | y :: l, h => mul_ne_zero (h y List.mem_cons_self)
      (list_prod_ne_zero_of_forall_ne l fun z hz => h z (List.mem_cons_of_mem y hz))

/-- Positive-definite residue Hankel matrix forces every residue `w k > 0` via Lagrange interpolants. -/
theorem pos_residues_of_hankel_posDef {d : ℕ} {s w : Fin d → ℝ} (hmono : StrictMono s)
    (hpd : ∀ v : Fin d → ℝ, v ≠ 0 →
      0 < ∑ i : Fin d, ∑ j : Fin d, v i * (∑ k : Fin d, w k * (-s k) ^ (i.val + j.val)) * v j) :
    ∀ k : Fin d, 0 < w k := by
  cases d with
  | zero => intro k; exact k.elim0
  | succ d' =>
    intro m; let a : Fin (d' + 1) → ℝ := fun k => -s k
    have ha_inj : Function.Injective a := neg_injective.comp hmono.injective
    let l : List ℝ := List.ofFn (fun j : Fin d' => a (m.succAbove j))
    let v : Fin (d' + 1) → ℝ := fun i => polyFromRoots l i.val
    have heval : ∀ x : ℝ, ∑ i : Fin (d' + 1), v i * x ^ i.val = (l.map (fun r => x - r)).prod := fun x => by
      rw [Fin.sum_univ_eq_sum_range (fun i => polyFromRoots l i * x ^ i) (d' + 1)]
      have hlen : l.length = d' := List.length_ofFn; rw [← hlen]; exact polyFromRoots_eval l x
    have hzero : ∀ k : Fin (d' + 1), k ≠ m → ∑ i : Fin (d' + 1), v i * (a k) ^ i.val = 0 := by
      intro k hkm; rw [heval]; obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hkm
      exact List.prod_eq_zero (List.mem_map.mpr ⟨a (m.succAbove j), List.mem_ofFn.mpr ⟨j, rfl⟩, sub_self _⟩)
    have hPm_ne : ∑ i : Fin (d' + 1), v i * (a m) ^ i.val ≠ 0 := by
      rw [heval]; refine list_prod_ne_zero_of_forall_ne _ fun y hy => ?_
      rcases List.mem_map.mp hy with ⟨r, hr, rfl⟩; rcases List.mem_ofFn.mp hr with ⟨j, rfl⟩
      exact sub_ne_zero.mpr fun h => Fin.succAbove_ne m j (ha_inj h).symm
    have hpos := hpd v fun hv0 => hPm_ne (by simp [hv0])
    rw [residue_hankel_quadForm_eq] at hpos
    have hsingle : ∑ k : Fin (d' + 1), w k * (∑ i : Fin (d' + 1), v i * (a k) ^ i.val) ^ 2 =
        w m * (∑ i : Fin (d' + 1), v i * (a m) ^ i.val) ^ 2 :=
      Finset.sum_eq_single m (fun k _ hkm => by rw [hzero k hkm]; ring)
        (fun hm => absurd (Finset.mem_univ m) hm)
    change 0 < ∑ k : Fin (d' + 1), w k * (∑ i : Fin (d' + 1), v i * (a k) ^ i.val) ^ 2 at hpos
    rw [hsingle] at hpos; exact pos_of_mul_pos_left hpos (le_of_lt (sq_pos_of_ne_zero hPm_ne))

/-- Transpose action `(Lᵀ v)_i = a_i v_i + b_i v_{i+1}` of a lower-bidiagonal Cholesky factor `L`. -/
def bidiagTransMul {d : ℕ} (a b v : Fin d → ℝ) (i : Fin d) : ℝ :=
  a i * v i + if h : i.val + 1 < d then b i * v ⟨i.val + 1, h⟩ else 0

/-- Bidiagonal Cholesky positivity (`Run 28 A1`): `∀ i, 0 < a i` forces `‖Lᵀ v‖² > 0` for `v ≠ 0`. -/
theorem bidiag_cholesky_quadForm_pos {d : ℕ} (a b : Fin d → ℝ) (ha : ∀ i, 0 < a i)
    (v : Fin d → ℝ) (hv : v ≠ 0) : 0 < ∑ i : Fin d, (bidiagTransMul a b v i) ^ 2 := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm fun hsum0 => hv ?_)
  have hall : ∀ i : Fin d, bidiagTransMul a b v i = 0 := fun i =>
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      sq_nonneg (bidiagTransMul a b v j)).mp hsum0 i (Finset.mem_univ i))
  have hlt_sub : ∀ {m : ℕ}, m < d → d - 1 - m < d := fun hm =>
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.zero_lt_of_lt hm) Nat.one_pos)
  have hback : ∀ m : ℕ, (hm : m < d) → v ⟨d - 1 - m, hlt_sub hm⟩ = 0 := by
    intro m; induction m with
    | zero =>
      intro hm; have hi := hall ⟨d - 1, hlt_sub hm⟩
      have hnot : ¬ (d - 1 + 1 < d) := by rw [Nat.sub_add_cancel (Nat.zero_lt_of_lt hm)]; exact lt_irrefl d
      simp only [bidiagTransMul, hnot, ↓reduceDIte, add_zero] at hi
      exact (mul_eq_zero.mp hi).resolve_left (ne_of_gt (ha ⟨d - 1, hlt_sub hm⟩))
    | succ m ih =>
      intro hm; have hm0 : m < d := Nat.lt_of_succ_lt hm
      have hnext_eq : (d - 1 - (m + 1)) + 1 = d - 1 - m := by
        rw [Nat.sub_succ]; exact Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt (Nat.lt_sub_of_add_lt hm))
      have hnext_lt : (d - 1 - (m + 1)) + 1 < d := by rw [hnext_eq]; exact hlt_sub hm0
      have hi := hall ⟨d - 1 - (m + 1), hlt_sub hm⟩
      simp only [bidiagTransMul, hnext_lt, ↓reduceDIte] at hi
      have hv_next : v ⟨(d - 1 - (m + 1)) + 1, hnext_lt⟩ = 0 := by
        rw [show (⟨(d - 1 - (m + 1)) + 1, hnext_lt⟩ : Fin d) = ⟨d - 1 - m, hlt_sub hm0⟩ from
          Fin.ext hnext_eq]; exact ih hm0
      rw [hv_next, mul_zero, add_zero] at hi
      exact (mul_eq_zero.mp hi).resolve_left (ne_of_gt (ha ⟨d - 1 - (m + 1), hlt_sub hm⟩))
  funext j; have hmlt : d - 1 - j.val < d := hlt_sub j.isLt
  rw [show j = ⟨d - 1 - (d - 1 - j.val), hlt_sub hmlt⟩ from
    Fin.ext (Nat.sub_sub_self (Nat.le_sub_one_of_lt j.isLt)).symm]
  exact hback (d - 1 - j.val) hmlt

private theorem sq_sum_le_card_mul_sum_sq {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ S, f i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, (f i) ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hinner : ∀ i ∈ S, ∑ j ∈ S, (f i - f j) ^ 2 =
      (S.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ S, f j) + ∑ j ∈ S, (f j) ^ 2 := fun i _ => by
    calc ∑ j ∈ S, (f i - f j) ^ 2 = ∑ j ∈ S, ((f i) ^ 2 - 2 * f i * f j + (f j) ^ 2) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = (∑ _j ∈ S, (f i) ^ 2) - (∑ j ∈ S, 2 * f i * f j) + ∑ j ∈ S, (f j) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (S.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ S, f j) + ∑ j ∈ S, (f j) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hexp : ∑ i ∈ S, ∑ j ∈ S, (f i - f j) ^ 2 =
      2 * ((S.card : ℝ) * (∑ i ∈ S, (f i) ^ 2) - (∑ i ∈ S, f i) ^ 2) := by
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      show ∑ i ∈ S, 2 * f i * (∑ j ∈ S, f j) = 2 * (∑ i ∈ S, f i) ^ 2 by
        rw [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring]; ring
  linarith

/-- Squared Samuelson centered-variance bound (`Run 29 A2`): `(ρ k - μ)² ≤ (d - 1) * V`. -/
theorem centered_variance_sq_le {d : ℕ} (hd : 1 ≤ d) (ρ : Fin d → ℝ) :
    let μ : ℝ := (∑ i : Fin d, ρ i) / (d : ℝ)
    let V : ℝ := (∑ i : Fin d, (ρ i - μ) ^ 2) / (d : ℝ)
    ∀ k : Fin d, (ρ k - μ) ^ 2 ≤ ((d : ℝ) - 1) * V := by
  intro μ V k; have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdpos; let x : Fin d → ℝ := fun i => ρ i - μ
  have hsum0 : ∑ i : Fin d, x i = 0 := by
    dsimp only [x, μ]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, mul_div_cancel₀ _ hdne, sub_self]
  have hsplit : x k + ∑ j ∈ Finset.univ.erase k, x j = 0 := by
    rw [Finset.add_sum_erase Finset.univ x (Finset.mem_univ k)]; exact hsum0
  have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ.erase k) x
  rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin, Nat.cast_sub hd, Nat.cast_one] at hcs
  have hxk_sq : (x k) ^ 2 = (∑ j ∈ Finset.univ.erase k, x j) ^ 2 := by
    rw [show x k = -(∑ j ∈ Finset.univ.erase k, x j) by linarith, neg_sq]
  have hsq_split : (x k) ^ 2 + ∑ j ∈ Finset.univ.erase k, (x j) ^ 2 = (d : ℝ) * V := by
    rw [Finset.add_sum_erase Finset.univ (fun i => (x i) ^ 2) (Finset.mem_univ k)]
    dsimp only [x, V]; exact (mul_div_cancel₀ _ hdne).symm
  exact le_of_mul_le_mul_left (by nlinarith : (d : ℝ) * (x k) ^ 2 ≤ (d : ℝ) * (((d : ℝ) - 1) * V)) hdpos

/-- Centered-variance ceiling (`Run 29 A2`): every sample obeys `ρ k ≤ μ + √((d - 1) * V)`. -/
theorem centered_variance_max_bound {d : ℕ} (hd : 1 ≤ d) (ρ : Fin d → ℝ) :
    let μ : ℝ := (∑ i : Fin d, ρ i) / (d : ℝ)
    let V : ℝ := (∑ i : Fin d, (ρ i - μ) ^ 2) / (d : ℝ)
    ∀ k : Fin d, ρ k ≤ μ + Real.sqrt (((d : ℝ) - 1) * V) := by
  intro μ V k; linarith [Real.le_sqrt_of_sq_le (centered_variance_sq_le hd ρ k)]

/-- Off-seam persistence (`Run 29 A3`): failure of `J^{d, n}` persists for every `m ≥ d` via reciprocal Rolle. -/
theorem not_all_neg_roots_persist_of_reciprocal_rolle {γ : ℕ → ℝ} {d n : ℕ}
    (hfail : ¬ ∃ s : Fin d → ℝ, StrictMono s ∧ (∀ i, s i < 0) ∧ (∀ i, jensenPoly γ d n (s i) = 0)) :
    ∀ m : ℕ, d ≤ m →
      ¬ ∃ s : Fin m → ℝ, StrictMono s ∧ (∀ i, s i < 0) ∧ (∀ i, jensenPoly γ m n (s i) = 0) := by
  intro m hdm; induction m, hdm using Nat.le_induction with
  | base => exact hfail
  | succ k _ ih =>
    rintro ⟨s, hmono, hneg, hroots⟩
    obtain ⟨r, hrmono, hrneg, _, hrroots⟩ := jensenPoly_pred_deg_roots_of_reciprocal_rolle hmono hneg hroots
    exact ih ⟨r, hrmono, hrneg, hrroots⟩

end
end
end ExactFlickerTheorem.RiemannHypothesis.Research.HeatVelocityBarrierFourAndResidueStieltjesBridge
