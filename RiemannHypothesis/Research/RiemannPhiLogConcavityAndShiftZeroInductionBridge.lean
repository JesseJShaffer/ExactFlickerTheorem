module

public import RiemannHypothesis.Research.Riemann1859RealRootAndMellinChannelBridge
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.RiemannPhiLogConcavityAndShiftZeroInductionBridge
@[expose] public section
noncomputable section
open scoped BigOperators
open Filter Topology
open ExactFlickerTheorem.RiemannHypothesis.Research.Riemann1859RealRootAndMellinChannelBridge
  (jensenPoly jensenPoly_eval_zero jensenPoly_succ_deg_recurrence)

/-! # Run 20 `21-M1` — Shift-Zero Wall Induction, Both-Arrows Rolle & Full `Φ` Log-Concavity (Pure `ℝ`) -/
/-! ## Section 1: Exact Noncircular Next-Moment Wall Induction Engine -/

def jensenTruncShiftOne (γ : ℕ → ℝ) (d : ℕ) (x : ℝ) : ℝ := ∑ j ∈ Finset.range d, (Nat.choose d j : ℝ) * γ (j + 1) * x ^ j
def nextMomentWall (γ : ℕ → ℝ) (d : ℕ) (s : ℝ) : ℝ := -(jensenTruncShiftOne γ d s) / s ^ d

theorem jensenPoly_shiftOne_split (γ : ℕ → ℝ) (d : ℕ) (x : ℝ) :
    jensenPoly γ d 1 x = jensenTruncShiftOne γ d x + γ (d + 1) * x ^ d := by
  unfold jensenPoly jensenTruncShiftOne
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.add_comm 1 d, Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm 1 j]]; simp

theorem jensenPoly_succ_at_root_eq_wall_diff {γ : ℕ → ℝ} {d : ℕ} {s : ℝ} (hroot : jensenPoly γ d 0 s = 0) (hs : s ≠ 0) :
    jensenPoly γ (d + 1) 0 s = s ^ (d + 1) * (γ (d + 1) - nextMomentWall γ d s) := by
  rw [jensenPoly_succ_deg_recurrence, hroot, zero_add, jensenPoly_shiftOne_split, nextMomentWall, pow_succ]
  have hsd : s ^ d ≠ 0 := pow_ne_zero d hs; field_simp; ring

private theorem neg_one_pow_sub_mul_succ {d m : ℕ} (hm : m ≤ d) : (-1 : ℝ) ^ (d - m) * (-1 : ℝ) ^ (d + 1) = (-1 : ℝ) ^ (m + 1) := by
  have hsq (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have h1 : (-1 : ℝ) ^ (d - m) * (-1 : ℝ) ^ m = (-1 : ℝ) ^ d := by rw [← pow_add, Nat.sub_add_cancel hm]
  calc (-1 : ℝ) ^ (d - m) * (-1 : ℝ) ^ (d + 1) = ((-1 : ℝ) ^ (d - m) * (-1 : ℝ) ^ m) * (-1 : ℝ) ^ (d + 1) * (-1 : ℝ) ^ m := by linear_combination ((-1 : ℝ) ^ (d - m) * (-1 : ℝ) ^ (d + 1)) * (hsq m).symm
    _ = (-1 : ℝ) ^ (m + 1) := by rw [h1, pow_succ, ← mul_assoc, hsq d]; ring
private theorem exists_root_Ioo_of_sign_flip {f : ℝ → ℝ} (hf : Continuous f) {a b σ : ℝ} (hab : a < b) (ha : 0 < σ * f a) (hb : σ * f b < 0) : ∃ x, a < x ∧ x < b ∧ f x = 0 := by
  obtain ⟨x, hx, hfx⟩ : ∃ x ∈ Set.Icc a b, f x = 0 := by
    rcases lt_or_gt_of_ne (show σ ≠ 0 from fun h => by rw [h, zero_mul] at ha; exact lt_irrefl 0 ha) with hσ | hσ
    · exact intermediate_value_Icc (le_of_lt hab) hf.continuousOn ⟨by nlinarith, by nlinarith⟩
    · exact intermediate_value_Icc' (le_of_lt hab) hf.continuousOn ⟨by nlinarith, by nlinarith⟩
  exact ⟨x, lt_of_le_of_ne hx.1 (fun h => by rw [h, hfx, mul_zero] at ha; exact lt_irrefl 0 ha), lt_of_le_of_ne hx.2 (fun h => by rw [← h, hfx, mul_zero] at hb; exact lt_irrefl 0 hb), hfx⟩
private theorem exists_neg_bound_jensenPoly_sign (γ : ℕ → ℝ) (d : ℕ) (hlead : 0 < γ (d + 1)) (c : ℝ) :
    ∃ M : ℝ, M < c ∧ 0 < (-1 : ℝ) ^ (d + 1) * jensenPoly γ (d + 1) 0 M := by
  set B : ℝ := ∑ j ∈ Finset.range (d + 1), |(Nat.choose (d + 1) j : ℝ) * γ j|
  set R : ℝ := max 1 (max (-c + 1) (B / γ (d + 1) + 1))
  have hR1 : 1 ≤ R := le_max_left _ _; have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  refine ⟨-R, by linarith [((le_max_left _ _).trans (le_max_right _ _) : -c + 1 ≤ R)], ?_⟩; unfold jensenPoly
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, zero_add, mul_add]
  have hpow : (-1 : ℝ) ^ (d + 1) * (γ (d + 1) * (-R) ^ (d + 1)) = γ (d + 1) * R ^ (d + 1) := by
    have hsq : (-1 : ℝ) ^ (d + 1) * (-1 : ℝ) ^ (d + 1) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [show (-R : ℝ) = (-1) * R by ring, mul_pow]; linear_combination (γ (d + 1) * R ^ (d + 1)) * hsq
  have htail : |(-1 : ℝ) ^ (d + 1) * ∑ j ∈ Finset.range (d + 1), (Nat.choose (d + 1) j : ℝ) * γ (0 + j) * (-R) ^ j| ≤ B * R ^ d := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; dsimp only [B]; rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => by rw [zero_add, abs_mul, abs_pow, abs_neg, abs_of_pos hRpos]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (abs_nonneg _))
  have hBR : B < γ (d + 1) * R := by linarith [(div_lt_iff₀ hlead).mp (by linarith [((le_max_right _ _).trans (le_max_right _ _) : B / γ (d + 1) + 1 ≤ R)] : B / γ (d + 1) < R)]
  rw [hpow, pow_succ R]; nlinarith [(abs_le.mp htail).1, pow_pos hRpos d]

theorem jensenPoly_succ_interlacing_roots_of_walls {γ : ℕ → ℝ} {d : ℕ} (hd : 1 ≤ d)
    {s : Fin d → ℝ} (hmono : StrictMono s) (hneg : ∀ i, s i < 0)
    (hroots : ∀ i, jensenPoly γ d 0 (s i) = 0) (hγ0 : 0 < γ 0) (hlead : 0 < γ (d + 1))
    (hEven : ∀ i : Fin d, Even i.val → γ (d + 1) < nextMomentWall γ d (s i))
    (hOdd : ∀ i : Fin d, Odd i.val → nextMomentWall γ d (s i) < γ (d + 1)) :
    ∃ t : Fin (d + 1) → ℝ, StrictMono t ∧ (∀ j, t j < 0) ∧
      (∀ j, jensenPoly γ (d + 1) 0 (t j) = 0) ∧ (∀ i : Fin d, t i.castSucc < s i ∧ s i < t i.succ) := by
  obtain ⟨M, hMs, hMsign⟩ := exists_neg_bound_jensenPoly_sign γ d hlead (s ⟨0, hd⟩)
  let g : Fin (d + 1) → ℝ := Fin.cons M s; let b : Fin (d + 2) → ℝ := Fin.snoc g (0 : ℝ)
  have hg_mono : StrictMono g := Fin.cases
    (Fin.cases (fun h => absurd h (lt_irrefl _)) fun j _ => by simpa [g] using lt_of_lt_of_le hMs (hmono.monotone (Nat.zero_le j.val : (⟨0, hd⟩ : Fin d) ≤ j)))
    fun i => Fin.cases (fun h => absurd h (Fin.not_lt_zero _)) fun j h => by simpa [g] using hmono (Fin.succ_lt_succ_iff.mp h)
  have hb_mono : StrictMono b := Fin.lastCases
    (Fin.lastCases (fun h => absurd h (lt_irrefl _)) fun _ h => absurd h (not_lt_of_ge (Fin.le_last _)))
    fun i => Fin.lastCases (fun _ => by simpa [b] using (Fin.cases (lt_trans hMs (hneg ⟨0, hd⟩)) hneg i : g i < 0))
      fun j h => by simpa [b] using hg_mono (Fin.castSucc_lt_castSucc_iff.mp h)
  have hsign : ∀ k : Fin (d + 2), 0 < (-1 : ℝ) ^ (d + 1 - k.val) * jensenPoly γ (d + 1) 0 (b k) :=
    Fin.lastCases (by simpa [b, jensenPoly_eval_zero] using hγ0) (Fin.cases (by simpa [b, g] using hMsign) fun i => by
      simp only [b, g, Fin.snoc_castSucc, Fin.cons_succ, Fin.val_castSucc, Fin.val_succ, Nat.succ_sub_succ]
      rw [jensenPoly_succ_at_root_eq_wall_diff (hroots i) (ne_of_lt (hneg i)),
        show s i ^ (d + 1) = (-1 : ℝ) ^ (d + 1) * (-s i) ^ (d + 1) by rw [← mul_pow]; congr 1; ring,
        ← mul_assoc, ← mul_assoc, neg_one_pow_sub_mul_succ (le_of_lt i.isLt), mul_assoc]
      have hspos : 0 < (-s i) ^ (d + 1) := pow_pos (neg_pos.mpr (hneg i)) (d + 1)
      rcases Nat.even_or_odd i.val with hev | hodd
      · rw [pow_succ, hev.neg_one_pow]; nlinarith [hEven i hev]
      · rw [pow_succ, hodd.neg_one_pow]; nlinarith [hOdd i hodd])
  have hex : ∀ j : Fin (d + 1), ∃ x, b j.castSucc < x ∧ x < b j.succ ∧ jensenPoly γ (d + 1) 0 x = 0 := fun j => by
    have h2 := hsign j.succ; simp only [Fin.val_succ, Nat.succ_sub_succ] at h2
    exact exists_root_Ioo_of_sign_flip (by unfold jensenPoly; fun_prop) (hb_mono Fin.castSucc_lt_succ) (hsign j.castSucc)
      (by simp only [Fin.val_castSucc]; rw [Nat.sub_add_comm (Nat.le_of_lt_succ j.isLt), pow_succ]; linarith)
  choose t ht_lo ht_hi ht_root using hex
  refine ⟨t, fun j₁ j₂ h => lt_trans (ht_hi j₁) (lt_of_le_of_lt (hb_mono.monotone h) (ht_lo j₂)),
    fun j => lt_of_lt_of_le (ht_hi j) ((hb_mono.monotone (Fin.le_last _)).trans_eq (by simp [b])), ht_root, fun i => ?_⟩
  have hbi : b i.succ.castSucc = s i := by simp only [b, g, Fin.snoc_castSucc, Fin.cons_succ]
  exact ⟨(by rw [← Fin.castSucc_succ]; exact hbi : b i.castSucc.succ = s i) ▸ ht_hi i.castSucc, hbi ▸ ht_lo i.succ⟩

/-! ## Section 2: Derivative, Critical-Value Identity & Both-Arrows Rolle Propagation -/
private theorem succ_mul_choose_succ : ∀ d j : ℕ, (j + 1) * Nat.choose (d + 1) (j + 1) = (d + 1) * Nat.choose d j
  | 0, 0 => by simp
  | 0, j + 1 => by simp [Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ (Nat.zero_lt_succ j))]
  | d + 1, 0 => by simp
  | d + 1, j + 1 => by
      have h3 : (j + 1 + 1) * (d + 1 + 1).choose (j + 1 + 1) = (j + 1) * (d + 1).choose (j + 1) + (d + 1).choose (j + 1) + (j + 1 + 1) * (d + 1).choose (j + 1 + 1) := by rw [Nat.choose_succ_succ (d + 1) (j + 1)]; ring
      rw [h3, succ_mul_choose_succ d j, succ_mul_choose_succ d (j + 1), Nat.choose_succ_succ d j]; ring

theorem hasDerivAt_jensenPoly (γ : ℕ → ℝ) (d n : ℕ) (x : ℝ) :
    HasDerivAt (jensenPoly γ (d + 1) n) ((d + 1 : ℝ) * jensenPoly γ d (n + 1) x) x := by
  unfold jensenPoly
  convert HasDerivAt.fun_sum (u := Finset.range (d + 1 + 1)) fun j _ => (hasDerivAt_pow j x).const_mul ((Nat.choose (d + 1) j : ℝ) * γ (n + j)) using 1
  rw [Finset.mul_sum, Finset.sum_range_succ' _ (d + 1)]; simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hch : ((j + 1 : ℕ) : ℝ) * (Nat.choose (d + 1) (j + 1) : ℝ) = ((d + 1 : ℕ) : ℝ) * (Nat.choose d j : ℝ) := by exact_mod_cast succ_mul_choose_succ d j
  rw [Nat.add_sub_cancel, show n + (j + 1) = n + 1 + j by ring]; push_cast at hch ⊢; linear_combination (γ (n + 1 + j) * x ^ j) * hch.symm

theorem jensenPoly_crit_value_eq {γ : ℕ → ℝ} {d n : ℕ} {r : ℝ} (hcrit : jensenPoly γ d (n + 1) r = 0) :
    jensenPoly γ (d + 1) n r = jensenPoly γ d n r := by rw [jensenPoly_succ_deg_recurrence, hcrit, mul_zero, add_zero]

theorem jensenPoly_shift_succ_roots_of_rolle {γ : ℕ → ℝ} {d n : ℕ} {s : Fin (d + 1) → ℝ}
    (hmono : StrictMono s) (hroots : ∀ i, jensenPoly γ (d + 1) n (s i) = 0) :
    ∃ r : Fin d → ℝ, StrictMono r ∧ (∀ i : Fin d, s i.castSucc < r i ∧ r i < s i.succ) ∧ (∀ i, jensenPoly γ d (n + 1) (r i) = 0) := by
  have hex : ∀ i : Fin d, ∃ r, s i.castSucc < r ∧ r < s i.succ ∧ jensenPoly γ d (n + 1) r = 0 := fun i => by
    obtain ⟨r, hr, hd⟩ := exists_hasDerivAt_eq_zero (hmono Fin.castSucc_lt_succ) (by unfold jensenPoly; fun_prop : Continuous _).continuousOn (by rw [hroots, hroots]) (fun x _ => hasDerivAt_jensenPoly γ d n x)
    exact ⟨r, hr.1, hr.2, (mul_eq_zero.mp hd).resolve_left (by positivity)⟩
  choose r hlo hhi hrt using hex
  exact ⟨r, fun i₁ i₂ h => lt_trans (hhi i₁) (lt_of_le_of_lt (hmono.monotone h) (hlo i₂)), fun i => ⟨hlo i, hhi i⟩, hrt⟩

theorem jensenPoly_all_shifts_of_shiftZero {γ : ℕ → ℝ}
    (h0 : ∀ d ≥ 1, ∃ s : Fin d → ℝ, StrictMono s ∧ (∀ i, s i < 0) ∧ (∀ i, jensenPoly γ d 0 (s i) = 0)) :
    ∀ d ≥ 1, ∀ n : ℕ, ∃ s : Fin d → ℝ, StrictMono s ∧ (∀ i, s i < 0) ∧ (∀ i, jensenPoly γ d n (s i) = 0) := by
  intro d hd n; induction n generalizing d with
  | zero => exact h0 d hd
  | succ n ih => obtain ⟨s, hm, hn, hr⟩ := ih (d + 1) (Nat.le_succ_of_le hd); obtain ⟨r, hrm, hint, hrr⟩ := jensenPoly_shift_succ_roots_of_rolle hm hr; exact ⟨r, hrm, fun i => lt_trans (hint i).2 (hn i.succ), hrr⟩

def recipJensenPoly (γ : ℕ → ℝ) (d n : ℕ) (y : ℝ) : ℝ := ∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℝ) * γ (n + j) * y ^ (d - j)

theorem recipJensenPoly_eq_pow_mul_jensenPoly (γ : ℕ → ℝ) (d n : ℕ) {y : ℝ} (hy : y ≠ 0) :
    recipJensenPoly γ d n y = y ^ d * jensenPoly γ d n y⁻¹ := by
  unfold recipJensenPoly jensenPoly; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
  have hpow : y ^ (d - j) = y ^ d * (y⁻¹) ^ j := by rw [pow_sub₀ y hy (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), ← inv_pow]
  linear_combination ((Nat.choose d j : ℝ) * γ (n + j)) * hpow

theorem hasDerivAt_recipJensenPoly (γ : ℕ → ℝ) (d n : ℕ) (y : ℝ) :
    HasDerivAt (recipJensenPoly γ (d + 1) n) ((d + 1 : ℝ) * recipJensenPoly γ d n y) y := by
  unfold recipJensenPoly
  convert HasDerivAt.fun_sum (u := Finset.range (d + 1 + 1)) fun j _ => (hasDerivAt_pow (d + 1 - j) y).const_mul ((Nat.choose (d + 1) j : ℝ) * γ (n + j)) using 1
  rw [Finset.mul_sum, Finset.sum_range_succ _ (d + 1)]; simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hsym : Nat.choose (d + 1) j = Nat.choose (d + 1) (d - j + 1) := by rw [← Nat.sub_add_comm hle]; exact (Nat.choose_symm (Nat.le_succ_of_le hle)).symm
  have hch : ((d + 1 - j : ℕ) : ℝ) * (Nat.choose (d + 1) j : ℝ) = ((d + 1 : ℕ) : ℝ) * (Nat.choose d j : ℝ) := by
    exact_mod_cast (by rw [Nat.sub_add_comm hle, hsym, succ_mul_choose_succ d (d - j), Nat.choose_symm hle] : (d + 1 - j) * Nat.choose (d + 1) j = (d + 1) * Nat.choose d j)
  rw [show d + 1 - j - 1 = d - j by rw [Nat.sub_add_comm hle, Nat.add_sub_cancel]]; push_cast at hch ⊢; linear_combination (γ (n + j) * y ^ (d - j)) * hch.symm

theorem jensenPoly_pred_deg_roots_of_reciprocal_rolle {γ : ℕ → ℝ} {d n : ℕ} {s : Fin (d + 1) → ℝ}
    (hmono : StrictMono s) (hneg : ∀ i, s i < 0) (hroots : ∀ i, jensenPoly γ (d + 1) n (s i) = 0) :
    ∃ r : Fin d → ℝ, StrictMono r ∧ (∀ i, r i < 0) ∧ (∀ i : Fin d, s i.castSucc < r i ∧ r i < s i.succ) ∧ (∀ i, jensenPoly γ d n (r i) = 0) := by
  have inv_lt : ∀ {u v : ℝ}, u < v → v < 0 → v⁻¹ < u⁻¹ := fun {u v} huv hv => by
    have h := inv_strictAnti₀ (by linarith : 0 < -v) (by linarith : -v < -u); rw [inv_neg, inv_neg] at h; linarith
  have hrec0 : ∀ i, recipJensenPoly γ (d + 1) n (s i)⁻¹ = 0 := fun i => by rw [recipJensenPoly_eq_pow_mul_jensenPoly _ _ _ (inv_ne_zero (ne_of_lt (hneg i))), inv_inv, hroots, mul_zero]
  have hex : ∀ i : Fin d, ∃ r, s i.castSucc < r ∧ r < s i.succ ∧ jensenPoly γ d n r = 0 := fun i => by
    obtain ⟨w, hw, hd⟩ := exists_hasDerivAt_eq_zero (inv_lt (hmono Fin.castSucc_lt_succ) (hneg _)) (by unfold recipJensenPoly; fun_prop : Continuous _).continuousOn (by rw [hrec0, hrec0]) (fun x _ => hasDerivAt_recipJensenPoly γ d n x)
    have hwr : recipJensenPoly γ d n w = 0 := (mul_eq_zero.mp hd).resolve_left (by positivity)
    have hw0 : w < 0 := lt_trans hw.2 (inv_lt_zero.mpr (hneg _))
    rw [recipJensenPoly_eq_pow_mul_jensenPoly _ _ _ (ne_of_lt hw0)] at hwr
    exact ⟨w⁻¹, by simpa using inv_lt hw.2 (inv_lt_zero.mpr (hneg _)), by simpa using inv_lt hw.1 hw0, (mul_eq_zero.mp hwr).resolve_left (pow_ne_zero d (ne_of_lt hw0))⟩
  choose r hlo hhi hrt using hex
  exact ⟨r, fun i₁ i₂ h => lt_trans (hhi i₁) (lt_of_le_of_lt (hmono.monotone h) (hlo i₂)), fun i => lt_trans (hhi i) (hneg i.succ), fun i => ⟨hlo i, hhi i⟩, hrt⟩

/-! ## Section 3: Unconditional All-`u ∈ ℝ` Strict Log-Concavity of Full `Φ`, `TP₂` & Heat Kernel -/

def phiScale (c u : ℝ) : ℝ := c * Real.exp (2 * u)
def phiLead (c u : ℝ) : ℝ := (2 * (phiScale c u) ^ 2 - 3 * phiScale c u) * Real.exp (u / 2 - phiScale c u)
def phiRatioTerm (c : ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  ((m : ℝ) ^ 4 + 3 * (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 - 1) / (2 * phiScale c u - 3)) * Real.exp (-(((m : ℝ) ^ 2 - 1) * phiScale c u))
def phiTrunc (c : ℝ) (M : ℕ) (u : ℝ) : ℝ := phiLead c u * (1 + ∑ m ∈ Finset.Icc 2 M, phiRatioTerm c m u)
def phiFull (c u : ℝ) : ℝ := phiLead c u * (1 + ∑' k : ℕ, phiRatioTerm c (k + 2) u)
private def phiRF (m : ℕ) (a : ℝ) : ℝ := (m : ℝ) ^ 4 + 3 * (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 - 1) / (2 * a - 3)
private def phiRF1 (m : ℕ) (a : ℝ) : ℝ := -6 * (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 - 1) / (2 * a - 3) ^ 2
private def phiRF2 (m : ℕ) (a : ℝ) : ℝ := 24 * (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 - 1) / (2 * a - 3) ^ 3
private def phiR1 (c : ℝ) (m : ℕ) (u : ℝ) : ℝ := 2 * phiScale c u * (phiRF1 m (phiScale c u) - ((m : ℝ) ^ 2 - 1) * phiRF m (phiScale c u)) * Real.exp (-(((m : ℝ) ^ 2 - 1) * phiScale c u))
private def phiR2 (c : ℝ) (m : ℕ) (u : ℝ) : ℝ := 4 * phiScale c u * (phiScale c u * phiRF2 m (phiScale c u) + (1 - 2 * ((m : ℝ) ^ 2 - 1) * phiScale c u) * phiRF1 m (phiScale c u) + (phiScale c u * ((m : ℝ) ^ 2 - 1) ^ 2 - ((m : ℝ) ^ 2 - 1)) * phiRF m (phiScale c u)) * Real.exp (-(((m : ℝ) ^ 2 - 1) * phiScale c u))
private def phiDomTerm (m : ℕ) : ℝ := 6 * (m : ℝ) ^ 8 * Real.exp (-3 * ((m : ℝ) ^ 2 - 1))
private def phiTruncD1 (c : ℝ) (M : ℕ) (u : ℝ) : ℝ := (5 / 2 - 2 * phiScale c u + 4 * phiScale c u / (2 * phiScale c u - 3)) + (∑ m ∈ Finset.Icc 2 M, phiR1 c m u) / (1 + ∑ m ∈ Finset.Icc 2 M, phiRatioTerm c m u)
private def phiTruncD2 (c : ℝ) (M : ℕ) (u : ℝ) : ℝ := (-4 * phiScale c u - 24 * phiScale c u / (2 * phiScale c u - 3) ^ 2) + ((1 + ∑ m ∈ Finset.Icc 2 M, phiRatioTerm c m u) * (∑ m ∈ Finset.Icc 2 M, phiR2 c m u) - (∑ m ∈ Finset.Icc 2 M, phiR1 c m u) ^ 2) / (1 + ∑ m ∈ Finset.Icc 2 M, phiRatioTerm c m u) ^ 2
private theorem three_le_phiScale {c u : ℝ} (hc : 3 ≤ c) (hu : 0 ≤ u) : 3 ≤ phiScale c u := by unfold phiScale; nlinarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * u)]
private theorem hasDerivAt_phiScale (c u : ℝ) : HasDerivAt (phiScale c) (2 * phiScale c u) u := by unfold phiScale; convert (((hasDerivAt_id' u).const_mul (2 : ℝ)).exp).const_mul c using 1; ring
private theorem phiLead_pos_of_scale {c u : ℝ} (ha : 3 / 2 < phiScale c u) : 0 < phiLead c u := mul_pos (by nlinarith) (Real.exp_pos _)
private theorem eventually_phiScale_gt {c u : ℝ} (ha : 3 / 2 < phiScale c u) : ∀ᶠ x in nhds u, 3 / 2 < phiScale c x := (isOpen_lt continuous_const (by unfold phiScale; fun_prop)).mem_nhds ha

private theorem hasDerivAt_log_phiLead_pair {c u : ℝ} (ha : 3 / 2 < phiScale c u) :
    HasDerivAt (fun x => Real.log (phiLead c x)) (5 / 2 - 2 * phiScale c u + 4 * phiScale c u / (2 * phiScale c u - 3)) u ∧
    HasDerivAt (fun x => 5 / 2 - 2 * phiScale c x + 4 * phiScale c x / (2 * phiScale c x - 3)) (-4 * phiScale c u - 24 * phiScale c u / (2 * phiScale c u - 3) ^ 2) u := by
  have hsc := hasDerivAt_phiScale c u; have hne : 2 * phiScale c u - 3 ≠ 0 := by linarith
  refine ⟨?_, by convert ((hasDerivAt_const u (5 / 2 : ℝ)).fun_sub (hsc.const_mul 2)).fun_add ((hsc.const_mul 4).fun_div ((hsc.const_mul 2).fun_sub (hasDerivAt_const u 3)) hne) using 1; field_simp; ring⟩
  unfold phiLead; convert ((((hsc.fun_pow 2).const_mul 2).fun_sub (hsc.const_mul 3)).fun_mul ((((hasDerivAt_id' u).div_const 2).fun_sub hsc).exp)).log (ne_of_gt (phiLead_pos_of_scale ha)) using 1
  have h2 : 2 * (phiScale c u) ^ 2 - 3 * phiScale c u ≠ 0 := by nlinarith
  have h3 : Real.exp (u / 2 - phiScale c u) ≠ 0 := ne_of_gt (Real.exp_pos _); field_simp; ring
theorem log_phiLead_second_deriv {c u : ℝ} (hc : 3 ≤ c) (hu : 0 ≤ u) :
    deriv (deriv (fun x => Real.log (phiLead c x))) u = -4 * phiScale c u - 24 * phiScale c u / (2 * phiScale c u - 3) ^ 2 := by
  have ha : 3 / 2 < phiScale c u := by linarith [three_le_phiScale hc hu]
  have hev : deriv (fun x => Real.log (phiLead c x)) =ᶠ[nhds u] fun x => 5 / 2 - 2 * phiScale c x + 4 * phiScale c x / (2 * phiScale c x - 3) := (eventually_phiScale_gt ha).mono fun x hx => (hasDerivAt_log_phiLead_pair hx).1.deriv
  rw [hev.deriv_eq, (hasDerivAt_log_phiLead_pair ha).2.deriv]
private theorem hasDerivAt_phiRatio_pair {c u : ℝ} (m : ℕ) (ha : 3 / 2 < phiScale c u) :
    HasDerivAt (phiRatioTerm c m) (phiR1 c m u) u ∧ HasDerivAt (phiR1 c m) (phiR2 c m u) u := by
  set a := phiScale c u; set k : ℝ := (m : ℝ) ^ 2 - 1; have hne : 2 * a - 3 ≠ 0 := by linarith
  have hden : HasDerivAt (fun t : ℝ => 2 * t - 3) 2 a := by convert ((hasDerivAt_id' a).const_mul 2).fun_sub (hasDerivAt_const a 3) using 1; ring
  have hf : HasDerivAt (phiRF m) (phiRF1 m a) a := by unfold phiRF; convert (hasDerivAt_const a ((m : ℝ) ^ 4)).fun_add ((hasDerivAt_const a (3 * (m : ℝ) ^ 2 * k)).fun_div hden hne) using 1; unfold phiRF1; field_simp; ring
  have hf1 : HasDerivAt (phiRF1 m) (phiRF2 m a) a := by unfold phiRF1; convert (hasDerivAt_const a (-6 * (m : ℝ) ^ 2 * k)).fun_div (hden.fun_pow 2) (pow_ne_zero 2 hne) using 1; unfold phiRF2; field_simp; ring
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(k * t))) (-k * Real.exp (-(k * a))) a := by convert (((hasDerivAt_id' a).const_mul k).fun_neg).exp using 1; ring
  have hg : HasDerivAt (fun t => phiRF m t * Real.exp (-(k * t))) ((phiRF1 m a - k * phiRF m a) * Real.exp (-(k * a))) a := by convert hf.fun_mul hexp using 1; ring
  have hh : HasDerivAt (fun t => 2 * t * (phiRF1 m t - k * phiRF m t) * Real.exp (-(k * t))) (2 * (a * phiRF2 m a + (1 - 2 * k * a) * phiRF1 m a + (a * k ^ 2 - k) * phiRF m a) * Real.exp (-(k * a))) a := by convert (((hasDerivAt_id' a).const_mul 2).fun_mul (hf1.fun_sub (hf.const_mul k))).fun_mul hexp using 1; ring
  exact ⟨by change HasDerivAt ((fun t => phiRF m t * Real.exp (-(k * t))) ∘ phiScale c) (phiR1 c m u) u; convert hg.comp u (hasDerivAt_phiScale c u) using 1; unfold phiR1; ring,
    by change HasDerivAt ((fun t => 2 * t * (phiRF1 m t - k * phiRF m t) * Real.exp (-(k * t))) ∘ phiScale c) (phiR2 c m u) u; convert hh.comp u (hasDerivAt_phiScale c u) using 1; unfold phiR2; ring⟩

private theorem phiR2_bounds {c u : ℝ} {m : ℕ} (hc : 3 ≤ c) (hu : 0 ≤ u) (hm : 2 ≤ m) :
    0 ≤ phiRatioTerm c m u ∧ phiRatioTerm c m u ≤ phiDomTerm m ∧ 0 ≤ phiR2 c m u ∧ phiR2 c m u / (4 * phiScale c u) ≤ phiDomTerm m := by
  set a := phiScale c u; set k : ℝ := (m : ℝ) ^ 2 - 1; set q := 3 * (m : ℝ) ^ 2 * k / (2 * a - 3)
  have ha : 3 ≤ a := three_le_phiScale hc hu; have hden : 3 ≤ 2 * a - 3 := by linarith
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk : 3 ≤ k := by dsimp only [k]; nlinarith
  have hm4 : (m : ℝ) ^ 4 = (m : ℝ) ^ 2 * (m : ℝ) ^ 2 := by ring
  have hm8 : (m : ℝ) ^ 8 = (m : ℝ) ^ 4 * (m : ℝ) ^ 4 := by ring
  have hmk : (m : ℝ) ^ 2 * k ≤ (m : ℝ) ^ 4 := by rw [hm4]; nlinarith [sq_nonneg (m : ℝ)]
  have hq0 : 0 ≤ q := by dsimp only [q]; positivity
  have hq_le : q ≤ (m : ℝ) ^ 4 := by dsimp only [q]; rw [div_le_iff₀ (by linarith)]; nlinarith
  have hf0 : 0 ≤ phiRF m a := by unfold phiRF; linarith [hq0, pow_nonneg (by linarith : (0 : ℝ) ≤ m) 4]
  have hnf1_eq : -phiRF1 m a = 2 * q / (2 * a - 3) := by unfold phiRF1; dsimp only [q]; field_simp; ring
  have hf2_eq : phiRF2 m a = 8 * q / (2 * a - 3) ^ 2 := by unfold phiRF2; dsimp only [q]; field_simp; ring
  have hnf1_0 : 0 ≤ -phiRF1 m a := by rw [hnf1_eq]; positivity
  have hf2_0 : 0 ≤ phiRF2 m a := by rw [hf2_eq]; positivity
  have hnf1_le : -phiRF1 m a ≤ (m : ℝ) ^ 4 := by rw [hnf1_eq, div_le_iff₀ (by linarith)]; nlinarith
  have hf2_le : phiRF2 m a ≤ (m : ℝ) ^ 4 := by rw [hf2_eq, div_le_iff₀ (by nlinarith : 0 < (2 * a - 3) ^ 2)]; nlinarith [show 9 ≤ (2 * a - 3) ^ 2 by nlinarith]
  have hbr0 : 0 ≤ a * phiRF2 m a + (1 - 2 * k * a) * phiRF1 m a + (a * k ^ 2 - k) * phiRF m a := by linarith [mul_nonneg (by linarith : 0 ≤ a) hf2_0, mul_nonneg (by nlinarith : 0 ≤ 2 * k * a - 1) hnf1_0, mul_nonneg (by nlinarith : 0 ≤ a * k ^ 2 - k) hf0]
  have hbr_le : a * phiRF2 m a + (1 - 2 * k * a) * phiRF1 m a + (a * k ^ 2 - k) * phiRF m a ≤ 2 * a * (m : ℝ) ^ 8 := by
    have h1 := mul_le_mul_of_nonneg_left hf2_le (by linarith : 0 ≤ a); have h2 := (mul_le_mul_of_nonneg_right (by linarith : 2 * k * a - 1 ≤ 2 * k * a) hnf1_0).trans (mul_le_mul_of_nonneg_left hnf1_le (by nlinarith))
    have h3 := (mul_le_mul_of_nonneg_right (by linarith : a * k ^ 2 - k ≤ a * k ^ 2) hf0).trans (mul_le_mul_of_nonneg_left (by unfold phiRF; linarith : phiRF m a ≤ 2 * (m : ℝ) ^ 4) (by positivity))
    have hcomb : a * (m : ℝ) ^ 4 * (1 + 2 * k + 2 * k ^ 2) ≤ 2 * a * (m : ℝ) ^ 8 := by rw [hm8]; nlinarith [show 1 + 2 * k + 2 * k ^ 2 ≤ 2 * (m : ℝ) ^ 4 by dsimp only [k]; nlinarith, mul_nonneg (by linarith : 0 ≤ a) (pow_nonneg (by linarith : (0 : ℝ) ≤ m) 4)]
    linarith
  have haexp : a * Real.exp (-(k * a)) ≤ 3 * Real.exp (-3 * k) := (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (k * (a - 3)), mul_nonneg (by linarith : 0 ≤ k - 1) (by linarith : 0 ≤ a - 3)] : a ≤ 3 * Real.exp (k * (a - 3))) (le_of_lt (Real.exp_pos _))).trans_eq (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  have hm48 : (m : ℝ) ^ 4 ≤ (m : ℝ) ^ 8 := by rw [hm8]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ m) 4]
  refine ⟨mul_nonneg hf0 (le_of_lt (Real.exp_pos _)), mul_le_mul (by unfold phiRF; linarith : phiRF m a ≤ 6 * (m : ℝ) ^ 8) (Real.exp_le_exp.mpr (by nlinarith)) (le_of_lt (Real.exp_pos _)) (by positivity), mul_nonneg (mul_nonneg (by linarith) hbr0) (le_of_lt (Real.exp_pos _)), ?_⟩
  unfold phiR2 phiDomTerm; have h4a : 4 * a ≠ 0 := by linarith
  rw [show 4 * a * (a * phiRF2 m a + (1 - 2 * k * a) * phiRF1 m a + (a * k ^ 2 - k) * phiRF m a) * Real.exp (-(k * a)) / (4 * a) = (a * phiRF2 m a + (1 - 2 * k * a) * phiRF1 m a + (a * k ^ 2 - k) * phiRF m a) * Real.exp (-(k * a)) by field_simp]
  nlinarith [mul_le_mul_of_nonneg_right hbr_le (le_of_lt (Real.exp_pos (-(k * a)))), mul_le_mul_of_nonneg_left haexp (by positivity : 0 ≤ 2 * (m : ℝ) ^ 8)]

theorem phiRatio_second_deriv_bound {c u : ℝ} {m : ℕ} (hc : 3 ≤ c) (hu : 0 ≤ u) (hm : 2 ≤ m) :
    0 ≤ phiRatioTerm c m u ∧ 0 ≤ deriv (deriv (phiRatioTerm c m)) u ∧ deriv (deriv (phiRatioTerm c m)) u / (4 * phiScale c u) ≤ 6 * (m : ℝ) ^ 8 * Real.exp (-3 * ((m : ℝ) ^ 2 - 1)) := by
  have ha : 3 / 2 < phiScale c u := by linarith [three_le_phiScale hc hu]
  have hev : deriv (phiRatioTerm c m) =ᶠ[nhds u] phiR1 c m := (eventually_phiScale_gt ha).mono fun x hx => (hasDerivAt_phiRatio_pair m hx).1.deriv
  rw [hev.deriv_eq, (hasDerivAt_phiRatio_pair m ha).2.deriv]; obtain ⟨h1, _, h2, h3⟩ := phiR2_bounds hc hu hm; exact ⟨h1, h2, h3⟩

theorem eight_thirds_lt_exp_one : (8 / 3 : ℝ) < Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5; norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
private theorem exp_neg_nat_le (n : ℕ) : Real.exp (-(n : ℝ)) ≤ (3 / 8 : ℝ) ^ n := by
  have h1 : Real.exp (-1 : ℝ) ≤ 3 / 8 := by rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; exact le_of_lt (by simpa using eight_thirds_lt_exp_one)
  rw [show Real.exp (-(n : ℝ)) = (Real.exp (-1 : ℝ)) ^ n by rw [← Real.exp_natCast_mul]; congr 1; ring]; exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1 n
private theorem phiDomTerm_shift_le : ∀ k : ℕ, phiDomTerm (k + 2) ≤ (1 / 100 : ℝ) ^ k * phiDomTerm 2
  | 0 => by simp
  | k + 1 => by
    set m := k + 2; have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
    have hm8 : ((m + 1 : ℕ) : ℝ) ^ 8 ≤ (3 / 2 : ℝ) ^ 8 * (m : ℝ) ^ 8 := by simpa [mul_pow] using pow_le_pow_left₀ (by positivity) (by push_cast; linarith : ((m + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (m : ℝ)) 8
    have he9 : Real.exp (-3 * (2 * (m : ℝ) + 1)) ≤ (3 / 8 : ℝ) ^ 9 := (Real.exp_le_exp.mpr (by push_cast; linarith : -3 * (2 * (m : ℝ) + 1) ≤ -(9 : ℕ))).trans (exp_neg_nat_le 9)
    have hstep : phiDomTerm (m + 1) ≤ (1 / 100 : ℝ) * phiDomTerm m := by
      unfold phiDomTerm; rw [show Real.exp (-3 * (((m + 1 : ℕ) : ℝ) ^ 2 - 1)) = Real.exp (-3 * ((m : ℝ) ^ 2 - 1)) * Real.exp (-3 * (2 * (m : ℝ) + 1)) by rw [← Real.exp_add]; congr 1; push_cast; ring]
      have hprod : 6 * ((m + 1 : ℕ) : ℝ) ^ 8 * (Real.exp (-3 * ((m : ℝ) ^ 2 - 1)) * Real.exp (-3 * (2 * (m : ℝ) + 1))) ≤ 6 * ((3 / 2 : ℝ) ^ 8 * (m : ℝ) ^ 8) * (Real.exp (-3 * ((m : ℝ) ^ 2 - 1)) * (3 / 8 : ℝ) ^ 9) := by gcongr
      nlinarith [show (3 / 2 : ℝ) ^ 8 * (3 / 8 : ℝ) ^ 9 ≤ 1 / 100 by norm_num, show (0 : ℝ) ≤ 6 * (m : ℝ) ^ 8 * Real.exp (-3 * ((m : ℝ) ^ 2 - 1)) by positivity]
    exact hstep.trans ((mul_le_mul_of_nonneg_left (phiDomTerm_shift_le k) (by norm_num)).trans_eq (by rw [pow_succ']; ring))
private theorem sum_Icc_two_eq_range (f : ℕ → ℝ) : ∀ M, ∑ m ∈ Finset.Icc 2 M, f m = ∑ k ∈ Finset.range (M - 1), f (k + 2)
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by rw [Finset.sum_Icc_succ_top (by linarith : 2 ≤ n + 2), sum_Icc_two_eq_range f (n + 1), show n + 2 - 1 = n + 1 from rfl, Finset.sum_range_succ]; rfl

theorem phiRatio_partial_sum_lt_quarter (M : ℕ) : ∑ m ∈ Finset.Icc 2 M, 6 * (m : ℝ) ^ 8 * Real.exp (-3 * ((m : ℝ) ^ 2 - 1)) < 1 / 4 := by
  have hT2 : phiDomTerm 2 ≤ 1536 * (3 / 8 : ℝ) ^ 9 := by unfold phiDomTerm; linarith [show Real.exp (-3 * ((2 : ℝ) ^ 2 - 1)) ≤ (3 / 8 : ℝ) ^ 9 by simpa [show (-3 * ((2 : ℝ) ^ 2 - 1) : ℝ) = -(9 : ℕ) by norm_num] using exp_neg_nat_le 9]
  have hgeom : ∑ k ∈ Finset.range (M - 1), (1 / 100 : ℝ) ^ k ≤ 100 / 99 := by
    rw [geom_sum_eq (by norm_num : (1 / 100 : ℝ) ≠ 1), show ((1 / 100 : ℝ) ^ (M - 1) - 1) / (1 / 100 - 1) = (100 / 99 : ℝ) * (1 - (1 / 100 : ℝ) ^ (M - 1)) by ring]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100) (M - 1)]
  calc ∑ m ∈ Finset.Icc 2 M, phiDomTerm m = ∑ k ∈ Finset.range (M - 1), phiDomTerm (k + 2) := sum_Icc_two_eq_range _ M
    _ ≤ (∑ k ∈ Finset.range (M - 1), (1 / 100 : ℝ) ^ k) * phiDomTerm 2 := by rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k _ => phiDomTerm_shift_le k
    _ ≤ (100 / 99 : ℝ) * (1536 * (3 / 8 : ℝ) ^ 9) := mul_le_mul hgeom hT2 (by unfold phiDomTerm; positivity) (by norm_num)
    _ < 1 / 4 := by norm_num

private theorem phiTrunc_tail_nonneg {c u : ℝ} (ha : 3 / 2 < phiScale c u) (M : ℕ) : 0 ≤ ∑ m ∈ Finset.Icc 2 M, phiRatioTerm c m u :=
  Finset.sum_nonneg fun m hm => by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have h1 : 0 ≤ (m : ℝ) ^ 2 - 1 := by nlinarith
    have h2 : 0 < 2 * phiScale c u - 3 := by linarith
    unfold phiRatioTerm; exact mul_nonneg (by positivity) (le_of_lt (Real.exp_pos _))
private theorem hasDerivAt_log_phiTrunc_pair {c u : ℝ} (ha : 3 / 2 < phiScale c u) (M : ℕ) :
    HasDerivAt (fun x => Real.log (phiTrunc c M x)) (phiTruncD1 c M u) u ∧ HasDerivAt (phiTruncD1 c M) (phiTruncD2 c M u) u := by
  have hS : HasDerivAt (fun x => 1 + ∑ m ∈ Finset.Icc 2 M, phiRatioTerm c m x) (∑ m ∈ Finset.Icc 2 M, phiR1 c m u) u := by simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (HasDerivAt.fun_sum fun m _ => (hasDerivAt_phiRatio_pair m ha).1)
  have hS1 : HasDerivAt (fun x => ∑ m ∈ Finset.Icc 2 M, phiR1 c m x) (∑ m ∈ Finset.Icc 2 M, phiR2 c m u) u := HasDerivAt.fun_sum fun m _ => (hasDerivAt_phiRatio_pair m ha).2
  have hSne : 1 + ∑ m ∈ Finset.Icc 2 M, phiRatioTerm c m u ≠ 0 := by linarith [phiTrunc_tail_nonneg ha M]
  refine ⟨((hasDerivAt_log_phiLead_pair ha).1.fun_add (hS.log hSne)).congr_of_eventuallyEq ((eventually_phiScale_gt ha).mono fun x hx => Real.log_mul (ne_of_gt (phiLead_pos_of_scale hx)) (by linarith [phiTrunc_tail_nonneg hx M])), ?_⟩
  unfold phiTruncD1; convert (hasDerivAt_log_phiLead_pair ha).2.fun_add (hS1.fun_div hS hSne) using 1; unfold phiTruncD2; ring
private theorem phiTruncD2_bounds {c u : ℝ} (hc : 3 ≤ c) (hu : 0 ≤ u) (M : ℕ) :
    phiTruncD2 c M u ≤ -3 * phiScale c u - 24 * phiScale c u / (2 * phiScale c u - 3) ^ 2 ∧ phiTruncD2 c M u < -3 * c := by
  set a := phiScale c u; set S := 1 + ∑ m ∈ Finset.Icc 2 M, phiRatioTerm c m u; set S2 := ∑ m ∈ Finset.Icc 2 M, phiR2 c m u
  have ha : 3 ≤ a := three_le_phiScale hc hu; have hS1 : 1 ≤ S := by linarith [phiTrunc_tail_nonneg (by linarith : 3 / 2 < a) M]
  have hS20 : 0 ≤ S2 := Finset.sum_nonneg fun m hm => (phiR2_bounds hc hu (Finset.mem_Icc.mp hm).1).2.2.1
  have hS2_lt : S2 < a := by
    have hsum : S2 ≤ (4 * a) * ∑ m ∈ Finset.Icc 2 M, 6 * (m : ℝ) ^ 8 * Real.exp (-3 * ((m : ℝ) ^ 2 - 1)) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm => ?_
      have := (div_le_iff₀ (by linarith : 0 < 4 * a)).mp (phiR2_bounds hc hu (Finset.mem_Icc.mp hm).1).2.2.2; unfold phiDomTerm at this; linarith
    nlinarith [phiRatio_partial_sum_lt_quarter M]
  have hfrac : (S * S2 - (∑ m ∈ Finset.Icc 2 M, phiR1 c m u) ^ 2) / S ^ 2 ≤ S2 := by
    rw [div_le_iff₀ (by positivity : 0 < S ^ 2)]; nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ S) (by linarith : 0 ≤ S - 1)) hS20, sq_nonneg (∑ m ∈ Finset.Icc 2 M, phiR1 c m u)]
  have hb1 : phiTruncD2 c M u ≤ -3 * a - 24 * a / (2 * a - 3) ^ 2 := by unfold phiTruncD2; linarith
  have hac : c ≤ a := by dsimp only [a, phiScale]; nlinarith [Real.one_le_exp (by linarith : 0 ≤ 2 * u)]
  exact ⟨hb1, by linarith [div_pos (by linarith : 0 < 24 * a) (sq_pos_of_pos (by linarith : 0 < 2 * a - 3))]⟩

theorem phiTrunc_log_second_deriv_lt_neg_three_c {c u : ℝ} (hc : 3 ≤ c) (hu : 0 ≤ u) (M : ℕ) :
    deriv (deriv (fun x => Real.log (phiTrunc c M x))) u ≤ -3 * phiScale c u - 24 * phiScale c u / (2 * phiScale c u - 3) ^ 2 ∧
    deriv (deriv (fun x => Real.log (phiTrunc c M x))) u < -3 * c := by
  have ha : 3 / 2 < phiScale c u := by linarith [three_le_phiScale hc hu]
  have hev : deriv (fun x => Real.log (phiTrunc c M x)) =ᶠ[nhds u] phiTruncD1 c M := (eventually_phiScale_gt ha).mono fun x hx => (hasDerivAt_log_phiTrunc_pair hx M).1.deriv
  rw [hev.deriv_eq, (hasDerivAt_log_phiTrunc_pair ha M).2.deriv]; exact phiTruncD2_bounds hc hu M
private theorem concave_nonneg_of_second_deriv_nonpos {h h' h'' : ℝ → ℝ}
    (hh1 : ∀ x ≥ 0, HasDerivAt h (h' x) x) (hh2 : ∀ x ≥ 0, HasDerivAt h' (h'' x) x) (hnp : ∀ x ≥ 0, h'' x ≤ 0)
    {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t * h x + (1 - t) * h y ≤ h (t * x + (1 - t) * y) := by
  wlog hxy : x ≤ y generalizing x y t
  · have h := this (t := 1 - t) hy hx (by linarith) (by linarith) (le_of_not_ge hxy); rw [show (1 - t) * y + (1 - (1 - t)) * x = t * x + (1 - t) * y by ring] at h; linarith
  by_cases htriv : x = y ∨ t = 0 ∨ t = 1
  · rcases htriv with rfl | rfl | rfl <;> ring_nf <;> linarith
  · push Not at htriv; have hlt : x < y := lt_of_le_of_ne hxy htriv.1
    have ht0' : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htriv.2.1); have ht1' : t < 1 := lt_of_le_of_ne ht1 htriv.2.2
    have hanti : AntitoneOn h' (Set.Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (fun u hu => (hh2 u hu).continuousAt.continuousWithinAt) (fun u hu => (hh2 u (interior_subset hu)).hasDerivWithinAt) (fun u hu => hnp u (interior_subset hu))
    set z := t * x + (1 - t) * y; have hxz : x < z := by dsimp only [z]; nlinarith
    have hzy : z < y := by dsimp only [z]; nlinarith
    have hcont : ContinuousOn h (Set.Ici 0) := fun u hu => (hh1 u hu).continuousAt.continuousWithinAt
    obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope h h' hxz (hcont.mono fun u hu => le_trans hx hu.1) (fun u hu => hh1 u (le_trans hx (le_of_lt hu.1)))
    obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope h h' hzy (hcont.mono fun u hu => le_trans (le_trans hx (le_of_lt hxz)) hu.1) (fun u hu => hh1 u (le_trans (le_trans hx (le_of_lt hxz)) (le_of_lt hu.1)))
    have hle := hanti (le_trans hx (le_of_lt hc₁.1)) (le_trans (le_trans hx (le_of_lt hxz)) (le_of_lt hc₂.1)) (le_of_lt (lt_trans hc₁.2 hc₂.1))
    rw [hs₁, hs₂, show z - x = (1 - t) * (y - x) by dsimp only [z]; ring, show y - z = t * (y - x) by dsimp only [z]; ring, div_le_div_iff₀ (by nlinarith) (by nlinarith)] at hle; nlinarith
private theorem phiFull_pos_and_tendsto {c u : ℝ} (hc : 3 ≤ c) (hu : 0 ≤ u) :
    0 < phiFull c u ∧ Tendsto (fun n : ℕ => Real.log (phiTrunc c (n + 1) u)) atTop (nhds (Real.log (phiFull c u))) := by
  have hsumm : Summable (fun k : ℕ => phiRatioTerm c (k + 2) u) := Summable.of_nonneg_of_le (fun k => (phiR2_bounds hc hu (Nat.le_add_left 2 k)).1)
    (fun k => (phiR2_bounds hc hu (Nat.le_add_left 2 k)).2.1.trans (phiDomTerm_shift_le k)) ((summable_geometric_of_lt_one (r := (1 / 100 : ℝ)) (by norm_num) (by norm_num)).mul_right (phiDomTerm 2))
  have hts : 0 ≤ ∑' k : ℕ, phiRatioTerm c (k + 2) u := tsum_nonneg fun k => (phiR2_bounds hc hu (Nat.le_add_left 2 k)).1
  have hpos : 0 < phiFull c u := by unfold phiFull; exact mul_pos (phiLead_pos_of_scale (by linarith [three_le_phiScale hc hu])) (by linarith)
  refine ⟨hpos, (Real.continuousAt_log (ne_of_gt hpos)).tendsto.comp ?_⟩
  rw [show (fun n : ℕ => phiTrunc c (n + 1) u) = fun n => phiLead c u * (1 + ∑ k ∈ Finset.range n, phiRatioTerm c (k + 2) u) from funext fun n => by unfold phiTrunc; rw [sum_Icc_two_eq_range]; rfl]
  exact (tendsto_const_nhds.add hsumm.hasSum.tendsto_sum_nat).const_mul (phiLead c u)

theorem phi_strongly_logConcave_nonneg {c x y t : ℝ} (hc : 3 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * Real.log (phiFull c x) + (1 - t) * Real.log (phiFull c y) + (3 * c / 2) * t * (1 - t) * (x - y) ^ 2 ≤ Real.log (phiFull c (t * x + (1 - t) * y)) := by
  have hM : ∀ n : ℕ, t * Real.log (phiTrunc c (n + 1) x) + (1 - t) * Real.log (phiTrunc c (n + 1) y) + (3 * c / 2) * t * (1 - t) * (x - y) ^ 2 ≤ Real.log (phiTrunc c (n + 1) (t * x + (1 - t) * y)) := fun n => by
    have hconc := concave_nonneg_of_second_deriv_nonpos (h := fun u => Real.log (phiTrunc c (n + 1) u) + (3 * c / 2) * u ^ 2)
      (h' := fun u => phiTruncD1 c (n + 1) u + 3 * c * u) (h'' := fun u => phiTruncD2 c (n + 1) u + 3 * c)
      (fun u hu => (hasDerivAt_log_phiTrunc_pair (c := c) (u := u) (by linarith [three_le_phiScale hc hu]) (n + 1)).1.fun_add (by convert (hasDerivAt_pow 2 u).const_mul (3 * c / 2) using 1; ring))
      (fun u hu => (hasDerivAt_log_phiTrunc_pair (c := c) (u := u) (by linarith [three_le_phiScale hc hu]) (n + 1)).2.fun_add (by simpa using (hasDerivAt_id' u).const_mul (3 * c)))
      (fun u hu => le_of_lt (by linarith [(phiTruncD2_bounds hc hu (n + 1)).2])) hx hy ht0 ht1
    nlinarith [show t * x ^ 2 + (1 - t) * y ^ 2 - (t * x + (1 - t) * y) ^ 2 = t * (1 - t) * (x - y) ^ 2 by ring]
  exact le_of_tendsto_of_tendsto ((((phiFull_pos_and_tendsto hc hx).2.const_mul t).add ((phiFull_pos_and_tendsto hc hy).2.const_mul (1 - t))).add
    (tendsto_const_nhds (x := (3 * c / 2) * t * (1 - t) * (x - y) ^ 2))) (phiFull_pos_and_tendsto hc (by nlinarith : 0 ≤ t * x + (1 - t) * y)).2 (Eventually.of_forall hM)

theorem even_strongConcave_all_real_of_nonneg {F : ℝ → ℝ} {κ : ℝ}
    (heven : ∀ u, F (-u) = F u) (hdiff : DifferentiableAt ℝ F 0)
    (hsc : ∀ ⦃x y t : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ t → t ≤ 1 → t * F x + (1 - t) * F y + (κ / 2) * t * (1 - t) * (x - y) ^ 2 ≤ F (t * x + (1 - t) * y)) :
    ∀ ⦃x y t : ℝ⦄, 0 ≤ t → t ≤ 1 → t * F x + (1 - t) * F y + (κ / 2) * t * (1 - t) * (x - y) ^ 2 ≤ F (t * x + (1 - t) * y) := by
  have hd := hdiff.hasDerivAt
  have hneg : HasDerivAt F (-deriv F 0) 0 := by simpa [show F ∘ Neg.neg = F from funext heven] using (by simpa using hd : HasDerivAt F (deriv F 0) (-0)).comp 0 (hasDerivAt_neg (0 : ℝ))
  have hF0 : HasDerivAt F 0 0 := by rwa [show deriv F 0 = 0 by linarith [hd.unique hneg]] at hd
  let h : ℝ → ℝ := fun u => F u + (κ / 2) * u ^ 2
  have hh_even : ∀ u, h u = h |u| := fun u => if hu : 0 ≤ u then by rw [abs_of_nonneg hu] else by rw [abs_of_neg (lt_of_not_ge hu)]; dsimp only [h]; rw [heven u, neg_sq]
  have hh_conc : ∀ ⦃a b s : ℝ⦄, 0 ≤ a → 0 ≤ b → 0 ≤ s → s ≤ 1 → s * h a + (1 - s) * h b ≤ h (s * a + (1 - s) * b) := fun {a b s} ha hb hs0 hs1 => by
    dsimp only [h]; nlinarith [hsc ha hb hs0 hs1, show s * a ^ 2 + (1 - s) * b ^ 2 - (s * a + (1 - s) * b) ^ 2 = s * (1 - s) * (a - b) ^ 2 by ring]
  have hh0 : HasDerivAt h 0 0 := by simpa [h] using hF0.fun_add (by convert (hasDerivAt_pow 2 (0 : ℝ)).const_mul (κ / 2) using 1; ring)
  have hh_le0 : ∀ u ≥ 0, h u ≤ h 0 := fun u hu => if hu0 : u = 0 then by rw [hu0] else by
    have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have htend : Tendsto (fun z => u * (z⁻¹ * (h z - h 0))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by simpa [slope_def_field, smul_eq_mul] using hh0.tendsto_slope_zero_right.const_mul u
    have hle : ∀ᶠ z in nhdsWithin 0 (Set.Ioi 0), h u - h 0 ≤ u * (z⁻¹ * (h z - h 0)) := Filter.mem_of_superset (Ioo_mem_nhdsGT hupos) fun z hz => by
      have hs0 : 0 < z / u := div_pos hz.1 hupos; have hst := hh_conc hu le_rfl (le_of_lt hs0) ((div_le_one hupos).mpr (le_of_lt hz.2))
      rw [show z / u * u + (1 - z / u) * 0 = z by rw [mul_zero, add_zero, div_mul_cancel₀ _ (ne_of_gt hupos)]] at hst
      show h u - h 0 ≤ u * (z⁻¹ * (h z - h 0)); rw [show u * (z⁻¹ * (h z - h 0)) = (z / u)⁻¹ * (h z - h 0) by field_simp, le_inv_mul_iff₀ hs0]; linarith
    linarith [ge_of_tendsto htend hle]
  have hh_anti : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → h b ≤ h a := fun {a b} ha hab => if hb0 : b = 0 then by rw [hb0, le_antisymm (hb0 ▸ hab) ha] else by
    have hbpos : 0 < b := lt_of_le_of_ne (le_trans ha hab) (Ne.symm hb0)
    have hst := hh_conc (le_of_lt hbpos) le_rfl (div_nonneg ha (le_of_lt hbpos)) ((div_le_one hbpos).mpr hab)
    rw [show a / b * b + (1 - a / b) * 0 = a by rw [mul_zero, add_zero, div_mul_cancel₀ _ (ne_of_gt hbpos)]] at hst
    nlinarith [hh_le0 b (le_of_lt hbpos), sub_nonneg.mpr ((div_le_one hbpos).mpr hab)]
  intro x y t ht0 ht1
  have habs : |t * x + (1 - t) * y| ≤ t * |x| + (1 - t) * |y| := (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1)])
  have hchain : t * h x + (1 - t) * h y ≤ h (t * x + (1 - t) * y) := by rw [hh_even x, hh_even y, hh_even (t * x + (1 - t) * y)]; exact (hh_conc (abs_nonneg x) (abs_nonneg y) ht0 ht1).trans (hh_anti (abs_nonneg _) habs)
  dsimp only [h] at hchain; nlinarith [show t * x ^ 2 + (1 - t) * y ^ 2 - (t * x + (1 - t) * y) ^ 2 = t * (1 - t) * (x - y) ^ 2 by ring]

theorem phi_strict_logConcave_all_real {c : ℝ} (hc : 3 ≤ c) {Φ_even : ℝ → ℝ}
    (heven : ∀ u, Φ_even (-u) = Φ_even u) (hagree : ∀ u, 0 ≤ u → Φ_even u = phiFull c u) (hdiff : DifferentiableAt ℝ Φ_even 0) :
    (∀ ⦃x y t : ℝ⦄, 0 ≤ t → t ≤ 1 → t * Real.log (Φ_even x) + (1 - t) * Real.log (Φ_even y) + (3 * c / 2) * t * (1 - t) * (x - y) ^ 2 ≤ Real.log (Φ_even (t * x + (1 - t) * y))) ∧
    (∀ ⦃x y t : ℝ⦄, x ≠ y → 0 < t → t < 1 → t * Real.log (Φ_even x) + (1 - t) * Real.log (Φ_even y) < Real.log (Φ_even (t * x + (1 - t) * y))) := by
  have hstrong := even_strongConcave_all_real_of_nonneg (F := fun u => Real.log (Φ_even u)) (κ := 3 * c) (fun u => by rw [heven u])
    (hdiff.log (ne_of_gt (by rw [hagree 0 le_rfl]; exact (phiFull_pos_and_tendsto hc le_rfl).1)))
    (fun {x y t} hx hy ht0 ht1 => by rw [hagree x hx, hagree y hy, hagree (t * x + (1 - t) * y) (by nlinarith)]; exact phi_strongly_logConcave_nonneg hc hx hy ht0 ht1)
  refine ⟨hstrong, fun {x y t} hxy ht0 ht1 => by
    linarith [@hstrong x y t (le_of_lt ht0) (le_of_lt ht1), mul_pos (mul_pos (mul_pos (by linarith : 0 < 3 * c / 2) ht0) (by linarith : 0 < 1 - t)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))]⟩

theorem strictConcave_tp2_minor_pos {g : ℝ → ℝ}
    (hg : ∀ ⦃x y t : ℝ⦄, x ≠ y → 0 < t → t < 1 → t * g x + (1 - t) * g y < g (t * x + (1 - t) * y))
    {u₁ u₂ v₁ v₂ : ℝ} (hu : u₁ < u₂) (hv : v₁ < v₂) :
    g (u₁ - v₂) + g (u₂ - v₁) < g (u₁ - v₁) + g (u₂ - v₂) ∧
    0 < Real.exp (g (u₁ - v₁)) * Real.exp (g (u₂ - v₂)) - Real.exp (g (u₁ - v₂)) * Real.exp (g (u₂ - v₁)) := by
  set a := u₁ - v₂; set b := u₂ - v₁; set t := ((u₁ - v₁) - a) / (b - a)
  have hba : 0 < b - a := by dsimp only [a, b]; linarith
  have ht0 : 0 < t := div_pos (by dsimp only [a]; linarith) hba; have ht1 : t < 1 := (div_lt_one hba).mpr (by dsimp only [b]; linarith)
  have hc1 := hg (ne_of_gt (by dsimp only [a, b]; linarith : a < b)) ht0 ht1; have hc2 := hg (ne_of_lt (by dsimp only [a, b]; linarith : a < b)) ht0 ht1
  rw [show t * b + (1 - t) * a = u₁ - v₁ by dsimp only [t]; field_simp [ne_of_gt hba]; dsimp only [a, b]; ring] at hc1
  rw [show t * a + (1 - t) * b = u₂ - v₂ by dsimp only [t]; field_simp [ne_of_gt hba]; dsimp only [a, b]; ring] at hc2
  have hsum : g (u₁ - v₂) + g (u₂ - v₁) < g (u₁ - v₁) + g (u₂ - v₂) := by linarith
  have hexp := Real.exp_lt_exp.mpr hsum; rw [Real.exp_add, Real.exp_add] at hexp; exact ⟨hsum, sub_pos.mpr hexp⟩

theorem heat_kernel_log_concave_of_lt_three_c_div_two {c lam : ℝ} (hc : 3 ≤ c) (hlam : lam < 3 * c / 2)
    {Φ_even : ℝ → ℝ} (heven : ∀ u, Φ_even (-u) = Φ_even u) (hagree : ∀ u, 0 ≤ u → Φ_even u = phiFull c u) (hdiff : DifferentiableAt ℝ Φ_even 0) :
    ∀ ⦃x y t : ℝ⦄, x ≠ y → 0 < t → t < 1 →
      t * Real.log (Real.exp (lam * x ^ 2) * Φ_even x) + (1 - t) * Real.log (Real.exp (lam * y ^ 2) * Φ_even y) <
        Real.log (Real.exp (lam * (t * x + (1 - t) * y) ^ 2) * Φ_even (t * x + (1 - t) * y)) := by
  have hpos : ∀ u, 0 < Φ_even u := fun u => if hu : 0 ≤ u then by rw [hagree u hu]; exact (phiFull_pos_and_tendsto hc hu).1
    else by rw [← heven u, hagree (-u) (by linarith)]; exact (phiFull_pos_and_tendsto hc (by linarith)).1
  have hstrong := (phi_strict_logConcave_all_real hc heven hagree hdiff).1
  intro x y t hxy ht0 ht1
  rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (hpos x)), Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (hpos y)),
    Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (hpos _)), Real.log_exp, Real.log_exp, Real.log_exp]
  nlinarith [@hstrong x y t (le_of_lt ht0) (le_of_lt ht1),
    show t * x ^ 2 + (1 - t) * y ^ 2 - (t * x + (1 - t) * y) ^ 2 = t * (1 - t) * (x - y) ^ 2 by ring,
    mul_pos (mul_pos (mul_pos (by linarith : 0 < 3 * c / 2 - lam) ht0) (by linarith : 0 < 1 - t)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))]

end
end
end ExactFlickerTheorem.RiemannHypothesis.Research.RiemannPhiLogConcavityAndShiftZeroInductionBridge
