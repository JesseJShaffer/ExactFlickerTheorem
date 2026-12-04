module

public import RiemannHypothesis.Research.CyclotomicDisjointPvenPairingAndHorizonBridge
public import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.OddPrefixEvenLiftAndMacroWaveSplitBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.CyclotomicDisjointPvenPairingAndHorizonBridge
  (h1Atom truncWeight prefixImbalance abel_weighted_prefix_imbalance_bound
    abs_tsum_signed_h1Atom_tail_le mobius_mul_chiNeg3_two_mul)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KFlexpCrossoversAndKlein4Mod12Bridge
  (chiNeg3Nat)

/-!
# Run 19 `20-M1` — Odd-Prefix Even Lift, Macro-Wave Abel Split & Zero-Integral `1 / (7 √2)` Ceiling
Quarantined pure-`ℝ` bridge reusing `19-M3`:
1. Exact disjoint parity partition of squarefree support `(0, t]` into odd squarefree `a ≤ t` and
   even squarefree `2 * b` (`b` odd squarefree, `b ≤ t / 2`), yielding exact lifts for principal `μ`
   and conductor-3 `μ · χ_{-3}`.
2. General `abelCost` subadditivity, macro-wave (`S_slow`) + intra-wave (`S - S_slow`) Abel triangle
   split, finite partition subadditivity, and full-prefix odd + half-address donor transfer with
   shared `k / (3 U³)` tail.
3. Zero-integral polynomial certificate `1 - 8 t^7 + 7 t^8 ≥ 0` yielding the telescoping
   `(8 / 7) C k / (V^3 √V)` Abel envelope and the exact `1 / (7 √2)` ceiling at `V ≥ 2 √k`.
4. Exact wave-increment variance diagonal + cross-term decomposition and `Split 1` energy identity.
-/

/-! ## Section 1: Exact Odd-to-Even Squarefree Prefix Lifts (`Runs 22 & 23 A1`) -/

private theorem mul2_inj {a b : ℕ} (h : 2 * a = 2 * b) : a = b :=
  Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h
private theorem squarefree_of_two_mul {b : ℕ} (h : Squarefree (2 * b)) : Squarefree b :=
  fun x hx => h x (dvd_mul_of_dvd_right hx 2)
private theorem odd_of_squarefree_two_mul {b : ℕ} (h : Squarefree (2 * b)) : Odd b := by
  by_contra hno
  obtain ⟨c, rfl⟩ := Nat.not_odd_iff_even.mp hno
  have hu : IsUnit (2 : ℕ) := h 2 ⟨c, by ring⟩
  rw [Nat.isUnit_iff] at hu; norm_num at hu
private theorem squarefree_two_mul_of_odd {b : ℕ} (hb : Squarefree b) (hodd : Odd b) :
    Squarefree (2 * b) := by
  intro x hx
  by_cases h2 : 2 ∣ x
  · obtain ⟨y, rfl⟩ := h2; obtain ⟨c, hc⟩ := hx
    have h2b : 2 ∣ b := ⟨y * y * c, mul2_inj (hc.trans (by ring))⟩
    have hmod := Nat.odd_iff.mp hodd; have hmod0 := Nat.mod_eq_zero_of_dvd h2b; linarith
  · have hxodd : Odd x := Nat.not_even_iff_odd.mp fun he => h2 (even_iff_two_dvd.mp he)
    exact hb x ((Nat.coprime_two_right.mpr (hxodd.mul hxodd)).dvd_of_dvd_mul_left hx)
def oddSqfPrefix [DecidablePred (Squarefree : ℕ → Prop)] (f : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ a ∈ (Finset.Ioc 0 t).filter (fun n => Squarefree n ∧ Odd n), f a

theorem squarefree_even_odd_partition [DecidablePred (Squarefree : ℕ → Prop)] (t : ℕ) :
    (Finset.Ioc 0 t).filter Squarefree =
      (Finset.Ioc 0 t).filter (fun n => Squarefree n ∧ Odd n) ∪
      ((Finset.Ioc 0 (t / 2)).filter (fun n => Squarefree n ∧ Odd n)).image (fun b => 2 * b) ∧
    Disjoint
      ((Finset.Ioc 0 t).filter (fun n => Squarefree n ∧ Odd n))
      (((Finset.Ioc 0 (t / 2)).filter (fun n => Squarefree n ∧ Odd n)).image (fun b => 2 * b)) := by
  refine ⟨?_, Finset.disjoint_left.mpr fun n h1 h2 => ?_⟩
  · ext n; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn0, hnt⟩, hsqf⟩
      by_cases hodd : Odd n
      · exact Or.inl ⟨⟨hn0, hnt⟩, hsqf, hodd⟩
      · right; obtain ⟨b, rfl⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
        have hb0 : 0 < b := (Nat.eq_zero_or_pos b).resolve_left fun h => by simp [h] at hn0
        have hbt : b ≤ t / 2 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)
        exact ⟨b, ⟨⟨hb0, hbt⟩, squarefree_of_two_mul hsqf, odd_of_squarefree_two_mul hsqf⟩, rfl⟩
    · rintro (⟨⟨hn0, hnt⟩, hsqf, _⟩ | ⟨b, ⟨⟨hb0, hbt⟩, hsqf, hodd⟩, rfl⟩)
      · exact ⟨⟨hn0, hnt⟩, hsqf⟩
      · exact ⟨⟨by linarith, (Nat.mul_le_mul_left 2 hbt).trans (Nat.mul_div_le t 2)⟩,
          squarefree_two_mul_of_odd hsqf hodd⟩
  · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h2
    have hm1 := Nat.odd_iff.mp (Finset.mem_filter.mp h1).2.2
    rw [Nat.mul_mod_right] at hm1; norm_num at hm1

theorem squarefree_parity_lift [DecidablePred (Squarefree : ℕ → Prop)] (t : ℕ) (f : ℕ → ℝ) (σ : ℝ)
    (h2 : ∀ b, Odd b → f (2 * b) = σ * f b) :
    (∑ n ∈ (Finset.Ioc 0 t).filter Squarefree, f n) =
      (∑ a ∈ (Finset.Ioc 0 t).filter (fun n => Squarefree n ∧ Odd n), f a) +
      σ * (∑ b ∈ (Finset.Ioc 0 (t / 2)).filter (fun n => Squarefree n ∧ Odd n), f b) := by
  obtain ⟨hpart, hdisj⟩ := squarefree_even_odd_partition t
  rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => mul2_inj h), Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun b hb => h2 b (Finset.mem_filter.mp hb).2.2)

theorem principal_mobius_even_lift [DecidablePred (Squarefree : ℕ → Prop)] (t : ℕ) (f : ℕ → ℝ)
    (h2 : ∀ b, Odd b → f (2 * b) = -f b) :
    (∑ n ∈ (Finset.Ioc 0 t).filter Squarefree, f n) =
      (∑ a ∈ (Finset.Ioc 0 t).filter (fun n => Squarefree n ∧ Odd n), f a) -
      (∑ b ∈ (Finset.Ioc 0 (t / 2)).filter (fun n => Squarefree n ∧ Odd n), f b) := by
  linarith [squarefree_parity_lift t f (-1) (fun b hb => by rw [h2 b hb]; ring)]
theorem chiNeg3_even_lift [DecidablePred (Squarefree : ℕ → Prop)] (t : ℕ) (g : ℕ → ℝ)
    (h2 : ∀ b, Odd b → g (2 * b) = g b) :
    (∑ n ∈ (Finset.Ioc 0 t).filter Squarefree, g n) =
      (∑ a ∈ (Finset.Ioc 0 t).filter (fun n => Squarefree n ∧ Odd n), g a) +
      (∑ b ∈ (Finset.Ioc 0 (t / 2)).filter (fun n => Squarefree n ∧ Odd n), g b) := by
  linarith [squarefree_parity_lift t g 1 (fun b hb => by rw [h2 b hb]; ring)]
theorem mobius_mul_chiNeg3_even_lift [DecidablePred (Squarefree : ℕ → Prop)] (t : ℕ) (mu : ℕ → ℤ)
    (hmu2 : ∀ b, Odd b → mu (2 * b) = -mu b) :
    (∑ n ∈ (Finset.Ioc 0 t).filter Squarefree, (mu n : ℝ) * (chiNeg3Nat n : ℝ)) =
      (∑ a ∈ (Finset.Ioc 0 t).filter (fun n => Squarefree n ∧ Odd n), (mu a : ℝ) * (chiNeg3Nat a : ℝ)) +
      (∑ b ∈ (Finset.Ioc 0 (t / 2)).filter (fun n => Squarefree n ∧ Odd n), (mu b : ℝ) * (chiNeg3Nat b : ℝ)) :=
  chiNeg3_even_lift t (fun n => (mu n : ℝ) * (chiNeg3Nat n : ℝ)) fun b hb => by
    rw [hmu2 b hb]; exact (mobius_mul_chiNeg3_two_mul (mu b) b).2

/-! ## Section 2: Macro-Wave (`tA`) + Intra-Wave (`fast`) Abel Split & Odd-Donor Transfer (`Runs 23 & 24 B1`) -/

def abelCost (w : ℕ → ℝ) (m : ℕ) (S : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range m, (w i - w (i + 1)) * |S i|) + w m * |S m|
theorem abelCost_truncWeight_eq (k n : ℕ) (a : ℕ → ℕ) (S : ℕ → ℝ) :
    abelCost (truncWeight k n a) n S =
      ∑ i ∈ Finset.range n, (truncWeight k n a i - truncWeight k n a (i + 1)) * |S i| := by
  simp [abelCost, truncWeight]
theorem abelCost_nonneg {w : ℕ → ℝ} {m : ℕ} (S : ℕ → ℝ)
    (hw_anti : ∀ i < m, w (i + 1) ≤ w i) (hw_nn : 0 ≤ w m) : 0 ≤ abelCost w m S :=
  add_nonneg (Finset.sum_nonneg fun i hi =>
    mul_nonneg (sub_nonneg.mpr (hw_anti i (Finset.mem_range.mp hi))) (abs_nonneg _))
    (mul_nonneg hw_nn (abs_nonneg _))
theorem abelCost_mul_const_le {w : ℕ → ℝ} {m : ℕ} {c : ℝ} (hc : |c| ≤ 1) (S : ℕ → ℝ)
    (hw_anti : ∀ i < m, w (i + 1) ≤ w i) (hw_nn : 0 ≤ w m) :
    abelCost w m (fun i => c * S i) ≤ abelCost w m S := by
  have hmul : ∀ x : ℝ, |c * x| ≤ |x| := fun x => by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hc (abs_nonneg x)).trans_eq (one_mul _)
  exact add_le_add (Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (hmul (S i)) (sub_nonneg.mpr (hw_anti i (Finset.mem_range.mp hi))))
    (mul_le_mul_of_nonneg_left (hmul (S m)) hw_nn)
theorem abel_cost_add_le {w : ℕ → ℝ} {m : ℕ} (S₁ S₂ : ℕ → ℝ)
    (hw_anti : ∀ i < m, w (i + 1) ≤ w i) (hw_nn : 0 ≤ w m) :
    abelCost w m (fun i => S₁ i + S₂ i) ≤ abelCost w m S₁ + abelCost w m S₂ := by
  unfold abelCost
  have hsum : (∑ i ∈ Finset.range m, (w i - w (i + 1)) * |S₁ i + S₂ i|) ≤
      (∑ i ∈ Finset.range m, (w i - w (i + 1)) * |S₁ i|) +
        (∑ i ∈ Finset.range m, (w i - w (i + 1)) * |S₂ i|) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi =>
      (mul_le_mul_of_nonneg_left (abs_add_le (S₁ i) (S₂ i))
        (sub_nonneg.mpr (hw_anti i (Finset.mem_range.mp hi)))).trans_eq (mul_add _ _ _)
  have hbd : w m * |S₁ m + S₂ m| ≤ w m * |S₁ m| + w m * |S₂ m| :=
    (mul_le_mul_of_nonneg_left (abs_add_le (S₁ m) (S₂ m)) hw_nn).trans_eq (mul_add _ _ _)
  linarith
theorem macro_fast_abel_triangle_bound {w : ℕ → ℝ} {m : ℕ} (S S_slow : ℕ → ℝ)
    (hw_anti : ∀ i < m, w (i + 1) ≤ w i) (hw_nn : 0 ≤ w m) :
    abelCost w m S ≤ abelCost w m S_slow + abelCost w m (fun i => S i - S_slow i) := by
  have heq : S = fun i => S_slow i + (S i - S_slow i) := funext fun i => by ring
  conv_lhs => rw [heq]
  exact abel_cost_add_le S_slow (fun i => S i - S_slow i) hw_anti hw_nn

theorem finset_partition_abel_subadditive {ι : Type*} (s : Finset ι) {w : ℕ → ℝ} {m : ℕ}
    (F : ι → ℕ → ℝ) (hw_anti : ∀ i < m, w (i + 1) ≤ w i) (hw_nn : 0 ≤ w m) :
    abelCost w m (fun i => ∑ j ∈ s, F j i) ≤ ∑ j ∈ s, abelCost w m (F j) := by
  unfold abelCost; rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · calc (∑ i ∈ Finset.range m, (w i - w (i + 1)) * |∑ j ∈ s, F j i|)
        ≤ ∑ i ∈ Finset.range m, (w i - w (i + 1)) * (∑ j ∈ s, |F j i|) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (sub_nonneg.mpr (hw_anti i (Finset.mem_range.mp hi)))
      _ = ∑ i ∈ Finset.range m, ∑ j ∈ s, (w i - w (i + 1)) * |F j i| :=
          Finset.sum_congr rfl fun i _ => Finset.mul_sum s (fun j => |F j i|) _
      _ = ∑ j ∈ s, ∑ i ∈ Finset.range m, (w i - w (i + 1)) * |F j i| := Finset.sum_comm
  · calc w m * |∑ j ∈ s, F j m|
        ≤ w m * ∑ j ∈ s, |F j m| := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw_nn
      _ = ∑ j ∈ s, w m * |F j m| := Finset.mul_sum s (fun j => |F j m|) _

private theorem sum_range_succ_eq_sum_Ioc (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, f (j + 1)) = ∑ m ∈ Finset.Ioc 0 n, f m := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIoc : Finset.Ioc 0 (n + 1) = insert (n + 1) (Finset.Ioc 0 n) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]
      exact ⟨fun ⟨hx0, hxn⟩ => (eq_or_lt_of_le hxn).elim Or.inl fun hlt => Or.inr ⟨hx0, Nat.lt_succ_iff.mp hlt⟩,
        fun h => h.elim (fun h => h.symm ▸ ⟨Nat.succ_pos n, le_rfl⟩) fun ⟨hx0, hxn⟩ => ⟨hx0, Nat.le_succ_of_le hxn⟩⟩
    rw [Finset.sum_range_succ, hIoc, Finset.sum_insert (by simp), ih, add_comm]

private theorem truncWeight_anti (k n : ℕ) (a : ℕ → ℕ)
    (ha_pos : ∀ i < n, 1 ≤ a i) (ha_mono : StrictMonoOn a (Set.Iio n)) :
    ∀ i < n, truncWeight k n a (i + 1) ≤ truncWeight k n a i := fun i hi => by
  by_cases hi1 : i + 1 < n
  · simp only [truncWeight, hi, hi1, ↓reduceIte]
    have ha1 : (1 : ℝ) ≤ (a i : ℝ) := by exact_mod_cast ha_pos i hi
    have hpow : (a i : ℝ) ^ 4 ≤ (a (i + 1) : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast le_of_lt (ha_mono hi hi1 (Nat.lt_succ_self i))) 4
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by positivity) hpow
  · simp only [truncWeight, hi, hi1, ↓reduceIte]; positivity

theorem full_prefix_abel_le_odd_add_donor [DecidablePred (Squarefree : ℕ → Prop)]
    (k : ℕ) {U : ℕ} (hU : 1 ≤ U) (s : ℕ → ℝ) (σ : ℝ) (hσ : |σ| ≤ 1)
    (hsqf : ∀ n, ¬ Squarefree n → s n = 0)
    (h2 : ∀ b, Odd b → s (2 * b) = σ * s b)
    (hs_tail : ∀ m : ℕ, |s (U + 1 + m)| ≤ 1) :
    |(∑ i ∈ Finset.range U, s (i + 1) * h1Atom k (i + 1)) +
        (∑' m : ℕ, s (U + 1 + m) * h1Atom k (U + 1 + m))| ≤
      abelCost (truncWeight k U (fun j => j + 1)) U (fun i => oddSqfPrefix s (i + 1)) +
      abelCost (truncWeight k U (fun j => j + 1)) U (fun i => oddSqfPrefix s ((i + 1) / 2)) +
      (k : ℝ) / (3 * (U : ℝ) ^ 3) := by
  let w := truncWeight k U (fun j => j + 1)
  let S_odd : ℕ → ℝ := fun i => oddSqfPrefix s (i + 1)
  let S_half : ℕ → ℝ := fun i => oddSqfPrefix s ((i + 1) / 2)
  have ha_pos : ∀ i < U, 1 ≤ i + 1 := fun _ _ => Nat.succ_pos _
  have ha_mono : StrictMonoOn (fun j : ℕ => j + 1) (Set.Iio U) := fun _ _ _ _ h => Nat.add_lt_add_right h 1
  have hw_anti : ∀ i < U, w (i + 1) ≤ w i := truncWeight_anti k U (fun j => j + 1) ha_pos ha_mono
  have hw_nn : 0 ≤ w U := by simp [w, truncWeight]
  have hpre : prefixImbalance s (fun j => j + 1) = fun i => S_odd i + σ * S_half i := funext fun i => by
    unfold prefixImbalance; dsimp only [S_odd, S_half]; unfold oddSqfPrefix
    rw [sum_range_succ_eq_sum_Ioc s (i + 1),
      ← Finset.sum_filter_of_ne (p := Squarefree) (fun n _ hne => by by_contra hn; exact hne (hsqf n hn)),
      squarefree_parity_lift (i + 1) s σ h2]
  have h1 : |∑ i ∈ Finset.range U, s (i + 1) * h1Atom k (i + 1)| ≤ abelCost w U (prefixImbalance s (fun j => j + 1)) := by
    dsimp only [w]; rw [abelCost_truncWeight_eq]
    exact abel_weighted_prefix_imbalance_bound k U s (fun j => j + 1) ha_pos ha_mono
  have h2_le : abelCost w U (fun i => S_odd i + σ * S_half i) ≤ abelCost w U S_odd + abelCost w U (fun i => σ * S_half i) :=
    abel_cost_add_le S_odd (fun i => σ * S_half i) hw_anti hw_nn
  have h3_le : abelCost w U (fun i => σ * S_half i) ≤ abelCost w U S_half :=
    abelCost_mul_const_le hσ S_half hw_anti hw_nn
  have hfin : |∑ i ∈ Finset.range U, s (i + 1) * h1Atom k (i + 1)| ≤ abelCost w U S_odd + abelCost w U S_half := by
    rw [hpre] at h1; linarith
  exact (abs_add_le _ _).trans (add_le_add hfin (abs_tsum_signed_h1Atom_tail_le k hU hs_tail))

/-! ## Section 3: Zero-Integral `1 / (7 √2)` Abel Envelope Ceiling (`0` Integral, Pure-`ℝ`) -/

theorem one_sub_eight_pow7_add_seven_pow8_nonneg (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ 1 - 8 * t ^ 7 + 7 * t ^ 8 := by
  have hfac : 1 - 8 * t ^ 7 + 7 * t ^ 8 =
      (1 - t) ^ 2 * (1 + 2 * t + 3 * t ^ 2 + 4 * t ^ 3 + 5 * t ^ 4 + 6 * t ^ 5 + 7 * t ^ 6) := by ring
  rw [hfac]; positivity

theorem inv_pow4_diff_mul_sqrt_le (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (a⁻¹ ^ 4 - b⁻¹ ^ 4) * Real.sqrt a ≤
      (8 / 7 : ℝ) * (a⁻¹ ^ 3 * (Real.sqrt a)⁻¹ - b⁻¹ ^ 3 * (Real.sqrt b)⁻¹) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hpoly := one_sub_eight_pow7_add_seven_pow8_nonneg (Real.sqrt a / Real.sqrt b) (by positivity)
  have hdiff : (8 / 7 : ℝ) * (a⁻¹ ^ 3 * (Real.sqrt a)⁻¹ - b⁻¹ ^ 3 * (Real.sqrt b)⁻¹) -
      (a⁻¹ ^ 4 - b⁻¹ ^ 4) * Real.sqrt a =
      ((Real.sqrt a)⁻¹ ^ 7 / 7) *
        (1 - 8 * (Real.sqrt a / Real.sqrt b) ^ 7 + 7 * (Real.sqrt a / Real.sqrt b) ^ 8) := by
    generalize hga : Real.sqrt a = sa at hsa ⊢
    generalize hgb : Real.sqrt b = sb at hsb ⊢
    have ha_eq : a = sa ^ 2 := by rw [← hga, Real.sq_sqrt (le_of_lt ha)]
    have hb_eq : b = sb ^ 2 := by rw [← hgb, Real.sq_sqrt (le_of_lt hb)]
    rw [ha_eq, hb_eq]; field_simp; ring
  linarith [mul_nonneg (show (0 : ℝ) ≤ (Real.sqrt a)⁻¹ ^ 7 / 7 by positivity) hpoly]

private theorem seq_ge_of_mono {a : ℕ → ℝ} {V : ℝ} {m : ℕ}
    (hV0 : V ≤ a 0) (hmono : ∀ i < m, a i ≤ a (i + 1)) : ∀ i ≤ m, V ≤ a i := by
  intro i hi; induction i with
  | zero => exact hV0
  | succ i ih => exact (ih (Nat.le_of_succ_le hi)).trans (hmono i (Nat.lt_of_succ_le hi))

theorem abel_sqrt_envelope_telescope_le {V C k : ℝ} (hV : 0 < V) (hC : 0 ≤ C) (hk : 0 ≤ k)
    (m : ℕ) (a S : ℕ → ℝ) (hV0 : V ≤ a 0) (hmono : ∀ i < m, a i ≤ a (i + 1))
    (hS : ∀ i ≤ m, |S i| ≤ C * Real.sqrt (a i)) :
    (∑ i ∈ Finset.range m, (k / (a i) ^ 4 - k / (a (i + 1)) ^ 4) * |S i|) + (k / (a m) ^ 4) * |S m| ≤
      (8 / 7 : ℝ) * C * k / (V ^ 3 * Real.sqrt V) := by
  have hge := seq_ge_of_mono hV0 hmono
  let φ : ℕ → ℝ := fun i => (a i)⁻¹ ^ 3 * (Real.sqrt (a i))⁻¹
  have hsum : (∑ i ∈ Finset.range m, (k / (a i) ^ 4 - k / (a (i + 1)) ^ 4) * |S i|) ≤
      (8 / 7 : ℝ) * C * k * (φ 0 - φ m) := by
    rw [← Finset.sum_range_sub' φ m, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have him : i < m := Finset.mem_range.mp hi
    have hai : 0 < a i := lt_of_lt_of_le hV (hge i (le_of_lt him))
    have hstep := hmono i him
    have hdiff_nn : 0 ≤ k / (a i) ^ 4 - k / (a (i + 1)) ^ 4 :=
      sub_nonneg.mpr (div_le_div_of_nonneg_left hk (by positivity) (pow_le_pow_left₀ (le_of_lt hai) hstep 4))
    have h1 : (k / (a i) ^ 4 - k / (a (i + 1)) ^ 4) * |S i| ≤
        C * k * (((a i)⁻¹ ^ 4 - (a (i + 1))⁻¹ ^ 4) * Real.sqrt (a i)) :=
      (mul_le_mul_of_nonneg_left (hS i (le_of_lt him)) hdiff_nn).trans_eq (by simp only [div_eq_mul_inv, inv_pow]; ring)
    exact h1.trans ((mul_le_mul_of_nonneg_left (inv_pow4_diff_mul_sqrt_le (a i) (a (i + 1)) hai hstep)
      (mul_nonneg hC hk)).trans_eq (by dsimp only [φ]; ring))
  have ham : 0 < a m := lt_of_lt_of_le hV (hge m le_rfl)
  have hsam : 0 < Real.sqrt (a m) := Real.sqrt_pos.mpr ham
  have hbd_eq : (k / (a m) ^ 4) * (C * Real.sqrt (a m)) = C * k * φ m := by
    dsimp only [φ]; generalize hgs : Real.sqrt (a m) = s at hsam ⊢
    have ham_eq : a m = s ^ 2 := by rw [← hgs, Real.sq_sqrt (le_of_lt ham)]
    rw [ham_eq]; field_simp
  have hbd : (k / (a m) ^ 4) * |S m| ≤ (8 / 7 : ℝ) * C * k * φ m := by
    have h1 : (k / (a m) ^ 4) * |S m| ≤ C * k * φ m :=
      (mul_le_mul_of_nonneg_left (hS m le_rfl) (by positivity)).trans_eq hbd_eq
    have hphi_nn : 0 ≤ C * k * φ m := by dsimp only [φ]; positivity
    linarith
  have ha0 : 0 < a 0 := lt_of_lt_of_le hV hV0
  have hphi0 : φ 0 ≤ 1 / (V ^ 3 * Real.sqrt V) := by
    have hden : V ^ 3 * Real.sqrt V ≤ (a 0) ^ 3 * Real.sqrt (a 0) :=
      mul_le_mul (pow_le_pow_left₀ (le_of_lt hV) hV0 3) (Real.sqrt_le_sqrt hV0) (Real.sqrt_nonneg V) (by positivity)
    have hrew : φ 0 = 1 / ((a 0) ^ 3 * Real.sqrt (a 0)) := by dsimp only [φ]; field_simp
    rw [hrew]; exact one_div_le_one_div_of_le (by positivity) hden
  have htot : (8 / 7 : ℝ) * C * k * φ 0 ≤ (8 / 7 : ℝ) * C * k / (V ^ 3 * Real.sqrt V) :=
    (mul_le_mul_of_nonneg_left hphi0 (by positivity)).trans_eq (by ring)
  linarith

theorem abel_sqrt_envelope_h1_ceiling_at_two_sqrt_k {V C k : ℝ}
    (hk : 0 < k) (hC : 0 ≤ C) (hV : 2 * Real.sqrt k ≤ V) :
    (8 / 7 : ℝ) * C * k / (V ^ 3 * Real.sqrt V) ≤
      (1 / (7 * Real.sqrt 2)) * C / (Real.sqrt k * Real.sqrt (Real.sqrt k)) := by
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have hssk : 0 < Real.sqrt (Real.sqrt k) := Real.sqrt_pos.mpr hsk
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hV0_pos : 0 < 2 * Real.sqrt k := by positivity
  have hV_pos : 0 < V := lt_of_lt_of_le hV0_pos hV
  have hden_le : (2 * Real.sqrt k) ^ 3 * Real.sqrt (2 * Real.sqrt k) ≤ V ^ 3 * Real.sqrt V :=
    mul_le_mul (pow_le_pow_left₀ (le_of_lt hV0_pos) hV 3) (Real.sqrt_le_sqrt hV) (Real.sqrt_nonneg _) (by positivity)
  have hstep : (8 / 7 : ℝ) * C * k / (V ^ 3 * Real.sqrt V) ≤
      (8 / 7 : ℝ) * C * k / ((2 * Real.sqrt k) ^ 3 * Real.sqrt (2 * Real.sqrt k)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
  refine hstep.trans_eq ?_
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt k)]
  generalize hgk : Real.sqrt k = sk at hsk hssk ⊢
  have hk_eq : k = sk ^ 2 := by rw [← hgk, Real.sq_sqrt (le_of_lt hk)]
  rw [hk_eq]; field_simp; ring

theorem abel_sqrt_envelope_at_two_sqrt_k_le {V C k : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    (hV : 2 * Real.sqrt k ≤ V) (m : ℕ) (a S : ℕ → ℝ) (hV0 : V ≤ a 0)
    (hmono : ∀ i < m, a i ≤ a (i + 1)) (hS : ∀ i ≤ m, |S i| ≤ C * Real.sqrt (a i)) :
    abelCost (fun i => k / (a i) ^ 4) m S ≤
      (1 / (7 * Real.sqrt 2)) * C / (Real.sqrt k * Real.sqrt (Real.sqrt k)) := by
  have hVpos : 0 < V := lt_of_lt_of_le (mul_pos (by norm_num) (Real.sqrt_pos.mpr hk)) hV
  exact (abel_sqrt_envelope_telescope_le hVpos hC (le_of_lt hk) m a S hV0 hmono hS).trans
    (abel_sqrt_envelope_h1_ceiling_at_two_sqrt_k hk hC hV)

theorem h1Atom_abel_sqrt_envelope_ceiling {k m : ℕ} (hk : 1 ≤ k) {V C : ℝ} (hC : 0 ≤ C)
    (hV : 2 * Real.sqrt (k : ℝ) ≤ V) (s : ℕ → ℝ) (a : ℕ → ℕ)
    (ha_pos : ∀ i < m + 1, 1 ≤ a i) (ha_mono : StrictMonoOn a (Set.Iio (m + 1)))
    (hV0 : V ≤ (a 0 : ℝ)) (hS : ∀ i ≤ m, |prefixImbalance s a i| ≤ C * Real.sqrt (a i : ℝ)) :
    |∑ i ∈ Finset.range (m + 1), s (a i) * h1Atom k (a i)| ≤
      (1 / (7 * Real.sqrt 2)) * C / (Real.sqrt (k : ℝ) * Real.sqrt (Real.sqrt (k : ℝ))) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 := abel_weighted_prefix_imbalance_bound k (m + 1) s a ha_pos ha_mono
  have hrew : (∑ i ∈ Finset.range (m + 1), (truncWeight k (m + 1) a i - truncWeight k (m + 1) a (i + 1)) *
        |prefixImbalance s a i|) = abelCost (fun i => (k : ℝ) / (a i : ℝ) ^ 4) m (prefixImbalance s a) := by
    rw [Finset.sum_range_succ]; unfold abelCost; congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have him : i < m := Finset.mem_range.mp hi
      simp [truncWeight, Nat.lt_succ_of_lt him, Nat.succ_lt_succ him]
    · simp [truncWeight]
  rw [hrew] at h1
  exact h1.trans (abel_sqrt_envelope_at_two_sqrt_k_le hkpos hC hV m (fun i => (a i : ℝ)) (prefixImbalance s a)
    hV0 (fun i hi => by exact_mod_cast le_of_lt (ha_mono (Nat.lt_succ_of_lt hi) (Nat.succ_lt_succ hi) (Nat.lt_succ_self i))) hS)

/-! ## Section 4: Wave-Increment Variance & `Split 1` Cross-Term Identities (`Run 24 B1`) -/

theorem sum_sq_eq_diag_add_offdiag {ι : Type*} [DecidableEq ι] (s : Finset ι) (d : ι → ℝ) :
    (∑ t ∈ s, d t) ^ 2 =
      (∑ t ∈ s, (d t) ^ 2) + ∑ t ∈ s, ∑ u ∈ s.filter (fun u => u ≠ t), d t * d u := by
  have h1 : (∑ t ∈ s, d t) ^ 2 = ∑ t ∈ s, ∑ u ∈ s, d t * d u := by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ => Finset.mul_sum s d (d t)
  have hsplit : ∀ t ∈ s, (∑ u ∈ s, d t * d u) =
      (d t) ^ 2 + ∑ u ∈ s.filter (fun u => u ≠ t), d t * d u := fun t ht => by
    have hpt : ∀ u ∈ s, d t * d u = (if u = t then d t * d u else 0) + (if u ≠ t then d t * d u else 0) :=
      fun u _ => by by_cases h : u = t <;> simp [h]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq' s t (fun u => d t * d u)]
    simp only [ht, ↓reduceIte, ← sq, ← Finset.sum_filter]
  rw [h1, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]

theorem sum_sq_eq_diag_add_two_cross {ι : Type*} [LinearOrder ι] (s : Finset ι) (d : ι → ℝ) :
    (∑ t ∈ s, d t) ^ 2 =
      (∑ t ∈ s, (d t) ^ 2) + 2 * ∑ t ∈ s, ∑ u ∈ s.filter (fun u => t < u), d t * d u := by
  have h1 : (∑ t ∈ s, d t) ^ 2 = ∑ t ∈ s, ∑ u ∈ s, d t * d u := by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ => Finset.mul_sum s d (d t)
  have hsplit : ∀ t ∈ s, (∑ u ∈ s, d t * d u) =
      (d t) ^ 2 + (∑ u ∈ s.filter (fun u => t < u), d t * d u) +
        (∑ u ∈ s.filter (fun u => u < t), d t * d u) := fun t ht => by
    have hpt : ∀ u ∈ s, d t * d u = (if u = t then d t * d u else 0) +
        (if t < u then d t * d u else 0) + (if u < t then d t * d u else 0) := fun u _ => by
      rcases lt_trichotomy u t with h | rfl | h
      · simp [ne_of_lt h, not_lt_of_gt h, h]
      · simp
      · simp [ne_of_gt h, h, not_lt_of_gt h]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq' s t (fun u => d t * d u)]
    simp only [ht, ↓reduceIte, ← sq, ← Finset.sum_filter]
  have hsymm : (∑ t ∈ s, ∑ u ∈ s.filter (fun u => u < t), d t * d u) =
      ∑ t ∈ s, ∑ u ∈ s.filter (fun u => t < u), d t * d u := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
  rw [h1, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib, hsymm]; ring

theorem sum_sq_le_diag_of_nonpos_cross {ι : Type*} [LinearOrder ι] (s : Finset ι) (d : ι → ℝ)
    (hcross : ∑ t ∈ s, ∑ u ∈ s.filter (fun u => t < u), d t * d u ≤ 0) :
    (∑ t ∈ s, d t) ^ 2 ≤ ∑ t ∈ s, (d t) ^ 2 := by
  linarith [sum_sq_eq_diag_add_two_cross s d]
theorem split1_wave_energy_decomp {ι : Type*} (s : Finset ι) (L R : ι → ℝ) :
    (∑ t ∈ s, (L t + R t) ^ 2) =
      (∑ t ∈ s, (L t) ^ 2) + (∑ t ∈ s, (R t) ^ 2) + 2 * ∑ t ∈ s, L t * R t := by
  have hexp : ∀ t ∈ s, (L t + R t) ^ 2 = (L t) ^ 2 + (R t) ^ 2 + 2 * (L t * R t) := fun _ _ => by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
theorem split1_wave_energy_le_sum_sq_of_nonpos_cross {ι : Type*} (s : Finset ι) (L R : ι → ℝ)
    (hcross : ∑ t ∈ s, L t * R t ≤ 0) :
    (∑ t ∈ s, (L t + R t) ^ 2) ≤ (∑ t ∈ s, (L t) ^ 2) + ∑ t ∈ s, (R t) ^ 2 := by
  linarith [split1_wave_energy_decomp s L R]

end

end ExactFlickerTheorem.RiemannHypothesis.Research.OddPrefixEvenLiftAndMacroWaveSplitBridge
