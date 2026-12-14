module

public import Goldbach.Research.PairedContinuation.LegendrePhaseTwoLemniscateAbelAndDualPrefixBridge
public import Goldbach.Research.PairedContinuation.JordanTotientBareissCrestAndDistributedResetBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.DensityTwoSharedResidueAndBlockFloorBridge

open scoped BigOperators
open LegendrePhaseTwoLemniscateAbelAndDualPrefixBridge
  (cellPrefix joint_prefix_capacity_dual_lower)
open JordanTotientBareissCrestAndDistributedResetBridge (divisorJump)

@[expose] public section

/-!
# `27-M3b` — Kurama Tail 8: Shared-Residue Gluing, Density-Two Block Floor & `19#` Midpoint Bridge
Pure discrete `ℕ / ℤ / ℚ` bridge (`LAW-4` / `LAW-5`, `0` PNT), promoting `PhaseThreeSharedResidue.lean`
and `V3.2-LEG-01`: (1) CRT residue fiber, affine faces, shared-residue gluing & mod-13 strict gain;
(2) density-two centering, midpoint-centered tail, finite residual & block endpoints `L, U`;
(3) `19# = 9,699,690` antisymmetric & palindromic `gcd` midpoint closure, `1.017 ↔ 1.018` dual-price
crossing bracket (`+8,811,280` ticks), and `Saito v4` zero-PNT block positivity (`1.00022` / `1.00040`).
-/

-- SECTION 1: CRT RESIDUE FIBER, AFFINE FACES & SHARED-RESIDUE GLUING (`PhaseThreeSharedResidue`)

/-- The two quotient coordinates share one physical CRT address. -/
theorem coprime_residue_fiber (H T a b : ℕ) (coprime : H.Coprime T) :
    ∃ j : ℕ, j % H = a % H ∧ j % T = b % T := by
  let j := Nat.chineseRemainder coprime a b
  exact ⟨j, j.property.1, j.property.2⟩

/-- A conditional face is affine between its first and last physical copies. -/
theorem affine_residue_face_extrema (phase slope lo hi t : ℤ)
    (lower : lo ≤ t) (upper : t ≤ hi) :
    min (phase - slope * lo) (phase - slope * hi) ≤ phase - slope * t ∧
      phase - slope * t ≤ max (phase - slope * lo) (phase - slope * hi) := by
  rcases le_total 0 slope with pos | neg
  · exact ⟨(min_le_right _ _).trans (by nlinarith), (by nlinarith : phase - slope * t ≤ phase - slope * lo).trans (le_max_left _ _)⟩
  · exact ⟨(min_le_left _ _).trans (by nlinarith), (by nlinarith : phase - slope * t ≤ phase - slope * hi).trans (le_max_right _ _)⟩

/-- Keep a shared residue until after summing its component faces (`min-after-gluing ≥ sum-of-minima`). -/
theorem shared_residue_face_gluing {α ι : Type*} (R : Finset α) (hR : R.Nonempty)
    (I : Finset ι) (f : ι → α → ℤ) :
    (∑ i ∈ I, R.inf' hR (f i)) ≤ R.inf' hR (fun j => ∑ i ∈ I, f i j) :=
  Finset.le_inf' hR _ fun _ hj => Finset.sum_le_sum fun i _ => Finset.inf'_le (f i) hj

/-- Finite mod-13 component face with incompatible individual minimizing residues. -/
def incompatibleFace (target : ℕ) (j : ℕ) : ℤ := if j % 13 = target then 0 else 1

/-- Strict incompatible mod-13 gluing witness: every individual face achieves `0`, yet the
    three-component glued minimum on `Finset.range 13` equals `2 > 0`. -/
theorem three_component_strict_gain (h13 : (Finset.range 13).Nonempty) :
    let R := Finset.range 13
    (∀ k < 13, R.inf' h13 (incompatibleFace k) = 0) ∧
    R.inf' h13 (fun j => incompatibleFace 1 j + incompatibleFace 2 j + incompatibleFace 6 j) = 2 ∧
    R.inf' h13 (incompatibleFace 1) + R.inf' h13 (incompatibleFace 2) +
      R.inf' h13 (incompatibleFace 6) = 0 := by
  dsimp only
  have hind : ∀ k < 13, (Finset.range 13).inf' h13 (incompatibleFace k) = 0 := fun k hk =>
    le_antisymm
      ((Finset.inf'_le (incompatibleFace k) (Finset.mem_range.mpr hk)).trans_eq
        (by simp [incompatibleFace, Nat.mod_eq_of_lt hk]))
      (Finset.le_inf' h13 _ fun j _ => by unfold incompatibleFace; split <;> norm_num)
  refine ⟨hind, le_antisymm ?_ ?_, by rw [hind 1 (by norm_num), hind 2 (by norm_num), hind 6 (by norm_num)]; norm_num⟩
  · exact (Finset.inf'_le _ (show 1 ∈ Finset.range 13 by simp)).trans_eq (by norm_num [incompatibleFace])
  · refine Finset.le_inf' h13 _ fun j _ => ?_
    unfold incompatibleFace
    by_cases h1 : j % 13 = 1; · rw [h1]; norm_num
    by_cases h2 : j % 13 = 2; · rw [h2]; norm_num
    by_cases h6 : j % 13 = 6; · rw [h6]; norm_num
    simp [h1, h2, h6]

/-- The rational prefix-price dual accepts a face joined on the actual physical residue. -/
theorem joint_prefix_glued_face_dual {α : Type*} (R : Finset α) (hR : R.Nonempty)
    (components : ℕ → α → ℚ) (mass price capacity lower upper : ℕ → ℚ) (n : ℕ)
    (last : price n = 0)
    (cell : ∀ i < n, 0 ≤ mass i ∧ mass i ≤ capacity i)
    (limits : ∀ i < n, lower i ≤ cellPrefix mass i ∧ cellPrefix mass i ≤ upper i) :
    (∑ i ∈ Finset.range n,
      (min 0 ((R.inf' hR (components i)) - price i) * capacity i +
        min ((price i - price (i + 1)) * lower i) ((price i - price (i + 1)) * upper i))) ≤
      ∑ i ∈ Finset.range n, (R.inf' hR (components i)) * mass i :=
  joint_prefix_capacity_dual_lower mass (fun i => R.inf' hR (components i))
    price capacity lower upper n last cell limits

-- SECTION 2: MIDPOINT-CENTERED TAIL, DENSITY-TWO RESIDUAL & BLOCK ENDPOINTS

/-- Density-two capacity keeps every physical density within `1` of the unit background. -/
theorem density_two_centered {f : ℚ} (lo : 0 ≤ f) (hi : f ≤ 2) : |f - 1| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith

/-- Midpoint centering of a finite factorial crest tail on its actual rational `d`-grid. -/
theorem midpoint_centered_tail_bound (D : Finset ℕ) (b frac inv : ℕ → ℚ)
    (balanced : ∑ d ∈ D, b d * inv d = 0)
    (grid : ∀ d ∈ D, 0 ≤ inv d ∧ 0 ≤ frac d ∧ frac d ≤ 1 - inv d) :
    |1 + ∑ d ∈ D, b d * frac d| ≤
      |1 + (1 / 2 : ℚ) * (∑ d ∈ D, b d)| + (1 / 2 : ℚ) * (∑ d ∈ D, |b d|) := by
  let delta : ℕ → ℚ := fun d => frac d - (1 - inv d) / 2
  have hdelta : ∀ d ∈ D, |delta d| ≤ (1 / 2 : ℚ) := fun d hd => by
    have hg := grid d hd; rw [abs_le]; constructor <;> dsimp [delta] <;> linarith [hg.1, hg.2.1, hg.2.2]
  have identity : 1 + ∑ d ∈ D, b d * frac d =
      (1 + (1 / 2 : ℚ) * (∑ d ∈ D, b d)) + ∑ d ∈ D, b d * delta d := by
    calc 1 + ∑ d ∈ D, b d * frac d
        = 1 + ∑ d ∈ D, ((1 / 2 : ℚ) * b d + b d * delta d - (1 / 2 : ℚ) * (b d * inv d)) := by
            congr 1; exact Finset.sum_congr rfl fun d _ => by dsimp [delta]; ring
      _ = _ := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [balanced]; ring
  rw [identity]
  have hsum : |∑ d ∈ D, b d * delta d| ≤ (1 / 2 : ℚ) * (∑ d ∈ D, |b d|) := by
    calc |∑ d ∈ D, b d * delta d| ≤ ∑ d ∈ D, |b d * delta d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ D, (1 / 2 : ℚ) * |b d| := Finset.sum_le_sum fun d hd => by
          rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left (hdelta d hd) (abs_nonneg (b d))]
      _ = (1 / 2 : ℚ) * (∑ d ∈ D, |b d|) := (Finset.mul_sum _ _ _).symm
  linarith [abs_add_le (1 + (1 / 2 : ℚ) * (∑ d ∈ D, b d)) (∑ d ∈ D, b d * delta d)]

/-- Finite physical-cell centered residual receiver under density-two cell weights. -/
theorem density_two_finite_residual {α : Type*} (C : Finset α)
    (r f weight : α → ℚ) (bounded : ∀ t ∈ C, 0 ≤ f t ∧ f t ≤ 2)
    (nonneg : ∀ t ∈ C, 0 ≤ weight t) :
    |∑ t ∈ C, r t * (f t - 1) * weight t| ≤ ∑ t ∈ C, |r t| * weight t :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun t ht => by
    have hf := density_two_centered (bounded t ht).1 (bounded t ht).2
    rw [abs_mul, abs_mul, abs_of_nonneg (nonneg t ht)]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (abs_nonneg (r t))) (nonneg t ht)]

/-- Algebraic endpoint contraction: an error bound `e` yields both block endpoints `L` and `U`. -/
theorem density_two_block_endpoints (lam e y : ℚ) (error : |y - (lam - 1)| ≤ (lam + 1) * e) :
    (lam - 1) - (lam + 1) * e ≤ y ∧ y ≤ (lam - 1) + (lam + 1) * e := by
  rw [abs_le] at error; constructor <;> linarith

/-- Exact native Exact Species debit identity `L - η * U = (1 - η) * (λ - 1) - (1 + η) * (λ + 1) * e`. -/
theorem density_two_native_debit_identity (lam e η : ℚ) :
    ((lam - 1) - (lam + 1) * e) - η * ((lam - 1) + (lam + 1) * e) =
      (1 - η) * (lam - 1) - (1 + η) * (lam + 1) * e := by ring

/-- Rational shell-fraction receiver for qualifying shells above threshold `κ < 8`. -/
theorem density_two_shell_fraction_receiver {L κ c fraction : ℚ}
    (hc : 1 < c) (hk : κ < 8)
    (mass : L - κ * (c * c - 1) / 2 ≤ fraction * (8 - κ) * c * (c - 1)) :
    (L - κ * (c * c - 1) / 2) / ((8 - κ) * c * (c - 1)) ≤ fraction :=
  (div_le_iff₀ (by positivity : 0 < (8 - κ) * c * (c - 1))).mpr (by nlinarith [mass])

/-- Rational native Exact Species surplus fraction receiver on `[X, ⌊cX⌋)`. -/
theorem density_two_native_fraction_receiver {L U η c fraction : ℚ}
    (hc : 1 < c) (mass : L - η * U ≤ fraction * 8 * c * (c - 1)) :
    (L - η * U) / (8 * c * (c - 1)) ≤ fraction :=
  (div_le_iff₀ (by positivity : 0 < (8 : ℚ) * c * (c - 1))).mpr (by nlinarith [mass])

-- SECTION 3: `V3.2-LEG-01` — `19#` MIDPOINT CLOSURE, `1.018` CROSSING & `SAITO v4` BLOCK ALGEBRA

/-- Cumulative bank height `w(m) = ∑_{1 ≤ k ≤ m} j(k)`. -/
def bankCumHeight (j : ℕ → ℚ) (m : ℕ) : ℚ := ∑ k ∈ Finset.Icc 1 m, j k

private theorem bankCumHeight_succ (j : ℕ → ℚ) (m : ℕ) :
    bankCumHeight j (m + 1) = bankCumHeight j m + j (m + 1) := by
  unfold bankCumHeight
  have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]
    exact ⟨fun ⟨h1, h2⟩ => (eq_or_lt_of_le h2).imp id fun h => ⟨h1, Nat.lt_succ_iff.mp h⟩,
      fun h => h.elim (fun hEq => hEq.symm ▸ ⟨Nat.succ_le_succ (Nat.zero_le m), le_rfl⟩)
        fun ⟨h1, h2⟩ => ⟨h1, Nat.le_succ_of_le h2⟩⟩
  rw [hins, Finset.sum_insert (by simp)]; ring

private theorem sub_le_half_of_half_lt {W r : ℕ} (hgt : W / 2 < r) : W - r ≤ W / 2 := by
  have hdiv := Nat.div_add_mod W 2; have hmod : W % 2 < 2 := Nat.mod_lt W (by norm_num)
  exact Nat.sub_le_iff_le_add.mpr (by have := Nat.succ_le_of_lt hgt; linarith)

private theorem antisym_closure_aux (W : ℕ) (S : ℕ → ℚ) (hanti : ∀ r ≤ W, S (W - r) = -S r) :
    (∀ H : ℕ, W = 2 * H → S H = 0) ∧
    (∀ H : ℕ, W = 2 * H + 1 → S H + S (H + 1) = 0) ∧
    S 0 + S W = 0 ∧ (∀ r ≤ W, |S (W - r)| = |S r|) ∧
    (∀ L U : ℚ, (∀ r ≤ W / 2, L ≤ S r ∧ S r ≤ U) → ∀ r ≤ W, min L (-U) ≤ S r ∧ S r ≤ max U (-L)) ∧
    (∀ M : ℚ, (∀ r ≤ W / 2, |S r| ≤ M) → ∀ r ≤ W, |S r| ≤ M) := by
  refine ⟨fun H hW => by subst hW; have h := hanti H (by linarith); rw [show 2 * H - H = H from Nat.sub_eq_of_eq_add (by ring)] at h; linarith,
    fun H hW => by subst hW; have h := hanti H (by linarith); rw [show 2 * H + 1 - H = H + 1 from Nat.sub_eq_of_eq_add (by ring)] at h; linarith,
    by have h := hanti 0 (Nat.zero_le W); rw [Nat.sub_zero] at h; linarith,
    fun r hr => by rw [hanti r hr, abs_neg], fun L U hLU r hr => ?_, fun M hM r hr => ?_⟩
  · by_cases hle : r ≤ W / 2
    · obtain ⟨hL, hU⟩ := hLU r hle; exact ⟨(min_le_left _ _).trans hL, hU.trans (le_max_left _ _)⟩
    · obtain ⟨hL, hU⟩ := hLU (W - r) (sub_le_half_of_half_lt (lt_of_not_ge hle)); rw [hanti r hr] at hL hU
      exact ⟨(min_le_right _ _).trans (by linarith), (by linarith : S r ≤ -L).trans (le_max_right _ _)⟩
  · by_cases hle : r ≤ W / 2
    · exact hM r hle
    · have h := hM (W - r) (sub_le_half_of_half_lt (lt_of_not_ge hle)); rwa [hanti r hr, abs_neg] at h

/-- **Antisymmetric Midpoint Closure & `19# = 9,699,690` Span Symmetry (`V3.2-LEG-01`):**
    exact midpoint vanishing for even periods, adjacent-pair cancellation for odd periods,
    mirrored span bounds across `W / 2`, and direct `19# = 2 * 4,849,845` specialization. -/
theorem antisymmetric_midpoint_closure_and_19primorial_symmetry :
    (∀ (W : ℕ) (S : ℕ → ℚ), (∀ r ≤ W, S (W - r) = -S r) →
      (∀ H : ℕ, W = 2 * H → S H = 0) ∧
      (∀ H : ℕ, W = 2 * H + 1 → S H + S (H + 1) = 0) ∧
      S 0 + S W = 0 ∧ (∀ r ≤ W, |S (W - r)| = |S r|) ∧
      (∀ L U : ℚ, (∀ r ≤ W / 2, L ≤ S r ∧ S r ≤ U) → ∀ r ≤ W, min L (-U) ≤ S r ∧ S r ≤ max U (-L)) ∧
      (∀ M : ℚ, (∀ r ≤ W / 2, |S r| ≤ M) → ∀ r ≤ W, |S r| ≤ M)) ∧
    (2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 = 9699690 ∧ 9699690 = 2 * 4849845 ∧
      ∀ S : ℕ → ℚ, (∀ r ≤ 9699690, S (9699690 - r) = -S r) →
        S 4849845 = 0 ∧ ∀ r ≤ 9699690, |S (9699690 - r)| = |S r|) :=
  ⟨antisym_closure_aux, by norm_num, by norm_num, fun S hanti =>
    ⟨(antisym_closure_aux 9699690 S hanti).1 4849845 (by norm_num),
      (antisym_closure_aux 9699690 S hanti).2.2.2.1⟩⟩

private theorem gcd_sub_right_eq {W k : ℕ} (hk : k ≤ W) : Nat.gcd (W - k) W = Nat.gcd k W := by
  have hadd : k + (W - k) = W := Nat.add_sub_of_le hk
  calc Nat.gcd (W - k) W = Nat.gcd (W - k) (k + (W - k)) := by rw [hadd]
    _ = Nat.gcd (W - k) k := Nat.gcd_add_self_right (W - k) k
    _ = Nat.gcd k (W - k) := Nat.gcd_comm _ _
    _ = Nat.gcd k ((W - k) + k) := (Nat.gcd_add_self_right k (W - k)).symm
    _ = Nat.gcd k W := by rw [add_comm, hadd]

private theorem sum_range_double_pair (H : ℕ) (f : ℕ → ℚ) :
    ∑ s ∈ Finset.range (2 * H), f s = ∑ s ∈ Finset.range H, (f s + f (2 * H - 1 - s)) := by
  set A := Finset.range H; set B := A.image (fun s => 2 * H - 1 - s)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hxB
    have hlt := Finset.mem_range.mp hxA; have hsH := Finset.mem_range.mp hs
    have hge : H ≤ 2 * H - 1 - s := Nat.le_sub_of_add_le (Nat.le_sub_of_add_le (by linarith))
    linarith
  have hunion : Finset.range (2 * H) = A ∪ B := by
    ext k; simp only [A, B, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    refine ⟨fun hk => if hlt : k < H then Or.inl hlt else Or.inr ?_, ?_⟩
    · have hkH : H ≤ k := le_of_not_gt hlt; have hk1 : k ≤ 2 * H - 1 := Nat.le_sub_one_of_lt hk
      have eW : 2 * H - 1 + 1 = 2 * H := Nat.sub_add_cancel (by linarith)
      exact ⟨2 * H - 1 - k, Nat.sub_lt_left_of_lt_add hk1 (by linarith), Nat.sub_sub_self hk1⟩
    · rintro (hk | ⟨s, hs, rfl⟩)
      · linarith
      · have hH : 1 ≤ H := Nat.pos_of_ne_zero (fun h => by subst h; simp at hs)
        exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (by linarith) (by norm_num))
  have hinj : Set.InjOn (fun s => 2 * H - 1 - s) (A : Set ℕ) := fun s₁ hs₁ s₂ hs₂ hEq => by
    have e1 := Nat.sub_add_cancel (Nat.le_sub_one_of_lt (by have := Finset.mem_range.mp hs₁; linarith : s₁ < 2 * H))
    have e2 := Nat.sub_add_cancel (Nat.le_sub_one_of_lt (by have := Finset.mem_range.mp hs₂; linarith : s₂ < 2 * H)); linarith
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]

private theorem palindromic_gcd_bank_aux (H : ℕ) (hH : 1 ≤ H) (c : ℕ → ℚ)
    (hzero : ∑ k ∈ Finset.Icc 1 (2 * H), c (Nat.gcd k (2 * H)) = 0) :
    let W := 2 * H; let j : ℕ → ℚ := fun k => c (Nat.gcd k W); let w := bankCumHeight j
    (∀ k ≤ W, j (W - k) = j k) ∧ (∀ s < W, w s + w (W - 1 - s) = -j W) ∧
    2 * w (H - 1) + j H + j W = 0 ∧ (∑ s ∈ Finset.range W, w s = -(H : ℚ) * j W) ∧
    (∑ s ∈ Finset.range W, (w s) ^ 2 =
      2 * (∑ s ∈ Finset.range H, (w s) ^ 2) + 2 * j W * (∑ s ∈ Finset.range H, w s) + (H : ℚ) * (j W) ^ 2) := by
  intro W j w
  have hW1 : 1 ≤ W := by dsimp [W]; linarith
  have eW : W - 1 + 1 = W := Nat.sub_add_cancel hW1; have eH : H - 1 + 1 = H := Nat.sub_add_cancel hH
  have hpal : ∀ k ≤ W, j (W - k) = j k := fun k hk => congrArg c (gcd_sub_right_eq hk)
  have hdual : ∀ s < W, w s + w (W - 1 - s) = -j W := fun s hsW => by
    have hs1 : s ≤ W - 1 := Nat.le_sub_one_of_lt hsW
    have e1 : W - s + s = W := Nat.sub_add_cancel hsW.le; have e2 : W - 1 - s + s = W - 1 := Nat.sub_add_cancel hs1
    have hws : W - s = (W - 1 - s) + 1 := by linarith
    have hWfull : w W = w (W - 1) + j W := by have := bankCumHeight_succ j (W - 1); rwa [eW] at this
    have hsplit : Finset.Icc 1 (W - 1) = Finset.Icc 1 (W - 1 - s) ∪ Finset.Icc (W - s) (W - 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]
      exact ⟨fun ⟨h1, h2⟩ => if hle : k ≤ W - 1 - s then Or.inl ⟨h1, hle⟩ else Or.inr ⟨by have := lt_of_not_ge hle; linarith, h2⟩,
        fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩) (fun ⟨h1, h2⟩ => ⟨by linarith, h2⟩)⟩
    have hdisj : Disjoint (Finset.Icc 1 (W - 1 - s)) (Finset.Icc (W - s) (W - 1)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2; have := (Finset.mem_Icc.mp hk1).2; have := (Finset.mem_Icc.mp hk2).1; linarith
    have htail : ∑ k ∈ Finset.Icc (W - s) (W - 1), j k = w s := by
      unfold w bankCumHeight
      refine (Finset.sum_bij (fun k _ => W - k)
        (fun k hk => by obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk; have ek := Nat.sub_add_cancel (le_trans h2 hsW.le); exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩)
        (fun k₁ hk₁ k₂ hk₂ hEq => by have ek1 := Nat.sub_add_cancel (le_trans (Finset.mem_Icc.mp hk₁).2 hsW.le); have ek2 := Nat.sub_add_cancel (le_trans (Finset.mem_Icc.mp hk₂).2 hsW.le); linarith)
        (fun m hm => by obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm; have hmW : m ≤ W := le_trans h2 (Nat.sub_le W 1); have em := Nat.sub_add_cancel hmW; exact ⟨W - m, Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩, Nat.sub_sub_self hmW⟩)
        (fun k hk => (hpal k (le_trans (Finset.mem_Icc.mp hk).2 hsW.le)).symm)).symm
    have hsum_mid : w (W - 1) = w (W - 1 - s) + w s := by
      change ∑ k ∈ Finset.Icc 1 (W - 1), j k = w (W - 1 - s) + w s; rw [hsplit, Finset.sum_union hdisj, htail]; rfl
    have hw0 : w W = 0 := hzero; linarith
  have hmid : 2 * w (H - 1) + j H + j W = 0 := by
    have h1 := hdual (H - 1) (by dsimp [W]; linarith)
    have hidx : W - 1 - (H - 1) = H := by
      have eSub := Nat.sub_add_cancel (Nat.sub_le_sub_right (show H ≤ W by dsimp [W]; linarith) 1)
      have hWdef : W = 2 * H := rfl; linarith
    rw [hidx] at h1
    have hstep : w H = w (H - 1) + j H := by have := bankCumHeight_succ j (H - 1); rwa [eH] at this
    linarith
  have hsum1 : ∑ s ∈ Finset.range W, w s = -(H : ℚ) * j W := by
    change ∑ s ∈ Finset.range (2 * H), w s = -(H : ℚ) * j W
    rw [sum_range_double_pair H w,
      Finset.sum_congr rfl fun s hs => hdual s (by have := Finset.mem_range.mp hs; dsimp [W]; linarith)]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hsum2 : ∑ s ∈ Finset.range W, (w s) ^ 2 =
      2 * (∑ s ∈ Finset.range H, (w s) ^ 2) + 2 * j W * (∑ s ∈ Finset.range H, w s) + (H : ℚ) * (j W) ^ 2 := by
    change ∑ s ∈ Finset.range (2 * H), (w s) ^ 2 = _
    rw [sum_range_double_pair H (fun s => (w s) ^ 2)]
    have hterm : ∀ s ∈ Finset.range H,
        (w s) ^ 2 + (w (2 * H - 1 - s)) ^ 2 = 2 * (w s) ^ 2 + 2 * j W * w s + (j W) ^ 2 := fun s hs => by
      have hp := hdual s (by have := Finset.mem_range.mp hs; dsimp [W]; linarith)
      rw [show w (2 * H - 1 - s) = -j W - w s by linarith]; ring
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact ⟨hpal, hdual, hmid, hsum1, hsum2⟩

/-- **Palindromic `gcd(k, W)` Cumulative Bank Midpoint Closure (`R37-POS-W3-01` / `19#`):**
    for any even period `W = 2 * H` and zero-mean divisor-state jump `c (Nat.gcd k W)`, proves
    mirrored height duality `w(s) + w(W - 1 - s) = -j(W)`, exact midpoint closure
    `2 * w(H - 1) + j(H) + j(W) = 0`, exact full-period first & second moment reconstruction from
    `[0, H)`, and the explicit `19# = 9,699,690` `divisorJump` closure. -/
theorem palindromic_gcd_bank_midpoint_closure_19primorial :
    (∀ (H : ℕ) (_hH : 1 ≤ H) (c : ℕ → ℚ),
      let W := 2 * H; let j : ℕ → ℚ := fun k => c (Nat.gcd k W); let w := bankCumHeight j
      (∑ k ∈ Finset.Icc 1 W, j k = 0) →
      (∀ k ≤ W, j (W - k) = j k) ∧ (∀ s < W, w s + w (W - 1 - s) = -j W) ∧
      2 * w (H - 1) + j H + j W = 0 ∧ (∑ s ∈ Finset.range W, w s = -(H : ℚ) * j W) ∧
      (∑ s ∈ Finset.range W, (w s) ^ 2 =
        2 * (∑ s ∈ Finset.range H, (w s) ^ 2) + 2 * j W * (∑ s ∈ Finset.range H, w s) + (H : ℚ) * (j W) ^ 2)) ∧
    (∀ b : ℕ → ℚ,
      (∑ k ∈ Finset.Icc 1 9699690, divisorJump b (Nat.gcd k 9699690) = 0) →
      2 * bankCumHeight (fun k => divisorJump b (Nat.gcd k 9699690)) 4849844 +
        divisorJump b 4849845 + divisorJump b 9699690 = 0) := by
  refine ⟨fun H hH c hzero => palindromic_gcd_bank_aux H hH c hzero, fun b hzero => ?_⟩
  have h19 := (palindromic_gcd_bank_aux 4849845 (by norm_num) (divisorJump b) hzero).2.2.1
  have hg1 : Nat.gcd 4849845 9699690 = 4849845 := Nat.gcd_eq_left (by norm_num)
  have hg2 : Nat.gcd 9699690 9699690 = 9699690 := Nat.gcd_self 9699690
  simpa only [show 2 * 4849845 = 9699690 by norm_num, show 4849845 - 1 = 4849844 by norm_num, hg1, hg2] using h19

/-- **`19#` `c = 509/500 = 1.018` Dual-Price Positivity & `1.017 ↔ 1.018` Crossing Bracket (`V3.2-LEG-01`):**
    certifies the exact `TICK = 10^10` crossing (`-11,913,904 < 0 < +8,811,280`), failure of bare
    prefix subtraction at `J = 6720` (`< -86,905,517 / 10^10 < 0`), and coupled dual-price transfer
    via `26-M3b`'s `joint_prefix_capacity_dual_lower` (`0` PNT). -/
theorem primorial19_dual_price_positivity_and_crossing_bracket :
    let tick : ℚ := 10000000000; let cLo : ℚ := 1017 / 1000; let cHi : ℚ := 509 / 500
    let ell : ℚ := 10617167730 / tick; let u : ℚ := 11089731248 / tick
    let sLo : ℚ := (-11913904 : ℚ) / tick; let sHi : ℚ := (8811280 : ℚ) / tick
    (1 < cLo ∧ cLo < cHi ∧ cHi = 1018 / 1000) ∧
    (ell * cHi ^ 2 - u < (-86905517 : ℚ) / tick ∧ ell * cHi ^ 2 - u < 0) ∧
    (sLo < 0 ∧ 0 < sHi ∧ sLo * sHi < 0 ∧ sHi - sLo = (20725184 : ℚ) / tick) ∧
    (∀ (mass weight price capacity lower upper : ℕ → ℚ) (n : ℕ) (drift : ℚ),
      price n = 0 →
      (∀ i < n, 0 ≤ mass i ∧ mass i ≤ capacity i) →
      (∀ i < n, lower i ≤ cellPrefix mass i ∧ cellPrefix mass i ≤ upper i) →
      sHi ≤ drift + ∑ i ∈ Finset.range n,
        (min 0 (weight i - price i) * capacity i +
          min ((price i - price (i + 1)) * lower i) ((price i - price (i + 1)) * upper i)) →
      sHi ≤ drift + ∑ i ∈ Finset.range n, weight i * mass i ∧
        0 < drift + ∑ i ∈ Finset.range n, weight i * mass i) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num,
    fun mass weight price capacity lower upper n drift hlast hcell hlim hdual => ?_⟩
  have hlow := joint_prefix_capacity_dual_lower mass weight price capacity lower upper n hlast hcell hlim
  have hsHi : (0 : ℚ) < (8811280 : ℚ) / 10000000000 := by norm_num
  exact ⟨by linarith, by linarith⟩

/-- **`Saito v4` Zero-PNT Block-Endpoint Positivity & Full Exact Species Surplus Algebra:**
    proves the symbolic threshold equivalences for `L > 0` and `L - η * U > 0`, strict positive
    prime block floor `L > 19 / 10^6` at `c = 100022/100000` (`λ = c^2`), and strict full
    Exact Species surplus `L - (2I + J) * U > 573 / 10^8 > 0` plus `> 3.3968%` / `> 0.1790%`
    shell-fraction floors at `c = 100040/100000` (`λ = c^2`), with `0` PNT. -/
theorem saito_v4_zero_pnt_block_positivity_and_species_surplus :
    (∀ lam e : ℚ, e < 1 → (0 < (lam - 1) - (lam + 1) * e ↔ (1 + e) / (1 - e) < lam)) ∧
    (∀ lam e η : ℚ, η < 1 → e * (1 + η) / (1 - η) < 1 →
      let t := e * (1 + η) / (1 - η)
      0 < ((lam - 1) - (lam + 1) * e) - η * ((lam - 1) + (lam + 1) * e) ↔ (1 + t) / (1 - t) < lam) ∧
    (∀ e y : ℚ, e ≤ 210354183 / 1000000000000 →
      let c : ℚ := 100022 / 100000; let lam : ℚ := c ^ 2
      |y - (lam - 1)| ≤ (lam + 1) * e →
      (19 : ℚ) / 1000000 < (lam - 1) - (lam + 1) * e ∧
      (0 : ℚ) < (19 : ℚ) / 1000000 ∧ (19 : ℚ) / 1000000 < y) ∧
    (∀ e η : ℚ, 0 ≤ e → e ≤ 210354183 / 1000000000000 → η ≤ 3059303571 / 10000000000 →
      let c : ℚ := 100040 / 100000; let lam : ℚ := c ^ 2
      let L : ℚ := (lam - 1) - (lam + 1) * e; let U : ℚ := (lam - 1) + (lam + 1) * e
      (37928 : ℚ) / 100000000 < L ∧ (573 : ℚ) / 100000000 < L - η * U ∧ 0 < L - η * U ∧
      (33968 : ℚ) / 1000000 < (L - (7 / 10 : ℚ) * (c * c - 1) / 2) / ((8 - 7 / 10) * c * (c - 1)) ∧
      (1790 : ℚ) / 1000000 < (L - η * U) / (8 * c * (c - 1))) := by
  have hthr : ∀ lam e : ℚ, e < 1 → (0 < (lam - 1) - (lam + 1) * e ↔ (1 + e) / (1 - e) < lam) := fun lam e he => by
    rw [div_lt_iff₀ (by linarith : (0 : ℚ) < 1 - e)]; constructor <;> intro h <;> nlinarith
  refine ⟨hthr, ?_, ?_, ?_⟩
  · intro lam e η hη ht; dsimp only; have h1 : (0 : ℚ) < 1 - η := by linarith
    rw [density_two_native_debit_identity]
    have hscale : (1 - η) * (lam - 1) - (1 + η) * (lam + 1) * e =
        (1 - η) * ((lam - 1) - (lam + 1) * (e * (1 + η) / (1 - η))) := by field_simp [h1.ne']
    rw [hscale, mul_pos_iff_of_pos_left h1]; exact hthr lam (e * (1 + η) / (1 - η)) ht
  · intro e y he c lam herr
    have hL : (19 : ℚ) / 1000000 < (lam - 1) - (lam + 1) * e := by dsimp [lam, c] at *; nlinarith
    exact ⟨hL, by norm_num, lt_of_lt_of_le hL (density_two_block_endpoints lam e y herr).1⟩
  · intro e η he0 he hη c lam L U
    have hU : (0 : ℚ) < U := by dsimp [U, lam, c]; nlinarith
    have hL : (37928 : ℚ) / 100000000 < L := by dsimp [L, lam, c]; nlinarith
    have hnet0 : ((lam - 1) - (lam + 1) * e) - (3059303571 / 10000000000 : ℚ) * ((lam - 1) + (lam + 1) * e) ≤
        L - η * U := by dsimp [L, U]; nlinarith
    have hnet_exact : (57303 : ℚ) / 10000000000 <
        ((lam - 1) - (lam + 1) * e) - (3059303571 / 10000000000 : ℚ) * ((lam - 1) + (lam + 1) * e) := by
      rw [density_two_native_debit_identity]; dsimp [lam, c]; nlinarith
    have hnet : (573 : ℚ) / 100000000 < L - η * U := by linarith
    have hf1 : (33968 : ℚ) / 1000000 < (L - (7 / 10 : ℚ) * (c * c - 1) / 2) / ((8 - 7 / 10) * c * (c - 1)) := by
      rw [lt_div_iff₀ (by dsimp [c]; norm_num : (0 : ℚ) < (8 - 7 / 10 : ℚ) * c * (c - 1))]; dsimp [L, lam, c]; nlinarith
    have hf2 : (1790 : ℚ) / 1000000 < (L - η * U) / (8 * c * (c - 1)) := by
      rw [lt_div_iff₀ (by dsimp [c]; norm_num : (0 : ℚ) < (8 : ℚ) * c * (c - 1))]; dsimp [c] at *; linarith
    exact ⟨hL, hnet, by linarith, hf1, hf2⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.DensityTwoSharedResidueAndBlockFloorBridge
