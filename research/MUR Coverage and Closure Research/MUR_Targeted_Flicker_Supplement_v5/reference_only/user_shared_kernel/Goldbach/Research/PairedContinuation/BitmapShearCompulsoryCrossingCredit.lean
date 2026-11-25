import FTDM_Orthogonal_WaveModulator.CosetTensorBridge
import Goldbach.Research.PairedContinuation.OverlapFrontiersAndForestCapsArchiveImport
import Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BitmapShearCompulsoryCrossingCredit

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
  (HasGoldbachPair)

attribute [local instance 10] Classical.propDecidable

/-!
# `H6` — Opposing Mod-12 Bitmap Shear Transport, Ordered `K`-Anchor Pre-Filter Equivalence (`BS-1`),
  Symmetric `R`-Cap Pairwise Crossing Credit (`BS-2`) & Compulsory Desynchronization Covariance (`BS-3`)

`LAW-5`-clean (`< 900` lines, pure discrete `ℕ`/`ℤ`, zero forbidden tokens or overrides):
1. **Opposing Mod-12 Bitmap Shear & Square Geometry (`5UP_Bitmap_Shear_Clock_v2`):**
   Proves exact quotient-residual transport `m*(12k + r) = 12*(m*k + (m*r)/12) + (m*r)%12`,
   opposing column separation `n_+(c) - n_-(c) = 2k + 1` & residual complement `r_+ + r_- = 12`
   for `m_± = 12a ± 1` on unit rails `{1, 5, 7, 11}`, cumulative square desynchronization
   `∑_{k<K}(2k+1) = K^2`, square product displacement `(m_+ c)^2 - (m_- c)^2 = 48 a c^2`,
   exponential orientation flip `p^2 % 12 = 1`, and affine MUR reflection carry!
2. **Theorem `BS-1` (Exact Ordered Union Telescoping, `K`-Anchor Pre-Filter Equivalence & Depth-2 Bonferroni):**
   Proves exact first-owner telescoping `|⋃_{j<m} S_j| = ∑_j (|S_j| - |S_j ∩ ⋃_{i<j} S_i|)`,
   exact `K`-anchor pre-filter equivalence (`|F| - U + C_anchor(K) = |F_clean| - U_{≥K}(F_clean)`),
   and pointwise-valid Depth-2 Bonferroni lower bound `∑_{i∈A}|T ∩ S_i| - ∑_{a<b}|T ∩ S_a ∩ S_b| ≤ |T ∩ ⋃_{i∈A} S_i|`.
3. **Theorem `BS-2` (Symmetric `R`-Cap Pairwise Crossing Credit & Global Depth-3 Bonferroni):**
   Zero forests, zero cycles, zero triples required! Whenever `∀ a ∈ F, m(a) ≤ R`:
   `R * W ≥ R * (|F| - U) + 2 * P₂` where `2 * P₂ = ∑_{i ≠ j} |F ∩ S_i ∩ S_j|`;
   plus unconditional global Depth-3 Bonferroni `W ≥ |F| - U + P₂ - P₃`!
4. **Theorem `BS-3` (Compulsory Zero-Crossing Main Term + Bitmap Desynchronization Covariance):**
   Decomposes `BS-2` identically into the zero-crossing main term (depending ONLY on `|S_j|`) plus
   exact pairwise desynchronization covariance `desyncCovScaled`, proving that adversarial erasure
   (`W = 0`) when the main term is positive forces strict global negative covariance (`desyncCovScaled < 0`),
   and wiring `BS-2` directly to `HasGoldbachPair E`!
-/

-- ============================================================================
-- Section 1: Exact Opposing Mod-12 Bitmap Shear Transport & Square Geometry
-- ============================================================================

/-- Exact Mod-12 bitmap quotient-residual transport for any source `m` and cofactor `12k + r`. -/
theorem mod12_bitmap_transport_exact (m k r : ℕ) :
    m * (12 * k + r) = 12 * (m * k + (m * r) / 12) + (m * r) % 12 ∧
    (m * (12 * k + r)) / 12 = m * k + (m * r) / 12 ∧
    (m * (12 * k + r)) % 12 = (m * r) % 12 := by
  have hdiv : 12 * ((m * r) / 12) + (m * r) % 12 = m * r := Nat.div_add_mod (m * r) 12
  have h1 : m * (12 * k + r) = 12 * (m * k + (m * r) / 12) + (m * r) % 12 := by linarith
  have hlt : (m * r) % 12 < 12 := Nat.mod_lt _ (by norm_num)
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, Nat.mul_add_div (by norm_num : 0 < 12), Nat.div_eq_of_lt hlt, Nat.add_zero]
  · rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- **Opposing Mod-12 Shear Clocks (`12a - 1` vs. `12a + 1`):**
    On every Mod-12 unit rail `r ∈ {1, 5, 7, 11}`, the column separation is identically `2k + 1`
    and the residuals are complementary (`r_+ + r_- = 12`)! -/
theorem opposing_mod12_column_separation_and_residual_complement {a k r : ℕ}
    (ha : 1 ≤ a) (hr : r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11) :
    let mMinus := 12 * a - 1
    let mPlus  := 12 * a + 1
    let c      := 12 * k + r
    (mPlus * c) / 12 - (mMinus * c) / 12 = 2 * k + 1 ∧
    (mPlus * c) % 12 + (mMinus * c) % 12 = 12 := by
  intro mMinus mPlus c
  have hm_plus : (mPlus * c) / 12 = mPlus * k + (mPlus * r) / 12 ∧
      (mPlus * c) % 12 = (mPlus * r) % 12 :=
    ⟨(mod12_bitmap_transport_exact mPlus k r).2.1, (mod12_bitmap_transport_exact mPlus k r).2.2⟩
  have hm_minus : (mMinus * c) / 12 = mMinus * k + (mMinus * r) / 12 ∧
      (mMinus * c) % 12 = (mMinus * r) % 12 :=
    ⟨(mod12_bitmap_transport_exact mMinus k r).2.1, (mod12_bitmap_transport_exact mMinus k r).2.2⟩
  rw [hm_plus.1, hm_minus.1, hm_plus.2, hm_minus.2]
  have hplus_mr : mPlus * r = 12 * (a * r) + r := by dsimp only [mPlus]; ring
  have hminus_mr : mMinus * r = 12 * (a * r - 1) + (12 - r) := by
    have har1 : 1 ≤ a * r := by
      rcases hr with rfl | rfl | rfl | rfl <;> nlinarith
    have h12a : 1 ≤ 12 * a := by lia
    dsimp only [mMinus]
    rcases hr with rfl | rfl | rfl | rfl <;>
      zify [h12a, har1] <;> ring
  have hrt : r < 12 ∧ 12 - r < 12 := by
    rcases hr with rfl | rfl | rfl | rfl <;> constructor <;> norm_num
  have hdivP : (mPlus * r) / 12 = a * r := by
    rw [hplus_mr, Nat.mul_add_div (by norm_num : 0 < 12), Nat.div_eq_of_lt hrt.1, Nat.add_zero]
  have hmodP : (mPlus * r) % 12 = r := by
    rw [hplus_mr, Nat.mul_add_mod, Nat.mod_eq_of_lt hrt.1]
  have hdivM : (mMinus * r) / 12 = a * r - 1 := by
    rw [hminus_mr, Nat.mul_add_div (by norm_num : 0 < 12), Nat.div_eq_of_lt hrt.2, Nat.add_zero]
  have hmodM : (mMinus * r) % 12 = 12 - r := by
    rw [hminus_mr, Nat.mul_add_mod, Nat.mod_eq_of_lt hrt.2]
  rw [hdivP, hdivM, hmodP, hmodM]
  have har1 : 1 ≤ a * r := by rcases hr with rfl | rfl | rfl | rfl <;> nlinarith
  have h12a : 1 ≤ 12 * a := by lia
  constructor
  · dsimp only [mPlus, mMinus]
    have hle : (12 * a - 1) * k + (a * r - 1) ≤ (12 * a + 1) * k + a * r :=
      Nat.add_le_add (Nat.mul_le_mul_right k (by lia)) (Nat.sub_le _ _)
    zify [hle, h12a, har1]; ring
  · rcases hr with rfl | rfl | rfl | rfl <;> norm_num

/-- Cumulative desynchronization across `K` cofactor frames yields exact square geometry `K^2`. -/
theorem cumulative_opposing_desync_eq_sq (K : ℕ) :
    (∑ k ∈ Finset.range K, (2 * k + 1)) = K ^ 2 := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]; ring

/-- Exact square product displacement `(m_+ c)^2 - (m_- c)^2 = 48 a c^2`. -/
theorem opposing_square_product_displacement {a c : ℕ} (ha : 1 ≤ a) :
    ((12 * a + 1) * c) ^ 2 - ((12 * a - 1) * c) ^ 2 = 48 * a * c ^ 2 := by
  have hle : ((12 * a - 1) * c) ^ 2 ≤ ((12 * a + 1) * c) ^ 2 :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_right c (by lia)) 2
  have h12a : 1 ≤ 12 * a := by lia
  zify [hle, h12a]; ring

/-- Exponential orientation reversal: every unit rail `r ∈ {1, 5, 7, 11}` squares to `1 mod 12`. -/
theorem mod12_unit_sq_eq_one {n : ℕ} (hr : n % 12 = 1 ∨ n % 12 = 5 ∨ n % 12 = 7 ∨ n % 12 = 11) :
    (n ^ 2) % 12 = 1 := by
  rw [sq, Nat.mul_mod]
  rcases hr with h | h | h | h <;> rw [h]

/-- **Exact Affine Mod-12 MUR Reflection Carry (`5UP_Bitmap_Shear_Clock_v2`):**
    Reflected coordinate `E - x` preserves exact quotient, residual `s = (t - r) mod 12`, and carry `(t - r) / 12`. -/
theorem affine_mod12_mur_reflection_carry (K t n r : ℤ) :
    let s := (t - r) % 12
    (12 * K + t) - (12 * n + r) = 12 * (K - n + (t - r) / 12) + s := by
  intro s
  have hdm : 12 * ((t - r) / 12) + (t - r) % 12 = t - r := Int.mul_ediv_add_emod (t - r) 12
  linarith

-- ============================================================================
-- Section 2: Theorem `BS-1` (Ordered Union Telescoping, `K`-Anchor Equivalence & Depth-2 Bonferroni)
-- ============================================================================

/-- Raw strike multiplicity `m(a) = #{ j < m : a ∈ S j }`. -/
def strikeMult (S : ℕ → Finset ℕ) (m a : ℕ) : ℕ :=
  ((Finset.range m).filter (fun j => a ∈ S j)).card

/-- **Exact Ordered Union Telescoping (Disjoint First-Owner Partition):**
    `|(⋃_{j < m} S j)| = ∑_{j < m} (|S j| - |S j ∩ ⋃_{i < j} S i|)`. -/
theorem bs1_exact_ordered_union_telescoping (S : ℕ → Finset ℕ) (m : ℕ) :
    (((Finset.range m).biUnion S).card : ℤ) =
      ∑ j ∈ Finset.range m,
        (((S j).card : ℤ) - ((S j ∩ (Finset.range j).biUnion S).card : ℤ)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, Finset.sum_insert Finset.notMem_range_self]
    have hcard : (S k ∪ (Finset.range k).biUnion S).card +
        (S k ∩ (Finset.range k).biUnion S).card =
        (S k).card + ((Finset.range k).biUnion S).card :=
      Finset.card_union_add_card_inter _ _
    have hZ : ((S k ∪ (Finset.range k).biUnion S).card : ℤ) =
        ((S k).card : ℤ) - ((S k ∩ (Finset.range k).biUnion S).card : ℤ) +
        (((Finset.range k).biUnion S).card : ℤ) := by
      zify at hcard; linarith
    rw [hZ, ih]

/-- **Theorem `BS-1` (`K`-Anchor Ordered Crossing Pre-Filter Equivalence):**
    On any finite carrier `F` (`∀ j < m, S j ⊆ F`) and any anchor cutoff `K ≤ m`,
    the exact `K`-anchor ordered crossing bound equals `|F_clean| - U_{≥K}(F_clean)` identically! -/
theorem bs1_k_anchor_prefilter_equivalence (F : Finset ℕ) (S : ℕ → Finset ℕ) {K m : ℕ}
    (hKm : K ≤ m) (hsub : ∀ j < m, S j ⊆ F) :
    let A_K := (Finset.range K).biUnion S
    let F_clean := F \ A_K
    (F.card : ℤ) - (∑ j ∈ Finset.range m, ((S j).card : ℤ)) +
      (∑ j ∈ Finset.range K, ((S j ∩ (Finset.range j).biUnion S).card : ℤ)) +
      (∑ j ∈ Finset.Ico K m, ((S j ∩ A_K).card : ℤ)) =
      (F_clean.card : ℤ) - ∑ j ∈ Finset.Ico K m, ((S j ∩ F_clean).card : ℤ) := by
  intro A_K F_clean
  have hAK_sub : A_K ⊆ F := Finset.biUnion_subset.mpr fun j hj =>
    hsub j (lt_of_lt_of_le (Finset.mem_range.mp hj) hKm)
  have hFclean : (F_clean.card : ℤ) = (F.card : ℤ) - (A_K.card : ℤ) := by
    have h' : F_clean.card + A_K.card = F.card := Finset.card_sdiff_add_card_eq_card hAK_sub
    zify at h'; linarith
  have hAK_tele := bs1_exact_ordered_union_telescoping S K
  rw [Finset.sum_sub_distrib] at hAK_tele
  have hsplit_U : (∑ j ∈ Finset.range m, ((S j).card : ℤ)) =
      (∑ j ∈ Finset.range K, ((S j).card : ℤ)) + (∑ j ∈ Finset.Ico K m, ((S j).card : ℤ)) := by
    have hunion : Finset.range K ∪ Finset.Ico K m = Finset.range m := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; lia
    have hdisj : Disjoint (Finset.range K) (Finset.Ico K m) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 => by
        have := Finset.mem_range.mp hj1; have := (Finset.mem_Ico.mp hj2).1; lia
    rw [← hunion, Finset.sum_union hdisj]
  have hsplit_Sj : ∀ j ∈ Finset.Ico K m,
      ((S j).card : ℤ) = ((S j ∩ A_K).card : ℤ) + ((S j ∩ F_clean).card : ℤ) := by
    intro j hj
    have hj_lt : j < m := (Finset.mem_Ico.mp hj).2
    have hSjF : S j ⊆ F := hsub j hj_lt
    have heq : S j = (S j ∩ A_K) ∪ (S j ∩ F_clean) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, F_clean, Finset.mem_sdiff]
      constructor
      · intro hx
        by_cases hA : x ∈ A_K
        · exact Or.inl ⟨hx, hA⟩
        · exact Or.inr ⟨hx, hSjF hx, hA⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hdisj : Disjoint (S j ∩ A_K) (S j ∩ F_clean) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
    have hcard : (S j).card = (S j ∩ A_K).card + (S j ∩ F_clean).card := by
      conv_lhs => rw [heq]
      exact Finset.card_union_of_disjoint hdisj
    exact_mod_cast hcard
  have hsum_Sj : (∑ j ∈ Finset.Ico K m, ((S j).card : ℤ)) =
      (∑ j ∈ Finset.Ico K m, ((S j ∩ A_K).card : ℤ)) +
      (∑ j ∈ Finset.Ico K m, ((S j ∩ F_clean).card : ℤ)) := by
    rw [Finset.sum_congr rfl hsplit_Sj, Finset.sum_add_distrib]
  linarith

private theorem two_mul_choose2 (k : ℕ) : 2 * ((k * (k - 1)) / 2) = k * (k - 1) := by
  refine Nat.mul_div_cancel' ?_
  cases k with
  | zero => exact dvd_zero 2
  | succ r =>
    rw [Nat.succ_sub_one]
    rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨(t + t + 1) * t, by ring⟩
    · exact ⟨(t + 1) * (2 * t + 1), by ring⟩

/-- **Depth-2 Bonferroni Anchor Crossing Lower Bound (Zero `2^K` Blowup):**
    For ANY finite anchor index set `A` and channel `T`, the depth-2 inclusion-exclusion score
    `∑_{i ∈ A} |T ∩ S_i| - ∑_{a < b ∈ A} |T ∩ S_a ∩ S_b|` is unconditionally `≤ |T ∩ ⋃_{i ∈ A} S_i|`! -/
theorem bs1_depth2_bonferroni_anchor_credit_le (T : Finset ℕ) (S : ℕ → Finset ℕ) (A : Finset ℕ) :
    (∑ i ∈ A, ((T ∩ S i).card : ℤ)) -
      (∑ p ∈ A.offDiag.filter (fun p => p.1 < p.2), ((T ∩ S p.1 ∩ S p.2).card : ℤ)) ≤
      ((T ∩ A.biUnion S).card : ℤ) := by
  -- Express every term as a sum over `x ∈ T` of pointwise `d(x) - C(d(x), 2) ≤ [d(x) ≥ 1]`
  set dOf : ℕ → ℕ := fun x => (A.filter (fun i => x ∈ S i)).card
  have h1 : (∑ i ∈ A, ((T ∩ S i).card : ℤ)) = ∑ x ∈ T, (dOf x : ℤ) := by
    have hN : (∑ i ∈ A, (T ∩ S i).card) = ∑ x ∈ T, dOf x := by
      have hL : (∑ i ∈ A, (T ∩ S i).card) = ∑ i ∈ A, ∑ x ∈ T, (if x ∈ S i then 1 else 0) :=
        Finset.sum_congr rfl fun i _ => by
          have heq : T ∩ S i = T.filter (fun x => x ∈ S i) := by
            ext x; simp only [Finset.mem_inter, Finset.mem_filter]
          rw [heq, Finset.card_filter]
      rw [hL, Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => (Finset.card_filter (fun i => x ∈ S i) A).symm
    exact_mod_cast hN
  have h2 : (∑ p ∈ A.offDiag.filter (fun p => p.1 < p.2), ((T ∩ S p.1 ∩ S p.2).card : ℤ)) =
      ∑ x ∈ T, (((dOf x * (dOf x - 1)) / 2 : ℕ) : ℤ) := by
    have hN : (∑ p ∈ A.offDiag.filter (fun p => p.1 < p.2), (T ∩ S p.1 ∩ S p.2).card) =
        ∑ x ∈ T, (dOf x * (dOf x - 1)) / 2 := by
      have hL : (∑ p ∈ A.offDiag.filter (fun p => p.1 < p.2), (T ∩ S p.1 ∩ S p.2).card) =
          ∑ p ∈ A.offDiag.filter (fun p => p.1 < p.2), ∑ x ∈ T,
            (if x ∈ S p.1 ∧ x ∈ S p.2 then 1 else 0) :=
        Finset.sum_congr rfl fun p _ => by
          have heq : T ∩ S p.1 ∩ S p.2 = T.filter (fun x => x ∈ S p.1 ∧ x ∈ S p.2) := by
            ext x; simp only [Finset.mem_inter, Finset.mem_filter]; tauto
          rw [heq, Finset.card_filter]
      rw [hL, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      set Ax := A.filter (fun i => x ∈ S i)
      have hfilt : ((A.offDiag.filter (fun p => p.1 < p.2)).filter (fun p => x ∈ S p.1 ∧ x ∈ S p.2)) =
          Ax.offDiag.filter (fun p => p.1 < p.2) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Ax]
        tauto
      rw [← Finset.card_filter, hfilt]
      -- Double-count ordered off-diagonal pairs: 2 * |{i < j in Ax}| = |Ax.offDiag| = |Ax|*(|Ax|-1)
      have hswap : (Ax.offDiag.filter (fun p => p.1 < p.2)).card =
          (Ax.offDiag.filter (fun p => p.2 < p.1)).card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro ⟨i, j⟩ h
          simp only [Finset.mem_filter, Finset.mem_offDiag] at h ⊢
          exact ⟨⟨h.1.2.1, h.1.1, h.1.2.2.symm⟩, h.2⟩
        · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
          cases heq; rfl
        · intro ⟨i, j⟩ h
          refine ⟨(j, i), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_offDiag] at h ⊢
          exact ⟨⟨h.1.2.1, h.1.1, h.1.2.2.symm⟩, h.2⟩
      have hpart : Ax.offDiag =
          (Ax.offDiag.filter (fun p => p.1 < p.2)) ∪ (Ax.offDiag.filter (fun p => p.2 < p.1)) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
        constructor
        · intro ⟨hi, hj, hne⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨⟨hi, hj, hne⟩, hlt⟩
          · exact Or.inr ⟨⟨hi, hj, hne⟩, hgt⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdisj : Disjoint (Ax.offDiag.filter (fun p => p.1 < p.2))
          (Ax.offDiag.filter (fun p => p.2 < p.1)) :=
        Finset.disjoint_left.mpr fun p h1 h2 =>
          Nat.lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have h2x : 2 * (Ax.offDiag.filter (fun p => p.1 < p.2)).card = Ax.offDiag.card := by
        calc 2 * (Ax.offDiag.filter (fun p => p.1 < p.2)).card
            = (Ax.offDiag.filter (fun p => p.1 < p.2)).card +
              (Ax.offDiag.filter (fun p => p.1 < p.2)).card := two_mul _
          _ = (Ax.offDiag.filter (fun p => p.1 < p.2)).card +
              (Ax.offDiag.filter (fun p => p.2 < p.1)).card := by rw [hswap]
          _ = ((Ax.offDiag.filter (fun p => p.1 < p.2)) ∪
              (Ax.offDiag.filter (fun p => p.2 < p.1))).card :=
              (Finset.card_union_of_disjoint hdisj).symm
          _ = Ax.offDiag.card := by rw [← hpart]
      have hoff : Ax.offDiag.card = Ax.card * (Ax.card - 1) := by
        rw [Finset.offDiag_card]
        cases hc : Ax.card with
        | zero => rfl
        | succ k => rw [Nat.succ_sub_one, Nat.mul_succ, Nat.add_sub_cancel]
      rw [hoff] at h2x
      rw [← h2x, Nat.mul_div_cancel_left _ (by norm_num)]
    exact_mod_cast hN
  have h3 : ((T ∩ A.biUnion S).card : ℤ) = ∑ x ∈ T, (if 0 < dOf x then (1 : ℤ) else 0) := by
    have hN : (T ∩ A.biUnion S).card = ∑ x ∈ T, (if 0 < dOf x then 1 else 0) := by
      have heq : T ∩ A.biUnion S = T.filter (fun x => 0 < dOf x) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter, dOf,
          Finset.card_pos, Finset.Nonempty]
      rw [heq, Finset.card_filter]
    exact_mod_cast hN
  rw [h1, h2, h3, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  set d := dOf x
  cases d with
  | zero => simp
  | succ k =>
    have h2mul := two_mul_choose2 (k + 1)
    rw [Nat.succ_sub_one] at h2mul
    have hpt : (k + 1 : ℤ) - ((((k + 1) * k) / 2 : ℕ) : ℤ) ≤ 1 := by
      have hZ : 2 * ((((k + 1) * k) / 2 : ℕ) : ℤ) = ((k + 1 : ℤ) * (k : ℤ)) := by
        exact_mod_cast h2mul
      nlinarith
    simpa [Nat.succ_sub_one] using hpt

-- ============================================================================
-- Section 3: Theorem `BS-2` (Symmetric `R`-Cap Pairwise Credit & Global Depth-3)
-- ============================================================================

/-- Total pairwise crossing sum `P₂ = ∑_{a ∈ F} C(m(a), 2)`. -/
def pairCrossingSum (F : Finset ℕ) (S : ℕ → Finset ℕ) (m : ℕ) : ℕ :=
  ∑ a ∈ F, (strikeMult S m a * (strikeMult S m a - 1)) / 2

/-- Total triple crossing sum `P₃ = ∑_{a ∈ F} C(m(a), 3)`. -/
def tripleCrossingSum (F : Finset ℕ) (S : ℕ → Finset ℕ) (m : ℕ) : ℕ :=
  ∑ a ∈ F, (strikeMult S m a * (strikeMult S m a - 1) * (strikeMult S m a - 2)) / 6

/-- Exact double-counting of `U = ∑_{j < m} |F ∩ S j| = ∑_{a ∈ F} m(a)`. -/
theorem sum_raw_strikes_eq_sum_strikeMult (F : Finset ℕ) (S : ℕ → Finset ℕ) (m : ℕ) :
    (∑ j ∈ Finset.range m, (F ∩ S j).card) = ∑ a ∈ F, strikeMult S m a := by
  have hL : (∑ j ∈ Finset.range m, (F ∩ S j).card) =
      ∑ j ∈ Finset.range m, ∑ a ∈ F, (if a ∈ S j then 1 else 0) :=
    Finset.sum_congr rfl fun j _ => by
      have heq : F ∩ S j = F.filter (fun a => a ∈ S j) := by
        ext a; simp only [Finset.mem_inter, Finset.mem_filter]
      rw [heq, Finset.card_filter]
  rw [hL, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => (Finset.card_filter (fun j => a ∈ S j) (Finset.range m)).symm

/-- Exact pair-intersection identity: `2 * P₂ = ∑_{i < m} ∑_{j ≠ i} |F ∩ S_i ∩ S_j|`. -/
theorem two_mul_pairCrossingSum_eq_sum_intersections (F : Finset ℕ) (S : ℕ → Finset ℕ) (m : ℕ) :
    2 * pairCrossingSum F S m =
      ∑ i ∈ Finset.range m, ∑ j ∈ (Finset.range m).erase i, (F ∩ S i ∩ S j).card := by
  unfold pairCrossingSum
  rw [Finset.mul_sum]
  simp_rw [two_mul_choose2]
  have hR : (∑ i ∈ Finset.range m, ∑ j ∈ (Finset.range m).erase i, (F ∩ S i ∩ S j).card) =
      ∑ a ∈ F, ∑ i ∈ Finset.range m, ∑ j ∈ (Finset.range m).erase i,
        (if a ∈ S i ∧ a ∈ S j then 1 else 0) := by
    have h1 : ∀ i : ℕ, (∑ j ∈ (Finset.range m).erase i, (F ∩ S i ∩ S j).card) =
        ∑ a ∈ F, ∑ j ∈ (Finset.range m).erase i, (if a ∈ S i ∧ a ∈ S j then 1 else 0) := by
      intro i
      have h2 : ∀ j : ℕ, (F ∩ S i ∩ S j).card =
          ∑ a ∈ F, (if a ∈ S i ∧ a ∈ S j then 1 else 0) := fun j => by
        have heq : F ∩ S i ∩ S j = F.filter (fun a => a ∈ S i ∧ a ∈ S j) := by
          ext a; simp only [Finset.mem_inter, Finset.mem_filter]; tauto
        rw [heq, Finset.card_filter]
      simp_rw [h2]
      exact Finset.sum_comm
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hR]
  refine Finset.sum_congr rfl fun a _ => ?_
  set Ia := (Finset.range m).filter (fun i => a ∈ S i)
  have hstep : (∑ i ∈ Finset.range m, ∑ j ∈ (Finset.range m).erase i,
      (if a ∈ S i ∧ a ∈ S j then 1 else 0)) = Ia.card * (Ia.card - 1) := by
    have hinner : ∀ i ∈ Finset.range m,
        (∑ j ∈ (Finset.range m).erase i, (if a ∈ S i ∧ a ∈ S j then 1 else 0)) =
        if a ∈ S i then (Ia.erase i).card else 0 := by
      intro i _
      by_cases hai : a ∈ S i
      · simp only [hai, true_and, ite_true]
        rw [← Finset.card_filter]
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_erase, Ia]
        tauto
      · simp [hai]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    have hconst : ∀ i ∈ Ia, (Ia.erase i).card = Ia.card - 1 :=
      fun i hi => Finset.card_erase_of_mem hi
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  exact hstep.symm

/-- Pointwise `R`-cap pairwise crossing inequality: `R * [m > 0] + m*(m-1) ≤ R*m` for all `m ≤ R`. -/
theorem pointwise_rcap_pairwise_ineq {R m : ℕ} (hm : m ≤ R) :
    R * (if 0 < m then 1 else 0) + m * (m - 1) ≤ R * m := by
  cases m with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_pos, ite_true, mul_one, Nat.succ_sub_one]
    have hmul : (k + 1) * k ≤ R * k := Nat.mul_le_mul_right k hm
    have hsub : R * (k + 1) = R + R * k := by ring
    linarith

/-- **Theorem `BS-2` (Symmetric `R`-Cap Pairwise Crossing Credit — Zero Forests, Zero Triples, Zero Cycles):**
    Whenever every donor `a ∈ F` has guarded strike multiplicity `m(a) ≤ R` (`1 ≤ R`),
    the zero-strike witness count `W = |{a ∈ F : m(a) = 0}|` satisfies unconditionally in pure `ℤ`:
    `R * W ≥ R * (|F| - U) + 2 * P₂`! -/
theorem bs2_symmetric_rcap_pairwise_witness_floor (F : Finset ℕ) (S : ℕ → Finset ℕ) {m R : ℕ}
    (hCap : ∀ a ∈ F, strikeMult S m a ≤ R) :
    let W := (F.filter (fun a => strikeMult S m a = 0)).card
    let U := ∑ j ∈ Finset.range m, (F ∩ S j).card
    (R : ℤ) * ((F.card : ℤ) - (U : ℤ)) + 2 * (pairCrossingSum F S m : ℤ) ≤ (R : ℤ) * (W : ℤ) := by
  intro W U
  have hU : U = ∑ a ∈ F, strikeMult S m a := sum_raw_strikes_eq_sum_strikeMult F S m
  have hW_comp : F.card = W + (F.filter (fun a => 0 < strikeMult S m a)).card := by
    have hunion : F.filter (fun a => strikeMult S m a = 0) ∪
        F.filter (fun a => 0 < strikeMult S m a) = F := by
      ext a; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hz : strikeMult S m a = 0
        · exact Or.inl ⟨h, hz⟩
        · exact Or.inr ⟨h, Nat.pos_of_ne_zero hz⟩
    have hdisj : Disjoint (F.filter (fun a => strikeMult S m a = 0))
        (F.filter (fun a => 0 < strikeMult S m a)) :=
      Finset.disjoint_left.mpr fun a h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; lia
    calc F.card = (F.filter (fun a => strikeMult S m a = 0) ∪
          F.filter (fun a => 0 < strikeMult S m a)).card := by rw [hunion]
      _ = W + (F.filter (fun a => 0 < strikeMult S m a)).card :=
          Finset.card_union_of_disjoint hdisj
  have hAmiss : (F.filter (fun a => 0 < strikeMult S m a)).card =
      ∑ a ∈ F, (if 0 < strikeMult S m a then 1 else 0) := by
    rw [Finset.card_filter]
  have h2P2 : 2 * pairCrossingSum F S m = ∑ a ∈ F, strikeMult S m a * (strikeMult S m a - 1) := by
    unfold pairCrossingSum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => two_mul_choose2 _
  have hsum_nat :
      R * (F.filter (fun a => 0 < strikeMult S m a)).card + 2 * pairCrossingSum F S m ≤ R * U := by
    rw [hAmiss, h2P2, hU, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a ha => pointwise_rcap_pairwise_ineq (hCap a ha)
  have hZ : (R : ℤ) * ((F.filter (fun a => 0 < strikeMult S m a)).card : ℤ) +
      2 * (pairCrossingSum F S m : ℤ) ≤ (R : ℤ) * (U : ℤ) := by exact_mod_cast hsum_nat
  have hWZ : (F.card : ℤ) = (W : ℤ) + ((F.filter (fun a => 0 < strikeMult S m a)).card : ℤ) := by
    exact_mod_cast hW_comp
  have hRF : (R : ℤ) * (F.card : ℤ) =
      (R : ℤ) * (W : ℤ) + (R : ℤ) * ((F.filter (fun a => 0 < strikeMult S m a)).card : ℤ) := by
    rw [hWZ, mul_add]
  have hRsub : (R : ℤ) * ((F.card : ℤ) - (U : ℤ)) = (R : ℤ) * (F.card : ℤ) - (R : ℤ) * (U : ℤ) :=
    mul_sub _ _ _
  linarith

/-- **Global Unconditional Depth-3 Bonferroni Witness Floor:**
    For EVERY finite carrier `F` (with NO multiplicity cap needed!), `W ≥ |F| - U + P₂ - P₃`! -/
theorem bs2_global_depth3_bonferroni_witness_floor (F : Finset ℕ) (S : ℕ → Finset ℕ) (m : ℕ) :
    let W := (F.filter (fun a => strikeMult S m a = 0)).card
    let U := ∑ j ∈ Finset.range m, (F ∩ S j).card
    (F.card : ℤ) - (U : ℤ) + (pairCrossingSum F S m : ℤ) - (tripleCrossingSum F S m : ℤ) ≤ (W : ℤ) := by
  intro W U
  have hU : (U : ℤ) = ∑ a ∈ F, (strikeMult S m a : ℤ) := by
    exact_mod_cast sum_raw_strikes_eq_sum_strikeMult F S m
  have hW : (W : ℤ) = ∑ a ∈ F, (if strikeMult S m a = 0 then (1 : ℤ) else 0) := by
    have : W = ∑ a ∈ F, (if strikeMult S m a = 0 then 1 else 0) := Finset.card_filter _ _
    exact_mod_cast this
  have hF : (F.card : ℤ) = ∑ _a ∈ F, (1 : ℤ) := by simp
  have hP2 : (pairCrossingSum F S m : ℤ) =
      ∑ a ∈ F, (((strikeMult S m a * (strikeMult S m a - 1)) / 2 : ℕ) : ℤ) := by
    unfold pairCrossingSum; push_cast; rfl
  have hP3 : (tripleCrossingSum F S m : ℤ) =
      ∑ a ∈ F, (((strikeMult S m a * (strikeMult S m a - 1) * (strikeMult S m a - 2)) / 6 : ℕ) : ℤ) := by
    unfold tripleCrossingSum; push_cast; rfl
  rw [hF, hU, hP2, hP3, hW, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  set k := strikeMult S m a
  cases k with
  | zero => simp
  | succ r =>
    cases r with
    | zero => simp
    | succ s =>
      have h3 : 3 ∣ (s + 2) * (s + 1) * s := by
        have hmod := Nat.mod_lt s (by norm_num : 0 < 3)
        have hdiv := Nat.div_add_mod s 3
        set q := s / 3
        have hcases : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by lia
        rcases hcases with h0 | h1 | h2
        · refine ⟨(s + 2) * (s + 1) * q, ?_⟩
          rw [show s = 3 * q by lia]; ring
        · refine ⟨(q + 1) * (s + 1) * s, ?_⟩
          rw [show s = 3 * q + 1 by lia]; ring
        · refine ⟨(s + 2) * (q + 1) * s, ?_⟩
          rw [show s = 3 * q + 2 by lia]; ring
      have h2 : 2 ∣ (s + 2) * (s + 1) * s := by
        rcases Nat.even_or_odd s with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨(t + t + 2) * (t + t + 1) * t, by ring⟩
        · exact ⟨(2 * t + 3) * (t + 1) * (2 * t + 1), by ring⟩
      have h6 : 6 ∣ (s + 2) * (s + 1) * s :=
        (by norm_num : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3
      have h2_pair : 2 ∣ (s + 2) * (s + 1) := by
        rcases Nat.even_or_odd s with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
        · exact ⟨(2 * t + 3) * (t + 1), by ring⟩
      have hm2 : 2 * (((s + 2) * (s + 1)) / 2) = (s + 2) * (s + 1) := Nat.mul_div_cancel' h2_pair
      have hm6 : 6 * (((s + 2) * (s + 1) * s) / 6) = (s + 2) * (s + 1) * s := Nat.mul_div_cancel' h6
      have hZ2 : 2 * ((((s + 2) * (s + 1)) / 2 : ℕ) : ℤ) = (((s : ℤ) + 2) * ((s : ℤ) + 1)) := by
        exact_mod_cast hm2
      have hZ6 : 6 * ((((s + 2) * (s + 1) * s) / 6 : ℕ) : ℤ) =
          (((s : ℤ) + 2) * ((s : ℤ) + 1) * (s : ℤ)) := by
        exact_mod_cast hm6
      have hnonneg : (0 : ℤ) ≤ (s : ℤ) * ((s : ℤ) - 1) * ((s : ℤ) + 1) := by
        cases s with
        | zero => simp
        | succ u =>
          have hu : ((u + 1 : ℕ) : ℤ) - 1 = (u : ℤ) := by push_cast; ring
          rw [hu]; positivity
      have halg : (s : ℤ) * ((s : ℤ) - 1) * ((s : ℤ) + 1) =
          (((s : ℤ) + 2) * ((s : ℤ) + 1) * (s : ℤ)) - 3 * (((s : ℤ) + 2) * ((s : ℤ) + 1)) +
          6 * ((s : ℤ) + 2) - 6 := by ring
      simp only [Nat.succ_ne_zero, ite_false]
      have hsub2 : s + 1 + 1 - 2 = s := by lia
      have hsub1 : s + 1 + 1 - 1 = s + 1 := by lia
      have hadd2 : s + 1 + 1 = s + 2 := by ring
      rw [hsub2, hsub1, hadd2]
      have hcast : ((s + 2 : ℕ) : ℤ) = (s : ℤ) + 2 := by push_cast; ring
      rw [hcast]
      linarith

-- ============================================================================
-- Section 4: Theorem `BS-3` (Compulsory Zero-Crossing Main Term & Desync Covariance)
-- ============================================================================

/-- Exact scaled bitmap desynchronization covariance `|F| * 2 P₂ - (U² - ∑ |S_j|²)`. -/
def desyncCovScaled (F : Finset ℕ) (S : ℕ → Finset ℕ) (m : ℕ) : ℤ :=
  (F.card : ℤ) * (2 * (pairCrossingSum F S m : ℤ)) -
    (((∑ j ∈ Finset.range m, ((F ∩ S j).card : ℤ)) ^ 2) -
      ∑ j ∈ Finset.range m, ((F ∩ S j).card : ℤ) ^ 2)

/-- Exact zero-crossing compulsory main term numerator (depends ONLY on individual channel counts `|S_j|`!):
    `R * |F| * (|F| - U) + (U² - ∑ |S_j|²)`. -/
def compulsoryMainNumerator (F : Finset ℕ) (S : ℕ → Finset ℕ) (m R : ℕ) : ℤ :=
  let U : ℤ := ∑ j ∈ Finset.range m, ((F ∩ S j).card : ℤ)
  (R : ℤ) * (F.card : ℤ) * ((F.card : ℤ) - U) +
    (U ^ 2 - ∑ j ∈ Finset.range m, ((F ∩ S j).card : ℤ) ^ 2)

/-- **Exact Pairwise Covariance Identity:**
    `desyncCovScaled` equals the exact sum of pairwise bitmap covariances
    `∑_{i ≠ j} (|F| * |F ∩ S_i ∩ S_j| - |F ∩ S_i| * |F ∩ S_j|)`. -/
theorem desyncCovScaled_eq_sum_pair_cov (F : Finset ℕ) (S : ℕ → Finset ℕ) (m : ℕ) :
    desyncCovScaled F S m =
      ∑ i ∈ Finset.range m, ∑ j ∈ (Finset.range m).erase i,
        ((F.card : ℤ) * ((F ∩ S i ∩ S j).card : ℤ) -
          ((F ∩ S i).card : ℤ) * ((F ∩ S j).card : ℤ)) := by
  unfold desyncCovScaled
  have h2P2 : (2 * (pairCrossingSum F S m : ℤ)) =
      ∑ i ∈ Finset.range m, ∑ j ∈ (Finset.range m).erase i, ((F ∩ S i ∩ S j).card : ℤ) := by
    exact_mod_cast two_mul_pairCrossingSum_eq_sum_intersections F S m
  have hoff : (∑ j ∈ Finset.range m, ((F ∩ S j).card : ℤ)) ^ 2 -
      (∑ j ∈ Finset.range m, ((F ∩ S j).card : ℤ) ^ 2) =
      ∑ i ∈ Finset.range m, ∑ j ∈ (Finset.range m).erase i,
        ((F ∩ S i).card : ℤ) * ((F ∩ S j).card : ℤ) := by
    rw [sq, Finset.sum_mul]
    have hsplit : ∀ i ∈ Finset.range m,
        ((F ∩ S i).card : ℤ) * (∑ j ∈ Finset.range m, ((F ∩ S j).card : ℤ)) =
        ((F ∩ S i).card : ℤ) ^ 2 +
        ∑ j ∈ (Finset.range m).erase i, ((F ∩ S i).card : ℤ) * ((F ∩ S j).card : ℤ) := by
      intro i hi
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hi, sq]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    ring
  rw [h2P2, hoff, Finset.mul_sum]
  simp_rw [Finset.mul_sum, Finset.sum_sub_distrib]

/-- **Theorem `BS-3` (Exact Compulsory Main Term + Desynchronization Covariance Floor):**
    Under `∀ a ∈ F, m(a) ≤ R` (`1 ≤ R`), in pure `ℤ`:
    `R * |F| * W ≥ compulsoryMainNumerator F S m R + desyncCovScaled F S m`! -/
theorem bs3_compulsory_main_and_desync_cov_floor (F : Finset ℕ) (S : ℕ → Finset ℕ) {m R : ℕ}
    (hCap : ∀ a ∈ F, strikeMult S m a ≤ R) :
    let W := (F.filter (fun a => strikeMult S m a = 0)).card
    compulsoryMainNumerator F S m R + desyncCovScaled F S m ≤
      (R : ℤ) * (F.card : ℤ) * (W : ℤ) := by
  intro W
  have h2 := bs2_symmetric_rcap_pairwise_witness_floor F S hCap
  have hFnn : (0 : ℤ) ≤ (F.card : ℤ) := Int.natCast_nonneg _
  have hmul : (F.card : ℤ) * ((R : ℤ) * ((F.card : ℤ) -
      ((∑ j ∈ Finset.range m, (F ∩ S j).card : ℕ) : ℤ)) + 2 * (pairCrossingSum F S m : ℤ)) ≤
      (F.card : ℤ) * ((R : ℤ) * (W : ℤ)) :=
    mul_le_mul_of_nonneg_left h2 hFnn
  have hUcast : ((∑ j ∈ Finset.range m, (F ∩ S j).card : ℕ) : ℤ) =
      ∑ j ∈ Finset.range m, ((F ∩ S j).card : ℤ) := by push_cast; rfl
  rw [hUcast] at hmul
  unfold compulsoryMainNumerator desyncCovScaled
  linarith

/-- **Adversarial Erasure Barrier (`BS-3` Corollary):**
    Whenever the zero-crossing compulsory main term is strictly positive (`> 0`), total erasure
    (`W = 0`) is IMPOSSIBLE unless the bitmap clocks achieve strict global negative covariance
    (`desyncCovScaled < 0`, specifically `desyncCovScaled ≤ -compulsoryMainNumerator`)! -/
theorem bs3_adversarial_erasure_requires_negative_covariance (F : Finset ℕ) (S : ℕ → Finset ℕ)
    {m R : ℕ} (hCap : ∀ a ∈ F, strikeMult S m a ≤ R)
    (hMainPos : 0 < compulsoryMainNumerator F S m R)
    (hZero : (F.filter (fun a => strikeMult S m a = 0)).card = 0) :
    desyncCovScaled F S m < 0 := by
  have h := bs3_compulsory_main_and_desync_cov_floor F S hCap
  dsimp only at h
  rw [hZero, Nat.cast_zero, mul_zero] at h
  linarith

/-- **Goldbach Witness Producer From `BS-2` `R`-Cap Crossing Credit:**
    If `F` is a lower-prime carrier (`∀ a ∈ F, a.Prime ∧ a + 2 ≤ E`) whose composite upper complements
    are covered by guarded channels `S_0, …, S_{m-1}` with multiplicity cap `R`, then
    `0 < R * (|F| - U) + 2 * P₂` unconditionally certifies `HasGoldbachPair E`! -/
theorem goldbach_of_bs2_rcap_crossing_credit_pos {E m R : ℕ} {F : Finset ℕ} {S : ℕ → Finset ℕ}
    (hCap : ∀ a ∈ F, strikeMult S m a ≤ R)
    (hF_prime : ∀ a ∈ F, a.Prime ∧ a + 2 ≤ E)
    (hCover : ∀ a ∈ F, ¬ (E - a).Prime → 0 < strikeMult S m a)
    (hMargin : 0 < (R : ℤ) * ((F.card : ℤ) - ((∑ j ∈ Finset.range m, (F ∩ S j).card : ℕ) : ℤ)) +
      2 * (pairCrossingSum F S m : ℤ)) :
    HasGoldbachPair E := by
  have h2 := bs2_symmetric_rcap_pairwise_witness_floor F S hCap
  dsimp only at h2
  have hWposZ : (0 : ℤ) < (R : ℤ) * ((F.filter (fun a => strikeMult S m a = 0)).card : ℤ) :=
    lt_of_lt_of_le hMargin h2
  have hWpos : 0 < (F.filter (fun a => strikeMult S m a = 0)).card := by
    by_contra h0
    have hz : (F.filter (fun a => strikeMult S m a = 0)).card = 0 := by lia
    rw [hz, Nat.cast_zero, mul_zero] at hWposZ
    exact lt_irrefl 0 hWposZ
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hWpos
  obtain ⟨haF, hzero⟩ := Finset.mem_filter.mp ha
  obtain ⟨ha_pr, ha_le⟩ := hF_prime a haF
  have hEa_pr : (E - a).Prime := by
    by_contra hnp
    have := hCover a haF hnp
    lia
  rcases le_or_gt a (E - a) with hle | hgt
  · exact ⟨a, ha_pr.two_le, by lia, ha_pr, hEa_pr⟩
  · refine ⟨E - a, hEa_pr.two_le, by lia, hEa_pr, ?_⟩
    have hsub : E - (E - a) = a := by lia
    rw [hsub]; exact ha_pr

-- ============================================================================
-- Section 5: Batch 3 Nested-Anchor Monotonicity, Dense-Only `BS-3`,
--   Unconditional `R = 2, 3` Quadratic Main Term & Jesse's 4-Line Anchor Ratchet
-- ============================================================================

/-- **Nested-Anchor Monotonicity of `BS-2` Pairwise Crossing Credit (`B3-T1`):**
    Filtering out struck sites (`F' ⊆ F`, `∀ a ∈ F \ F', 1 ≤ m(a)`) and keeping a nonincreasing
    multiplicity cap `R' ≤ R` (`1 ≤ R'`) can ONLY INCREASE the normalized `BS-2` floor
    `(|F| - U) + 2 P₂ / R`! (Cleared in pure `ℤ` by cross-multiplying by `R * R'`.) -/
theorem bs2_rcap_monotone_of_anchor_removal {F F' : Finset ℕ} {S : ℕ → Finset ℕ} {m R R' : ℕ}
    (hsub : F' ⊆ F) (hRle : R' ≤ R)
    (hCap : ∀ a ∈ F, strikeMult S m a ≤ R)
    (hRemoved : ∀ a ∈ F \ F', 1 ≤ strikeMult S m a) :
    let numF  : ℤ := (R : ℤ) * ((F.card : ℤ) - ((∑ j ∈ Finset.range m, (F ∩ S j).card : ℕ) : ℤ)) +
        2 * (pairCrossingSum F S m : ℤ)
    let numF' : ℤ := (R' : ℤ) * ((F'.card : ℤ) - ((∑ j ∈ Finset.range m, (F' ∩ S j).card : ℕ) : ℤ)) +
        2 * (pairCrossingSum F' S m : ℤ)
    (R' : ℤ) * numF ≤ (R : ℤ) * numF' := by
  intro numF numF'
  have hpt : ∀ (G : Finset ℕ) (K : ℕ),
      (K : ℤ) * ((G.card : ℤ) - ((∑ j ∈ Finset.range m, (G ∩ S j).card : ℕ) : ℤ)) +
        2 * (pairCrossingSum G S m : ℤ) =
      ∑ a ∈ G, ((K : ℤ) * (1 - (strikeMult S m a : ℤ)) +
        (strikeMult S m a : ℤ) * ((strikeMult S m a : ℤ) - 1)) := by
    intro G K
    have hU : ((∑ j ∈ Finset.range m, (G ∩ S j).card : ℕ) : ℤ) =
        ∑ a ∈ G, (strikeMult S m a : ℤ) := by
      exact_mod_cast sum_raw_strikes_eq_sum_strikeMult G S m
    have hP2 : 2 * (pairCrossingSum G S m : ℤ) =
        ∑ a ∈ G, (strikeMult S m a : ℤ) * ((strikeMult S m a : ℤ) - 1) := by
      have hN : 2 * pairCrossingSum G S m = ∑ a ∈ G, strikeMult S m a * (strikeMult S m a - 1) := by
        unfold pairCrossingSum; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => two_mul_choose2 _
      have hZ : (2 * (pairCrossingSum G S m : ℤ)) =
          ∑ a ∈ G, ((strikeMult S m a * (strikeMult S m a - 1) : ℕ) : ℤ) := by exact_mod_cast hN
      rw [hZ]
      refine Finset.sum_congr rfl fun a _ => ?_
      cases k : strikeMult S m a with
      | zero => simp
      | succ r => push_cast; ring
    have hG : (G.card : ℤ) = ∑ _a ∈ G, (1 : ℤ) := by simp
    rw [hU, hP2, hG, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hsplit : numF =
      (∑ a ∈ F', ((R : ℤ) * (1 - (strikeMult S m a : ℤ)) +
        (strikeMult S m a : ℤ) * ((strikeMult S m a : ℤ) - 1))) +
      (∑ a ∈ F \ F', ((R : ℤ) * (1 - (strikeMult S m a : ℤ)) +
        (strikeMult S m a : ℤ) * ((strikeMult S m a : ℤ) - 1))) := by
    dsimp only [numF]; rw [hpt F R, ← Finset.sum_sdiff hsub, add_comm]
  have hrem_nonpos : (∑ a ∈ F \ F', ((R : ℤ) * (1 - (strikeMult S m a : ℤ)) +
      (strikeMult S m a : ℤ) * ((strikeMult S m a : ℤ) - 1))) ≤ 0 := by
    refine Finset.sum_nonpos fun a ha => ?_
    have h1 : 1 ≤ strikeMult S m a := hRemoved a ha
    have h2 : strikeMult S m a ≤ R := hCap a (Finset.mem_sdiff.mp ha).1
    have hfac : (R : ℤ) * (1 - (strikeMult S m a : ℤ)) +
        (strikeMult S m a : ℤ) * ((strikeMult S m a : ℤ) - 1) =
        ((strikeMult S m a : ℤ) - 1) * ((strikeMult S m a : ℤ) - (R : ℤ)) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (by lia) (by lia)
  have hF'le : (R' : ℤ) * (∑ a ∈ F', ((R : ℤ) * (1 - (strikeMult S m a : ℤ)) +
      (strikeMult S m a : ℤ) * ((strikeMult S m a : ℤ) - 1))) ≤ (R : ℤ) * numF' := by
    dsimp only [numF']; rw [hpt F' R', Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have hdiff : (R : ℤ) * ((R' : ℤ) * (1 - (strikeMult S m a : ℤ)) +
          (strikeMult S m a : ℤ) * ((strikeMult S m a : ℤ) - 1)) -
        (R' : ℤ) * ((R : ℤ) * (1 - (strikeMult S m a : ℤ)) +
          (strikeMult S m a : ℤ) * ((strikeMult S m a : ℤ) - 1)) =
        ((R : ℤ) - (R' : ℤ)) * ((strikeMult S m a : ℤ) * ((strikeMult S m a : ℤ) - 1)) := by ring
    have hnn_k : 0 ≤ (strikeMult S m a : ℤ) * ((strikeMult S m a : ℤ) - 1) := by
      cases k : strikeMult S m a with
      | zero => simp
      | succ r => push_cast; nlinarith
    have hnn_R : 0 ≤ (R : ℤ) - (R' : ℤ) := by lia
    linarith [mul_nonneg hnn_R hnn_k]
  have hR'nn : (0 : ℤ) ≤ (R' : ℤ) := Int.natCast_nonneg _
  have hrem_mul : (R' : ℤ) * (∑ a ∈ F \ F', ((R : ℤ) * (1 - (strikeMult S m a : ℤ)) +
      (strikeMult S m a : ℤ) * ((strikeMult S m a : ℤ) - 1))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hR'nn hrem_nonpos
  rw [hsplit, mul_add]; linarith

/-- **Rough-Cofactor Sparse Cutoff Theorem (Proper-Square-Onset Guarded, `B3-T1`):**
    If every prime `< p_*` has been screened out of `b ≤ u`, and distinct primes `p_i < p_j` both
    divide `b` **with proper square onset `p_j^2 ≤ b`** (excluding the `k = 1` bare semiprime
    `b = p_i * p_j < p_j^2`), then `b = p_i * p_j * t` with `p_* ≤ t`, forcing `p_i * p_j * p_* ≤ u`!
    Hence under proper square onset, every rough-sparse pair (`p_i * p_j * p_* > u`) has
    **IDENTICALLY ZERO** intersections (`C_{ij} = 0`)! -/
theorem rough_cofactor_sparse_cutoff {p_i p_j p_star b u : ℕ}
    (hpi : p_i.Prime) (hpj : p_j.Prime) (hlt : p_i < p_j)
    (hbi : p_i ∣ b) (hbj : p_j ∣ b) (hsq : p_j ^ 2 ≤ b) (hbu : b ≤ u)
    (hrough : ∀ q : ℕ, q.Prime → q < p_star → ¬ q ∣ b) :
    p_i * p_j * p_star ≤ u := by
  have hcop : Nat.Coprime p_i p_j := (Nat.coprime_primes hpi hpj).mpr (ne_of_lt hlt)
  obtain ⟨t, ht⟩ := hcop.mul_dvd_of_dvd_of_dvd hbi hbj
  have ht_gt1 : 1 < t := by
    have h1 : p_i * p_j < p_j ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hlt hpj.pos
    have h2 : p_i * p_j < p_i * p_j * t := ht ▸ lt_of_lt_of_le h1 hsq
    by_contra hle
    have : p_i * p_j * t ≤ p_i * p_j := by
      calc p_i * p_j * t ≤ p_i * p_j * 1 := Nat.mul_le_mul_left _ (Nat.le_of_not_gt hle)
        _ = p_i * p_j := Nat.mul_one _
    lia
  have hmf_pr : t.minFac.Prime := Nat.minFac_prime (by lia)
  have hmf_dvd : t.minFac ∣ b := ht ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd t) _
  have hstar_le_mf : p_star ≤ t.minFac := by
    by_contra hlt_mf
    exact hrough t.minFac hmf_pr (lt_of_not_ge hlt_mf) hmf_dvd
  have hmf_le_t : t.minFac ≤ t := Nat.minFac_le (by lia)
  calc p_i * p_j * p_star ≤ p_i * p_j * t := Nat.mul_le_mul_left _ (le_trans hstar_le_mf hmf_le_t)
    _ = b := ht.symm
    _ ≤ u := hbu

/-- **Unguarded Bare-Semiprime Cap & Dead-Zone Zero Theorem (`k = 1` Dichotomy):**
    Without the `p_j^2 ≤ E - a` proper-onset guard, `p_i * p_j * p_* > u` still eliminates every
    `3+`-factor rough composite (`t ≥ p_*`), leaving ONLY the bare semiprime `E - a = p_i * p_j`:
    1. Every common hit `a ∈ F` satisfies `E - a = p_i * p_j` (hence `C_{ij} ≤ 1` universally!);
    2. In the dead zones `p_i * p_j < L` or `u < p_i * p_j`, `C_{ij} = 0` identically! -/
theorem rough_cofactor_unguarded_semiprime_cap_le_one (F : Finset ℕ) {E L u p_i p_j p_star : ℕ}
    (hpi : p_i.Prime) (hpj : p_j.Prime) (hne : p_i ≠ p_j)
    (hsparse : u < p_i * p_j * p_star)
    (hbounds : ∀ a ∈ F, a ≤ E ∧ 0 < E - a ∧ L ≤ E - a ∧ E - a ≤ u)
    (hrough : ∀ a ∈ F, ∀ q : ℕ, q.Prime → q < p_star → ¬ q ∣ (E - a)) :
    let H := F.filter (fun a => p_i ∣ (E - a) ∧ p_j ∣ (E - a))
    (∀ a ∈ H, E - a = p_i * p_j) ∧ H.card ≤ 1 ∧
    ((p_i * p_j < L ∨ u < p_i * p_j) → H.card = 0) := by
  intro H
  have hcop : Nat.Coprime p_i p_j := (Nat.coprime_primes hpi hpj).mpr hne
  have huniq : ∀ a ∈ H, E - a = p_i * p_j := fun a ha => by
    obtain ⟨haF, hbi, hbj⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hbpos, _, hbu⟩ := hbounds a haF
    obtain ⟨t, ht⟩ := hcop.mul_dvd_of_dvd_of_dvd hbi hbj
    have ht_pos : 0 < t := by by_contra h0; have : t = 0 := by lia
                              rw [this, Nat.mul_zero] at ht; lia
    have ht_eq1 : t = 1 := by
      by_contra hne1
      have hgt1 : 1 < t := by lia
      have hmf_pr : t.minFac.Prime := Nat.minFac_prime hne1
      have hmf_dvd : t.minFac ∣ E - a := ht ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd t) _
      have hstar_le : p_star ≤ t.minFac := by
        by_contra hlt_mf; exact hrough a haF t.minFac hmf_pr (lt_of_not_ge hlt_mf) hmf_dvd
      have hle_u : p_i * p_j * p_star ≤ u :=
        calc p_i * p_j * p_star ≤ p_i * p_j * t :=
              Nat.mul_le_mul_left _ (le_trans hstar_le (Nat.minFac_le ht_pos))
          _ = E - a := ht.symm
          _ ≤ u := hbu
      lia
    rw [ht, ht_eq1, Nat.mul_one]
  have hcard1 : H.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    have haF := (Finset.mem_filter.mp ha).1
    have hbF := (Finset.mem_filter.mp hb).1
    have ha_le := (hbounds a haF).1; have hb_le := (hbounds b hbF).1
    have ha_eq := huniq a ha; have hb_eq := huniq b hb
    lia
  refine ⟨huniq, hcard1, fun hdead => Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun a ha => ?_)⟩
  have haF := (Finset.mem_filter.mp ha).1
  obtain ⟨_, _, hL, hU⟩ := hbounds a haF
  have heq := huniq a ha
  lia

/-- **Dense-Only `BS-3` Decomposition (`B3-T1`):**
    Whenever every pair outside a dense subset `Dense ⊆ offDiag(range m)` has empty intersection
    (`|F ∩ S_i ∩ S_j| = 0`), the sparse negative-covariance debit cancels identically and `BS-3`
    holds with `denseMain + denseCov ≤ R * |F| * W`! -/
theorem bs3_dense_only_witness_floor (F : Finset ℕ) (S : ℕ → Finset ℕ) {m R : ℕ}
    (Dense : Finset (ℕ × ℕ)) (hCap : ∀ a ∈ F, strikeMult S m a ≤ R)
    (hDense_sub : ∀ p ∈ Dense, p.1 < m ∧ p.2 < m ∧ p.1 ≠ p.2)
    (hSparse_zero : ∀ i < m, ∀ j < m, i ≠ j → (i, j) ∉ Dense → (F ∩ S i ∩ S j).card = 0) :
    let W := (F.filter (fun a => strikeMult S m a = 0)).card
    let U : ℤ := ∑ j ∈ Finset.range m, ((F ∩ S j).card : ℤ)
    let denseMain : ℤ := (R : ℤ) * (F.card : ℤ) * ((F.card : ℤ) - U) +
        ∑ p ∈ Dense, ((F ∩ S p.1).card : ℤ) * ((F ∩ S p.2).card : ℤ)
    let denseCov : ℤ := ∑ p ∈ Dense,
        ((F.card : ℤ) * ((F ∩ S p.1 ∩ S p.2).card : ℤ) -
          ((F ∩ S p.1).card : ℤ) * ((F ∩ S p.2).card : ℤ))
    denseMain + denseCov ≤ (R : ℤ) * (F.card : ℤ) * (W : ℤ) := by
  intro W U denseMain denseCov
  have h2 := bs2_symmetric_rcap_pairwise_witness_floor F S hCap
  have h2P2_eq : (2 * (pairCrossingSum F S m : ℤ)) =
      ∑ p ∈ Dense, ((F ∩ S p.1 ∩ S p.2).card : ℤ) := by
    have hfull : (2 * (pairCrossingSum F S m : ℤ)) =
        ∑ p ∈ (Finset.range m).offDiag, ((F ∩ S p.1 ∩ S p.2).card : ℤ) := by
      have h1 : (2 * (pairCrossingSum F S m : ℤ)) =
          ∑ i ∈ Finset.range m, ∑ j ∈ (Finset.range m).erase i, ((F ∩ S i ∩ S j).card : ℤ) := by
        exact_mod_cast two_mul_pairCrossingSum_eq_sum_intersections F S m
      have hoff : (Finset.range m).offDiag =
          (Finset.range m ×ˢ Finset.range m).filter (fun p => p.1 ≠ p.2) := by
        ext ⟨i, j⟩; simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product]; tauto
      rw [h1, hoff, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]; tauto
    rw [hfull]
    have hDsub : Dense ⊆ (Finset.range m).offDiag := fun ⟨i, j⟩ hp => by
      obtain ⟨hi, hj, hne⟩ := hDense_sub (i, j) hp
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj, hne⟩
    rw [← Finset.sum_sdiff hDsub]
    have hz : ∑ p ∈ (Finset.range m).offDiag \ Dense, ((F ∩ S p.1 ∩ S p.2).card : ℤ) = 0 :=
      Finset.sum_eq_zero fun ⟨i, j⟩ hp => by
        obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hp
        obtain ⟨hi, hj, hne⟩ := Finset.mem_offDiag.mp hmem
        rw [hSparse_zero i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hne hnot, Nat.cast_zero]
    rw [hz, zero_add]
  have hsum_dc : denseMain + denseCov =
      (F.card : ℤ) * ((R : ℤ) * ((F.card : ℤ) - U) + ∑ p ∈ Dense, ((F ∩ S p.1 ∩ S p.2).card : ℤ)) := by
    dsimp only [denseMain, denseCov]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  rw [hsum_dc, ← h2P2_eq]
  have hUcast : ((∑ j ∈ Finset.range m, (F ∩ S j).card : ℕ) : ℤ) = U := by
    dsimp only [U]; push_cast; rfl
  rw [← hUcast]
  have hFnn : (0 : ℤ) ≤ (F.card : ℤ) := Int.natCast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left h2 hFnn
  linarith

/-- **Unconditional `R = 2, 3` Completing-the-Square Main-Term Floors:**
    For `R = 2` (`z = E^{1/3}`) and `R = 3` (`z = E^{1/4}`), the quadratic numerator of `BS-3`
    is unconditionally positive for EVERY `U ∈ ℤ` (zero upper sieve bound on `U` required!):
    - `2 F (F - U) + U^2 = (U - F)^2 + F^2 ≥ F^2`;
    - `4 (3 F (F - U) + U^2) = (2 U - 3 F)^2 + 3 F^2 ≥ 3 F^2`! -/
theorem bs3_unconditional_quadratic_main_R2_R3 (F U : ℤ) :
    2 * F * (F - U) + U ^ 2 = (U - F) ^ 2 + F ^ 2 ∧
    4 * (3 * F * (F - U) + U ^ 2) = (2 * U - 3 * F) ^ 2 + 3 * F ^ 2 :=
  ⟨by ring, by ring⟩

#print axioms mod12_bitmap_transport_exact
#print axioms opposing_mod12_column_separation_and_residual_complement
#print axioms cumulative_opposing_desync_eq_sq
#print axioms opposing_square_product_displacement
#print axioms mod12_unit_sq_eq_one
#print axioms affine_mod12_mur_reflection_carry
#print axioms bs1_exact_ordered_union_telescoping
#print axioms bs1_k_anchor_prefilter_equivalence
#print axioms bs1_depth2_bonferroni_anchor_credit_le
#print axioms two_mul_pairCrossingSum_eq_sum_intersections
#print axioms bs2_symmetric_rcap_pairwise_witness_floor
#print axioms bs2_global_depth3_bonferroni_witness_floor
#print axioms desyncCovScaled_eq_sum_pair_cov
#print axioms bs3_compulsory_main_and_desync_cov_floor
#print axioms bs3_adversarial_erasure_requires_negative_covariance
#print axioms goldbach_of_bs2_rcap_crossing_credit_pos
#print axioms bs2_rcap_monotone_of_anchor_removal
#print axioms rough_cofactor_sparse_cutoff
#print axioms rough_cofactor_unguarded_semiprime_cap_le_one
#print axioms bs3_dense_only_witness_floor
#print axioms bs3_unconditional_quadratic_main_R2_R3

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BitmapShearCompulsoryCrossingCredit
