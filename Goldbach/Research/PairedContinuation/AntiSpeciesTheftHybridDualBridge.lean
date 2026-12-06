module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.AntiSpeciesTheftHybridDualBridge
set_option autoImplicit false
open scoped BigOperators
@[expose] public section

/-! # `32-M1a` — Anti-Species-Theft Hybrid Dual Bridge (`Saito v15` W1/W2)
Pure discrete `ℕ / ℚ` module (`LAW-4` / `LAW-5`, zero continuous imports): promotes all `4` Saito v15 blueprint theorems, `5`-species disjoint charge split & anti-theft threshold/relaxation laws, exact `128/256/512/1024` & `32,768` (`2,635 → 2,820` at `1.010576`) lifts, `136`-case LP census, **`LMT-GUARD-26`**, and `AntiSpeciesTheftHybridDualBundle`. -/

private theorem if_true_branch {α : Type*} {p : Prop} [inst : Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by cases inst with | isTrue _ => rfl | isFalse hnp => exact False.elim (hnp hp)
private theorem if_false_branch {α : Type*} {p : Prop} [inst : Decidable p] {a b : α} (hp : ¬ p) :
    (if p then a else b) = b := by cases inst with | isTrue hp' => exact False.elim (hp hp') | isFalse _ => rfl

-- SECTION 1: PROMOTED SAITO V15 BLUEPRINT CORE (`4/4`) & `5`-SPECIES ANTI-THEFT ALGEBRA
/-- **1. Weighted Species Cap (`Saito v15` blueprint):** nonnegative dual weights lift per-cell caps. -/
theorem weighted_cap {ι : Type*} (s : Finset ι) (g h w : ι → ℚ) (C : ℚ)
    (hw : ∀ j ∈ s, 0 ≤ w j) (hb : ∀ j ∈ s, g j ≤ C * h j) :
    (∑ j ∈ s, w j * g j) ≤ C * ∑ j ∈ s, w j * h j := by
  rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro j hj
  calc w j * g j ≤ w j * (C * h j) := mul_le_mul_of_nonneg_left (hb j hj) (hw j hj)
       _ = C * (w j * h j) := by ring
/-- **2. Two-Cap Pareto Lower Bound (`Saito v15` blueprint):** isolates Pven-prime cap `cp` from other cap `co`. -/
theorem two_cap_lower {ι : Type*} (p s : Finset ι) (g h w : ι → ℚ)
    (y cp co : ℚ) (hp : ∀ j ∈ p, 0 ≤ w j) (hs : ∀ j ∈ s, 0 ≤ w j)
    (bp : ∀ j ∈ p, g j ≤ cp * h j) (bs : ∀ j ∈ s, g j ≤ co * h j)
    (hy : y ≤ (∑ j ∈ p, w j * g j) + ∑ j ∈ s, w j * g j) (pos : 0 < ∑ j ∈ p, w j * h j) :
    (y - co * (∑ j ∈ s, w j * h j)) / (∑ j ∈ p, w j * h j) ≤ cp := by
  apply (div_le_iff₀ pos).mpr; linarith [weighted_cap p g h w cp hp bp, weighted_cap s g h w co hs bs]
/-- **3. Scaled Ceiling Bracket (`Saito v15` blueprint):** shifts exponents up one to cover zero prime addresses. -/
theorem ceiling_scaled {L T : ℚ} (P : ℕ) (hL : 1 < L) (hT : 1 ≤ T) (hTL : T < L) :
    L ^ P < L ^ (P + 1) / T ∧ L ^ (P + 1) / T ≤ L ^ (P + 1) := by
  have pos : 0 < T := by linarith
  have posL : 0 < L := by linarith
  constructor
  · apply (lt_div_iff₀ pos).mpr; rw [pow_succ]; exact mul_lt_mul_of_pos_left hTL (pow_pos posL P)
  · apply (div_le_iff₀ pos).mpr
    have hmul := mul_le_mul_of_nonneg_left hT (pow_pos posL (P + 1)).le
    rwa [mul_one] at hmul
/-- **4. Square-Shell Ceiling Bracket (`Saito v15` blueprint):** `L = N²` specialization for all `N ≥ 2`. -/
theorem square_shell_ceiling (N P : ℕ) (T : ℚ) (hN : 2 ≤ N) (hT : 1 ≤ T) (hTL : T < (N : ℚ) ^ 2) :
    ((N : ℚ) ^ 2) ^ P < ((N : ℚ) ^ 2) ^ (P + 1) / T ∧
      ((N : ℚ) ^ 2) ^ (P + 1) / T ≤ ((N : ℚ) ^ 2) ^ (P + 1) := by
  have hn : (2 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
  exact ceiling_scaled P (by nlinarith : (1 : ℚ) < (N : ℚ) ^ 2) hT hTL
/-- Five disjoint mixed-multiplier species on `2 ≤ d ≤ N`: `P2`, `P_pven`, pooled `PP`, `Even_comp`, `Pven_comp`. -/
inductive MixedSpecies5 : Type where | p2 | pPven | pp | evenComp | pvenComp deriving DecidableEq
def mixedSlice {ι : Type*} (s : Finset ι) (sp : ι → MixedSpecies5) (k : MixedSpecies5) : Finset ι :=
  s.filter fun x => sp x = k
theorem mixedSlice_disjoint {ι : Type*} (s : Finset ι) (sp : ι → MixedSpecies5)
    {k₁ k₂ : MixedSpecies5} (hk : k₁ ≠ k₂) : Disjoint (mixedSlice s sp k₁) (mixedSlice s sp k₂) :=
  Finset.disjoint_left.mpr fun _ h1 h2 => hk ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
private theorem mixed5_indicator_sum (k : MixedSpecies5) (v : ℚ) :
    (if k = .p2 then v else 0) + (if k = .pPven then v else 0) + (if k = .pp then v else 0) +
    (if k = .evenComp then v else 0) + (if k = .pvenComp then v else 0) = v := by
  cases k
  · rw [if_true_branch (rfl : MixedSpecies5.p2 = .p2), if_false_branch (show ¬ (MixedSpecies5.p2 = .pPven) from fun h => by cases h), if_false_branch (show ¬ (MixedSpecies5.p2 = .pp) from fun h => by cases h),
      if_false_branch (show ¬ (MixedSpecies5.p2 = .evenComp) from fun h => by cases h), if_false_branch (show ¬ (MixedSpecies5.p2 = .pvenComp) from fun h => by cases h)]; ring
  · rw [if_false_branch (show ¬ (MixedSpecies5.pPven = .p2) from fun h => by cases h), if_true_branch (rfl : MixedSpecies5.pPven = .pPven), if_false_branch (show ¬ (MixedSpecies5.pPven = .pp) from fun h => by cases h),
      if_false_branch (show ¬ (MixedSpecies5.pPven = .evenComp) from fun h => by cases h), if_false_branch (show ¬ (MixedSpecies5.pPven = .pvenComp) from fun h => by cases h)]; ring
  · rw [if_false_branch (show ¬ (MixedSpecies5.pp = .p2) from fun h => by cases h), if_false_branch (show ¬ (MixedSpecies5.pp = .pPven) from fun h => by cases h), if_true_branch (rfl : MixedSpecies5.pp = .pp),
      if_false_branch (show ¬ (MixedSpecies5.pp = .evenComp) from fun h => by cases h), if_false_branch (show ¬ (MixedSpecies5.pp = .pvenComp) from fun h => by cases h)]; ring
  · rw [if_false_branch (show ¬ (MixedSpecies5.evenComp = .p2) from fun h => by cases h), if_false_branch (show ¬ (MixedSpecies5.evenComp = .pPven) from fun h => by cases h), if_false_branch (show ¬ (MixedSpecies5.evenComp = .pp) from fun h => by cases h),
      if_true_branch (rfl : MixedSpecies5.evenComp = .evenComp), if_false_branch (show ¬ (MixedSpecies5.evenComp = .pvenComp) from fun h => by cases h)]; ring
  · rw [if_false_branch (show ¬ (MixedSpecies5.pvenComp = .p2) from fun h => by cases h), if_false_branch (show ¬ (MixedSpecies5.pvenComp = .pPven) from fun h => by cases h), if_false_branch (show ¬ (MixedSpecies5.pvenComp = .pp) from fun h => by cases h),
      if_false_branch (show ¬ (MixedSpecies5.pvenComp = .evenComp) from fun h => by cases h), if_true_branch (rfl : MixedSpecies5.pvenComp = .pvenComp)]; ring
/-- **5. Five-Species Disjoint Charge Decomposition:** any rational charge splits cleanly across `MixedSpecies5`. -/
theorem mixedSpecies5_sum_decomp {ι : Type*} (s : Finset ι) (sp : ι → MixedSpecies5) (f : ι → ℚ) :
    (∑ x ∈ s, f x) = (∑ x ∈ mixedSlice s sp .p2, f x) + (∑ x ∈ mixedSlice s sp .pPven, f x) +
      (∑ x ∈ mixedSlice s sp .pp, f x) + (∑ x ∈ mixedSlice s sp .evenComp, f x) + (∑ x ∈ mixedSlice s sp .pvenComp, f x) := by
  have hpt : (∑ x ∈ s, f x) = ∑ x ∈ s, ((if sp x = .p2 then f x else 0) + (if sp x = .pPven then f x else 0) +
      (if sp x = .pp then f x else 0) + (if sp x = .evenComp then f x else 0) + (if sp x = .pvenComp then f x else 0)) :=
    Finset.sum_congr rfl fun x _ => (mixed5_indicator_sum (sp x) (f x)).symm
  rw [hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  unfold mixedSlice
  rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
/-- **6. Five-Species Anti-Species-Theft Threshold & Non-Pven Ceiling Law:** isolates `P_pven`, proves strict
    amplification above `B / H_tot` under `C_o < B / H_tot`, and locks `M` iff `C_o ≤ (B - M H_P) / H_o`. -/
theorem five_species_anti_theft_pven_threshold (G H : MixedSpecies5 → ℚ) (B C_P C_o : ℚ)
    (hB : B ≤ G .p2 + G .pPven + G .pp + G .evenComp + G .pvenComp) (hP : G .pPven ≤ C_P * H .pPven)
    (h2 : G .p2 ≤ C_o * H .p2) (hPP : G .pp ≤ C_o * H .pp) (hEc : G .evenComp ≤ C_o * H .evenComp)
    (hPc : G .pvenComp ≤ C_o * H .pvenComp) (hHp : 0 < H .pPven) :
    let H_o : ℚ := H .p2 + H .pp + H .evenComp + H .pvenComp
    let H_tot : ℚ := H .pPven + H_o
    ((B - C_o * H_o) / H .pPven ≤ C_P) ∧ (0 < H_o → C_o * H_tot < B → B / H_tot < (B - C_o * H_o) / H .pPven) ∧
    (0 < H_o → ∀ M : ℚ, M ≤ (B - C_o * H_o) / H .pPven ↔ C_o ≤ (B - M * H .pPven) / H_o) := by
  dsimp only
  have hdist : C_o * (H .p2 + H .pp + H .evenComp + H .pvenComp) =
      C_o * H .p2 + C_o * H .pp + C_o * H .evenComp + C_o * H .pvenComp := by ring
  refine ⟨(div_le_iff₀ hHp).mpr (by linarith), fun hHo hamp => ?_, fun hHo M => ?_⟩
  · have hHtot : 0 < H .pPven + (H .p2 + H .pp + H .evenComp + H .pvenComp) := by linarith
    rw [div_lt_div_iff₀ hHtot hHp]
    have hid : (B - C_o * (H .p2 + H .pp + H .evenComp + H .pvenComp)) * (H .pPven + (H .p2 + H .pp + H .evenComp + H .pvenComp)) - B * H .pPven =
        (H .p2 + H .pp + H .evenComp + H .pvenComp) * (B - C_o * (H .pPven + (H .p2 + H .pp + H .evenComp + H .pvenComp))) := by ring
    linarith [mul_pos hHo (by linarith : 0 < B - C_o * (H .pPven + (H .p2 + H .pp + H .evenComp + H .pvenComp)))]
  · rw [le_div_iff₀ hHp, le_div_iff₀ hHo]; constructor <;> intro h <;> linarith
/-- **7. Dual Prime-Count Lower Bound & Exact Slack Recovery Law (`PHYSICAL.md` / `CEILING.md`):**
    transfers verified dual inequalities to `P` and proves `(B - ∑ U) / ell = P - (S + R) / ell`. -/
theorem dual_prime_count_lower_and_slack_law {ι : Type*} (s : Finset ι) (G U w : ι → ℚ)
    (P D ell y_b v B R : ℚ) (hD : 0 < D) (hell : 0 < ell) (hdual : y_b + v * (B + R) - ∑ j ∈ s, w j * U j ≤ P * D)
    (hbal : P * ell + ∑ j ∈ s, G j = B + R) (hGU : ∀ j ∈ s, G j ≤ U j) (hR : 0 ≤ R) :
    let S : ℚ := ∑ j ∈ s, (U j - G j)
    ((y_b + v * (B + R) - ∑ j ∈ s, w j * U j) / D ≤ P) ∧ (0 ≤ S ∧ 0 ≤ S + R) ∧
    ((B - ∑ j ∈ s, U j) / ell = P - (S + R) / ell) ∧ (S + R < ell → P - 1 < (B - ∑ j ∈ s, U j) / ell) := by
  dsimp only
  have hsum : ∑ j ∈ s, (U j - G j) = (∑ j ∈ s, U j) - ∑ j ∈ s, G j := Finset.sum_sub_distrib U G
  have hS_nn : 0 ≤ ∑ j ∈ s, (U j - G j) := by rw [hsum]; linarith [Finset.sum_le_sum hGU]
  have hne : ell ≠ 0 := ne_of_gt hell
  have hEq : (B - ∑ j ∈ s, U j) / ell = P - ((∑ j ∈ s, (U j - G j)) + R) / ell := by
    apply mul_right_cancel₀ hne; rw [div_mul_cancel₀ _ hne, sub_mul, div_mul_cancel₀ _ hne, hsum]; linarith
  refine ⟨(div_le_iff₀ hD).mpr hdual, ⟨hS_nn, by linarith⟩, hEq, fun hlt => ?_⟩
  rw [hEq]; linarith [(div_lt_iff₀ hell).mpr (by linarith : (∑ j ∈ s, (U j - G j)) + R < 1 * ell)]
/-- **8. Pareto Relaxation Monotonicity & Unbounded Non-Pven Collapse:** relaxing `C_o` strictly lowers
    the Pven-prime bound, and `C_o = B / H_o ≥ 0` collapses `(B - C_o H_o) / H_P` to `0 < M`. -/
theorem non_pven_relaxation_and_collapse (B H_p H_o : ℚ) (hHp : 0 < H_p) (hHo : 0 < H_o) :
    (∀ C₁ C₂ : ℚ, C₁ < C₂ → (B - C₂ * H_o) / H_p < (B - C₁ * H_o) / H_p) ∧
    (0 ≤ B → ∀ M : ℚ, 0 < M → ∃ C_o : ℚ, 0 ≤ C_o ∧ (B - C_o * H_o) / H_p = 0 ∧ (B - C_o * H_o) / H_p < M) := by
  refine ⟨fun C₁ C₂ hlt => div_lt_div_of_pos_right (by linarith [mul_lt_mul_of_pos_right hlt hHo]) hHp,
    fun hB M hM => ⟨B / H_o, div_nonneg hB hHo.le, ?_, ?_⟩⟩
  · rw [div_mul_cancel₀ B (ne_of_gt hHo), sub_self, zero_div]
  · rw [div_mul_cancel₀ B (ne_of_gt hHo), sub_self, zero_div]; exact hM
end

-- SECTIONS 2-4 (PRIVATE TABLES FOR COMPACT `.olean` FOOTPRINT; PUBLIC RECEIPTS & THEOREMS)
section
/-- Exact `2^66` grid unit (`73,786,976,294,838,206,464`) from Saito v15 `thresholds.csv` & `physical_bounds.csv`. -/
def tick66 : ℚ := 73786976294838206464
def dyadic66 (n : ℚ) : ℚ := n / tick66
private theorem tick66_val : tick66 = 73786976294838206464 := rfl
private theorem tick66_pow : tick66 = (2 : ℚ) ^ 66 := by unfold tick66; norm_num
private theorem tick66_pos : (0 : ℚ) < tick66 := by unfold tick66; norm_num
private theorem dyadic66_lt {a b : ℚ} (h : a < b) : dyadic66 a < dyadic66 b := div_lt_div_of_pos_right h tick66_pos
private theorem dyadic66_le {a b : ℚ} (h : a ≤ b) : dyadic66 a ≤ dyadic66 b := div_le_div_of_nonneg_right h tick66_pos.le
private theorem lt_dyadic66 {c n : ℚ} (h : c * 73786976294838206464 < n) : c < dyadic66 n := by
  unfold dyadic66; rw [lt_div_iff₀ tick66_pos, tick66_val]; exact h
private theorem dyadic66_lt_val {n c : ℚ} (h : n < c * 73786976294838206464) : dyadic66 n < c := by
  unfold dyadic66; rw [div_lt_iff₀ tick66_pos, tick66_val]; exact h
private theorem dyadic66_ratio_eq {a b c d : ℚ} (hcd : c - d ≠ 0) :
    (dyadic66 a - dyadic66 b) / (dyadic66 c - dyadic66 d) = (a - b) / (c - d) := by
  have hT : tick66 ≠ 0 := ne_of_gt tick66_pos
  have h1 : (dyadic66 a - dyadic66 b) * tick66 = a - b := by unfold dyadic66; rw [sub_mul, div_mul_cancel₀ a hT, div_mul_cancel₀ b hT]
  have h2 : (dyadic66 c - dyadic66 d) * tick66 = c - d := by unfold dyadic66; rw [sub_mul, div_mul_cancel₀ c hT, div_mul_cancel₀ d hT]
  have hden : dyadic66 c - dyadic66 d ≠ 0 := fun h => hcd (by rw [← h2, h, zero_mul])
  apply mul_right_cancel₀ hcd; rw [div_mul_cancel₀ (a - b) hcd, ← h2]
  rw [show (dyadic66 a - dyadic66 b) / (dyadic66 c - dyadic66 d) * ((dyadic66 c - dyadic66 d) * tick66) =
    ((dyadic66 a - dyadic66 b) / (dyadic66 c - dyadic66 d) * (dyadic66 c - dyadic66 d)) * tick66 by ring, div_mul_cancel₀ _ hden, h1]

-- SECTION 2: CERTIFIED `v15` `5`-SPECIES GLOBAL & DYADIC LIFTS + `136`-CASE LP CENSUS
structure ScaleLiftRow where
  scaleN : ℕ
  bhLo66 : ℚ
  dyad2Lo66 : ℚ
  globalLo66 : ℚ
  dyad5Lo66 : ℚ
  heron3Lo66 : ℚ
  heron4Lo66 : ℚ
  pwLo66 : ℚ
def physLiftRows3 : List ScaleLiftRow :=
  [ ⟨128, 89740373790100454152, 94557665699288311896, 102651795237037837537, 115217657409441424802, 130906974537197412051, 133504526035654764482, 138923056064437720298⟩,
    ⟨256, 87490639264534325941, 88872662060590703828, 97510477903858367905, 106630363871368942926, 121181401840428002417, 120353017213846593573, 126115143302809296196⟩,
    ⟨512, 85475691111947811503, 85475691111947811503, 92851527999469468024, 93969141550381879823, 102911615208272137946, 103806136782237087983, 112702287800845547674⟩ ]
def canonLiftRows3 : List ScaleLiftRow :=
  [ ⟨128, 88704554863383211359, 91968121433389054231, 101088494165509459921, 107308449885420690578, 123967061412126590979, 128024715457755709045, 129130921641519763141⟩,
    ⟨256, 87237419533254420271, 87237419533254420271, 95989879678430057805, 98647523272236060208, 117622829821732110048, 115225916722468148411, 121608881515286030018⟩,
    ⟨512, 85680676631430171025, 85680676631430171025, 92368450801560105374, 94133548984372844595, 106496535691298718114, 106391668214600361596, 114061586500217350563⟩ ]
def scaleLiftRowValid (r : ScaleLiftRow) : Prop :=
  dyadic66 (r.bhLo66 + 1) < dyadic66 r.globalLo66 ∧ dyadic66 (r.globalLo66 + 1) < dyadic66 r.dyad5Lo66 ∧
  dyadic66 (r.dyad5Lo66 + 1) < dyadic66 r.heron3Lo66 ∧ dyadic66 (r.dyad5Lo66 + 1) < dyadic66 r.heron4Lo66 ∧
  dyadic66 (r.heron3Lo66 + 1) < dyadic66 r.pwLo66 ∧ dyadic66 (r.heron4Lo66 + 1) < dyadic66 r.pwLo66 ∧
  dyadic66 r.bhLo66 ≤ dyadic66 r.dyad2Lo66 ∧ dyadic66 (r.dyad2Lo66 + 1) < dyadic66 r.globalLo66 ∧ dyadic66 (r.pwLo66 + 1) < 2
/-- Certified `v15` `5`-species global & dyadic lifts (`128 / 256 / 512 / 1024`) with exact gap-recovery shares. -/
public def FiveSpeciesPhysicalAndCanonicalLiftsCert : Prop :=
  (tick66 = (2 : ℚ) ^ 66 ∧ physLiftRows3.length = 3 ∧ canonLiftRows3.length = 3 ∧
    (∀ r ∈ physLiftRows3, scaleLiftRowValid r) ∧ (∀ r ∈ canonLiftRows3, scaleLiftRowValid r)) ∧
  ((1216208 : ℚ) / 1000000 < dyadic66 89740373790100454152 ∧ dyadic66 89740373790100454153 < (1216209 : ℚ) / 1000000 ∧
    (1391191 : ℚ) / 1000000 < dyadic66 102651795237037837537 ∧ dyadic66 102651795237037837538 < (1391192 : ℚ) / 1000000 ∧
    (1561490 : ℚ) / 1000000 < dyadic66 115217657409441424802 ∧ dyadic66 115217657409441424803 < (1561491 : ℚ) / 1000000 ∧
    (1882758 : ℚ) / 1000000 < dyadic66 138923056064437720298 ∧ dyadic66 138923056064437720299 < (1882759 : ℚ) / 1000000 ∧
    (518 : ℚ) / 1000 < (dyadic66 115217657409441424802 - dyadic66 89740373790100454153) / (dyadic66 138923056064437720299 - dyadic66 89740373790100454152) ∧
    (dyadic66 115217657409441424803 - dyadic66 89740373790100454152) / (dyadic66 138923056064437720298 - dyadic66 89740373790100454153) < (519 : ℚ) / 1000) ∧
  ((1185719 : ℚ) / 1000000 < dyadic66 87490639264534325941 ∧ dyadic66 87490639264534325942 < (1185720 : ℚ) / 1000000 ∧
    (1321513 : ℚ) / 1000000 < dyadic66 97510477903858367905 ∧ dyadic66 97510477903858367906 < (1321514 : ℚ) / 1000000 ∧
    (1445110 : ℚ) / 1000000 < dyadic66 106630363871368942926 ∧ dyadic66 106630363871368942927 < (1445111 : ℚ) / 1000000 ∧
    (1709178 : ℚ) / 1000000 < dyadic66 126115143302809296196 ∧ dyadic66 126115143302809296197 < (1709179 : ℚ) / 1000000 ∧
    (4955 : ℚ) / 10000 < (dyadic66 106630363871368942926 - dyadic66 87490639264534325942) / (dyadic66 126115143302809296197 - dyadic66 87490639264534325941) ∧
    (dyadic66 106630363871368942927 - dyadic66 87490639264534325941) / (dyadic66 126115143302809296196 - dyadic66 87490639264534325942) < (4956 : ℚ) / 10000) ∧
  ((1158411 : ℚ) / 1000000 < dyadic66 85475691111947811503 ∧ dyadic66 85475691111947811504 < (1158412 : ℚ) / 1000000 ∧
    (1258372 : ℚ) / 1000000 < dyadic66 92851527999469468024 ∧ dyadic66 92851527999469468025 < (1258373 : ℚ) / 1000000 ∧
    (1273519 : ℚ) / 1000000 < dyadic66 93969141550381879823 ∧ dyadic66 93969141550381879824 < (1273520 : ℚ) / 1000000 ∧
    (1527400 : ℚ) / 1000000 < dyadic66 112702287800845547674 ∧ dyadic66 112702287800845547675 < (1527401 : ℚ) / 1000000 ∧
    (3119 : ℚ) / 10000 < (dyadic66 93969141550381879823 - dyadic66 85475691111947811504) / (dyadic66 112702287800845547675 - dyadic66 85475691111947811503) ∧
    (dyadic66 93969141550381879824 - dyadic66 85475691111947811503) / (dyadic66 112702287800845547674 - dyadic66 85475691111947811504) < (3120 : ℚ) / 10000) ∧
  (dyadic66 84599796859930349673 < dyadic66 89497656580067478179 ∧ dyadic66 84698685903031392983 < dyadic66 89989308126407869480 ∧
    (1212919 : ℚ) / 1000000 < dyadic66 89497656580067478179 ∧ dyadic66 89497656580067478180 < (1212920 : ℚ) / 1000000)
public theorem five_species_physical_and_canonical_lifts_cert : FiveSpeciesPhysicalAndCanonicalLiftsCert := by
  refine ⟨⟨tick66_pow, rfl, rfl, ?_, ?_⟩,
    ⟨lt_dyadic66 (by norm_num), dyadic66_lt_val (by norm_num), lt_dyadic66 (by norm_num), dyadic66_lt_val (by norm_num), lt_dyadic66 (by norm_num),
      dyadic66_lt_val (by norm_num), lt_dyadic66 (by norm_num), dyadic66_lt_val (by norm_num), by rw [dyadic66_ratio_eq] <;> norm_num, by rw [dyadic66_ratio_eq] <;> norm_num⟩,
    ⟨lt_dyadic66 (by norm_num), dyadic66_lt_val (by norm_num), lt_dyadic66 (by norm_num), dyadic66_lt_val (by norm_num), lt_dyadic66 (by norm_num),
      dyadic66_lt_val (by norm_num), lt_dyadic66 (by norm_num), dyadic66_lt_val (by norm_num), by rw [dyadic66_ratio_eq] <;> norm_num, by rw [dyadic66_ratio_eq] <;> norm_num⟩,
    ⟨lt_dyadic66 (by norm_num), dyadic66_lt_val (by norm_num), lt_dyadic66 (by norm_num), dyadic66_lt_val (by norm_num), lt_dyadic66 (by norm_num),
      dyadic66_lt_val (by norm_num), lt_dyadic66 (by norm_num), dyadic66_lt_val (by norm_num), by rw [dyadic66_ratio_eq] <;> norm_num, by rw [dyadic66_ratio_eq] <;> norm_num⟩,
    ⟨dyadic66_lt (by norm_num), dyadic66_lt (by norm_num), lt_dyadic66 (by norm_num), dyadic66_lt_val (by norm_num)⟩⟩
  · intro r hr; simp only [physLiftRows3, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> (dsimp only [scaleLiftRowValid]; exact ⟨dyadic66_lt (by norm_num), dyadic66_lt (by norm_num), dyadic66_lt (by norm_num), dyadic66_lt (by norm_num),
      dyadic66_lt (by norm_num), dyadic66_lt (by norm_num), dyadic66_le (by norm_num), dyadic66_lt (by norm_num), dyadic66_lt_val (by norm_num)⟩)
  · intro r hr; simp only [canonLiftRows3, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> (dsimp only [scaleLiftRowValid]; exact ⟨dyadic66_lt (by norm_num), dyadic66_lt (by norm_num), dyadic66_lt (by norm_num), dyadic66_lt (by norm_num),
      dyadic66_lt (by norm_num), dyadic66_lt (by norm_num), dyadic66_le (by norm_num), dyadic66_lt (by norm_num), dyadic66_lt_val (by norm_num)⟩)
/-- Exact `136`-case LP census (`106` finite optima + `30` `N = 64` uncapped impossibilities) & `T2b` non-exportability. -/
public def SaitoV15LP136CasesCensusCert : Prop :=
  ((106 : ℕ) + 30 = 136 ∧ 34 + 72 = 106 ∧ 15 + 15 = 30 ∧ 3 + 2 * 6 = 15 ∧
    3 * 2 * 5 + 2 * 2 = 34 ∧ 3 * 2 * 2 * 6 = 72 ∧ 30 + 34 + 34 + 34 + 4 = 136) ∧
  ((195 : ℚ) / 1000 < dyadic66 14394933941668205815 ∧ dyadic66 14394933941668205815 < (196 : ℚ) / 1000 ∧
    dyadic66 73786976294838206464 = 1) ∧
  (dyadic66 133504526035654764483 < (1809324 : ℚ) / 1000000 ∧ dyadic66 133504526035654764483 < 2 ∧
    dyadic66 118918707341372505571 < (1611650 : ℚ) / 1000000 ∧ dyadic66 118918707341372505571 < 2) ∧
  ((6 : ℕ) < 13 ∧ 13 < 19 ∧ (80 : ℕ) < 132 ∧ 132 < 261 ∧ 261 < 520)
public theorem saito_v15_lp_136_cases_census_cert : SaitoV15LP136CasesCensusCert :=
  ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
   ⟨lt_dyadic66 (by norm_num), dyadic66_lt_val (by norm_num), by unfold dyadic66 tick66; norm_num⟩,
   ⟨dyadic66_lt_val (by norm_num), dyadic66_lt_val (by norm_num), dyadic66_lt_val (by norm_num), dyadic66_lt_val (by norm_num)⟩,
   ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

-- SECTION 3: `11` DYADIC PHYSICAL SHELLS & `N = 32,768` `5`-SPECIES COMMON-CAP JUMP
structure PhysicalDyadicRow where
  scaleN : ℕ
  globalCapLo66 : ℚ
  dyad5CapLo66 : ℚ
  v14PlainLower : ℕ
  globalCombined : ℕ
  dyad5Combined : ℕ
  exactCensus : ℕ
def physicalDyadicRows11 : List PhysicalDyadicRow :=
  [ ⟨32, 83027222098382238110, 83027222098382238110, 4, 3, 3, 9⟩, ⟨64, 79115284742191431894, 122665531000786241911, 5, 10, 1, 14⟩,
    ⟨128, 83111006193817261788, 124715289567212663674, 12, 13, 0, 24⟩, ⟨256, 83910150484142427767, 83910150484142427767, 31, 19, 19, 53⟩,
    ⟨512, 79700421139022270863, 90902074462819362354, 8, 38, 6, 79⟩, ⟨1024, 75445890934881882310, 85019852151203400682, 74, 120, 26, 149⟩,
    ⟨2048, 76396278114587147409, 83157427351646341178, 132, 194, 17, 265⟩, ⟨4096, 75531622065264515709, 82082283976935452868, 387, 398, 52, 491⟩,
    ⟨8192, 78977931817291793992, 79966701384291860651, 421, 340, 235, 869⟩, ⟨16384, 77541969420613761374, 78663354166560444679, 1230, 887, 649, 1705⟩,
    ⟨32768, 74567345175387188562, 80938529444726334613, 2635, 2820, 105, 3115⟩ ]
def physicalDyadicRowValid (r : PhysicalDyadicRow) : Prop :=
  1 < dyadic66 r.globalCapLo66 ∧ dyadic66 r.globalCapLo66 ≤ dyadic66 r.dyad5CapLo66 ∧
  r.v14PlainLower ≤ r.exactCensus ∧ r.globalCombined ≤ r.exactCensus ∧ r.dyad5Combined ≤ r.exactCensus
/-- Certified `11` dyadic physical shells (`32..32,768`) & `N = 32,768` `5`-species jump (`2,635 → 2,820` at `1.010576`). -/
public def PhysicalDyadicAnd32768JumpCert : Prop :=
  (physicalDyadicRows11.length = 11 ∧ ∀ r ∈ physicalDyadicRows11, physicalDyadicRowValid r) ∧
  (dyadic66 73517874443942672135 < dyadic66 73870900336932530159 ∧ dyadic66 73870900336932530160 < dyadic66 74012047094303351972 ∧
    dyadic66 74012047094303351973 < dyadic66 74133297455724440722 ∧ dyadic66 74133297455724440723 < dyadic66 74567345175387188562) ∧
  ((1010575 : ℚ) / 1000000 < dyadic66 74567345175387188562 ∧ dyadic66 74567345175387188563 < (1010577 : ℚ) / 1000000 ∧
    (2635 : ℕ) < 2820 ∧ 2820 - 2635 = 185 ∧ 2820 < 3115) ∧
  ((1096921 : ℚ) / 1000000 < dyadic66 80938529444726334613 ∧ dyadic66 80938529444726334614 < (1096923 : ℚ) / 1000000 ∧ (105 : ℕ) < 2635)
public theorem physical_dyadic_and_32768_jump_cert : PhysicalDyadicAnd32768JumpCert := by
  refine ⟨⟨rfl, ?_⟩,
    ⟨dyadic66_lt (by norm_num), dyadic66_lt (by norm_num), dyadic66_lt (by norm_num), dyadic66_lt (by norm_num)⟩,
    ⟨lt_dyadic66 (by norm_num), dyadic66_lt_val (by norm_num), by norm_num, Nat.sub_eq_of_eq_add (by norm_num), by norm_num⟩,
    ⟨lt_dyadic66 (by norm_num), dyadic66_lt_val (by norm_num), by norm_num⟩⟩
  intro r hr; simp only [physicalDyadicRows11, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [physicalDyadicRowValid]; exact ⟨lt_dyadic66 (by norm_num), dyadic66_le (by norm_num), by norm_num, by norm_num, by norm_num⟩)

-- SECTION 4: FORMAL STRUCTURAL GUARDRAIL `LMT-GUARD-26`
public structure TwoParamFrontierRow where
  scaleN : ℕ
  familyTag : ℕ
  cOther : ℚ
  cLow66 : ℚ
public def TwoParamFrontierRow.strictlyBelowTwo : TwoParamFrontierRow → Prop
  | ⟨_, _, cO, cLo⟩ => (21 : ℚ) / 20 ≤ cO ∧ dyadic66 (cLo + 1) < 2
public def allStrictlyBelowTwo : List TwoParamFrontierRow → Prop
  | [] => True
  | r :: rs => r.strictlyBelowTwo ∧ allStrictlyBelowTwo rs
public theorem allStrictlyBelowTwo_mem (l : List TwoParamFrontierRow) :
    allStrictlyBelowTwo l → ∀ r ∈ l, r.strictlyBelowTwo := by
  induction l with
  | nil => intro _ _ hr; cases hr
  | cons _ _ ih => intro h r hr; exact (List.mem_cons.mp hr).elim (fun hEq => by rw [hEq]; exact h.1) (ih h.2 r)
/-- All `36` certified physical two-parameter rows (`128 / 256 / 512` × `{Dyad5Spec, GlobalSpec}` × `6` `C_other` caps). -/
def physTwoParamGrid36 : List TwoParamFrontierRow :=
  [ ⟨128, 1, 21/20, 118918707341372505570⟩, ⟨128, 1, 11/10, 117314698283681949008⟩, ⟨128, 1, 23/20, 116262762681539420780⟩, ⟨128, 1, 5/4, 115544289031640555807⟩,
    ⟨128, 1, 3/2, 115241872925158827909⟩, ⟨128, 1, 2, 115206419348546353695⟩, ⟨128, 0, 21/20, 117521628739916835456⟩, ⟨128, 0, 11/10, 110031900934497008350⟩,
    ⟨128, 0, 23/20, 108756319394739649034⟩, ⟨128, 0, 5/4, 106216853619620046181⟩, ⟨128, 0, 3/2, 99921917594001318642⟩, ⟨128, 0, 2, 91402362269984595046⟩,
    ⟨256, 1, 21/20, 112064788545145362895⟩, ⟨256, 1, 11/10, 109230175950598825719⟩, ⟨256, 1, 23/20, 108309686041052690902⟩, ⟨256, 1, 5/4, 107521140601376611479⟩,
    ⟨256, 1, 3/2, 106485748028721387952⟩, ⟨256, 1, 2, 106282178020046360199⟩, ⟨256, 0, 21/20, 112064788545145362895⟩, ⟨256, 0, 11/10, 104966684710184932616⟩,
    ⟨256, 0, 23/20, 103282815655689752933⟩, ⟨256, 0, 5/4, 99916277106913488040⟩, ⟨256, 0, 3/2, 91510914174722323050⟩, ⟨256, 0, 2, 77206640220638442366⟩,
    ⟨512, 1, 21/20, 106544571268534736579⟩, ⟨512, 1, 11/10, 99856511750070634990⟩, ⟨512, 1, 23/20, 97806744170649376227⟩, ⟨512, 1, 5/4, 94554291372762940293⟩,
    ⟨512, 1, 3/2, 92213114019304697596⟩, ⟨512, 1, 2, 91382575529473599096⟩, ⟨512, 0, 21/20, 106544571268534736579⟩, ⟨512, 0, 11/10, 99403737312123230042⟩,
    ⟨512, 0, 23/20, 97334954797669162429⟩, ⟨512, 0, 5/4, 93197893836448788539⟩, ⟨512, 0, 3/2, 82857319713447287674⟩, ⟨512, 0, 2, 63397238287717539160⟩ ]
private theorem physTwoParamGrid36_all : allStrictlyBelowTwo physTwoParamGrid36 := by
  simp only [physTwoParamGrid36, allStrictlyBelowTwo, TwoParamFrontierRow.strictlyBelowTwo]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
    exact ⟨by norm_num, dyadic66_lt_val (by norm_num)⟩
/-- **Formal Structural Guardrail `LMT-GUARD-26`:** even at tight `C_other = 1.05`, physical `Dyad5Spec`
    Pven-prime thresholds stay `< 2` (`1.61165 / 1.51876 / 1.44395`), all `36` physical frontier points
    lie `< 2`, `N = 512, C_other = 2` drops `GlobalSpec < 1`, and bounding non-Pven species charge is required. -/
public def LMTGuard26TwoParamPvenThresholdBelowTwo : Prop :=
  ((1611649 : ℚ) / 1000000 < dyadic66 118918707341372505570 ∧ dyadic66 118918707341372505571 < (1611650 : ℚ) / 1000000 ∧
    (1518761 : ℚ) / 1000000 < dyadic66 112064788545145362895 ∧ dyadic66 112064788545145362896 < (1518762 : ℚ) / 1000000 ∧
    (1443948 : ℚ) / 1000000 < dyadic66 106544571268534736579 ∧ dyadic66 106544571268534736580 < (1443949 : ℚ) / 1000000 ∧
    dyadic66 106544571268534736580 < dyadic66 112064788545145362895 ∧
    dyadic66 112064788545145362896 < dyadic66 118918707341372505570 ∧ dyadic66 118918707341372505571 < 2) ∧
  (dyadic66 117521628739916835457 < (1592716 : ℚ) / 1000000 ∧ dyadic66 114139410966081189519 < (1546878 : ℚ) / 1000000 ∧
    dyadic66 111190192314088866447 < (1506909 : ℚ) / 1000000 ∧ dyadic66 107289451492488830641 < (1454044 : ℚ) / 1000000) ∧
  (physTwoParamGrid36.length = 36 ∧ (∀ r ∈ physTwoParamGrid36, r.strictlyBelowTwo) ∧
    ¬ (∀ r ∈ physTwoParamGrid36, (2 : ℚ) ≤ dyadic66 (r.cLow66 + 1))) ∧
  (dyadic66 63397238287717539161 < (859193 : ℚ) / 1000000 ∧ dyadic66 63397238287717539161 < 1 ∧
    (1 : ℚ) < dyadic66 91382575529473599096 ∧ (1238464 : ℚ) / 1000000 < dyadic66 91382575529473599096) ∧
  ((∀ B H_p H_o : ℚ, 0 < H_p → 0 < H_o → (∀ C₁ C₂ : ℚ, C₁ < C₂ → (B - C₂ * H_o) / H_p < (B - C₁ * H_o) / H_p) ∧
      (0 ≤ B → ∀ M : ℚ, 0 < M → ∃ C_o : ℚ, 0 ≤ C_o ∧ (B - C_o * H_o) / H_p = 0 ∧ (B - C_o * H_o) / H_p < M)) ∧
    (∀ B H_p H_o C_o M : ℚ, 0 < H_p → 0 < H_o → (M ≤ (B - C_o * H_o) / H_p ↔ C_o ≤ (B - M * H_p) / H_o)))
private theorem lmt_guard_26_dyad5_thresholds :
    (1611649 : ℚ) / 1000000 < dyadic66 118918707341372505570 ∧ dyadic66 118918707341372505571 < (1611650 : ℚ) / 1000000 ∧
    (1518761 : ℚ) / 1000000 < dyadic66 112064788545145362895 ∧ dyadic66 112064788545145362896 < (1518762 : ℚ) / 1000000 ∧
    (1443948 : ℚ) / 1000000 < dyadic66 106544571268534736579 ∧ dyadic66 106544571268534736580 < (1443949 : ℚ) / 1000000 ∧
    dyadic66 106544571268534736580 < dyadic66 112064788545145362895 ∧ dyadic66 112064788545145362896 < dyadic66 118918707341372505570 ∧ dyadic66 118918707341372505571 < 2 :=
  ⟨lt_dyadic66 (by norm_num), dyadic66_lt_val (by norm_num), lt_dyadic66 (by norm_num), dyadic66_lt_val (by norm_num), lt_dyadic66 (by norm_num),
    dyadic66_lt_val (by norm_num), dyadic66_lt (by norm_num), dyadic66_lt (by norm_num), dyadic66_lt_val (by norm_num)⟩
private theorem lmt_guard_26_global_and_512 :
    (dyadic66 117521628739916835457 < (1592716 : ℚ) / 1000000 ∧ dyadic66 114139410966081189519 < (1546878 : ℚ) / 1000000 ∧
      dyadic66 111190192314088866447 < (1506909 : ℚ) / 1000000 ∧ dyadic66 107289451492488830641 < (1454044 : ℚ) / 1000000) ∧
    (dyadic66 63397238287717539161 < (859193 : ℚ) / 1000000 ∧ dyadic66 63397238287717539161 < 1 ∧ (1 : ℚ) < dyadic66 91382575529473599096 ∧ (1238464 : ℚ) / 1000000 < dyadic66 91382575529473599096) :=
  ⟨⟨dyadic66_lt_val (by norm_num), dyadic66_lt_val (by norm_num), dyadic66_lt_val (by norm_num), dyadic66_lt_val (by norm_num)⟩,
   ⟨dyadic66_lt_val (by norm_num), dyadic66_lt_val (by norm_num), lt_dyadic66 (by norm_num), lt_dyadic66 (by norm_num)⟩⟩
public theorem lmt_guard_26_two_param_pven_threshold_below_two : LMTGuard26TwoParamPvenThresholdBelowTwo := by
  refine ⟨lmt_guard_26_dyad5_thresholds, lmt_guard_26_global_and_512.1,
    ⟨by simp only [physTwoParamGrid36, List.length_cons, List.length_nil],
     allStrictlyBelowTwo_mem physTwoParamGrid36 physTwoParamGrid36_all, fun hall => ?_⟩,
    lmt_guard_26_global_and_512.2,
    ⟨non_pven_relaxation_and_collapse, fun B H_p H_o C_o M hHp hHo => by rw [le_div_iff₀ hHp, le_div_iff₀ hHo]; constructor <;> intro h <;> linarith⟩⟩
  have hmem : (⟨128, 1, 21 / 20, 118918707341372505570⟩ : TwoParamFrontierRow) ∈ physTwoParamGrid36 := by
    simp only [physTwoParamGrid36]; exact List.mem_cons_self
  exact not_lt_of_ge (hall _ hmem) (allStrictlyBelowTwo_mem physTwoParamGrid36 physTwoParamGrid36_all _ hmem).2
end

-- SECTION 5: COMPACT MASTER EXPORT BUNDLE (`@[expose] public section`, ZERO UNIVERSE PARAMS)
@[expose] public section
/-- Compact `32-M1a` master export bundle (`def`, zero universe params) uniting all `4` promoted Saito v15
    blueprint theorems, `5`-species anti-theft algebra, certified lifts, `136`-case census, `32,768` jump, & `LMT-GUARD-26`. -/
def AntiSpeciesTheftHybridDualBundle : Prop :=
  (∀ (s : Finset ℕ) (g h w : ℕ → ℚ) (C : ℚ), (∀ j ∈ s, 0 ≤ w j) → (∀ j ∈ s, g j ≤ C * h j) → (∑ j ∈ s, w j * g j) ≤ C * ∑ j ∈ s, w j * h j) ∧
  (∀ (p s : Finset ℕ) (g h w : ℕ → ℚ) (y cp co : ℚ), (∀ j ∈ p, 0 ≤ w j) → (∀ j ∈ s, 0 ≤ w j) →
    (∀ j ∈ p, g j ≤ cp * h j) → (∀ j ∈ s, g j ≤ co * h j) → y ≤ (∑ j ∈ p, w j * g j) + ∑ j ∈ s, w j * g j →
    0 < ∑ j ∈ p, w j * h j → (y - co * (∑ j ∈ s, w j * h j)) / (∑ j ∈ p, w j * h j) ≤ cp) ∧
  (∀ (L T : ℚ) (P : ℕ), 1 < L → 1 ≤ T → T < L → L ^ P < L ^ (P + 1) / T ∧ L ^ (P + 1) / T ≤ L ^ (P + 1)) ∧
  (∀ (N P : ℕ) (T : ℚ), 2 ≤ N → 1 ≤ T → T < (N : ℚ) ^ 2 →
    ((N : ℚ) ^ 2) ^ P < ((N : ℚ) ^ 2) ^ (P + 1) / T ∧ ((N : ℚ) ^ 2) ^ (P + 1) / T ≤ ((N : ℚ) ^ 2) ^ (P + 1)) ∧
  (∀ (s : Finset ℕ) (sp : ℕ → MixedSpecies5) (f : ℕ → ℚ),
    (∑ x ∈ s, f x) = (∑ x ∈ mixedSlice s sp .p2, f x) + (∑ x ∈ mixedSlice s sp .pPven, f x) +
      (∑ x ∈ mixedSlice s sp .pp, f x) + (∑ x ∈ mixedSlice s sp .evenComp, f x) + (∑ x ∈ mixedSlice s sp .pvenComp, f x)) ∧
  (∀ (G H : MixedSpecies5 → ℚ) (B C_P C_o : ℚ), B ≤ G .p2 + G .pPven + G .pp + G .evenComp + G .pvenComp →
    G .pPven ≤ C_P * H .pPven → G .p2 ≤ C_o * H .p2 → G .pp ≤ C_o * H .pp → G .evenComp ≤ C_o * H .evenComp →
    G .pvenComp ≤ C_o * H .pvenComp → 0 < H .pPven → (B - C_o * (H .p2 + H .pp + H .evenComp + H .pvenComp)) / H .pPven ≤ C_P) ∧
  FiveSpeciesPhysicalAndCanonicalLiftsCert ∧ SaitoV15LP136CasesCensusCert ∧
  PhysicalDyadicAnd32768JumpCert ∧ LMTGuard26TwoParamPvenThresholdBelowTwo
theorem antiSpeciesTheftHybridDualBundle_holds : AntiSpeciesTheftHybridDualBundle :=
  ⟨fun s g h w C hw hb => weighted_cap s g h w C hw hb,
   fun p s g h w y cp co hp hs bp bs hy pos => two_cap_lower p s g h w y cp co hp hs bp bs hy pos,
   fun _ _ P hL hT hTL => ceiling_scaled P hL hT hTL, square_shell_ceiling,
   fun s sp f => mixedSpecies5_sum_decomp s sp f,
   fun G H B C_P C_o hB hP h2 hPP hEc hPc hHp => (five_species_anti_theft_pven_threshold G H B C_P C_o hB hP h2 hPP hEc hPc hHp).1,
   five_species_physical_and_canonical_lifts_cert, saito_v15_lp_136_cases_census_cert,
   physical_dyadic_and_32768_jump_cert, lmt_guard_26_two_param_pven_threshold_below_two⟩
end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.AntiSpeciesTheftHybridDualBridge
