import Goldbach.Research.PairedContinuation.Batch12BlockOccupancyAndGroupedVetoTransfers
import Goldbach.Research.PairedContinuation.Batch12PrimePeelingAndGrowingWaveTransfers

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch13HeadHullSparsityAndLiftedVetoTransfers

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch12BlockOccupancyAndGroupedVetoTransfers
  (blockGapCeiling two_mul_le_balanced_split block_occupancy_and_grouped_union_bounds
   batch12_stagewise_block_survival_receivers groupedVetoSurvivors groupedVetoSignedFloor
   groupedVetoFloorNat groupedVeto_exact_and_sound groupedVeto_mono_insert
   disjoint_pair_partition_groupedVeto_and_twin_floor)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch12PrimePeelingAndGrowingWaveTransfers
  (peeled_carrier_moment_identities legendre_peeled_plus_stratum_hybrid_floor
   normalized_composite_concentration_ge_one rough_semiprime_mod_zero_empty)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch11BilateralJSmallStrataAndCoupledVariance
  (weighted_cauchy_schwarz_Q dotListQ greedyFillList coupled_budget_sum_le_greedy_sorted
   jSmallOfCutoff jSmallOfCutoff_subset_Jboth)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch8SparseH1SignedEnergyAndTwinTransfers
  (bilateral_guarded_H1_twin_lower_and_exact)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WideBandGuardedBipartiteGapCap
  (isGuardedRough guardedOwnerFiber guardedPairFiber)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootBipartiteLegendreIdentity
  (primeBand)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TilePlacementBurauGateAndMomentFloor
  (anchoredTile)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BurauAnchoredSemiprimeExclusion
  (adjSteps)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch9VarianceBurauAndFractionalSlideTransfers
  (burauExcessEnergy)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.V39SiblingSingleHitSemiprimeBandsAndPerKillCap
  (stagedPerKillBudget AllStagesKillsBounded)

attribute [local instance 10] Classical.propDecidable

/-!
# `G2.47` — Batch 13 `T1 / T2 / T3 / T4`: Head-Hull Spend Factorization, Active-Support `κ_C`, Lifted CRT Fiber-Complement Veto & Two-Level Twin Grouping

Strictly pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: zero `ℝ`/`ℂ`/`Analysis` imports,
zero prohibited tactics or kernel limit overrides):
1. **`T1` (`ARITHMETIC_IDENTITIES §1–§2`) — Head-Block Physical Hull, Period-Sum Threshold & Spend Factorization**
2. **`T3` (`ARITHMETIC_IDENTITIES §4`) — Active-Support Composite Concentration Factorization & Peeling Invariance**
3. **`T4` (`ARITHMETIC_IDENTITIES §5`) — Lifted CRT Fiber-Complement Veto, Commutation & Donor-Self Correction**
4. **`T2` (`ARITHMETIC_IDENTITIES §3`) — Two-Level Grouped Occupancy & `max(L_crt, L_32, |J_small|)` H1 Transfer**
-/

-- ============================================================================
-- Section 1: Batch 13 `T1` — Head-Block Hull, Period Bounds & Spend Factorization
-- ============================================================================

/-- **Ordinal Physical-Hull Span Bound (`ARITHMETIC_IDENTITIES_Batch13 §1`):**
    If `H ⊆ Ico a (a + n)` has cardinality `m` and a sub-block `B ⊆ H` of cardinality `h`
    captures all elements of `H` inside `[u, v]` (`a ≤ u`, `v < a + n`, `u ≤ v`), then
    `v - u + 1 ≤ n - m + h`. -/
theorem ordinal_block_physical_hull_le {a n m h u v : ℕ} (H B : Finset ℕ)
    (hHI : H ⊆ Finset.Ico a (a + n)) (hm : H.card = m)
    (hBH : B ⊆ H) (hh : B.card = h)
    (hau : a ≤ u) (hvn : v < a + n) (huv : u ≤ v)
    (hcap : ∀ x ∈ H, u ≤ x → x ≤ v → x ∈ B) :
    v - u + 1 ≤ n - m + h := by
  have hsub1 : H \ B ⊆ Finset.Ico a (a + n) := (Finset.sdiff_subset).trans hHI
  have hdisj : Disjoint (H \ B) (Finset.Ico u (v + 1)) := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    rcases Finset.mem_sdiff.mp hx1 with ⟨hxH, hxnB⟩
    rcases Finset.mem_Ico.mp hx2 with ⟨hux, hxv⟩
    exact hxnB (hcap x hxH hux (Nat.lt_succ_iff.mp hxv))
  have hunion : (H \ B) ∪ Finset.Ico u (v + 1) ⊆ Finset.Ico a (a + n) :=
    Finset.union_subset hsub1 (Finset.Ico_subset_Ico hau (Nat.succ_le_of_lt hvn))
  have hle_tot : ((H \ B) ∪ Finset.Ico u (v + 1)).card ≤ (Finset.Ico a (a + n)).card :=
    Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hBH, hm, hh] at hle_tot
  have hico1 : (Finset.Ico u (v + 1)).card = v + 1 - u := Nat.card_Ico u (v + 1)
  have hico2 : (Finset.Ico a (a + n)).card = a + n - a := Nat.card_Ico a (a + n)
  have hhm : h ≤ m := by rw [← hh, ← hm]; exact Finset.card_le_card hBH
  lia

/-- **Interval Arithmetic Progression Ceiling (`ARITHMETIC_IDENTITIES_Batch13 §1`):**
    In any physical interval `Ico a (a + L)` (`L > 0`), any fixed residue class modulo `p > 0`
    occupies at most `1 + (L - 1) / p` indices. -/
theorem ap_residue_hits_in_interval_le {a L p r : ℕ} (hL : 0 < L) (hp : 0 < p) :
    ((Finset.Ico a (a + L)).filter (fun x => x % p = r)).card ≤ 1 + (L - 1) / p := by
  set S := (Finset.Ico a (a + L)).filter (fun x => x % p = r)
  have hinj : Set.InjOn (fun x => (x - a) / p) (S : Set ℕ) := by
    intro x hx y hy heq
    rcases Finset.mem_filter.mp hx with ⟨hxI, hxp⟩
    rcases Finset.mem_filter.mp hy with ⟨hyI, hyp⟩
    have hax : a ≤ x := (Finset.mem_Ico.mp hxI).1
    have hay : a ≤ y := (Finset.mem_Ico.mp hyI).1
    have hmod_xy : x % p = y % p := hxp.trans hyp.symm
    have hstep : ∀ u v, a ≤ u → a ≤ v → u ≤ v → u % p = v % p →
        (u - a) / p = (v - a) / p → u = v := by
      intro u v hau hav huv hmv hdv
      have hmz : ((v : ℤ) % (p : ℤ)) = ((u : ℤ) % (p : ℤ)) := by exact_mod_cast hmv.symm
      have hd_dvd : (p : ℤ) ∣ ((v : ℤ) - (u : ℤ)) := by
        rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmz, sub_self, Int.zero_emod]
      have hd_nat_int : ((p : ℕ) : ℤ) ∣ (((v - u : ℕ) : ℤ)) := by
        rwa [Nat.cast_sub huv]
      have hdvd_nat : p ∣ (v - u) := Int.natCast_dvd_natCast.mp hd_nat_int
      have hv_eq := (Nat.div_add_mod (v - a) p).symm
      have hu_eq := (Nat.div_add_mod (u - a) p).symm
      rw [← hdv] at hv_eq
      have hrm1 := Nat.mod_lt (v - a) hp
      have hvu_lt : v - u < p := by lia
      have h0 : v - u = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_nat hvu_lt
      lia
    rcases le_total x y with hxy | hyx
    · exact hstep x y hax hay hxy hmod_xy heq
    · exact (hstep y x hay hax hyx hmod_xy.symm heq.symm).symm
  have hmaps : Set.MapsTo (fun x => (x - a) / p) (S : Set ℕ) (Finset.range (1 + (L - 1) / p) : Set ℕ) := by
    intro x hx
    have hxI := (Finset.mem_filter.mp hx).1
    obtain ⟨hax, hxL⟩ := Finset.mem_Ico.mp hxI
    have hsub : x - a ≤ L - 1 := by lia
    have hdiv : (x - a) / p ≤ (L - 1) / p := Nat.div_le_div_right hsub
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by lia))
  have hle := Finset.card_le_card_of_injOn (fun x => (x - a) / p) hmaps hinj
  simpa only [Finset.card_range] using hle

/-- **Uniform Period-Sum Block Survival & Failure Threshold (`ARITHMETIC_IDENTITIES_Batch13 §1`):**
    1. If every conductor `p ∈ C` deletes at most `1 + (L - 1) / p` coordinates inside block `I_b`,
       and `∑ p ∈ C, (1 + (L - 1) / p) < h_minus ≤ I_b.card`, then `I_b` retains a survivor.
    2. Conversely, once `h_minus ≤ C.card`, every summand is at least `1`, so `h_minus ≤ ∑ p ∈ C, (1 + (L - 1) / p)`
       holds unconditionally for all `L`. -/
theorem uniform_period_sum_block_survival_and_threshold
    (I_b C : Finset ℕ) (V : ℕ → Finset ℕ) (L h_minus : ℕ)
    (hV : ∀ p ∈ C, (I_b ∩ V p).card ≤ 1 + (L - 1) / p) :
    (h_minus ≤ I_b.card → (∑ p ∈ C, (1 + (L - 1) / p)) < h_minus →
      (I_b \ C.biUnion V).Nonempty) ∧
    (h_minus ≤ C.card → h_minus ≤ ∑ p ∈ C, (1 + (L - 1) / p)) := by
  refine ⟨fun hhI hlt => ?_, fun hle => ?_⟩
  · have hbu : (I_b ∩ C.biUnion V).card ≤ ∑ p ∈ C, (I_b ∩ V p).card := by
      rw [Finset.inter_biUnion]
      exact Finset.card_biUnion_le
    have hsum : (I_b ∩ C.biUnion V).card ≤ ∑ p ∈ C, (1 + (L - 1) / p) :=
      hbu.trans (Finset.sum_le_sum fun p hp => hV p hp)
    have hsub : I_b = (I_b \ C.biUnion V) ∪ (I_b ∩ C.biUnion V) := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hcard : I_b.card ≤ (I_b \ C.biUnion V).card + (I_b ∩ C.biUnion V).card := by
      conv_lhs => rw [hsub]
      exact Finset.card_union_le _ _
    exact Finset.card_pos.mp (by lia)
  · calc h_minus ≤ C.card := hle
      _ = ∑ _p ∈ C, 1 := by simp
      _ ≤ ∑ p ∈ C, (1 + (L - 1) / p) := Finset.sum_le_sum fun p _ => Nat.le_add_right 1 _

/-- Mutual strong-recursion helper for `lastCutGroupedCap`: `min_{a ≤ min k b} (P(a) + cost a (b + 1))`. -/
def lastCutGroupedCapAux (cost : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | b + 1, 0 => lastCutGroupedCapAux cost 0 0 + cost 0 (b + 1)
  | b + 1, k + 1 =>
    if h : k + 1 ≤ b then
      min (lastCutGroupedCapAux cost (b + 1) k)
        (lastCutGroupedCapAux cost (k + 1) (k + 1) + cost (k + 1) (b + 1))
    else lastCutGroupedCapAux cost (b + 1) k
termination_by b k => (b, k)
decreasing_by
  · exact Prod.Lex.left _ _ (Nat.zero_lt_succ b)
  · exact Prod.Lex.right _ (Nat.lt_succ_self k)
  · exact Prod.Lex.left _ _ (Nat.lt_succ_iff.mpr h)
  · exact Prod.Lex.right _ (Nat.lt_succ_self k)

/-- **Last-Cut Grouped Partition DP Recurrence (`ARITHMETIC_IDENTITIES_Batch13 §2`):**
    `P(0) = 0`, `P(b + 1) = min_{a ≤ b} (P(a) + cost a (b + 1))`. -/
def lastCutGroupedCap (cost : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  lastCutGroupedCapAux cost b b

private theorem lastCutGroupedCapAux_le (cost : ℕ → ℕ → ℕ) (b : ℕ) :
    ∀ k : ℕ, k ≤ b → ∀ a : ℕ, a ≤ k →
      lastCutGroupedCapAux cost (b + 1) k ≤
        lastCutGroupedCap cost a + cost a (b + 1)
  | 0, _, a, ha => by
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero ha
      subst ha0
      simp only [lastCutGroupedCapAux, lastCutGroupedCap, le_rfl]
  | k + 1, hk_le, a, hak => by
      rw [lastCutGroupedCapAux]
      simp only [hk_le, ↓reduceDIte]
      rcases Nat.lt_or_eq_of_le hak with hlt | rfl
      · exact (min_le_left _ _).trans
          (lastCutGroupedCapAux_le cost b k (Nat.le_of_lt hk_le) a (Nat.lt_succ_iff.mp hlt))
      · exact min_le_right _ _

/-- Every valid cut `a < b` upper-bounds `lastCutGroupedCap cost b ≤ lastCutGroupedCap cost a + cost a b`. -/
theorem lastCutGroupedCap_le_cut (cost : ℕ → ℕ → ℕ) {a b : ℕ} (hab : a < b) :
    lastCutGroupedCap cost b ≤ lastCutGroupedCap cost a + cost a b := by
  cases b with
  | zero => exact absurd hab (Nat.not_lt_zero _)
  | succ b' =>
      change lastCutGroupedCapAux cost (b' + 1) (b' + 1) ≤ _
      rw [lastCutGroupedCapAux]
      simp only [Nat.not_succ_le_self, ↓reduceDIte]
      exact lastCutGroupedCapAux_le cost b' b' le_rfl a (Nat.lt_succ_iff.mp hab)

/-- By telescoping along any increasing cut chain `a₀ :: rest`, `lastCutGroupedCap cost last ≤ lastCutGroupedCap cost a₀ + chainSpend`. -/
theorem lastCutGroupedCap_le_chain (cost : ℕ → ℕ → ℕ) :
    ∀ (a₀ : ℕ) (cuts : List ℕ) (last : ℕ),
      (a₀ :: cuts).Pairwise (· < ·) →
      (∀ x ∈ cuts, x < last) → a₀ < last →
      lastCutGroupedCap cost last ≤
        lastCutGroupedCap cost a₀ +
          (List.zipWith cost (a₀ :: cuts) (cuts ++ [last])).sum
  | a₀, [], last, _, _, hal => by
      simp only [List.nil_append, List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons,
        List.sum_nil, add_zero]
      exact lastCutGroupedCap_le_cut cost hal
  | a₀, a₁ :: rest, last, hpw, hlt_last, _ => by
      have ha₀₁ : a₀ < a₁ := (List.pairwise_cons.mp hpw).1 a₁ List.mem_cons_self
      have hpw_tail : (a₁ :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      have hlt_tail : ∀ x ∈ rest, x < last := fun x hx =>
        hlt_last x (List.mem_cons_of_mem a₁ hx)
      have ha₁_last : a₁ < last := hlt_last a₁ List.mem_cons_self
      have hrec := lastCutGroupedCap_le_chain cost a₁ rest last hpw_tail hlt_tail ha₁_last
      have hfirst := lastCutGroupedCap_le_cut cost ha₀₁
      have hzip : List.zipWith cost (a₀ :: a₁ :: rest) ((a₁ :: rest) ++ [last]) =
          cost a₀ a₁ :: List.zipWith cost (a₁ :: rest) (rest ++ [last]) := rfl
      rw [hzip, List.sum_cons]
      exact hrec.trans (by lia)

/-- **Dimensionless Spend Factorization & Survival/Decline Transfer (`ARITHMETIC_IDENTITIES_Batch13 §2`):**
    For `K = ∑ j, K_j > 0`, `A = ∑ j, K_j * C_j`, and `m > 0`:
    `A / (m * (m + 1)) = (K / m) * (C_bar / (m + 1))` with `C_bar = A / K`, transferring decay bounds cleanly. -/
theorem dimensionless_spend_factorization_and_decay {ι : Type*} (J : Finset ι)
    (K_step C_step : ι → ℕ) (m : ℕ) (hm : 0 < m)
    (hK_pos : 0 < ∑ j ∈ J, K_step j) :
    let K : ℚ := ∑ j ∈ J, (K_step j : ℚ)
    let A : ℚ := ∑ j ∈ J, (K_step j : ℚ) * (C_step j : ℚ)
    let C_bar : ℚ := A / K
    let R : ℚ := A / ((m : ℚ) * ((m : ℚ) + 1))
    R = (K / (m : ℚ)) * (C_bar / ((m : ℚ) + 1)) ∧
    (∀ c₁ c₂ rho : ℚ, 0 ≤ rho → 0 ≤ c₂ →
      K / (m : ℚ) ≤ c₁ → C_bar ≤ c₂ * ((m : ℚ) + 1) * rho → R ≤ c₁ * c₂ * rho) ∧
    (∀ R₁ R₂ : ℚ, 0 ≤ R₁ → 0 ≤ R₂ →
      ((10000 : ℚ) * R₂ ^ 5 < R₁ ^ 5 ↔ R₂ ^ 5 < R₁ ^ 5 / 10000)) := by
  intro K A C_bar R
  have hKq : (0 : ℚ) < K := by
    have : 0 < ((∑ j ∈ J, K_step j : ℕ) : ℚ) := Nat.cast_pos.mpr hK_pos
    simpa [K] using this
  have hKne : K ≠ 0 := ne_of_gt hKq
  have hmq : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  have hm1q : (0 : ℚ) < (m : ℚ) + 1 := by linarith
  have hm_ne : (m : ℚ) ≠ 0 := ne_of_gt hmq
  have hm1_ne : (m : ℚ) + 1 ≠ 0 := ne_of_gt hm1q
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [R, C_bar]
    field_simp [hKne, hm_ne, hm1_ne]
  · intro c₁ c₂ rho hrho hc₂ hc1 hC
    have hfac : R = (K / (m : ℚ)) * (C_bar / ((m : ℚ) + 1)) := by
      dsimp only [R, C_bar]
      field_simp [hKne, hm_ne, hm1_ne]
    rw [hfac]
    have hC_div : C_bar / ((m : ℚ) + 1) ≤ c₂ * rho := by
      rw [div_le_iff₀ hm1q]
      nlinarith
    have hK_nn : 0 ≤ K / (m : ℚ) := div_nonneg (le_of_lt hKq) (le_of_lt hmq)
    calc (K / (m : ℚ)) * (C_bar / ((m : ℚ) + 1))
        ≤ (K / (m : ℚ)) * (c₂ * rho) := mul_le_mul_of_nonneg_left hC_div hK_nn
      _ ≤ c₁ * (c₂ * rho) := mul_le_mul_of_nonneg_right hc1 (mul_nonneg hc₂ hrho)
      _ = c₁ * c₂ * rho := by ring
  · intro R₁ R₂ _ _
    constructor <;> intro h <;> linarith

/-- **Batch 13 `T1` Stagewise Balanced Survival Transfer (`Batch 12 T1 × Batch 13 §2`):**
    Combines balanced per-kill split caps with `batch12_stagewise_block_survival_receivers` on `[a, b]`. -/
theorem batch13_balanced_stagewise_survival_transfer {a b : ℕ} (hab : a < b)
    (R : Finset ℕ) (hR : ∀ r ∈ R, a < r ∧ r < b)
    (stages : List (List ℕ × ℕ))
    (hbd : AllStagesKillsBounded a b R stages)
    (hlt : burauExcessEnergy (adjSteps (anchoredTile a b R)) + stagedPerKillBudget R stages <
      (b - a) * (b - a - 1)) :
    (R \ (stages.flatMap Prod.fst).toFinset).Nonempty ∧
    ((∀ r ∈ R, ¬ (r.Prime ∧ (r + 2).Prime) → r ∈ (stages.flatMap Prod.fst).toFinset) →
      (R.filter (fun x => x.Prime ∧ (x + 2).Prime)).Nonempty) ∧
    ((∀ r ∈ R, ¬ r.Prime → r ∈ (stages.flatMap Prod.fst).toFinset) →
      (R.filter Nat.Prime).Nonempty) :=
  batch12_stagewise_block_survival_receivers hab R hR stages hbd hlt

-- ============================================================================
-- Section 2: Batch 13 `T3` — Active-Support `κ_C` Factorization & Peeling
-- ============================================================================

/-- **Active-Support Composite Concentration Factorization & Uniform-Multiplicity Equality (`ARITHMETIC_IDENTITIES_Batch13 §4`):**
    Restricting composite hit mass `Q = ∑_{k ∈ C} m k` and second moment `L_C = ∑_{k ∈ C} (m k)^2`
    to active composites `C_+ = C.filter (fun k => 0 < m k)`:
    1. `Q` and `L_C` are preserved identically on `C_+`;
    2. Exact sparsity factorization `(|C| * L_C) / Q^2 = (|C| / |C_+|) * ((|C_+| * L_C) / Q^2)`;
    3. `1 ≤ (|C_+| * L_C) / Q^2` with equality **iff** `m` is constant on `C_+`. -/
theorem active_support_kappa_factorization_and_equality
    (C : Finset ℕ) (m : ℕ → ℕ)
    (hQ : 0 < ∑ k ∈ C, m k) :
    let C_pos := C.filter (fun k => 0 < m k)
    let Q := ∑ k ∈ C, m k
    let L_C := ∑ k ∈ C, (m k) ^ 2
    Q = (∑ k ∈ C_pos, m k) ∧
    L_C = (∑ k ∈ C_pos, (m k) ^ 2) ∧
    0 < C_pos.card ∧
    ((C.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2 =
      ((C.card : ℚ) / (C_pos.card : ℚ)) *
        (((C_pos.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2) ∧
    1 ≤ ((C_pos.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2 ∧
    (((C_pos.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2 = 1 ↔
      ∀ j ∈ C_pos, ∀ k ∈ C_pos, m j = m k) := by
  intro C_pos Q L_C
  have hQ_eq : Q = ∑ k ∈ C_pos, m k := by
    dsimp only [Q, C_pos]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : 0 < m k
    · simp [hk]
    · have hk0 : m k = 0 := Nat.eq_zero_of_not_pos hk
      simp [hk0]
  have hL_eq : L_C = ∑ k ∈ C_pos, (m k) ^ 2 := by
    dsimp only [L_C, C_pos]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : 0 < m k
    · simp [hk]
    · have hk0 : m k = 0 := Nat.eq_zero_of_not_pos hk
      simp [hk0]
  have hCpos_ne : C_pos.Nonempty := by
    by_contra hEmp
    have h0 : C_pos = ∅ := Finset.not_nonempty_iff_eq_empty.mp hEmp
    have hQ0 : Q = 0 := by rw [hQ_eq, h0, Finset.sum_empty]
    lia
  have hCpos_pos : 0 < C_pos.card := Finset.card_pos.mpr hCpos_ne
  have hCpos_q : (0 : ℚ) < (C_pos.card : ℚ) := Nat.cast_pos.mpr hCpos_pos
  have hQq : (0 : ℚ) < (Q : ℚ) := Nat.cast_pos.mpr hQ
  have hQ2_pos : (0 : ℚ) < (Q : ℚ) ^ 2 := sq_pos_of_pos hQq
  have hdiff_id :
      ∑ j ∈ C_pos, ∑ k ∈ C_pos, ((m j : ℚ) - (m k : ℚ)) ^ 2 =
        2 * ((C_pos.card : ℚ) * (L_C : ℚ) - (Q : ℚ) ^ 2) := by
    have hQ_cast : (Q : ℚ) = ∑ k ∈ C_pos, (m k : ℚ) := by exact_mod_cast hQ_eq
    have hL_cast : (L_C : ℚ) = ∑ k ∈ C_pos, (m k : ℚ) ^ 2 := by exact_mod_cast hL_eq
    have hinner : ∀ j ∈ C_pos,
        (∑ k ∈ C_pos, ((m j : ℚ) - (m k : ℚ)) ^ 2) =
          (C_pos.card : ℚ) * (m j : ℚ) ^ 2 - 2 * (Q : ℚ) * (m j : ℚ) + (L_C : ℚ) := by
      intro j _
      have hpt : ∀ k ∈ C_pos, ((m j : ℚ) - (m k : ℚ)) ^ 2 =
          (m j : ℚ) ^ 2 - (2 * (m j : ℚ)) * (m k : ℚ) + (m k : ℚ) ^ 2 := fun k _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← hQ_cast, ← hL_cast]
      ring
    have hm_sum : (∑ j ∈ C_pos, 2 * (Q : ℚ) * (m j : ℚ)) = 2 * (Q : ℚ) * (Q : ℚ) := by
      rw [← Finset.mul_sum, ← hQ_cast]
    have hl_sum : (∑ j ∈ C_pos, (C_pos.card : ℚ) * (m j : ℚ) ^ 2) =
        (C_pos.card : ℚ) * (L_C : ℚ) := by
      rw [← Finset.mul_sum, ← hL_cast]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, hl_sum, hm_sum]
    ring
  have hsum_nn : 0 ≤ ∑ j ∈ C_pos, ∑ k ∈ C_pos, ((m j : ℚ) - (m k : ℚ)) ^ 2 :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hge_Q2 : (Q : ℚ) ^ 2 ≤ (C_pos.card : ℚ) * (L_C : ℚ) := by linarith
  have hge_one : 1 ≤ ((C_pos.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2 :=
    (one_le_div hQ2_pos).mpr hge_Q2
  refine ⟨hQ_eq, hL_eq, hCpos_pos, ?_, hge_one, ?_⟩
  · field_simp [ne_of_gt hCpos_q, ne_of_gt hQ2_pos]
  · constructor
    · intro heq j hj k hk
      have hnum : (C_pos.card : ℚ) * (L_C : ℚ) - (Q : ℚ) ^ 2 = 0 := by
        have hm := (div_eq_one_iff_eq (ne_of_gt hQ2_pos)).mp heq
        linarith
      have hzero : ∑ j' ∈ C_pos, ∑ k' ∈ C_pos, ((m j' : ℚ) - (m k' : ℚ)) ^ 2 = 0 := by
        rw [hdiff_id, hnum, mul_zero]
      have hterm0 : ((m j : ℚ) - (m k : ℚ)) ^ 2 = 0 := by
        have houter := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ =>
          Finset.sum_nonneg fun k' _ => sq_nonneg _).mp hzero j hj
        exact (Finset.sum_eq_zero_iff_of_nonneg fun k' _ => sq_nonneg _).mp houter k hk
      have hqeq : (m j : ℚ) = (m k : ℚ) := sub_eq_zero.mp (sq_eq_zero_iff.mp hterm0)
      exact Nat.cast_injective hqeq
    · intro hconst
      have hzero : ∑ j ∈ C_pos, ∑ k ∈ C_pos, ((m j : ℚ) - (m k : ℚ)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k hk => by
          rw [hconst j hj k hk, sub_self, zero_pow two_ne_zero]
      have hnum : (C_pos.card : ℚ) * (L_C : ℚ) = (Q : ℚ) ^ 2 := by linarith
      rw [hnum, div_self (ne_of_gt hQ2_pos)]

/-- **Prime-Only Peeling Invariance of `κ_C` (`Batch 12 T2a × Batch 13 T3`):**
    Deleting any subset `D ⊆ S.filter Nat.Prime` leaves composite set `C`, active support `C_+`,
    composite mass `Q`, and second moment `L_C` identical. -/
theorem peeled_kappa_invariance_and_hybrid_transfer (S D : Finset ℕ) (m : ℕ → ℕ)
    (hD : D ⊆ S.filter Nat.Prime) :
    let S' := S \ D
    let C := S.filter (fun x => ¬ x.Prime)
    let C' := S'.filter (fun x => ¬ x.Prime)
    let C_pos := C.filter (fun k => 0 < m k)
    let C'_pos := C'.filter (fun k => 0 < m k)
    C' = C ∧ C'_pos = C_pos ∧
    (∑ k ∈ C', m k) = (∑ k ∈ C, m k) ∧
    (∑ k ∈ C', (m k) ^ 2) = (∑ k ∈ C, (m k) ^ 2) := by
  intro S' C C' C_pos C'_pos
  have hcomp : C' = C := (peeled_carrier_moment_identities S D m hD).2.2.2.2.2.1
  refine ⟨hcomp, ?_, ?_, ?_⟩
  · dsimp only [C'_pos, C_pos]; rw [hcomp]
  · rw [hcomp]
  · rw [hcomp]

-- ============================================================================
-- Section 3: Batch 13 `T4` — Lifted CRT Fiber-Complement Veto & Donor-Self Correction
-- ============================================================================

/-- **Coordinate Fiber-Complement Operator (`ARITHMETIC_IDENTITIES_Batch13 §5`):**
    Sums table entries along fiber `0 ≤ v < bound` at coordinate `t` and subtracts the current entry. -/
def coordFiberComplement (bound t : ℕ) (T : (ℕ → ℕ) → ℤ) (coord : ℕ → ℕ) : ℤ :=
  (∑ v ∈ Finset.range bound, T (Function.update coord t v)) - T coord

/-- Fiber-complement operators on distinct coordinates `t₁ ≠ t₂` commute identically. -/
theorem coordFiberComplement_comm {b₁ b₂ t₁ t₂ : ℕ} (hne : t₁ ≠ t₂)
    (T : (ℕ → ℕ) → ℤ) (coord : ℕ → ℕ) :
    coordFiberComplement b₁ t₁ (coordFiberComplement b₂ t₂ T) coord =
      coordFiberComplement b₂ t₂ (coordFiberComplement b₁ t₁ T) coord := by
  unfold coordFiberComplement
  have hsum1 : (∑ v₁ ∈ Finset.range b₁, ∑ v₂ ∈ Finset.range b₂,
      T (Function.update (Function.update coord t₁ v₁) t₂ v₂)) =
      ∑ v₂ ∈ Finset.range b₂, ∑ v₁ ∈ Finset.range b₁,
      T (Function.update (Function.update coord t₂ v₂) t₁ v₁) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₂ _ => Finset.sum_congr rfl fun v₁ _ => ?_
    rw [Function.update_comm hne]
  simp only [Finset.sum_sub_distrib]
  linarith [hsum1]

private theorem pairwise_coprime_prod_dvd_iff_modEq {x E : ℕ} (D : Finset ℕ)
    (hD : ∀ t ∈ D, Nat.Prime t) :
    (∀ t ∈ D, x % t = E % t) ↔ x % (∏ t ∈ D, t) = E % (∏ t ∈ D, t) := by
  induction D using Finset.induction_on with
  | empty => simp [Nat.mod_one]
  | @insert t D' ht_not_mem ih =>
      have hD' : ∀ s ∈ D', Nat.Prime s := fun s hs => hD s (Finset.mem_insert_of_mem hs)
      have ht_pr : Nat.Prime t := hD t (Finset.mem_insert_self t D')
      have hcop : Nat.Coprime t (∏ s ∈ D', s) :=
        Nat.Coprime.prod_right fun s hs =>
          (ht_pr.coprime_iff_not_dvd).mpr fun hd =>
            ht_not_mem (((Nat.prime_dvd_prime_iff_eq ht_pr (hD' s hs)).mp hd) ▸ hs)
      rw [Finset.prod_insert ht_not_mem, Finset.forall_mem_insert, ih hD']
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop)

/-- **Exact Divisor Inclusion-Exclusion `g_M(E)` & Iterated Coordinate Fiber Complement (`ARITHMETIC_IDENTITIES_Batch13 §5`):**
    For any finite bank `F` and distinct primes `M`, the survived residue count
    `#{x ∈ F : ∀ t ∈ M, x % t ≠ E % t}` equals `∑_{D ⊆ M} (-1)^|D| · #{x ∈ F : x ≡ E [MOD ∏ D]}`,
    and inserting one prime `t ∉ M` updates by the exact fiber-complement difference! -/
theorem exact_divisor_inclusion_exclusion_and_fiber_step (F M : Finset ℕ) (E : ℕ)
    (hM : ∀ t ∈ M, Nat.Prime t) :
    ((F.filter (fun x => ∀ t ∈ M, x % t ≠ E % t)).card : ℤ) =
      ∑ D ∈ M.powerset, (-1 : ℤ) ^ D.card *
        ((F.filter (fun x => x % (∏ t ∈ D, t) = E % (∏ t ∈ D, t))).card : ℤ) ∧
    (∀ t : ℕ, t ∉ M → Nat.Prime t →
      ((F.filter (fun x => ∀ s ∈ insert t M, x % s ≠ E % s)).card : ℤ) =
        (∑ r ∈ Finset.range t,
          ((F.filter (fun x => (∀ s ∈ M, x % s ≠ E % s) ∧ x % t = r)).card : ℤ)) -
          ((F.filter (fun x => (∀ s ∈ M, x % s ≠ E % s) ∧ x % t = E % t)).card : ℤ)) := by
  refine ⟨?_, fun t _ ht_pr => ?_⟩
  · have hprod_ind : ∀ x : ℕ,
        (if ∀ t ∈ M, x % t ≠ E % t then (1 : ℤ) else 0) =
          ∏ t ∈ M, (1 - if x % t = E % t then (1 : ℤ) else 0) := by
      intro x
      by_cases hx : ∀ t ∈ M, x % t ≠ E % t
      · split_ifs
        symm
        refine Finset.prod_eq_one fun t ht => ?_
        split_ifs
        · exact absurd ‹_› (hx t ht)
        · ring
      · split_ifs
        push Not at hx
        obtain ⟨t, htM, hteq⟩ := hx
        symm
        refine Finset.prod_eq_zero htM ?_
        split_ifs
        ring
    have hprod_expand : ∀ x : ℕ,
        (∏ t ∈ M, ((1 : ℤ) - if x % t = E % t then (1 : ℤ) else 0)) =
          ∑ D ∈ M.powerset, (-1 : ℤ) ^ D.card *
            (if ∀ t ∈ D, x % t = E % t then (1 : ℤ) else 0) := by
      intro x
      have hrewrite :
          (∏ t ∈ M, ((1 : ℤ) - if x % t = E % t then (1 : ℤ) else 0)) =
            ∏ t ∈ M, ((if x % t = E % t then (-1 : ℤ) else 0) + 1) := by
        refine Finset.prod_congr rfl fun t _ => ?_
        split_ifs <;> ring
      rw [hrewrite, Finset.prod_add]
      refine Finset.sum_congr rfl fun D _ => ?_
      have hleft : (∏ t ∈ D, if x % t = E % t then (-1 : ℤ) else 0) =
          (-1 : ℤ) ^ D.card * (if ∀ t ∈ D, x % t = E % t then (1 : ℤ) else 0) := by
        by_cases hD : ∀ t ∈ D, x % t = E % t
        · split_ifs
          rw [mul_one]
          calc (∏ t ∈ D, if x % t = E % t then (-1 : ℤ) else 0)
              = ∏ _t ∈ D, (-1 : ℤ) := Finset.prod_congr rfl fun t ht => by
                  split_ifs <;> [rfl; exact absurd (hD t ht) ‹_›]
            _ = (-1 : ℤ) ^ D.card := Finset.prod_const (-1 : ℤ)
        · split_ifs
          rw [mul_zero]
          push Not at hD
          obtain ⟨t, htD, hne⟩ := hD
          refine Finset.prod_eq_zero htD ?_
          split_ifs <;> [exact absurd ‹_› hne; rfl]
      rw [Finset.prod_const_one, mul_one, hleft]
    have hlhs : ((F.filter (fun x => ∀ t ∈ M, x % t ≠ E % t)).card : ℤ) =
        ∑ x ∈ F, if ∀ t ∈ M, x % t ≠ E % t then (1 : ℤ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [hlhs]
    have hcongr : (∑ x ∈ F, if ∀ t ∈ M, x % t ≠ E % t then (1 : ℤ) else 0) =
        ∑ x ∈ F, ∑ D ∈ M.powerset, (-1 : ℤ) ^ D.card *
          (if ∀ t ∈ D, x % t = E % t then (1 : ℤ) else 0) :=
      Finset.sum_congr rfl fun x _ => (hprod_ind x).trans (hprod_expand x)
    rw [hcongr, Finset.sum_comm]
    refine Finset.sum_congr rfl fun D hD => ?_
    rw [← Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
    refine congrArg ((-1 : ℤ) ^ D.card * ·) (Finset.sum_congr rfl fun x _ => ?_)
    have hD_pr : ∀ t ∈ D, Nat.Prime t := fun t ht => hM t (Finset.mem_powerset.mp hD ht)
    have hiff := pairwise_coprime_prod_dvd_iff_modEq D hD_pr (x := x) (E := E)
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl
  · have ht_pos : 0 < t := ht_pr.pos
    have hsum_all : (∑ r ∈ Finset.range t,
        ((F.filter (fun x => (∀ s ∈ M, x % s ≠ E % s) ∧ x % t = r)).card : ℤ)) =
        ((F.filter (fun x => ∀ s ∈ M, x % s ≠ E % s)).card : ℤ) := by
      norm_cast
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hxF, hxM, _⟩ => ⟨hxF, hxM⟩,
          fun ⟨hxF, hxM⟩ => ⟨x % t, Nat.mod_lt x ht_pos, hxF, hxM, rfl⟩⟩
      · intro r₁ _ r₂ _ hne
        exact Finset.disjoint_left.mpr fun x h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    have hpart : (F.filter (fun x => ∀ s ∈ M, x % s ≠ E % s)).card =
        (F.filter (fun x => ∀ s ∈ insert t M, x % s ≠ E % s)).card +
        (F.filter (fun x => (∀ s ∈ M, x % s ≠ E % s) ∧ x % t = E % t)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
        constructor
        · intro ⟨hxF, hxM⟩
          by_cases hxt : x % t = E % t
          · exact Or.inr ⟨hxF, hxM, hxt⟩
          · refine Or.inl ⟨hxF, fun s hs => ?_⟩
            rcases hs with rfl | hsM
            · exact hxt
            · exact hxM s hsM
        · rintro (⟨hxF, hxins⟩ | ⟨hxF, hxM, _⟩)
          · exact ⟨hxF, fun s hs => hxins s (Or.inr hs)⟩
          · exact ⟨hxF, hxM⟩
      · refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
        have h1' := (Finset.mem_filter.mp h1).2 t (Finset.mem_insert_self t M)
        have h2' := (Finset.mem_filter.mp h2).2.2
        exact h1' h2'
    rw [hsum_all]
    have hz : ((F.filter (fun x => ∀ s ∈ M, x % s ≠ E % s)).card : ℤ) =
        ((F.filter (fun x => ∀ s ∈ insert t M, x % s ≠ E % s)).card : ℤ) +
        ((F.filter (fun x => (∀ s ∈ M, x % s ≠ E % s) ∧ x % t = E % t)).card : ℤ) := by
      exact_mod_cast hpart
    linarith

private theorem forall₂_le_trans_b13 :
    ∀ {hs Hs' Hs : List ℚ},
      List.Forall₂ (fun h H => 0 ≤ h ∧ h ≤ H) hs Hs' →
      List.Forall₂ (· ≤ ·) Hs' Hs →
      List.Forall₂ (fun h H => 0 ≤ h ∧ h ≤ H) hs Hs
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h0 hfor', .cons hH'H hle' =>
      .cons ⟨h0.1, h0.2.trans hH'H⟩ (forall₂_le_trans_b13 hfor' hle')

/-- **Rough-Bank Donor-Self Correction, `0 mod t` Resonance Immunity & Coupled Capacity Monotonicity (`ARITHMETIC_IDENTITIES_Batch13 §5`):**
    1. If `x ≤ E` and `E - x` is prime divisible by prime `t`, then `x = E - t`, so at most ONE
       element in `F` contributes a PA donor-self exception modulo `t`;
    2. When `t ∣ E` and `t ≤ z` on a `z`-rough semiprime bank (`rough_semiprime_mod_zero_empty`),
       the `0 mod t` veto class is strictly empty;
    3. Any refined per-owner capacity list `Hs' ≤ Hs` and total cap `U' ≤ U` shrinks the coupled greedy bound! -/
theorem rough_bank_donor_self_and_coupled_refinement
    (F : Finset ℕ) (E t z : ℕ) (ht_pr : Nat.Prime t) (hF_le : ∀ x ∈ F, x ≤ E) :
    (F.filter (fun x => x % t = E % t ∧ Nat.Prime (E - x))).card ≤ 1 ∧
    ((∀ x ∈ F, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z < p ∧ z < q ∧ x = p * q) →
      t ≤ z → t ∣ E → F.filter (fun x => x % t = E % t) = ∅) ∧
    (∀ (Hs Hs' hs cs : List ℚ) (U U' : ℚ),
      (∀ H ∈ Hs, 0 ≤ H) → 0 ≤ U' → U' ≤ U →
      List.Forall₂ (· ≤ ·) Hs' Hs →
      List.Forall₂ (fun h H => 0 ≤ h ∧ h ≤ H) hs Hs' → hs.sum ≤ U' →
      cs.length = Hs.length → cs.Pairwise (· ≥ ·) → (∀ c ∈ cs, 0 ≤ c) →
      dotListQ hs cs ≤ dotListQ (greedyFillList Hs U) cs) := by
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.card_le_one.mpr fun x hx y hy => ?_
    rcases Finset.mem_filter.mp hx with ⟨hxF, hxm, hxp⟩
    rcases Finset.mem_filter.mp hy with ⟨hyF, hym, hyp⟩
    have hx_le := hF_le x hxF
    have hy_le := hF_le y hyF
    have hdvd_x : t ∣ (E - x) := by
      have : (E - x) % t = 0 := by
        have hzx : ((E : ℤ) - (x : ℤ)) % (t : ℤ) = 0 := by
          rw [Int.sub_emod]; have hmz : (x : ℤ) % (t : ℤ) = (E : ℤ) % (t : ℤ) := by exact_mod_cast hxm
          rw [hmz, sub_self, Int.zero_emod]
        exact_mod_cast hzx
      exact Nat.dvd_of_mod_eq_zero this
    have hdvd_y : t ∣ (E - y) := by
      have : (E - y) % t = 0 := by
        have hzy : ((E : ℤ) - (y : ℤ)) % (t : ℤ) = 0 := by
          rw [Int.sub_emod]; have hmz : (y : ℤ) % (t : ℤ) = (E : ℤ) % (t : ℤ) := by exact_mod_cast hym
          rw [hmz, sub_self, Int.zero_emod]
        exact_mod_cast hzy
      exact Nat.dvd_of_mod_eq_zero this
    have hxt : E - x = t := ((Nat.dvd_prime hxp).mp hdvd_x).resolve_left ht_pr.ne_one |>.symm
    have hyt : E - y = t := ((Nat.dvd_prime hyp).mp hdvd_y).resolve_left ht_pr.ne_one |>.symm
    lia
  · intro hF_rough htz htE
    have hEm : E % t = 0 := Nat.mod_eq_zero_of_dvd htE
    ext x
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hxF hxm
    have hxt : x % t = 0 := hxm.trans hEm
    have hem := Finset.card_eq_zero.mp (rough_semiprime_mod_zero_empty F z t ht_pr htz hF_rough)
    have hmem : x ∈ F.filter (fun y => y % t = 0) := Finset.mem_filter.mpr ⟨hxF, hxt⟩
    rw [hem] at hmem
    exact Finset.notMem_empty x hmem
  · intro Hs Hs' hs cs U U' hHs hU' hUU' hle hfor hsum hlen hcpw hcnn
    exact coupled_budget_sum_le_greedy_sorted Hs hs cs U hHs (hU'.trans hUU')
      (forall₂_le_trans_b13 hfor hle) (hsum.trans hUU') hlen hcpw hcnn

-- ============================================================================
-- Section 4: Batch 13 `T2` — Two-Level Grouped Occupancy & Bilateral `J_small ∨ L_32`
-- ============================================================================

/-- **Two-Level Consecutive Grouped Occupancy Transfer (`ARITHMETIC_IDENTITIES_Batch13 §3`):**
    Applying grouped veto across two disjoint consecutive conductor bands `G₁, G₂ ⊆ S` preserves
    and sharpens the union bound on `[I] \ ⋃_{p ∈ S} V p` relative to `G₁` alone. -/
theorem two_level_grouped_occupancy_bounds {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (I : Finset α) (S G₁ G₂ : Finset ι) (V : ι → Finset α)
    (hG₁₂ : G₁ ∪ G₂ ⊆ S) (_hdisj : Disjoint G₁ G₂) :
    ((G₁ ∪ G₂).biUnion V).card ≤ (G₁.biUnion V).card + (G₂.biUnion V).card ∧
    (S.biUnion V).card ≤ ((G₁ ∪ G₂).biUnion V).card + ∑ p ∈ S \ (G₁ ∪ G₂), (V p).card ∧
    (I.card > ((G₁ ∪ G₂).biUnion V).card + ∑ p ∈ S \ (G₁ ∪ G₂), (V p).card →
      (I \ S.biUnion V).Nonempty) ∧
    groupedVetoFloorNat I S G₁ V ≤ groupedVetoFloorNat I S (G₁ ∪ G₂) V := by
  have h12 : ((G₁ ∪ G₂).biUnion V).card ≤ (G₁.biUnion V).card + (G₂.biUnion V).card := by
    rw [Finset.union_biUnion]; exact Finset.card_union_le _ _
  have hbd := block_occupancy_and_grouped_union_bounds I S (G₁ ∪ G₂) V hG₁₂
  refine ⟨h12, hbd.1.1, fun hgt =>
    hbd.2 _ ((Finset.card_le_card Finset.inter_subset_right).trans hbd.1.1) hgt, ?_⟩
  have hstep : ∀ B₀ : Finset ι, G₁ ∪ B₀ ⊆ S →
      groupedVetoFloorNat I S G₁ V ≤ groupedVetoFloorNat I S (G₁ ∪ B₀) V := by
    intro B₀ hsub
    induction B₀ using Finset.induction_on with
    | empty => simp
    | @insert u B' _ ih =>
        have hsub' : G₁ ∪ B' ⊆ S :=
          (Finset.union_subset_union_right (Finset.subset_insert u B')).trans hsub
        have ih' := ih hsub'
        by_cases huG₁ : u ∈ G₁ ∪ B'
        · have heq : G₁ ∪ insert u B' = G₁ ∪ B' := by
            ext x; simp only [Finset.mem_union, Finset.mem_insert]
            exact ⟨by rintro (h | rfl | h) <;> [exact Or.inl h; exact Finset.mem_union.mp huG₁; exact Or.inr h],
              by rintro (h | h) <;> [exact Or.inl h; exact Or.inr (Or.inr h)]⟩
          rw [heq]; exact ih'
        · have huS : u ∈ S \ (G₁ ∪ B') :=
            Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_union_right G₁ (Finset.mem_insert_self u B')), huG₁⟩
          have hmono := (groupedVeto_mono_insert I S (G₁ ∪ B') V huS).2.2
          have heq : insert u (G₁ ∪ B') = G₁ ∪ insert u B' := by
            ext x; simp only [Finset.mem_insert, Finset.mem_union]
            exact ⟨by rintro (rfl | h | h) <;> [exact Or.inr (Or.inl rfl); exact Or.inl h; exact Or.inr (Or.inr h)],
              by rintro (h | rfl | h) <;> [exact Or.inr (Or.inl h); exact Or.inl rfl; exact Or.inr (Or.inr h)]⟩
          rw [heq] at hmono
          exact ih'.trans hmono
  exact hstep G₂ hG₁₂

/-- **Bilateral Fréchet Partition + `L_crt` + `jSmallOfCutoff` Max `H1` Twin Survival (`ARITHMETIC_IDENTITIES_Batch13 §3`):**
    Any disjoint head partition `(H_cls k)_{k ∈ P_fr}` inside `T` gives a valid Fréchet floor
    `L_fr = ∑ k ∈ P_fr, (|A_k| + |B_k| - |H_k|) ≤ |J_both|`, and taking `max(max L_crt L_fr, |jSmall|)`
    feeds directly into `Batch 12` / `Batch 8` `H1` twin-prime survival! -/
theorem bilateral_frechet_partition_and_jSmall_twin_survival {T : Finset ℕ} {z c B_max Q : ℕ}
    (hz_le : z ≤ c) (hc_le : c ≤ Nat.sqrt B_max) (hz4 : B_max < (z + 1) ^ 4)
    (hTL : ∀ x ∈ T, 2 ≤ x ∧ x ≤ B_max ∧ isGuardedRough z x)
    (hTU : ∀ x ∈ T, 2 ≤ x + 2 ∧ x + 2 ≤ B_max ∧ isGuardedRough z (x + 2))
    {κ₀ κ ι : Type*} [DecidableEq ι]
    (P_fr : Finset κ₀) (H_cls : κ₀ → Finset ℕ)
    (hHsub : ∀ k ∈ P_fr, H_cls k ⊆ T)
    (hHdisj : ∀ k₁ ∈ P_fr, ∀ k₂ ∈ P_fr, k₁ ≠ k₂ → Disjoint (H_cls k₁) (H_cls k₂))
    (P_crt : Finset κ) (K_cls : κ → Finset ℕ)
    (S_cls B_cls : κ → Finset ι) (V_cls : κ → ι → Finset ℕ)
    (hBsub : ∀ k ∈ P_crt, B_cls k ⊆ S_cls k)
    (hKsub : ∀ k ∈ P_crt, K_cls k ⊆ T)
    (hdisj_crt : ∀ k₁ ∈ P_crt, ∀ k₂ ∈ P_crt, k₁ ≠ k₂ → Disjoint (K_cls k₁) (K_cls k₂))
    (hJboth : ∀ k ∈ P_crt, K_cls k \ (S_cls k).biUnion (V_cls k) ⊆
      T.filter (fun x => ¬ x.Prime ∧ ¬ (x + 2).Prime)) :
    let L_crt : ℕ := ∑ k ∈ P_crt, groupedVetoFloorNat (K_cls k) (S_cls k) (B_cls k) (V_cls k)
    let L_fr : ℕ := ∑ k ∈ P_fr,
      (((H_cls k).filter (fun x => ¬ x.Prime)).card +
        ((H_cls k).filter (fun x => ¬ (x + 2).Prime)).card - (H_cls k).card)
    let T_U := T.image (fun x => x + 2)
    let A := primeBand z c
    let B := primeBand c (Nat.sqrt B_max)
    let S_L : ℤ := ∑ p ∈ A ∪ B, ((guardedOwnerFiber T p).card : ℤ)
    let S_U : ℤ := ∑ p ∈ A ∪ B, ((guardedOwnerFiber T_U p).card : ℤ)
    let P_L : ℤ := ∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T p q).card : ℤ)
    let P_U : ℤ := ∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T_U p q).card : ℤ)
    L_fr ≤ (T.filter (fun x => ¬ x.Prime ∧ ¬ (x + 2).Prime)).card ∧
    (T.card : ℤ) - (S_L + S_U) + (P_L + P_U) +
        (max (max L_crt L_fr) (jSmallOfCutoff T z Q).card : ℤ) ≤
      ((T.filter (fun x => x.Prime ∧ (x + 2).Prime)).card : ℤ) := by
  intro L_crt L_fr
  have hfr_term : ∀ k ∈ P_fr,
      (((H_cls k).filter (fun x => ¬ x.Prime)).card +
        ((H_cls k).filter (fun x => ¬ (x + 2).Prime)).card - (H_cls k).card) ≤
        ((H_cls k).filter (fun x => ¬ x.Prime ∧ ¬ (x + 2).Prime)).card := by
    intro k _
    set Ak := (H_cls k).filter (fun x => ¬ x.Prime)
    set Bk := (H_cls k).filter (fun x => ¬ (x + 2).Prime)
    have hsub : Ak ∪ Bk ⊆ H_cls k := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hinter : Ak ∩ Bk = (H_cls k).filter (fun x => ¬ x.Prime ∧ ¬ (x + 2).Prime) := by
      ext x; simp only [Ak, Bk, Finset.mem_inter, Finset.mem_filter]; tauto
    have hci := Finset.card_union_add_card_inter Ak Bk
    have hle : (Ak ∪ Bk).card ≤ (H_cls k).card := Finset.card_le_card hsub
    rw [hinter] at hci
    lia
  have hpw_fr : Set.PairwiseDisjoint (P_fr : Set _)
      (fun k => (H_cls k).filter (fun x => ¬ x.Prime ∧ ¬ (x + 2).Prime)) := fun k₁ hk₁ k₂ hk₂ hne =>
    Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.disjoint_left.mp (hHdisj k₁ hk₁ k₂ hk₂ hne))
        (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
  have hbi_sub : P_fr.biUnion (fun k => (H_cls k).filter (fun x => ¬ x.Prime ∧ ¬ (x + 2).Prime)) ⊆
      T.filter (fun x => ¬ x.Prime ∧ ¬ (x + 2).Prime) :=
    Finset.biUnion_subset.mpr fun k hk =>
      Finset.filter_subset_filter _ (hHsub k hk)
  have hLfr_le : L_fr ≤ (T.filter (fun x => ¬ x.Prime ∧ ¬ (x + 2).Prime)).card := by
    refine (Finset.sum_le_sum hfr_term).trans ?_
    rw [← Finset.card_biUnion hpw_fr]
    exact Finset.card_le_card hbi_sub
  exact ⟨hLfr_le,
    (disjoint_pair_partition_groupedVeto_and_twin_floor hz_le hc_le hz4 hTL hTU P_crt K_cls
      S_cls B_cls V_cls hBsub hKsub hdisj_crt hJboth L_fr hLfr_le).2⟩

#print axioms ordinal_block_physical_hull_le
#print axioms ap_residue_hits_in_interval_le
#print axioms uniform_period_sum_block_survival_and_threshold
#print axioms lastCutGroupedCap_le_cut
#print axioms lastCutGroupedCap_le_chain
#print axioms dimensionless_spend_factorization_and_decay
#print axioms batch13_balanced_stagewise_survival_transfer
#print axioms active_support_kappa_factorization_and_equality
#print axioms peeled_kappa_invariance_and_hybrid_transfer
#print axioms coordFiberComplement_comm
#print axioms exact_divisor_inclusion_exclusion_and_fiber_step
#print axioms rough_bank_donor_self_and_coupled_refinement
#print axioms two_level_grouped_occupancy_bounds
#print axioms bilateral_frechet_partition_and_jSmall_twin_survival

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch13HeadHullSparsityAndLiftedVetoTransfers
