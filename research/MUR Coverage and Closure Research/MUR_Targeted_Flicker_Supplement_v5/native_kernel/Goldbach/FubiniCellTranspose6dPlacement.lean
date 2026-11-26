module

public import Goldbach.OtherLocalLawsAndLimits
public import Goldbach.limits.FibonacciAndEulerRelationships
public import Operations.MUR.MURsummation
public import Operations.OvercomingSelbergParity

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.FubiniCellTranspose6dPlacement

@[expose] public section

/-- Block index `k = (r - a) / (2 * q_up)` partitioning `r ∈ S` into span-`< 2 * q_up` odd-wheel cells (`HK-3`). -/
def commonTargetBlockIndex (a q_up r : ℕ) : ℕ := (r - a) / (2 * q_up)

/-- Pre-clipped cell `C_k = {r ∈ S | commonTargetBlockIndex a q_up r = k}` (`GUARD-26`, `GUARD-28`). -/
def commonTargetCell (S : Finset ℕ) (a q_up k : ℕ) : Finset ℕ :=
  S.filter (fun r => commonTargetBlockIndex a q_up r = k)

def commonTargetPrimeSlice (M : ℕ) (S : Finset ℕ) (a q_up k : ℕ) : Finset ℕ :=
  (commonTargetCell S a q_up k).filter (fun r => Nat.Prime (M + r))

def commonTargetCompositeSlice (M : ℕ) (S : Finset ℕ) (a q_up k : ℕ) : Finset ℕ :=
  commonTargetCell S a q_up k \ commonTargetPrimeSlice M S a q_up k

def commonTargetCompositeOwnerImage (M : ℕ) (S : Finset ℕ) (a q_up k : ℕ) : Finset ℕ :=
  (commonTargetCompositeSlice M S a q_up k).image (fun r => (M + r).minFac)

def commonTargetGlobalOwnerFiber (M : ℕ) (S_sel : Finset ℕ) (d : ℕ) : Finset ℕ :=
  (S_sel.filter (fun r => ¬ Nat.Prime (M + r))).filter (fun r => (M + r).minFac = d)

attribute [local instance 10] Classical.propDecidable

private theorem cell_span_lt_two_mul_qup {S : Finset ℕ} {a q_up k x y : ℕ}
    (hq3 : 3 ≤ q_up)
    (hx_a : a ≤ x) (hy_a : a ≤ y)
    (hx_c : x ∈ commonTargetCell S a q_up k)
    (hy_c : y ∈ commonTargetCell S a q_up k)
    (hle : x ≤ y) :
    y - x < 2 * q_up := by
  have h2q_pos : 0 < 2 * q_up := by linarith
  have hx_blk : (x - a) / (2 * q_up) = k := (Finset.mem_filter.mp hx_c).2
  have hy_blk : (y - a) / (2 * q_up) = k := (Finset.mem_filter.mp hy_c).2
  have hx_div := Nat.div_add_mod (x - a) (2 * q_up)
  have hy_div := Nat.div_add_mod (y - a) (2 * q_up)
  have hy_mod : (y - a) % (2 * q_up) < 2 * q_up := Nat.mod_lt _ h2q_pos
  rw [hx_blk] at hx_div
  rw [hy_blk] at hy_div
  set rx := (x - a) % (2 * q_up)
  set ry := (y - a) % (2 * q_up)
  have hx_sub := Nat.sub_add_cancel hx_a
  have hy_sub := Nat.sub_add_cancel hy_a
  have hyx_sub := Nat.sub_add_cancel hle
  linarith

theorem preclipped_cell_composite_owner_bijOn
    {M q_up a : ℕ} (S : Finset ℕ)
    (hq3 : 3 ≤ q_up)
    (hS_odd_rough : ∀ r ∈ S, a ≤ r ∧ (M + r) % 2 = 1 ∧
      (¬ Nat.Prime (M + r) → 2 ≤ M + r ∧ q_up ≤ (M + r).minFac))
    (k : ℕ) :
    Set.BijOn (fun r => (M + r).minFac)
      (↑(commonTargetCompositeSlice M S a q_up k) : Set ℕ)
      (↑(commonTargetCompositeOwnerImage M S a q_up k) : Set ℕ) ∧
    (commonTargetCell S a q_up k).card =
      (commonTargetPrimeSlice M S a q_up k).card +
      (commonTargetCompositeOwnerImage M S a q_up k).card := by
  set C_k := commonTargetCell S a q_up k
  set P_k := commonTargetPrimeSlice M S a q_up k
  set Comp_k := commonTargetCompositeSlice M S a q_up k
  set Img_k := commonTargetCompositeOwnerImage M S a q_up k
  have hdisj : Disjoint P_k Comp_k := disjoint_sdiff_self_right
  have hunion : P_k ∪ Comp_k = C_k := Finset.union_sdiff_of_subset (Finset.filter_subset _ C_k)
  have hmaps : Set.MapsTo (fun r => (M + r).minFac) (↑Comp_k : Set ℕ) (↑Img_k : Set ℕ) :=
    fun _ hr => Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hr))
  have hinj : Set.InjOn (fun r => (M + r).minFac) (↑Comp_k : Set ℕ) := by
    intro r1 hr1_coe r2 hr2_coe hmf_eq
    change (M + r1).minFac = (M + r2).minFac at hmf_eq
    obtain ⟨hr1_cell, hr1_notP⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hr1_coe)
    obtain ⟨hr2_cell, _⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hr2_coe)
    have hr1_S : r1 ∈ S := (Finset.mem_filter.mp hr1_cell).1
    have hr2_S : r2 ∈ S := (Finset.mem_filter.mp hr2_cell).1
    have hr1_np : ¬ Nat.Prime (M + r1) := fun hp => hr1_notP (Finset.mem_filter.mpr ⟨hr1_cell, hp⟩)
    obtain ⟨ha1, hodd1, hcomp1⟩ := hS_odd_rough r1 hr1_S
    obtain ⟨ha2, hodd2, _⟩ := hS_odd_rough r2 hr2_S
    obtain ⟨_, hq_le_d⟩ := hcomp1 hr1_np
    set d := (M + r1).minFac
    have hd_dvd1 : d ∣ M + r1 := Nat.minFac_dvd (M + r1)
    have hd_dvd2 : d ∣ M + r2 := by rw [hmf_eq]; exact Nat.minFac_dvd (M + r2)
    have hd_odd : d % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
      · exfalso
        have h2d : 2 ∣ M + r1 := dvd_trans (Nat.dvd_of_mod_eq_zero hd0) hd_dvd1
        rw [Nat.mod_eq_zero_of_dvd h2d] at hodd1; norm_num at hodd1
      · exact hd1
    rcases le_total r1 r2 with hle | hge
    · have hspan : (M + r2) - (M + r1) < 2 * d := by
        rw [Nat.add_sub_add_left]
        exact lt_of_lt_of_le (cell_span_lt_two_mul_qup hq3 ha1 ha2 hr1_cell hr2_cell hle)
          (Nat.mul_le_mul_left 2 hq_le_d)
      have heq_M := Operations.OvercomingSelbergParity.osp02_preclipped_cell_transpose_cap
        hd_odd hodd1 hodd2 hd_dvd1 hd_dvd2 (Nat.add_le_add_left hle M) hspan
      linarith
    · have hspan : (M + r1) - (M + r2) < 2 * d := by
        rw [Nat.add_sub_add_left]
        exact lt_of_lt_of_le (cell_span_lt_two_mul_qup hq3 ha2 ha1 hr2_cell hr1_cell hge)
          (Nat.mul_le_mul_left 2 hq_le_d)
      have heq_M := Operations.OvercomingSelbergParity.osp02_preclipped_cell_transpose_cap
        hd_odd hodd2 hodd1 hd_dvd2 hd_dvd1 (Nat.add_le_add_left hge M) hspan
      linarith
  have hsurj : Set.SurjOn (fun r => (M + r).minFac) (↑Comp_k : Set ℕ) (↑Img_k : Set ℕ) := by
    intro d hd_coe
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hd_coe)
    exact ⟨r, Finset.mem_coe.mpr hr, rfl⟩
  have hcard_comp : Comp_k.card = Img_k.card := (Finset.card_image_of_injOn hinj).symm
  refine ⟨⟨hmaps, hinj, hsurj⟩, ?_⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_comp]

theorem preclipped_fubini_cell_transpose_conservation
    {M q_up a b_hi : ℕ} (S K_sel D_tr : Finset ℕ)
    (hq3 : 3 ≤ q_up)
    (hS_odd_rough : ∀ r ∈ S, a ≤ r ∧ r ≤ b_hi ∧ (M + r) % 2 = 1 ∧
      (¬ Nat.Prime (M + r) → 2 ≤ M + r ∧ q_up ≤ (M + r).minFac ∧ (M + r).minFac ∈ D_tr)) :
    let S_sel := K_sel.biUnion (commonTargetCell S a q_up)
    S_sel.card =
      (∑ k ∈ K_sel, (commonTargetPrimeSlice M S a q_up k).card) +
      (∑ d ∈ D_tr, (commonTargetGlobalOwnerFiber M S_sel d).card) := by
  dsimp only
  set S_sel := K_sel.biUnion (commonTargetCell S a q_up)
  have hS_base : ∀ r ∈ S, a ≤ r ∧ (M + r) % 2 = 1 ∧
      (¬ Nat.Prime (M + r) → 2 ≤ M + r ∧ q_up ≤ (M + r).minFac) := fun r hr => by
    obtain ⟨ha, _, hodd, hcomp⟩ := hS_odd_rough r hr
    exact ⟨ha, hodd, fun hnp => ⟨(hcomp hnp).1, (hcomp hnp).2.1⟩⟩
  have h_img_sub : ∀ k ∈ K_sel, commonTargetCompositeOwnerImage M S a q_up k ⊆ D_tr := by
    intro k _ d hd_img
    obtain ⟨r, hr_comp, rfl⟩ := Finset.mem_image.mp hd_img
    obtain ⟨hr_cell, hr_notP⟩ := Finset.mem_sdiff.mp hr_comp
    have hr_np : ¬ Nat.Prime (M + r) := fun hp => hr_notP (Finset.mem_filter.mpr ⟨hr_cell, hp⟩)
    exact ((hS_odd_rough r (Finset.mem_filter.mp hr_cell).1).2.2.2 hr_np).2.2
  have h_fib_card : ∀ d ∈ D_tr,
      (commonTargetGlobalOwnerFiber M S_sel d).card =
        (K_sel.filter (fun k => d ∈ commonTargetCompositeOwnerImage M S a q_up k)).card := by
    intro d _
    refine Finset.card_bij (fun r _ => commonTargetBlockIndex a q_up r) ?_ ?_ ?_
    · intro r hr_fib
      obtain ⟨hr_comp, hmf_d⟩ := Finset.mem_filter.mp hr_fib
      obtain ⟨hr_sel, hr_np⟩ := Finset.mem_filter.mp hr_comp
      obtain ⟨k, hk_sel, hr_cell⟩ := Finset.mem_biUnion.mp hr_sel
      rw [(Finset.mem_filter.mp hr_cell).2]
      have hr_notP : r ∉ commonTargetPrimeSlice M S a q_up k :=
        fun hp => hr_np (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨hk_sel,
        hmf_d ▸ Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hr_cell, hr_notP⟩)⟩
    · intro r1 hr1 r2 hr2 hblk
      obtain ⟨hr1_comp, hmf1⟩ := Finset.mem_filter.mp hr1
      obtain ⟨hr2_comp, hmf2⟩ := Finset.mem_filter.mp hr2
      obtain ⟨hr1_sel, hr1_np⟩ := Finset.mem_filter.mp hr1_comp
      obtain ⟨hr2_sel, hr2_np⟩ := Finset.mem_filter.mp hr2_comp
      have hr1_S : r1 ∈ S := by
        obtain ⟨_, _, hc⟩ := Finset.mem_biUnion.mp hr1_sel; exact (Finset.mem_filter.mp hc).1
      have hr2_S : r2 ∈ S := by
        obtain ⟨_, _, hc⟩ := Finset.mem_biUnion.mp hr2_sel; exact (Finset.mem_filter.mp hc).1
      set k := commonTargetBlockIndex a q_up r1
      have hc1 : r1 ∈ commonTargetCompositeSlice M S a q_up k :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hr1_S, rfl⟩,
          fun hp => hr1_np (Finset.mem_filter.mp hp).2⟩
      have hc2 : r2 ∈ commonTargetCompositeSlice M S a q_up k :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hr2_S, hblk.symm⟩,
          fun hp => hr2_np (Finset.mem_filter.mp hp).2⟩
      exact (preclipped_cell_composite_owner_bijOn S hq3 hS_base k).1.2.1
        (Finset.mem_coe.mpr hc1) (Finset.mem_coe.mpr hc2) (hmf1.trans hmf2.symm)
    · intro k hk
      obtain ⟨hk_sel, hd_img⟩ := Finset.mem_filter.mp hk
      obtain ⟨r, hr_comp, hmf_d⟩ := Finset.mem_image.mp hd_img
      obtain ⟨hr_cell, hr_notP⟩ := Finset.mem_sdiff.mp hr_comp
      have hr_np : ¬ Nat.Prime (M + r) := fun hp => hr_notP (Finset.mem_filter.mpr ⟨hr_cell, hp⟩)
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨k, hk_sel, hr_cell⟩, hr_np⟩, hmf_d⟩,
        (Finset.mem_filter.mp hr_cell).2⟩
  have h_fubini :
      (∑ k ∈ K_sel, (commonTargetCompositeOwnerImage M S a q_up k).card) =
        ∑ d ∈ D_tr, (commonTargetGlobalOwnerFiber M S_sel d).card := by
    calc
      (∑ k ∈ K_sel, (commonTargetCompositeOwnerImage M S a q_up k).card)
          = ∑ k ∈ K_sel, ∑ d ∈ D_tr, if d ∈ commonTargetCompositeOwnerImage M S a q_up k then 1 else 0 := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (h_img_sub k hk)]
      _ = ∑ d ∈ D_tr, ∑ k ∈ K_sel, if d ∈ commonTargetCompositeOwnerImage M S a q_up k then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ d ∈ D_tr, (commonTargetGlobalOwnerFiber M S_sel d).card := by
            refine Finset.sum_congr rfl fun d hd => ?_
            rw [← Finset.card_filter]
            exact (h_fib_card d hd).symm
  have h_cells_disj : (↑K_sel : Set ℕ).PairwiseDisjoint (commonTargetCell S a q_up) :=
    fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ hr1 hr2 =>
      hne (((Finset.mem_filter.mp hr1).2).symm.trans (Finset.mem_filter.mp hr2).2)
  rw [Finset.card_biUnion h_cells_disj,
    Finset.sum_congr rfl (fun k _ => (preclipped_cell_composite_owner_bijOn S hq3 hS_base k).2),
    Finset.sum_add_distrib, h_fubini]

/-- **`v1.7.0` Repair 3b: Pre-Clipped Fubini Margin Directly Produces Subset `ParityBypassCertificate` & `GoldbachPrimePair`:** -/
theorem goldbachPrimePair_of_preclipped_fubini_margin
    {M q_up a b_hi : ℕ} (S K_sel D_tr : Finset ℕ)
    (hq3 : 3 ≤ q_up)
    (hS_odd_rough : ∀ r ∈ S, a ≤ r ∧ r ≤ b_hi ∧ (M + r) % 2 = 1 ∧
      (¬ Nat.Prime (M + r) → 2 ≤ M + r ∧ q_up ≤ (M + r).minFac ∧ (M + r).minFac ∈ D_tr))
    (h_sub : K_sel.biUnion (commonTargetCell S a q_up) ⊆
      limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M)
    (h_margin :
      (∑ d ∈ D_tr, (commonTargetGlobalOwnerFiber M
        (K_sel.biUnion (commonTargetCell S a q_up)) d).card) <
      (K_sel.biUnion (commonTargetCell S a q_up)).card) :
    let S_sel := K_sel.biUnion (commonTargetCell S a q_up)
    (∃ P : Operations.OvercomingSelbergParity.ParityBypassCertificate,
      P.A_supply = S_sel.card ∧
      P.C_credit = 0 ∧
      P.O_actual = (S_sel.filter
        (fun r => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r))).card) ∧
    Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)) := by
  dsimp only
  set S_sel := K_sel.biUnion (commonTargetCell S a q_up)
  have hcon_fub := preclipped_fubini_cell_transpose_conservation S K_sel D_tr hq3 hS_odd_rough
  change S_sel.card =
    (∑ k ∈ K_sel, (commonTargetPrimeSlice M S a q_up k).card) +
    (∑ d ∈ D_tr, (commonTargetGlobalOwnerFiber M S_sel d).card) at hcon_fub
  have h_prime_sum_eq :
      (∑ k ∈ K_sel, (commonTargetPrimeSlice M S a q_up k).card) =
        (S_sel.filter (fun r => Nat.Prime (M + r))).card := by
    have hp_disj : (↑K_sel : Set ℕ).PairwiseDisjoint (commonTargetPrimeSlice M S a q_up) :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ hr1 hr2 =>
        hne (((Finset.mem_filter.mp (Finset.mem_filter.mp hr1).1).2).symm.trans
          (Finset.mem_filter.mp (Finset.mem_filter.mp hr2).1).2)
    rw [← Finset.card_biUnion hp_disj]
    congr 1
    ext r
    simp only [S_sel, commonTargetPrimeSlice, Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨k, hk, hc, hp⟩ => ⟨⟨k, hk, hc⟩, hp⟩, fun ⟨⟨k, hk, hc⟩, hp⟩ => ⟨k, hk, hc, hp⟩⟩
  have h_comp_eq :
      S_sel.filter (fun r => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r)) =
        S_sel.filter (fun r => ¬ Nat.Prime (M + r)) := by
    refine Finset.filter_congr fun r hr_sel => ?_
    have hr_sub := h_sub hr_sel
    obtain ⟨h2r, _, _, _⟩ :=
      limits.MidpointToPrimeComplementRelationships.mem_subHalfLowerPrimeRadii_two_mul_lt_and_coprime hr_sub
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr_sub).1).1
    exact ⟨fun hc => hc.2, fun hnp => ⟨by linarith, hnp⟩⟩
  have h_split :
      (S_sel.filter (fun r => Nat.Prime (M + r))).card +
      (S_sel.filter (fun r => ¬ Nat.Prime (M + r))).card = S_sel.card := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp)]
    congr 1; ext r; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left,
      fun hr => if hp : Nat.Prime (M + r) then Or.inl ⟨hr, hp⟩ else Or.inr ⟨hr, hp⟩⟩
  have h_actual_eq_fib :
      (S_sel.filter (fun r => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r))).card =
        ∑ d ∈ D_tr, (commonTargetGlobalOwnerFiber M S_sel d).card := by
    rw [h_comp_eq]
    linarith
  let P : Operations.OvercomingSelbergParity.ParityBypassCertificate := {
    mechanism := .M1_PreClipped2QupFubiniTranspose
    A_supply := S_sel.card
    C_credit := 0
    O_actual := (S_sel.filter
      (fun r => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r))).card
    C_asym := ∑ d ∈ D_tr, (commonTargetGlobalOwnerFiber M S_sel d).card
    N_winners := ∑ k ∈ K_sel, (commonTargetPrimeSlice M S a q_up k).card
    h_conservation := by rw [h_actual_eq_fib]; linarith
    h_asym_dom := le_of_eq h_actual_eq_fib
    h_strict_margin := by linarith
  }
  exact ⟨⟨P, rfl, rfl, rfl⟩,
    SemiprimeWitnessLock.parityBypass_on_subHalf_subset_yields_goldbachPrimePair h_sub P rfl rfl rfl⟩

/-- **Exact Weld of `murAdmissibleRadiiGe7` to `closedFormChordCountGe7` Across All 6 Mod-12 Lanes (`Primes Minus One Modulo` p. 44):** -/
theorem murAdmissibleRadiiGe7_card_eq_closedFormChordCountGe7 {M : ℕ} (hM : 7 ≤ M) :
    (Operations.MUR.MURsummation.murAdmissibleRadiiGe7 M).card =
      ExactSpecies.SixRail_EvenSpecies.closedFormChordCountGe7 (2 * M) := by
  rw [← ExactSpecies.SixRail_EvenSpecies.card_admissibleChordsGe7_eq_closedForm (2 * M),
      Nat.mul_div_right M Nat.two_pos]
  unfold Operations.MUR.MURsummation.murAdmissibleRadiiGe7
  refine Finset.card_bij (fun r _ => M - r) ?_ ?_ ?_
  · intro r hr
    obtain ⟨hr_rng, hc1, hc2⟩ := Finset.mem_filter.mp hr
    have hr_lt : r < M - 6 := Finset.mem_range.mp hr_rng
    have hM6 : M - 6 + 6 = M := Nat.sub_add_cancel (by linarith)
    have hrM : r ≤ M := by linarith
    have hMr : M - r + r = M := Nat.sub_add_cancel hrM
    have href : 2 * M - (M - r) = M + r := Nat.sub_eq_of_eq_add (by linarith)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith, Nat.sub_le M r⟩, hc1, ?_⟩
    rwa [href]
  · intro r1 hr1 r2 hr2 heq
    have hM6 : M - 6 + 6 = M := Nat.sub_add_cancel (by linarith)
    have h1 : r1 ≤ M := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hr1).1; linarith
    have h2 : r2 ≤ M := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hr2).1; linarith
    linarith [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2]
  · intro x hx
    obtain ⟨hx_icc, hc1, hc2⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx7, hxM⟩ := Finset.mem_Icc.mp hx_icc
    have hinv : M - (M - x) = x := Nat.sub_sub_self hxM
    have hsum : M + (M - x) = 2 * M - x := by
      have hs := Nat.sub_add_cancel hxM
      exact (Nat.sub_eq_of_eq_add (by linarith)).symm
    have hM6 : M - 6 + 6 = M := Nat.sub_add_cancel (by linarith)
    refine ⟨M - x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, ?_⟩, hinv⟩
    · linarith [Nat.sub_add_cancel hxM]
    · rwa [hinv]
    · rwa [hsum]

/-- **`v1.5.5` Carrier Continuity: Pre-Clipped Cell Owner Image Equals Modulated `(C.hiSample r).lpfDivisor` Image:** -/
theorem commonTargetCompositeOwnerImage_eq_ftdm_lpfDivisor_image
    {A W M a q_up k : ℕ} (hW : 0 < W) (hM : 2 ≤ M)
    (S : Finset ℕ) (_hS : ∀ r ∈ S, r ≤ M - 2) :
    let C := Operations.OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW S
    commonTargetCompositeOwnerImage M S a q_up k =
      ((commonTargetCell S a q_up k).filter (fun r => (C.hiSample r).species14 ≠ .P_A)).image
        (fun r => (C.hiSample r).lpfDivisor) := by
  dsimp only
  unfold commonTargetCompositeOwnerImage
  have hslice_eq :
      commonTargetCompositeSlice M S a q_up k =
        (commonTargetCell S a q_up k).filter
          (fun r => ((Operations.OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW S).hiSample r).species14 ≠ .P_A) := by
    ext r
    simp only [commonTargetCompositeSlice, commonTargetPrimeSlice, Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨hc, hnot⟩
      refine ⟨hc, fun hpa => hnot ⟨hc, ?_⟩⟩
      have hMr2 : 2 ≤ M + r := by linarith
      have hrsc := (FTDM_Orthogonal_WaveModulator.ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical
        (by linarith : 1 ≤ M + r)).1
      change ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple
        (FTDM_Orthogonal_WaveModulator.ExactRSCBridge.bandDecodedIndexedRSC5 (M + r)) = .P_A at hpa
      rw [hrsc] at hpa
      exact (FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime hMr2).mp hpa
    · rintro ⟨hc, hne_pa⟩
      refine ⟨hc, fun ⟨_, hp⟩ => hne_pa ?_⟩
      have hMr2 : 2 ≤ M + r := by linarith
      have hrsc := (FTDM_Orthogonal_WaveModulator.ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical
        (by linarith : 1 ≤ M + r)).1
      change ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple
        (FTDM_Orthogonal_WaveModulator.ExactRSCBridge.bandDecodedIndexedRSC5 (M + r)) = .P_A
      rw [hrsc]
      exact (FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime hMr2).mpr hp
  rw [hslice_eq]
  refine Finset.image_congr fun r _ => ?_
  have hMr2 : 2 ≤ M + r := by linarith
  exact (Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div hMr2).1.symm

end
end ExactFlickerTheorem.Goldbach.FubiniCellTranspose6dPlacement
