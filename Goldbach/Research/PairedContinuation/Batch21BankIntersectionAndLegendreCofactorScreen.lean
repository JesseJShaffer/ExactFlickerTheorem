module

public import Goldbach.Research.PairedContinuation.Batch20BucketReserveW10AntiShieldAndLegendreH1
public import Goldbach.Research.PairedContinuation.Batch19PhysicalUnionReleaseAndChiralPvenCatalan
public import Topologies.Domains.PvenDomains

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch21BankIntersectionAndLegendreCofactorScreen

open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains.PvenDomains
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch19PhysicalUnionReleaseAndChiralPvenCatalan
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch20BucketReserveW10AntiShieldAndLegendreH1

@[expose] public section

/-!
# `G2.59` — Batch 21 Physical Bank-Intersection Tiling-Independence, Sub-Half Geometry,
  Legendre Chiral Lane-Mass Floor, `2z` Guarded Cofactor Screen & Abel Telescope

Pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: zero `ℝ` / `ℂ` / `Analysis` imports,
zero forbidden tokens, zero kernel overrides):

1. **`goldbach_bankIntersection_tilingIndependence_and_subHalf_equivalence` (`T4`):**
   - Exact physical bank-intersection tiling-independence: when disjoint square-cutoff offers `V`
     are intersected with a physical bank `H` inside each tile `T b`, `∑ b, |H ∩ T b| - |V ∩ (H ∩ T b)|`
     equals `|H \ V|` independently of the tiling `T` and dominates coarse tile offers `∑ b, |H ∩ T b| - |V ∩ T b|`;
   - Exact sub-half geometry equivalence `2 * (M - a) < M ↔ E + d < 4 * a` (`2 * M = E + d`, `a ≤ M`);
   - Physical `W_{10}` placement witness (`M = 844`, `31^2 ↦ 727` coprime to `W_{10}` with `goldbachRailFactor < 1`).
2. **`legendre_chiralLaneMassFloor_guardedCofactor2zScreen_and_abelTelescope` (`T1`):**
   - Exact chiral-lane mass lower bound `(T / b^2 - Q / a^2) ≤ ∑_{p ∈ Primes} 1/p^2` and squared count floor;
   - Guarded `n < (z + 1)^4` two-prime cofactor bound `u.primeFactorsList.length ≤ 2` + `2z` proper-divisor
     rejection soundness against `firstOwnerLayerFinset`;
   - Exact chiral `(2k + 1)` quadratic-shell Abel summation-by-parts identity `b^2 * P b - ∑_{k=a}^{b-1} (2k+1) * P k = |Primes|`.
-/

-- ============================================================================
-- SECTION 1: GOLDBACH PHYSICAL BANK-INTERSECTION TILING-INDEPENDENCE (`T4`)
-- ============================================================================

/-- **Physical Bank-Intersection Tiling-Independence, Coarse Dominance, Sub-Half Equivalence
    & `W_{10}` Placement Witness (`G2.59.1`):** -/
theorem goldbach_bankIntersection_tilingIndependence_and_subHalf_equivalence :
    (∀ {β : Type*} [DecidableEq β] (Buckets : Finset β) (T : β → Finset ℕ) (H V : Finset ℕ),
      (Buckets : Set β).PairwiseDisjoint T →
      H ⊆ Buckets.biUnion T →
      (∑ b ∈ Buckets, ((H ∩ T b).card - (V ∩ (H ∩ T b)).card) = (H \ V).card) ∧
      (∑ b ∈ Buckets, ((H ∩ T b).card - (V ∩ T b).card) ≤
        ∑ b ∈ Buckets, ((H ∩ T b).card - (V ∩ (H ∩ T b)).card))) ∧
    (∀ (E d M a : ℕ), 2 * M = E + d → a ≤ M → (2 * (M - a) < M ↔ E + d < 4 * a)) ∧
    (2 * 844 - 31 ^ 2 = 727 ∧
      Nat.Coprime 727 (2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29) ∧
      goldbachRailFactor {3, 5, 7, 11, 13, 17, 19, 23, 29} < 1) := by
  refine ⟨fun Buckets T H V hdisj hcov => ?_, fun E d M a hM ha => ?_, ?_⟩
  · have hterm : ∀ b ∈ Buckets, (H ∩ T b).card - (V ∩ (H ∩ T b)).card = ((H \ V) ∩ T b).card := by
      intro b _
      have hsub : V ∩ (H ∩ T b) ⊆ H ∩ T b := Finset.inter_subset_right
      rw [← Finset.inter_eq_left.mpr hsub, ← Finset.card_sdiff]
      congr 1
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hdisjHV : (Buckets : Set _).PairwiseDisjoint (fun b => (H \ V) ∩ T b) := by
      intro b₁ hb₁ b₂ hb₂ hne
      exact Finset.disjoint_of_subset_right Finset.inter_subset_right
        (Finset.disjoint_of_subset_left Finset.inter_subset_right (hdisj hb₁ hb₂ hne))
    have hpartHV : Buckets.biUnion (fun b => (H \ V) ∩ T b) = H \ V := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨b, _, hx, _⟩; exact hx
      · intro hx
        obtain ⟨b, hb, hxT⟩ := Finset.mem_biUnion.mp (hcov hx.1)
        exact ⟨b, hb, hx, hxT⟩
    have hexact : ∑ b ∈ Buckets, ((H ∩ T b).card - (V ∩ (H ∩ T b)).card) = (H \ V).card := by
      calc ∑ b ∈ Buckets, ((H ∩ T b).card - (V ∩ (H ∩ T b)).card)
          = ∑ b ∈ Buckets, ((H \ V) ∩ T b).card := Finset.sum_congr rfl hterm
        _ = (Buckets.biUnion (fun b => (H \ V) ∩ T b)).card := (Finset.card_biUnion hdisjHV).symm
        _ = (H \ V).card := by rw [hpartHV]
    refine ⟨hexact, Finset.sum_le_sum fun b _ => ?_⟩
    have hsubV : V ∩ (H ∩ T b) ⊆ V ∩ T b := by
      intro x hx
      simp only [Finset.mem_inter] at hx ⊢
      exact ⟨hx.1, hx.2.2⟩
    exact Nat.sub_le_sub_left (Finset.card_le_card hsubV) _
  · lia
  · refine ⟨by norm_num, by norm_num, ?_⟩
    have hw := unitProcession_c05_semiprimeRay_railUniformCancellation_and_bilateralVoidLaw.2.2.2.2.2.2.2.2.2
    linarith

-- ============================================================================
-- SECTION 2: LEGENDRE CHIRAL LANE-MASS FLOOR, `2z` SCREEN & ABEL TELESCOPE
-- ============================================================================

/-- **Legendre Chiral-Lane Mass Floor, Guarded `n < (z + 1)^4` `2z` Cofactor Screen &
    Exact Quadratic-Shell Abel Summation-by-Parts (`G2.59.2`):** -/
theorem legendre_chiralLaneMassFloor_guardedCofactor2zScreen_and_abelTelescope :
    (∀ (a b : ℕ) (Primes Comps Lane : Finset ℕ),
      1 ≤ a → a ≤ b →
      Primes ∪ Comps = Lane → Disjoint Primes Comps →
      Lane ⊆ Finset.Icc a b →
      ((Lane.card : ℚ) / (b : ℚ) ^ 2 - (Comps.card : ℚ) / (a : ℚ) ^ 2 ≤
        ∑ p ∈ Primes, (1 : ℚ) / (p : ℚ) ^ 2) ∧
      ((a : ℚ) ^ 2 * (∑ p ∈ Primes, (1 : ℚ) / (p : ℚ) ^ 2) ≤ (Primes.card : ℚ))) ∧
    (∀ (U n z : ℕ), 2 ≤ n → ¬ Nat.Prime n → z < n.minFac → n < (z + 1) ^ 4 →
      let p := n.minFac
      let u := n / p
      u < (z + 1) ^ 3 ∧ u.primeFactorsList.length ≤ 2 ∧
      (∀ d : ℕ, 2 ≤ d → d < p → d ∣ u → n ∉ firstOwnerLayerFinset U p)) ∧
    (∀ (a b : ℕ) (Primes : Finset ℕ), 1 ≤ a → a ≤ b →
      (∀ p ∈ Primes, p ∈ Finset.Icc a b) →
      let P : ℕ → ℚ := fun k => ∑ p ∈ Primes.filter (· ≤ k), (1 : ℚ) / (p : ℚ) ^ 2
      (b : ℚ) ^ 2 * P b - ∑ k ∈ Finset.Ico a b, ((2 * k + 1 : ℕ) : ℚ) * P k =
        (Primes.card : ℚ)) := by
  refine ⟨fun a b Primes Comps Lane ha hab hunion hdisj hsub => ?_,
    fun U n z hn hnp hz hlt4 => ?_, fun a b Primes ha hab hsub => ?_⟩
  · have hPsub : Primes ⊆ Finset.Icc a b :=
      Finset.Subset.trans (hunion ▸ Finset.subset_union_left) hsub
    have hLcard : Lane.card = Primes.card + Comps.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have ha_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by lia : 0 < a)
    have hb_pos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by lia : 0 < b)
    have hab_q : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab
    have ha2_pos : (0 : ℚ) < (a : ℚ) ^ 2 := sq_pos_of_pos ha_pos
    have hb2_pos : (0 : ℚ) < (b : ℚ) ^ 2 := sq_pos_of_pos hb_pos
    have hinv_le : (1 : ℚ) / (b : ℚ) ^ 2 ≤ (1 : ℚ) / (a : ℚ) ^ 2 := by
      have hsq : (a : ℚ) ^ 2 ≤ (b : ℚ) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le ha2_pos hsq
    have hP_lo : (Primes.card : ℚ) / (b : ℚ) ^ 2 ≤ ∑ p ∈ Primes, (1 : ℚ) / (p : ℚ) ^ 2 := by
      have hconst : (Primes.card : ℚ) / (b : ℚ) ^ 2 = ∑ _ ∈ Primes, ((1 : ℚ) / (b : ℚ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hconst]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpb : p ≤ b := (Finset.mem_Icc.mp (hPsub hp)).2
      have hpa : 1 ≤ p := le_trans ha (Finset.mem_Icc.mp (hPsub hp)).1
      have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by lia : 0 < p)
      have hpb_q : (p : ℚ) ≤ (b : ℚ) := by exact_mod_cast hpb
      exact one_div_le_one_div_of_le (sq_pos_of_pos hp_pos) (by nlinarith)
    have hcomp_diff : (Comps.card : ℚ) / (b : ℚ) ^ 2 ≤ (Comps.card : ℚ) / (a : ℚ) ^ 2 := by
      have hC0 : (0 : ℚ) ≤ (Comps.card : ℚ) := Nat.cast_nonneg _
      calc (Comps.card : ℚ) / (b : ℚ) ^ 2 = (Comps.card : ℚ) * ((1 : ℚ) / (b : ℚ) ^ 2) := by ring
        _ ≤ (Comps.card : ℚ) * ((1 : ℚ) / (a : ℚ) ^ 2) := mul_le_mul_of_nonneg_left hinv_le hC0
        _ = (Comps.card : ℚ) / (a : ℚ) ^ 2 := by ring
    have hfloor : (Lane.card : ℚ) / (b : ℚ) ^ 2 - (Comps.card : ℚ) / (a : ℚ) ^ 2 ≤
        ∑ p ∈ Primes, (1 : ℚ) / (p : ℚ) ^ 2 := by
      have hsplit : (Lane.card : ℚ) / (b : ℚ) ^ 2 =
          (Primes.card : ℚ) / (b : ℚ) ^ 2 + (Comps.card : ℚ) / (b : ℚ) ^ 2 := by
        rw [hLcard, Nat.cast_add]; ring
      linarith
    have hceil : (a : ℚ) ^ 2 * (∑ p ∈ Primes, (1 : ℚ) / (p : ℚ) ^ 2) ≤ (Primes.card : ℚ) := by
      rw [Finset.mul_sum]
      calc ∑ p ∈ Primes, (a : ℚ) ^ 2 * ((1 : ℚ) / (p : ℚ) ^ 2)
          ≤ ∑ _ ∈ Primes, (1 : ℚ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hap : a ≤ p := (Finset.mem_Icc.mp (hPsub hp)).1
            have hap_q : (a : ℚ) ≤ (p : ℚ) := by exact_mod_cast hap
            have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by lia : 0 < p)
            have hp2_pos : (0 : ℚ) < (p : ℚ) ^ 2 := sq_pos_of_pos hp_pos
            rw [mul_one_div, div_le_one hp2_pos]
            nlinarith
        _ = (Primes.card : ℚ) := by simp
    exact ⟨hfloor, hceil⟩
  · dsimp only
    set p := n.minFac
    set u := n / p
    have hp_dvd : p ∣ n := Nat.minFac_dvd n
    have hpu : p * u = n := Nat.mul_div_cancel' hp_dvd
    have hp_ge : z + 1 ≤ p := hz
    have hu_pos : 0 < u := by
      rcases Nat.eq_zero_or_pos u with hu0 | hpos
      · rw [hu0, mul_zero] at hpu; lia
      · exact hpos
    have hu_lt3 : u < (z + 1) ^ 3 := by
      have hmul : (z + 1) * u ≤ p * u := Nat.mul_le_mul_right u hp_ge
      have hpow : (z + 1) ^ 4 = (z + 1) * (z + 1) ^ 3 := by ring
      have hlt_mul : (z + 1) * u < (z + 1) * (z + 1) ^ 3 := by lia
      exact Nat.lt_of_mul_lt_mul_left hlt_mul
    have hu_omega : u.primeFactorsList.length ≤ 2 := by
      by_contra hge3
      have hlen3 : 3 ≤ u.primeFactorsList.length := by lia
      have hmem_ge : ∀ r ∈ u.primeFactorsList, z + 1 ≤ r := by
        intro r hr
        have hrp := Nat.prime_of_mem_primeFactorsList hr
        have hrd_u : r ∣ u := Nat.dvd_of_mem_primeFactorsList hr
        have hrd_n : r ∣ n := dvd_trans hrd_u ⟨p, by rw [← hpu, mul_comm]⟩
        have hmin := Nat.minFac_le_of_dvd hrp.two_le hrd_n
        lia
      have hprod_lb : ∀ (L : List ℕ), (∀ r ∈ L, z + 1 ≤ r) → (z + 1) ^ L.length ≤ L.prod := by
        intro L hL
        induction L with
        | nil => simp
        | cons x xs ih =>
          simp only [List.length_cons, List.prod_cons, pow_succ']
          have hx := hL x (List.mem_cons_self ..)
          have hxs := ih fun r hr => hL r (List.mem_cons_of_mem _ hr)
          exact Nat.mul_le_mul hx hxs
      have hpow_le : (z + 1) ^ 3 ≤ (z + 1) ^ u.primeFactorsList.length :=
        Nat.pow_le_pow_right (by lia) hlen3
      have hprod_eq : u.primeFactorsList.prod = u := Nat.prod_primeFactorsList (by lia)
      have hle_prod := hprod_lb u.primeFactorsList hmem_ge
      rw [hprod_eq] at hle_prod
      lia
    refine ⟨hu_lt3, hu_omega, fun d hd hdp hd_dvd hmem => ?_⟩
    have hfirst : IsFirstOwner n p := by
      unfold firstOwnerLayerFinset at hmem
      exact (Finset.mem_filter.mp hmem).2
    have hd_n : d ∣ n := dvd_trans hd_dvd ⟨p, by rw [← hpu, mul_comm]⟩
    exact hfirst.2.2 d hd hdp hd_n
  · dsimp only
    set P : ℕ → ℚ := fun k => ∑ p ∈ Primes.filter (· ≤ k), (1 : ℚ) / (p : ℚ) ^ 2
    have hstep_P : ∀ k : ℕ, P (k + 1) - P k =
        if k + 1 ∈ Primes then (1 : ℚ) / ((k + 1 : ℕ) : ℚ) ^ 2 else 0 := by
      intro k
      have hsplit : Primes.filter (· ≤ k + 1) =
          if k + 1 ∈ Primes then insert (k + 1) (Primes.filter (· ≤ k)) else Primes.filter (· ≤ k) := by
        ext x
        split_ifs with hmem
        · simp only [Finset.mem_insert, Finset.mem_filter]
          constructor
          · rintro ⟨hxP, hxk1⟩
            rcases Nat.eq_or_lt_of_le hxk1 with rfl | hlt
            · left; rfl
            · right; exact ⟨hxP, Nat.lt_succ_iff.mp hlt⟩
          · rintro (rfl | ⟨hxP, hxk⟩)
            · exact ⟨hmem, le_rfl⟩
            · exact ⟨hxP, Nat.le_succ_of_le hxk⟩
        · simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hxP, hxk1⟩
            refine ⟨hxP, ?_⟩
            by_contra hgt
            have hxk : x = k + 1 := by lia
            exact hmem (hxk ▸ hxP)
          · rintro ⟨hxP, hxk⟩
            exact ⟨hxP, Nat.le_succ_of_le hxk⟩
      dsimp only [P]
      rw [hsplit]
      split_ifs with hmem
      · have hnotin : k + 1 ∉ Primes.filter (· ≤ k) := by
          simp only [Finset.mem_filter, not_and]; intro _; lia
        rw [Finset.sum_insert hnotin]
        ring
      · ring
    have hPa : P (a - 1) = 0 := by
      dsimp only [P]
      have hfil : Primes.filter (· ≤ a - 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hle
        have hpa := (Finset.mem_Icc.mp (hsub p hp)).1
        lia
      rw [hfil, Finset.sum_empty]
    have hPb : P b = ∑ p ∈ Primes, (1 : ℚ) / (p : ℚ) ^ 2 := by
      dsimp only [P]
      congr 1
      rw [Finset.filter_eq_self]
      intro p hp
      exact (Finset.mem_Icc.mp (hsub p hp)).2
    have hIco_id : ∑ k ∈ Finset.Ico a b, ((2 * k + 1 : ℕ) : ℚ) * P k =
        ∑ k ∈ Finset.Ico a b, ((((k + 1 : ℕ) : ℚ) ^ 2) * P k - ((k : ℚ) ^ 2) * P k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    have htele : ∑ k ∈ Finset.Ico a b,
        ((((k + 1 : ℕ) : ℚ) ^ 2) * P (k + 1) - ((k : ℚ) ^ 2) * P k) =
        ((b : ℚ) ^ 2) * P b - ((a : ℚ) ^ 2) * P a := by
      let g : ℕ → ℚ := fun k => ((k : ℚ) ^ 2) * P k
      have haux : ∀ m : ℕ, ∑ k ∈ Finset.Ico a (a + m), (g (k + 1) - g k) = g (a + m) - g a := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [show a + (m + 1) = (a + m) + 1 by lia, Finset.sum_Ico_succ_top (by lia), ih]
          ring
      have hm := haux (b - a)
      rwa [Nat.add_sub_of_le hab] at hm
    have hPa_eq : P a = if a ∈ Primes then (1 : ℚ) / (a : ℚ) ^ 2 else 0 := by
      have := hstep_P (a - 1)
      rw [Nat.sub_add_cancel ha, hPa, sub_zero] at this
      exact this
    have hdiff_sum : (b : ℚ) ^ 2 * P b - ∑ k ∈ Finset.Ico a b, ((2 * k + 1 : ℕ) : ℚ) * P k =
        ((a : ℚ) ^ 2 * P a) +
          ∑ k ∈ Finset.Ico a b, (((k + 1 : ℕ) : ℚ) ^ 2 * (P (k + 1) - P k)) := by
      rw [hIco_id]
      have hcomb : (∑ k ∈ Finset.Ico a b, (((k + 1 : ℕ) : ℚ) ^ 2 * (P (k + 1) - P k))) +
          (∑ k ∈ Finset.Ico a b, ((((k + 1 : ℕ) : ℚ) ^ 2) * P k - ((k : ℚ) ^ 2) * P k)) =
          ∑ k ∈ Finset.Ico a b, ((((k + 1 : ℕ) : ℚ) ^ 2) * P (k + 1) - ((k : ℚ) ^ 2) * P k) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      linarith [htele, hcomb]
    rw [hdiff_sum]
    have hP_eval : (a : ℚ) ^ 2 * P a +
        ∑ k ∈ Finset.Ico a b, (((k + 1 : ℕ) : ℚ) ^ 2 * (P (k + 1) - P k)) = (Primes.card : ℚ) := by
      have hsum_step : ∑ k ∈ Finset.Ico a b, (((k + 1 : ℕ) : ℚ) ^ 2 * (P (k + 1) - P k)) =
          ∑ k ∈ Finset.Ico a b, (if k + 1 ∈ Primes then (1 : ℚ) else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hstep_P k]
        split_ifs with hmem
        · have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
          field_simp [hk1]
        · ring
      have ha_term : (a : ℚ) ^ 2 * P a = if a ∈ Primes then (1 : ℚ) else 0 := by
        rw [hPa_eq]
        split_ifs with hm
        · have haq : (a : ℚ) ≠ 0 := by exact_mod_cast (by lia : a ≠ 0)
          field_simp [haq]
        · ring
      rw [ha_term, hsum_step]
      have hshift : (if a ∈ Primes then (1 : ℚ) else 0) +
          ∑ k ∈ Finset.Ico a b, (if k + 1 ∈ Primes then (1 : ℚ) else 0) =
          ∑ m ∈ Finset.Icc a b, (if m ∈ Primes then (1 : ℚ) else 0) := by
        have hIcc : Finset.Icc a b = insert a ((Finset.Ico a b).map ⟨Nat.succ, Nat.succ_injective⟩) := by
          ext m
          simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, Finset.mem_Ico,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨hma, hmb⟩
            rcases Nat.eq_or_lt_of_le hma with rfl | hlt
            · left; rfl
            · right; refine ⟨m - 1, ⟨by lia, by lia⟩, by lia⟩
          · rintro (rfl | ⟨k, ⟨hka, hkb⟩, rfl⟩)
            · exact ⟨le_rfl, hab⟩
            · exact ⟨by lia, by lia⟩
        have hnotin : a ∉ (Finset.Ico a b).map ⟨Nat.succ, Nat.succ_injective⟩ := by
          simp only [Finset.mem_map, Finset.mem_Ico, Function.Embedding.coeFn_mk, not_exists, not_and]
          intro k hk hEq; lia
        rw [hIcc, Finset.sum_insert hnotin, Finset.sum_map]
        rfl
      rw [hshift, Finset.sum_boole]
      have hfil_all : (Finset.Icc a b).filter (· ∈ Primes) = Primes := by
        ext m
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun hm => ⟨hsub m hm, hm⟩⟩
      rw [hfil_all]
    exact hP_eval

end

#print axioms goldbach_bankIntersection_tilingIndependence_and_subHalf_equivalence
#print axioms legendre_chiralLaneMassFloor_guardedCofactor2zScreen_and_abelTelescope

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch21BankIntersectionAndLegendreCofactorScreen
