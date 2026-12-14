module
public import Goldbach.Research.PairedContinuation.UniversalTriangularGeodeBridge
public import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.NormNum.Prime
set_option autoImplicit false
namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.MultiFaceGeodeConverseAndMomentTruncationBridge
open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.UniversalTriangularGeodeBridge
  (chooseNat triNum altSign triangularGeodeZ geodeCoreB sumList popMomentZ geodeMomentEvalZ
   two_mul_triNum chooseNat_one chooseNat_absorb_left triangularGeodeZ_zero
   triangularGeodeZ_succ_eq_altSign_mul_core geodeCoreB_master_factorization
   triangularGeodeZ_odd_le_indicator geodeMomentEvalZ_eq_sumList)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
  (actualProperSources fourth_root_next_prime_clear mem_actualProperSources_iff actualProperSources_empty_iff_prime)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge (headClearPred)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (primeDivisorSupport mem_primeDivisorSupport_iff eDepthExec eDepthExec_spec)
open ExactFlickerTheorem.LimitsAndBounds.CompositeKnowledgeRules (prod_primePower_eq_self)
@[expose] public section

/-!
# `28-M2a3` — `Saito v10` Measured-Mean Converse, Pure-`ℕ` Moment Truncation & Multi-Face Geode Bridge
Pure discrete `ℕ / ℤ` bridge (`LAW-4` / `LAW-5` clean, `Run 27` / Pillar 20):
`Saito v10` sharp measured-mean converse (`2 * G_d(r) ≤ d * (d + 1 - r)`, sharp at `0` & `d + 1`),
pure-`ℕ` moment truncation (`(z + 1) ^ k > U → M_k = 0`), all-depth & rank-cap-free multi-face
Geodes (`all_depth_actual_geode_gem_cutter`, `6 * K ≥ 6*(M_0 - M_1) + 5*M_2 - 3*M_3`), and the
constructive squarefree triprime proper-source rank-2 witness `106,913 = 17 * 19 * 331`.
-/

/-! ## Section 1 — `Saito v10` Sharp Universal Measured-Mean Converse -/
/-- Equivalence between `28-M2a1`'s standalone `chooseNat` and Mathlib's `Nat.choose`. -/
theorem chooseNat_eq_choose (n k : ℕ) : chooseNat n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih => cases k with | zero => rfl | succ k => simp only [chooseNat, Nat.choose_succ_succ', ih]
/-- Sharp equality witness at `r = 0`: `2 * G_d(0) = d * (d + 1)`. -/
theorem triangularGeodeZ_measured_mean_eq_zero (d : ℕ) (hd : 2 ≤ d) :
    2 * triangularGeodeZ d 0 = (d : ℤ) * ((d : ℤ) + 1 - (0 : ℤ)) := by
  rw [triangularGeodeZ_zero d hd, sub_zero]
  have h2t := congrArg (fun n : ℕ => (n : ℤ)) (two_mul_triNum d)
  simp only [Int.natCast_mul, Int.natCast_add] at h2t; exact h2t
/-- Sharp equality witness at `r = d + 1`: both sides vanish (`2 * G_d(d + 1) = 0`). -/
theorem triangularGeodeZ_measured_mean_eq_succ (d : ℕ) (hd : 2 ≤ d) :
    2 * triangularGeodeZ d (d + 1) = (d : ℤ) * ((d : ℤ) + 1 - ((d + 1 : ℕ) : ℤ)) := by
  have hfac := geodeCoreB_master_factorization d d hd; rw [sub_self, mul_zero, zero_mul] at hfac
  have hpos : (0 : ℤ) < 2 * ((d + 1 : ℕ) : ℤ) := by rw [Int.natCast_succ]; linarith [Int.natCast_nonneg d]
  have hcore : geodeCoreB d (d + 1) = 0 := (mul_eq_zero.mp hfac).resolve_left (ne_of_gt hpos)
  rw [triangularGeodeZ_succ_eq_altSign_mul_core d d hd, hcore, mul_zero, mul_zero, Int.natCast_succ]; ring

/-- **`Saito v10` Sharp Universal Measured-Mean Converse (Pointwise):**
    for every odd degree `d ≥ 3` and every rank `r : ℕ`, `2 * G_d(r) ≤ d * (d + 1 - r)`. -/
theorem triangularGeodeZ_measured_mean_converse (d : ℕ) (hd : 3 ≤ d) (hodd : d % 2 = 1) (r : ℕ) :
    2 * triangularGeodeZ d r ≤ (d : ℤ) * ((d : ℤ) + 1 - (r : ℤ)) := by
  have hd2 : 2 ≤ d := by linarith
  cases r with
  | zero => rw [Int.natCast_zero]; exact le_of_eq (triangularGeodeZ_measured_mean_eq_zero d hd2)
  | succ r' =>
    by_cases hle : r' + 1 ≤ d + 1
    · have hle0 := triangularGeodeZ_odd_le_indicator d hd2 hodd (r' + 1)
      rw [ite_eq_right (Nat.succ_ne_zero r')] at hle0
      have hcast : ((r' + 1 : ℕ) : ℤ) ≤ (d : ℤ) + 1 := by
        have h1 : ((r' + 1 : ℕ) : ℤ) ≤ ((d + 1 : ℕ) : ℤ) := Int.ofNat_le.mpr hle
        rwa [Int.natCast_succ d] at h1
      have hmul0 := mul_nonneg (Int.natCast_nonneg d) (sub_nonneg.mpr hcast); linarith
    · have hgt : d + 1 ≤ r' := Nat.le_of_lt_succ (Nat.lt_of_not_ge hle)
      have h2d : d - 2 + 2 = d := Nat.sub_add_cancel hd2
      have h1d : d - 1 + 1 = d := Nat.sub_add_cancel (by linarith)
      have hd_eq : d - 1 = (d - 2) + 1 := by linarith
      have hfac := geodeCoreB_master_factorization d r' hd2
      have htr := triangularGeodeZ_succ_eq_altSign_mul_core d r' hd2
      have hsign : altSign d = -1 := by unfold altSign; rw [hodd]; rfl
      rw [hsign, Int.neg_mul, Int.one_mul] at htr
      have habs : (r' + 1) * chooseNat r' (d - 2) = (d - 1) * chooseNat (r' + 1) (d - 1) := by
        have h := chooseNat_absorb_left r' (d - 2); rwa [← hd_eq] at h
      have hchoose_ge : d - 1 ≤ chooseNat r' (d - 2) := by
        rw [chooseNat_eq_choose]
        calc d - 1 = (d - 2) + 1 := hd_eq
          _ = ((d - 2) + 1).choose (d - 2) := (Nat.choose_succ_self_right (d - 2)).symm
          _ ≤ r'.choose (d - 2) := Nat.choose_le_choose (d - 2) (by linarith)
      have hdiff_ge : 2 ≤ r' + 1 - d := by have := Nat.sub_add_cancel (by linarith : d ≤ r' + 1); linarith
      have hmain_nat : d ≤ (r' + 1 - d) * chooseNat r' (d - 2) := by
        have := Nat.mul_le_mul hdiff_ge hchoose_ge; linarith
      have hmain_mul_nat : d * (r' + 1) ≤ (d - 1) * (r' + 1 - d) * chooseNat (r' + 1) (d - 1) := by
        calc d * (r' + 1) ≤ (r' + 1 - d) * chooseNat r' (d - 2) * (r' + 1) := Nat.mul_le_mul_right _ hmain_nat
          _ = (r' + 1 - d) * ((r' + 1) * chooseNat r' (d - 2)) := by ring
          _ = (r' + 1 - d) * ((d - 1) * chooseNat (r' + 1) (d - 1)) := by rw [habs]
          _ = (d - 1) * (r' + 1 - d) * chooseNat (r' + 1) (d - 1) := by ring
      have hmain_int : (d : ℤ) * ((r' + 1 : ℕ) : ℤ) ≤
          ((d - 1 : ℕ) : ℤ) * (((r' + 1 : ℕ) : ℤ) - (d : ℤ)) * (chooseNat (r' + 1) (d - 1) : ℤ) := by
        have hc := Int.ofNat_le.mpr hmain_mul_nat
        have hsub : ((r' + 1 - d : ℕ) : ℤ) = ((r' + 1 : ℕ) : ℤ) - (d : ℤ) := Int.natCast_sub (by linarith)
        simp only [Int.natCast_mul, hsub] at hc; exact hc
      have hgap_nonneg : (0 : ℤ) ≤ ((r' + 1 : ℕ) : ℤ) - ((d + 1 : ℕ) : ℤ) :=
        sub_nonneg.mpr (Int.ofNat_le.mpr (by linarith))
      have hscaled : ((r' + 1 : ℕ) : ℤ) * ((d : ℤ) * (((r' + 1 : ℕ) : ℤ) - ((d + 1 : ℕ) : ℤ))) ≤
          2 * ((r' + 1 : ℕ) : ℤ) * geodeCoreB d (r' + 1) := by
        rw [hfac]
        have hprod := mul_le_mul_of_nonneg_right hmain_int hgap_nonneg
        rw [show ((r' + 1 : ℕ) : ℤ) * ((d : ℤ) * (((r' + 1 : ℕ) : ℤ) - ((d + 1 : ℕ) : ℤ))) =
              (d : ℤ) * ((r' + 1 : ℕ) : ℤ) * (((r' + 1 : ℕ) : ℤ) - ((d + 1 : ℕ) : ℤ)) by ring,
            show (((d - 1 : ℕ) : ℤ) * (((r' + 1 : ℕ) : ℤ) - (d : ℤ)) *
                  (((r' + 1 : ℕ) : ℤ) - ((d + 1 : ℕ) : ℤ))) * (chooseNat (r' + 1) (d - 1) : ℤ) =
              ((d - 1 : ℕ) : ℤ) * (((r' + 1 : ℕ) : ℤ) - (d : ℤ)) * (chooseNat (r' + 1) (d - 1) : ℤ) *
                (((r' + 1 : ℕ) : ℤ) - ((d + 1 : ℕ) : ℤ)) by ring]
        exact hprod
      have hrpos : (0 : ℤ) < ((r' + 1 : ℕ) : ℤ) := by rw [Int.natCast_succ]; linarith [Int.natCast_nonneg r']
      have hcore_ge : (d : ℤ) * (((r' + 1 : ℕ) : ℤ) - ((d + 1 : ℕ) : ℤ)) ≤ 2 * geodeCoreB d (r' + 1) := by
        refine le_of_mul_le_mul_left ?_ hrpos
        rw [show ((r' + 1 : ℕ) : ℤ) * (2 * geodeCoreB d (r' + 1)) = 2 * ((r' + 1 : ℕ) : ℤ) * geodeCoreB d (r' + 1) by ring]
        exact hscaled
      rw [Int.natCast_succ d] at hcore_ge
      rw [htr, show (d : ℤ) * ((d : ℤ) + 1 - ((r' + 1 : ℕ) : ℤ)) =
            -((d : ℤ) * (((r' + 1 : ℕ) : ℤ) - ((d : ℤ) + 1))) by ring]; linarith

/-- **`Saito v10` Sharp Universal Measured-Mean Converse (Finite Population):**
    for odd `d ≥ 3` and every rank list `xs`, `2 * F_d(xs) ≤ d * ((d + 1) * M_0 - M_1)`. -/
theorem geodeMomentEvalZ_measured_mean_converse (d : ℕ) (hd : 3 ≤ d) (hodd : d % 2 = 1) (xs : List ℕ) :
    2 * geodeMomentEvalZ d xs ≤ (d : ℤ) * (((d : ℤ) + 1) * popMomentZ xs 0 - popMomentZ xs 1) := by
  rw [geodeMomentEvalZ_eq_sumList]
  induction xs with
  | nil => simp only [List.map_nil, sumList, popMomentZ, mul_zero, sub_self, le_refl]
  | cons r rs ih =>
    have hc0 : chooseNat r 0 = 1 := by cases r <;> rfl
    have hp0 : popMomentZ (r :: rs) 0 = 1 + popMomentZ rs 0 := by
      change (chooseNat r 0 : ℤ) + popMomentZ rs 0 = 1 + popMomentZ rs 0; rw [hc0, Int.natCast_one]
    have hp1 : popMomentZ (r :: rs) 1 = (r : ℤ) + popMomentZ rs 1 := by
      change (chooseNat r 1 : ℤ) + popMomentZ rs 1 = (r : ℤ) + popMomentZ rs 1; rw [chooseNat_one]
    have hstep : sumList ((r :: rs).map (triangularGeodeZ d)) =
        triangularGeodeZ d r + sumList (rs.map (triangularGeodeZ d)) := rfl
    have hpt := triangularGeodeZ_measured_mean_converse d hd hodd r
    rw [hstep, hp0, hp1,
      show (d : ℤ) * (((d : ℤ) + 1) * (1 + popMomentZ rs 0) - ((r : ℤ) + popMomentZ rs 1)) =
        (d : ℤ) * ((d : ℤ) + 1 - (r : ℤ)) + (d : ℤ) * (((d : ℤ) + 1) * popMomentZ rs 0 - popMomentZ rs 1) by ring,
      mul_add]; linarith

/-- Sharp measured-mean nonpositivity threshold: `M_1 ≥ (d + 1) * M_0` forces `F_d ≤ 0`. -/
theorem geodeMomentEvalZ_nonpos_of_mean_ge_succ (d : ℕ) (hd : 3 ≤ d) (hodd : d % 2 = 1)
    (xs : List ℕ) (hmean : ((d : ℤ) + 1) * popMomentZ xs 0 ≤ popMomentZ xs 1) : geodeMomentEvalZ d xs ≤ 0 := by
  have hconv := geodeMomentEvalZ_measured_mean_converse d hd hodd xs
  have hle0 := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg d) (sub_nonpos.mpr hmean); linarith

/-! ## Section 2 — Pure-`ℕ` Physical Moment Truncation Lemma -/
/-- If every active source in `src` exceeds `z` and `∏ p ∈ src, p ≤ x`, then `(z + 1) ^ src.card ≤ x`. -/
theorem pow_card_le_of_prod_le {src : Finset ℕ} {z x : ℕ}
    (hmin : ∀ p ∈ src, z < p) (hprod : (∏ p ∈ src, p) ≤ x) : (z + 1) ^ src.card ≤ x := by
  calc (z + 1) ^ src.card = ∏ _p ∈ src, (z + 1) := (Finset.prod_const (z + 1)).symm
    _ ≤ ∏ p ∈ src, p := Finset.prod_le_prod fun p hp => Nat.succ_le_of_lt (hmin p hp)
    _ ≤ x := hprod
/-- If `(z + 1) ^ k > U` while every source in `src` exceeds `z` and `∏ p ∈ src, p ≤ x ≤ U`, then `src.card < k`. -/
theorem card_lt_of_pow_gt {src : Finset ℕ} {k z x U : ℕ}
    (hxU : x ≤ U) (hmin : ∀ p ∈ src, z < p) (hprod : (∏ p ∈ src, p) ≤ x)
    (htrunc : U < (z + 1) ^ k) : src.card < k := by
  by_contra! hge
  have hpow := Nat.pow_le_pow_right (Nat.succ_pos z) hge
  have hleU := (pow_card_le_of_prod_le hmin hprod).trans hxU; linarith
/-- **Pure-`ℕ` Physical Moment Truncation Lemma:** `(z + 1) ^ k > U` forces `M_k(S) = 0`. -/
theorem physical_moment_truncation_eq_zero (S : Finset ℕ) (src : ℕ → Finset ℕ) (k z U : ℕ)
    (hbound : ∀ x ∈ S, x ≤ U) (hmin : ∀ x ∈ S, ∀ p ∈ src x, z < p)
    (hprod : ∀ x ∈ S, (∏ p ∈ src x, p) ≤ x) (htrunc : U < (z + 1) ^ k) :
    (∑ x ∈ S, (src x).card.choose k) = 0 :=
  Finset.sum_eq_zero fun x hx =>
    Nat.choose_eq_zero_of_lt (card_lt_of_pow_gt (hbound x hx) (hmin x hx) (hprod x hx) htrunc)

/-- The product of all distinct proper square-onset prime sources of `x ≥ 1` is at most `x`. -/
theorem prod_actualProperSources_le {x : ℕ} (hx : 1 ≤ x) : (∏ p ∈ actualProperSources x, p) ≤ x := by
  calc ∏ p ∈ actualProperSources x, p
      ≤ ∏ p ∈ primeDivisorSupport x, p :=
        Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) fun p hp _ =>
          Nat.succ_le_of_lt ((mem_primeDivisorSupport_iff hx).mp hp).1.pos
    _ ≤ ∏ p ∈ primeDivisorSupport x, p ^ eDepthExec x p := by
        refine Finset.prod_le_prod fun p hp => ?_
        obtain ⟨pr, dvd⟩ := (mem_primeDivisorSupport_iff hx).mp hp
        have hpos : 1 ≤ eDepthExec x p := Nat.pos_of_ne_zero fun hz =>
          (eDepthExec_spec hx pr.two_le).2 (by simpa only [hz, zero_add, pow_one] using dvd)
        simpa only [pow_one] using Nat.pow_le_pow_right pr.pos hpos
    _ = x := prod_primePower_eq_self hx

/-- Direct instantiation of physical moment truncation on `actualProperSources` (`27-M2a`). -/
theorem actualProperSources_moment_truncation_eq_zero (S : Finset ℕ) (k z U : ℕ)
    (hcarrier : ∀ x ∈ S, 1 ≤ x ∧ x ≤ U ∧ headClearPred z x) (htrunc : U < (z + 1) ^ k) :
    (∑ x ∈ S, (actualProperSources x).card.choose k) = 0 := by
  refine physical_moment_truncation_eq_zero S actualProperSources k z U
    (fun x hx => (hcarrier x hx).2.1) ?_ (fun x hx => prod_actualProperSources_le (hcarrier x hx).1) htrunc
  intro x hx p hp; obtain ⟨pr, _, dvd⟩ := (mem_actualProperSources_iff (hcarrier x hx).1).mp hp
  by_contra! hle; exact (hcarrier x hx).2.2 p pr hle dvd

/-- Next-prime all-depth proper-source rank cap: `B < u ^ (d + 1)` forces `r(x) ≤ d`. -/
theorem all_depth_actual_rank_cap {x B z u d : ℕ} (hx : 1 ≤ x) (hB : x ≤ B) (zu : z < u)
    (next : ∀ p : ℕ, p.Prime → z < p → p < u → False) (clear : headClearPred z x) (window : B < u ^ (d + 1)) :
    (actualProperSources x).card ≤ d := by
  have nextClear := fourth_root_next_prime_clear clear zu next
  have hstep : u - 1 + 1 = u := Nat.sub_add_cancel (lt_of_le_of_lt (Nat.zero_le z) zu)
  refine Nat.le_of_lt_succ (card_lt_of_pow_gt hB ?_ (prod_actualProperSources_le hx) (by rwa [hstep]))
  intro p hp; obtain ⟨pr, _, dvd⟩ := (mem_actualProperSources_iff hx).mp hp
  by_contra! hle; exact nextClear p pr hle dvd

/-! ## Section 3 — Multi-Face Geode Gem-Cutters & `106,913` Rank-2 Witness -/

/-- Rank-`k` intersection moment and exact rank-`m` face count on a finite carrier `C`. -/
def geodeMoment {α : Type*} (C : Finset α) (rank : α → ℕ) (k : ℕ) : ℤ := ∑ x ∈ C, ((rank x).choose k : ℤ)
def geodeFaceCount {α : Type*} (C : Finset α) (rank : α → ℕ) (m : ℕ) : ℤ :=
  ∑ x ∈ C, if rank x = m then (1 : ℤ) else 0

private theorem alternating_choose_face (r m : ℕ) :
    (∑ k ∈ Finset.range (r + 1), ((-1 : ℤ) ^ k) * (r.choose k : ℤ) * (k.choose m : ℤ)) =
      if r = m then (-1 : ℤ) ^ m else 0 := by
  by_cases hmr : m ≤ r
  · have head : (∑ k ∈ Finset.range m, ((-1 : ℤ) ^ k) * (r.choose k : ℤ) * (k.choose m : ℤ)) = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk), Nat.cast_zero, mul_zero]
    have hend : r - m + 1 + m = r + 1 := by have := Nat.sub_add_cancel hmr; linarith
    have split := Finset.sum_range_add_sum_Ico
      (fun k => ((-1 : ℤ) ^ k) * (r.choose k : ℤ) * (k.choose m : ℤ)) (Nat.le_succ_of_le hmr)
    rw [← split, head, zero_add]
    have shift := Finset.sum_Ico_add'
      (fun k => ((-1 : ℤ) ^ k) * (r.choose k : ℤ) * (k.choose m : ℤ)) 0 (r - m + 1) m
    rw [Nat.Ico_zero_eq_range, zero_add, hend] at shift; rw [← shift]
    have point (j : ℕ) :
        ((-1 : ℤ) ^ (j + m)) * (r.choose (j + m) : ℤ) * ((j + m).choose m : ℤ) =
          (-1 : ℤ) ^ m * (r.choose m : ℤ) * (((-1 : ℤ) ^ j) * ((r - m).choose j : ℤ)) := by
      have hchoose := Nat.choose_mul (n := r) (k := j + m) (s := m) (Nat.le_add_left m j)
      rw [Nat.add_sub_cancel] at hchoose
      have casted : (r.choose (j + m) : ℤ) * ((j + m).choose m : ℤ) =
          (r.choose m : ℤ) * ((r - m).choose j : ℤ) := by exact_mod_cast hchoose
      rw [mul_assoc, casted, pow_add]; ring
    rw [Finset.sum_congr rfl fun j _ => point j, ← Finset.mul_sum, Int.alternating_sum_range_choose]
    by_cases hrm : r = m
    · subst r; rw [Nat.sub_self, Nat.choose_self, Nat.cast_one, ite_eq_left rfl, ite_eq_left rfl, mul_one, mul_one]
    · have hd : r - m ≠ 0 := fun hz => hrm (Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp hz) hmr)
      rw [ite_eq_right hd, mul_zero, ite_eq_right hrm]
  · have hlt : r < m := Nat.lt_of_not_ge hmr
    have hz : (∑ k ∈ Finset.range (r + 1), ((-1 : ℤ) ^ k) * (r.choose k : ℤ) * (k.choose m : ℤ)) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hlt),
          Nat.cast_zero, mul_zero]
    rw [hz, ite_eq_right (Nat.ne_of_lt hlt)]

private theorem truncated_rank_sum {d r : ℕ} (hdr : r ≤ d) (f : ℕ → ℤ) (zero : ∀ k, r < k → f k = 0) :
    (∑ k ∈ Finset.range (d + 1), f k) = ∑ k ∈ Finset.range (r + 1), f k := by
  have hsplit := Finset.sum_range_add_sum_Ico f (Nat.succ_le_succ hdr)
  have htail : (∑ k ∈ Finset.Ico (r + 1) (d + 1), f k) = 0 :=
    Finset.sum_eq_zero fun k hk => zero k (lt_of_lt_of_le (Nat.lt_succ_self r) (Finset.mem_Ico.mp hk).1)
  rw [htail, add_zero] at hsplit; exact hsplit.symm

/-- Universal all-depth finite face cutter row in `ℤ` (top moment coefficient vanishes identically). -/
theorem all_depth_geode_face_row (d m r : ℕ) (hdr : r ≤ d) (_hmd : m < d) :
    (d.choose m : ℤ) * (if r = 0 then 1 else 0) =
      (∑ k ∈ Finset.range d, ((-1 : ℤ) ^ k) * ((d.choose m : ℤ) - (k.choose m : ℤ)) * (r.choose k : ℤ)) +
      (-1 : ℤ) ^ m * (if r = m then 1 else 0) := by
  let c : ℤ := d.choose m
  let f : ℕ → ℤ := fun k => ((-1 : ℤ) ^ k) * (c - (k.choose m : ℤ)) * (r.choose k : ℤ)
  have hlast : f d = 0 := by dsimp [f, c]; rw [sub_self, mul_zero, zero_mul]
  have hfull : (∑ k ∈ Finset.range d, f k) = ∑ k ∈ Finset.range (d + 1), f k := by
    rw [Finset.sum_range_succ, hlast, add_zero]
  have hfactor : (∑ k ∈ Finset.range (d + 1), f k) =
      c * (∑ k ∈ Finset.range (d + 1), ((-1 : ℤ) ^ k) * (r.choose k : ℤ)) -
      (∑ k ∈ Finset.range (d + 1), ((-1 : ℤ) ^ k) * (r.choose k : ℤ) * (k.choose m : ℤ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by dsimp [f]; ring
  have h0 : (∑ k ∈ Finset.range (d + 1), ((-1 : ℤ) ^ k) * (r.choose k : ℤ)) = if r = 0 then 1 else 0 := by
    rw [truncated_rank_sum hdr (fun k => ((-1 : ℤ) ^ k) * (r.choose k : ℤ))
      (fun k hk => by rw [Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, mul_zero])]
    exact Int.alternating_sum_range_choose
  have hm : (∑ k ∈ Finset.range (d + 1), ((-1 : ℤ) ^ k) * (r.choose k : ℤ) * (k.choose m : ℤ)) =
      if r = m then (-1 : ℤ) ^ m else 0 := by
    rw [truncated_rank_sum hdr (fun k => ((-1 : ℤ) ^ k) * (r.choose k : ℤ) * (k.choose m : ℤ))
      (fun k hk => by rw [Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, mul_zero, zero_mul])]
    exact alternating_choose_face r m
  change c * (if r = 0 then 1 else 0) = (∑ k ∈ Finset.range d, f k) + (-1 : ℤ) ^ m * (if r = m then 1 else 0)
  rw [hfull, hfactor, h0, hm]
  by_cases hrm : r = m
  · rw [ite_eq_left hrm, ite_eq_left hrm]; ring
  · rw [ite_eq_right hrm, ite_eq_right hrm]; ring

/-- Universal all-depth multi-face Geode gem-cutter on any finite carrier with `rank x ≤ d`. -/
theorem all_depth_geode_gem_cutter {α : Type*} (C : Finset α) (rank : α → ℕ) (d m : ℕ)
    (_hd : 2 ≤ d) (hm : m < d) (cap : ∀ x ∈ C, rank x ≤ d) :
    (d.choose m : ℤ) * geodeFaceCount C rank 0 =
      (∑ k ∈ Finset.range d, ((-1 : ℤ) ^ k) * ((d.choose m : ℤ) - (k.choose m : ℤ)) * geodeMoment C rank k) +
      (-1 : ℤ) ^ m * geodeFaceCount C rank m := by
  unfold geodeFaceCount geodeMoment; rw [Finset.mul_sum]
  rw [Finset.sum_congr (s₁ := C) rfl fun x hx => all_depth_geode_face_row d m (rank x) (cap x hx) hm,
    Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
  · rw [Finset.mul_sum]

/-- Exact all-depth multi-face Geode gem-cutter on `actualProperSources` below `u ^ (d + 1)`. -/
theorem all_depth_actual_geode_gem_cutter (C : Finset ℕ) (B z u d m : ℕ)
    (hd : 2 ≤ d) (hm : m < d) (window : B < u ^ (d + 1)) (zu : z < u)
    (next : ∀ p : ℕ, p.Prime → z < p → p < u → False) (carrier : ∀ x ∈ C, 2 ≤ x ∧ x ≤ B ∧ headClearPred z x) :
    (d.choose m : ℤ) * geodeFaceCount C (fun x => (actualProperSources x).card) 0 =
      (∑ k ∈ Finset.range d, ((-1 : ℤ) ^ k) * ((d.choose m : ℤ) - (k.choose m : ℤ)) *
        geodeMoment C (fun x => (actualProperSources x).card) k) +
      (-1 : ℤ) ^ m * geodeFaceCount C (fun x => (actualProperSources x).card) m :=
  all_depth_geode_gem_cutter C (fun x => (actualProperSources x).card) d m hd hm fun x hx =>
    all_depth_actual_rank_cap (by linarith [(carrier x hx).1]) (carrier x hx).2.1 zu next (carrier x hx).2.2 window

private theorem triangularGeodeZ_three_eq (r : ℕ) :
    triangularGeodeZ 3 r =
      6 * ((r.choose 0 : ℤ) - (r.choose 1 : ℤ)) + 5 * (r.choose 2 : ℤ) - 3 * (r.choose 3 : ℤ) := by
  change (6 : ℤ) * (0 + 1 * (chooseNat r 0 : ℤ) + (-1) * (chooseNat r 1 : ℤ)) +
      5 * (chooseNat r 2 : ℤ) + (-3) * (chooseNat r 3 : ℤ) = _
  rw [chooseNat_eq_choose r 0, chooseNat_eq_choose r 1, chooseNat_eq_choose r 2, chooseNat_eq_choose r 3]; ring

/-- **Rank-Cap-Free Cubic Multi-Face Geode (`∀ C : Finset α`, arbitrary `rank : α → ℕ`):**
    `6 * (M_0 - M_1) + 5 * M_2 - 3 * M_3 ≤ 6 * K` in `ℤ` with zero rank cap. -/
theorem cubic_geode_finset_lower {α : Type*} (C : Finset α) (rank : α → ℕ) :
    6 * (geodeMoment C rank 0 - geodeMoment C rank 1) + 5 * geodeMoment C rank 2 - 3 * geodeMoment C rank 3 ≤
      6 * geodeFaceCount C rank 0 := by
  have hpt : ∀ x ∈ C,
      6 * (((rank x).choose 0 : ℤ) - ((rank x).choose 1 : ℤ)) + 5 * ((rank x).choose 2 : ℤ) -
        3 * ((rank x).choose 3 : ℤ) ≤ 6 * (if rank x = 0 then (1 : ℤ) else 0) := by
    intro x _; rw [← triangularGeodeZ_three_eq (rank x)]
    have hle := triangularGeodeZ_odd_le_indicator 3 (by norm_num) rfl (rank x)
    have htri3 : (triNum 3 : ℤ) = 6 := rfl; rw [htri3] at hle
    by_cases hz : rank x = 0
    · rw [ite_eq_left hz] at hle ⊢; linarith
    · rw [ite_eq_right hz] at hle ⊢; linarith
  have hsum := Finset.sum_le_sum hpt; unfold geodeMoment geodeFaceCount
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum; exact hsum

/-- Specialization of the rank-cap-free cubic Geode to `actualProperSources` (`K = (C.filter Nat.Prime).card`). -/
theorem cubic_geode_actual_finset_lower (C : Finset ℕ) (hC : ∀ x ∈ C, 2 ≤ x) :
    6 * (geodeMoment C (fun x => (actualProperSources x).card) 0 -
          geodeMoment C (fun x => (actualProperSources x).card) 1) +
      5 * geodeMoment C (fun x => (actualProperSources x).card) 2 -
      3 * geodeMoment C (fun x => (actualProperSources x).card) 3 ≤ 6 * ((C.filter Nat.Prime).card : ℤ) := by
  have hK : geodeFaceCount C (fun x => (actualProperSources x).card) 0 = ((C.filter Nat.Prime).card : ℤ) := by
    unfold geodeFaceCount
    calc (∑ x ∈ C, if (actualProperSources x).card = 0 then (1 : ℤ) else 0)
        = ∑ x ∈ C, if Nat.Prime x then (1 : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hiff : (actualProperSources x).card = 0 ↔ Nat.Prime x := by
            rw [Finset.card_eq_zero, actualProperSources_empty_iff_prime (hC x hx)]
          by_cases hp : Nat.Prime x
          · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
          · rw [ite_eq_right (fun h => hp (hiff.mp h)), ite_eq_right hp]
      _ = ((C.filter Nat.Prime).card : ℤ) := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← hK]; exact cubic_geode_finset_lower C (fun x => (actualProperSources x).card)

/-- Constructive prime factorization and square-onset bounds for `106,913 = 17 * 19 * 331`. -/
theorem witness_106913_primes :
    106913 = 17 * 19 * 331 ∧ Nat.Prime 17 ∧ Nat.Prime 19 ∧ Nat.Prime 331 ∧
      17 * 17 ≤ 106913 ∧ 19 * 19 ≤ 106913 ∧ 106913 < 331 * 331 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Constructive proper-source set of the squarefree triprime `106,913 = 17 * 19 * 331`: `{17, 19}`. -/
theorem actualProperSources_106913_eq : actualProperSources 106913 = {17, 19} := by
  obtain ⟨hfac, h17, h19, h331, h17sq, h19sq, h331gt⟩ := witness_106913_primes
  ext p; rw [mem_actualProperSources_iff (by norm_num : (1 : ℕ) ≤ 106913), Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hsq, hdvd⟩; rw [hfac] at hdvd
    rcases (Nat.Prime.dvd_mul hp).mp hdvd with h12 | h3
    · rcases (Nat.Prime.dvd_mul hp).mp h12 with hp17 | hp19
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp h17).mp hp17)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp h19).mp hp19)
    · have hp331 : p = 331 := (Nat.prime_dvd_prime_iff_eq hp h331).mp h3; rw [hp331] at hsq; linarith
  · rintro (rfl | rfl)
    · exact ⟨h17, h17sq, ⟨19 * 331, by norm_num⟩⟩
    · exact ⟨h19, h19sq, ⟨17 * 331, by norm_num⟩⟩

/-- Exact proper-source rank `2` of the squarefree triprime `106,913 = 17 * 19 * 331`. -/
theorem actualProperSources_106913_card : (actualProperSources 106913).card = 2 := by
  rw [actualProperSources_106913_eq]; exact Finset.card_pair (by norm_num : (17 : ℕ) ≠ 19)

/-! ## Section 4 — `28-M2a3` Summary Bundle -/

/-- Summary bundle for `28-M2a3`: `Saito v10` measured-mean converse, pure-`ℕ` moment truncation,
    all-depth & rank-cap-free multi-face Geodes, and the `106,913 = 17 * 19 * 331` rank-2 witness. -/
def MultiFaceConverseAndTruncationBundle : Prop :=
  (∀ d : ℕ, 3 ≤ d → d % 2 = 1 → ∀ r : ℕ, 2 * triangularGeodeZ d r ≤ (d : ℤ) * ((d : ℤ) + 1 - (r : ℤ))) ∧
  (∀ d : ℕ, 2 ≤ d → 2 * triangularGeodeZ d 0 = (d : ℤ) * ((d : ℤ) + 1 - (0 : ℤ)) ∧
    2 * triangularGeodeZ d (d + 1) = (d : ℤ) * ((d : ℤ) + 1 - ((d + 1 : ℕ) : ℤ))) ∧
  (∀ d : ℕ, 3 ≤ d → d % 2 = 1 → ∀ xs : List ℕ,
    2 * geodeMomentEvalZ d xs ≤ (d : ℤ) * (((d : ℤ) + 1) * popMomentZ xs 0 - popMomentZ xs 1)) ∧
  (∀ (S : Finset ℕ) (k z U : ℕ), (∀ x ∈ S, 1 ≤ x ∧ x ≤ U ∧ headClearPred z x) → U < (z + 1) ^ k →
    (∑ x ∈ S, (actualProperSources x).card.choose k) = 0) ∧
  (∀ (C : Finset ℕ) (rank : ℕ → ℕ),
    6 * (geodeMoment C rank 0 - geodeMoment C rank 1) + 5 * geodeMoment C rank 2 - 3 * geodeMoment C rank 3 ≤
      6 * geodeFaceCount C rank 0) ∧
  (∀ (C : Finset ℕ), (∀ x ∈ C, 2 ≤ x) →
    6 * (geodeMoment C (fun x => (actualProperSources x).card) 0 -
          geodeMoment C (fun x => (actualProperSources x).card) 1) +
      5 * geodeMoment C (fun x => (actualProperSources x).card) 2 -
      3 * geodeMoment C (fun x => (actualProperSources x).card) 3 ≤ 6 * ((C.filter Nat.Prime).card : ℤ)) ∧
  (∀ (C : Finset ℕ) (B z u d m : ℕ), 2 ≤ d → m < d → B < u ^ (d + 1) → z < u →
    (∀ p : ℕ, p.Prime → z < p → p < u → False) → (∀ x ∈ C, 2 ≤ x ∧ x ≤ B ∧ headClearPred z x) →
    (d.choose m : ℤ) * geodeFaceCount C (fun x => (actualProperSources x).card) 0 =
      (∑ k ∈ Finset.range d, ((-1 : ℤ) ^ k) * ((d.choose m : ℤ) - (k.choose m : ℤ)) *
        geodeMoment C (fun x => (actualProperSources x).card) k) +
      (-1 : ℤ) ^ m * geodeFaceCount C (fun x => (actualProperSources x).card) m) ∧
  (106913 = 17 * 19 * 331 ∧ Nat.Prime 17 ∧ Nat.Prime 19 ∧ Nat.Prime 331 ∧
    17 * 17 ≤ 106913 ∧ 19 * 19 ≤ 106913 ∧ 106913 < 331 * 331 ∧
    actualProperSources 106913 = {17, 19} ∧ (actualProperSources 106913).card = 2)

theorem multiFace_converse_and_truncation_bundle : MultiFaceConverseAndTruncationBundle := by
  rcases witness_106913_primes with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨triangularGeodeZ_measured_mean_converse,
    fun d hd => ⟨triangularGeodeZ_measured_mean_eq_zero d hd, triangularGeodeZ_measured_mean_eq_succ d hd⟩,
    geodeMomentEvalZ_measured_mean_converse, actualProperSources_moment_truncation_eq_zero,
    fun C rank => cubic_geode_finset_lower C rank, cubic_geode_actual_finset_lower,
    all_depth_actual_geode_gem_cutter,
    ⟨h1, h2, h3, h4, h5, h6, h7, actualProperSources_106913_eq, actualProperSources_106913_card⟩⟩
end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.MultiFaceGeodeConverseAndMomentTruncationBridge
