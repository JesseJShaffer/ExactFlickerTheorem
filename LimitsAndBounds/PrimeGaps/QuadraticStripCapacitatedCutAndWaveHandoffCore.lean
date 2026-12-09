module

public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
public import FlickerWaveform.EuclideanAnchorBridge
public import LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
public import LimitsAndBounds.PrimeGaps.Sharp4WMaximalSquareInvariantMarkedOwnerAndLinearGramBridge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
set_option autoImplicit false
namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
@[expose] public section
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open FlickerWaveform.EuclideanAnchorBridge (nativePrimeAt)
open FlickerWaveform.NumberLine_ObstructionDensity_Bisection (stagePrimeList stageMaxPrime)
open Topologies.CoordinateGridTopology (waveGridFinset)
open Topologies.ModularTopologies (unitResidueFinset)
open LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves (waveIndex0)
/-! # Module `#172` — `LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore`
Canonical Stage-6 pure-discrete (`ℕ`/`ℤ`) core (`PF37-01`..`PF37-03`, `PG-PF-01`, `R2-PF06`):
1. Signed 2D quadratic strip & unique-odd short-cell quotient (`PF37-R1-SIGNED`);
2. Capacitated physical-edge fiber cut, positive Euler balance & bipartite 2-core bound (`PF37-01`, `PF37-02`, `R2-PF06`);
3. Simultaneous Pven frame-intersection, disjoint-subset survivor rank & wave-to-Legendre receiver;
4. 5UP Prime-Gap Rounds 1–3 core (`pnPlusOne`, staggered/coset ceilings, post-cubic packing, handoff, Oppermann). -/
-- Section 1: Constructive Prime Bridge (0 contradiction / 0 nonconstructive choice) & 2D Quadratic Strip
private theorem odd_succ_le {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) (hab : a < b) : a + 2 ≤ b :=
  (Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hab)).elim
    (fun heq => by have hm := congrArg (· % 2) (Nat.add_one a ▸ heq); rw [Nat.add_mod, ha, hb] at hm; exact absurd hm (by norm_num))
    Nat.succ_le_of_lt
private theorem getLastD_append_eq : ∀ (xs : List ℕ) (a d : ℕ), (xs ++ [a]).getLastD d = a
  | [], _, _ => rfl | [_], _, _ => rfl | _ :: y :: ys, a, d => getLastD_append_eq (y :: ys) a d
private theorem genPrimeAt_ge_three : ∀ k : ℕ, 3 ≤ genPrimeAt (k + 1)
  | 0 => le_rfl | m + 1 => Nat.le_trans (genPrimeAt_ge_three m) (Nat.le_of_lt (genPrimeAt_step_lt _))
private theorem stagePrimeList_eq_gen : ∀ n : ℕ,
    stagePrimeList (n + 1) ≠ [] ∧ (stagePrimeList (n + 1)).prod = genPrimorial n ∧ nativePrimeAt n = genPrimeAt n
  | 0 => ⟨by simp [stagePrimeList], rfl, rfl⟩ | 1 => ⟨by simp [stagePrimeList], rfl, rfl⟩
  | k + 2 => by
    obtain ⟨_, hprod, _⟩ := stagePrimeList_eq_gen (k + 1)
    set prev := stagePrimeList (k + 2); set W := prev.prod; set U := (unitResidueFinset W).erase 1; have hW_eq : W = genPrimorial (k + 1) := hprod
    have hW_gt2 : 2 < genPrimorial (k + 1) := lt_of_lt_of_le (Nat.lt_succ_self 2) (le_trans (genPrimeAt_ge_three k) (genPrimeAt_and_genPrimorial_spec (k + 1)).2.2.1)
    set q := genPrimeAt (k + 2); have hq_pr : Nat.Prime q := genPrimeAt_prime (k + 2)
    have hW_pos : 1 ≤ W := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 1)) (hW_eq ▸ genPrimorial_two_le (k + 1))
    have hq_lt_W : q < W := Nat.lt_of_le_of_lt (hW_eq ▸ genPrimeAt_le_pred_of_gt_two hW_gt2) (Nat.sub_lt hW_pos (Nat.succ_pos 0))
    have hq_ndvd : ¬ (q ∣ W) := fun hd => Nat.not_lt_of_ge (((genPrimeAt_and_genPrimorial_spec (k + 1)).2.2.2.1 q hq_pr).mp (hW_eq ▸ hd)) (genPrimeAt_step_lt (k + 1))
    have hq_mem : q ∈ U := Finset.mem_erase.mpr ⟨Nat.ne_of_gt hq_pr.one_lt, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt_W, constructive_coprime_of_prime_not_dvd hq_pr hq_ndvd⟩⟩
    have hneU : U.Nonempty := ⟨q, hq_mem⟩
    have hmin_eq : U.min' hneU = q := by
      apply le_antisymm (Finset.min'_le U q hq_mem)
      set m := U.min' hneU; obtain ⟨hm_ne1, hm_unit⟩ := Finset.mem_erase.mp (Finset.min'_mem U hneU); obtain ⟨_, hm_cop⟩ := Finset.mem_filter.mp hm_unit
      have hm2 : 2 ≤ m := by
        cases hm_eq : m with
        | zero => have hcop0 : Nat.Coprime 0 W := hm_eq ▸ hm_cop; have hW1 : W = 1 := Nat.gcd_zero_left W ▸ hcop0.gcd_eq_one; rw [← hW_eq, hW1] at hW_gt2; exact absurd hW_gt2 (by norm_num)
        | succ m' => cases m' with | zero => exact absurd hm_eq hm_ne1 | succ m'' => exact Nat.le_add_left 2 m''
      obtain ⟨_, hd_le, hd_dvd, hd_pr, _⟩ := minDiv_spec hm2
      have hd_ndvd_W : ¬ (minDiv m ∣ W) := fun hdW => hd_pr.not_dvd_one (hm_cop.gcd_eq_one ▸ Nat.dvd_gcd hd_dvd hdW)
      have h_gt_prev : genPrimeAt (k + 1) < minDiv m := (Nat.lt_or_ge (genPrimeAt (k + 1)) (minDiv m)).elim id fun hle =>
        absurd (hW_eq ▸ ((genPrimeAt_and_genPrimorial_spec (k + 1)).2.2.2.1 (minDiv m) hd_pr).mpr hle) hd_ndvd_W
      exact (Nat.lt_or_ge m q).elim (fun hmq => absurd hd_pr ((genPrimeAt_and_genPrimorial_spec (k + 1)).2.2.2.2.2 (minDiv m) h_gt_prev (Nat.lt_of_le_of_lt hd_le hmq))) id
    have hlist : stagePrimeList (k + 3) = prev ++ [q] := by show prev ++ [if h : U.Nonempty then U.min' h else W + 1] = prev ++ [q]; rw [dite_eq_left hneU, hmin_eq]
    have hnat : nativePrimeAt (k + 2) = q := by change stageMaxPrime (k + 3) = q; unfold stageMaxPrime; rw [hlist, getLastD_append_eq]
    refine ⟨by rw [hlist]; simp, ?_, hnat⟩
    change (stagePrimeList (k + 3)).prod = genPrimeAt (k + 2) * genPrimorial (k + 1); rw [hlist, List.prod_append, List.prod_singleton]; exact hprod ▸ mul_comm _ _
theorem genPrimeAt_eq_nativePrimeAt (n : ℕ) : genPrimeAt n = nativePrimeAt n := (stagePrimeList_eq_gen n).2.2.symm
theorem nativePrimeAt_is_prime (n : ℕ) : Nat.Prime (nativePrimeAt n) := genPrimeAt_eq_nativePrimeAt n ▸ genPrimeAt_prime n
theorem nativePrimeAt_is_strictMono : StrictMono nativePrimeAt := fun _ _ hij => genPrimeAt_eq_nativePrimeAt _ ▸ genPrimeAt_eq_nativePrimeAt _ ▸ genPrimeAt_strictMono hij
theorem genPrimeAt_surj_prime {p : ℕ} (hp : Nat.Prime p) : ∃ n : ℕ, genPrimeAt n = p := by
  have hge : ∀ k : ℕ, k + 2 ≤ genPrimeAt k := fun k => by induction k with | zero => exact le_rfl | succ m ih => exact Nat.le_trans (Nat.succ_le_succ ih) (genPrimeAt_step_lt m)
  have hstep : ∀ k : ℕ, (∃ j ≤ k, genPrimeAt j = p) ∨ genPrimeAt k < p := fun k => by
    induction k with | zero => exact (Nat.eq_or_lt_of_le hp.two_le).elim (fun h2 => Or.inl ⟨0, le_rfl, h2⟩) Or.inr | succ m ih =>
      rcases ih with ⟨j, hj, rfl⟩ | hlt; exact Or.inl ⟨j, Nat.le_trans hj (Nat.le_succ m), rfl⟩
      exact (Nat.lt_or_ge p (genPrimeAt (m + 1))).elim (fun hlt2 => absurd hp ((genPrimeAt_and_genPrimorial_spec m).2.2.2.2.2 p hlt hlt2))
        (fun hle => (Nat.eq_or_lt_of_le hle).elim (fun heq => Or.inl ⟨m + 1, le_rfl, heq⟩) Or.inr)
  exact (hstep p).elim (fun ⟨j, _, hj⟩ => ⟨j, hj⟩) fun hlt => absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right p 2) (hge p)) hlt) (Nat.lt_irrefl p)
/-- **Exact mathematical identity:** Signed 2D quadratic-strip identity (`PF37-R1-SIGNED`, `0 Classical.choice`). -/
theorem quadratic_strip (b c q u : ℤ) : (b * q + c * u) ^ 2 = 4 * b * c * (q * u) + (b * q - c * u) ^ 2 := by ring
/-- **Exact mathematical identity:** Division-free signed 2D quadratic-strip clipping equivalence (`0 Classical.choice`). -/
theorem quadratic_strip_clip {b c q u L U : ℤ} (hbc : 0 < b * c) :
    (L ≤ q * u ∧ q * u ≤ U) ↔
      ((b * q + c * u) ^ 2 - 4 * b * c * U ≤ (b * q - c * u) ^ 2 ∧ (b * q - c * u) ^ 2 ≤ (b * q + c * u) ^ 2 - 4 * b * c * L) := by
  have hid := quadratic_strip b c q u; constructor
  · rintro ⟨hL, hU⟩; exact ⟨by linarith [mul_le_mul_of_nonneg_left hU (le_of_lt hbc)], by linarith [mul_le_mul_of_nonneg_left hL (le_of_lt hbc)]⟩
  · rintro ⟨hU, hL⟩; exact ⟨le_of_mul_le_mul_left (a := 4 * b * c) (by linarith) (by linarith), le_of_mul_le_mul_left (a := 4 * b * c) (by linarith) (by linarith)⟩
/-- **Exact mathematical identity:** Uniqueness of odd multiple quotient `u` in width-`< 2 * q` cell (`0 Classical.choice`). -/
theorem unique_odd_short_cell_quotient {q L U u₁ u₂ : ℕ} (_hq : 0 < q) (hLU : L ≤ U) (hshort : U - L < 2 * q)
    (hu1 : u₁ % 2 = 1) (hu2 : u₂ % 2 = 1) (h1 : L ≤ q * u₁ ∧ q * u₁ ≤ U) (h2 : L ≤ q * u₂ ∧ q * u₂ ≤ U) : u₁ = u₂ := by
  have haux : ∀ a b : ℕ, a % 2 = 1 → b % 2 = 1 → a < b → L ≤ q * a → q * b ≤ U → False := fun a b ha hb hab haL hbU => by
    have hmul : q * a + 2 * q ≤ q * b := (show q * (a + 2) = q * a + 2 * q by ring) ▸ Nat.mul_le_mul_left q (odd_succ_le ha hb hab)
    have := Nat.add_sub_cancel' hLU; exact Nat.not_lt_of_ge (by linarith : 2 * q ≤ U - L) hshort
  exact (lt_trichotomy u₁ u₂).elim (fun h => False.elim (haux u₁ u₂ hu1 hu2 h h1.1 h2.2)) (fun h => h.elim id fun h => False.elim (haux u₂ u₁ hu2 hu1 h h2.1 h1.2))

-- Section 2: Capacitated Physical-Edge Fiber Cut & Bipartite 2-Core Euler Balance
/-- **Exact mathematical identity:** Capacitated physical-edge residue cut upper bound (`PF37-02`). -/
theorem physical_residue_cut_card_bound (S C L R : Finset ℕ) (p q : ℕ) (cp cq : ℕ → ℕ) (hCS : C ⊆ S)
    (hcp : ∀ r ∈ S.image (· % p), (C.filter (fun x => x % p = r)).card ≤ cp r) (hcq : ∀ r ∈ R, (C.filter (fun x => x % q = r)).card ≤ cq r) :
    let a := ∑ r ∈ (S.image (· % p)).filter (fun r => r ∉ L), min (cp r) ((S.filter (fun x => x % p = r)).card)
    let b := ∑ r ∈ R, min (cq r) ((S.filter (fun x => x % q = r)).card)
    C.card ≤ a + b + (S.filter (fun x => x % p ∈ L ∧ x % q ∉ R)).card := by
  dsimp only; set C₁ := C.filter (fun x => x % p ∉ L); set C₂ := C.filter (fun x => x % p ∈ L ∧ x % q ∈ R); set C₃ := C.filter (fun x => x % p ∈ L ∧ x % q ∉ R)
  have hcov : C ⊆ C₁ ∪ (C₂ ∪ C₃) := fun x hx => by
    simp only [C₁, C₂, C₃, Finset.mem_union, Finset.mem_filter]
    by_cases hpL : x % p ∈ L
    · by_cases hqR : x % q ∈ R
      · exact Or.inr (Or.inl ⟨hx, hpL, hqR⟩)
      · exact Or.inr (Or.inr ⟨hx, hpL, hqR⟩)
    · exact Or.inl ⟨hx, hpL⟩
  have hC₁ : C₁.card ≤ ∑ r ∈ (S.image (· % p)).filter (fun r => r ∉ L), min (cp r) ((S.filter (fun x => x % p = r)).card) := by
    rw [Finset.card_eq_sum_card_fiberwise (s := C₁) (t := (S.image (· % p)).filter (fun r => r ∉ L)) (f := fun x : ℕ => x % p)
      fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (hCS (Finset.mem_filter.mp hx).1), (Finset.mem_filter.mp hx).2⟩]
    refine Finset.sum_le_sum fun r hr => le_min (le_trans (Finset.card_le_card fun x hx => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩) (hcp r (Finset.mem_filter.mp hr).1))
      (Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨hCS (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩)
  have hC₂ : C₂.card ≤ ∑ r ∈ R, min (cq r) ((S.filter (fun x => x % q = r)).card) := by
    rw [Finset.card_eq_sum_card_fiberwise (s := C₂) (t := R) (f := fun x : ℕ => x % q) fun x hx => (Finset.mem_filter.mp hx).2.2]
    refine Finset.sum_le_sum fun r hr => le_min (le_trans (Finset.card_le_card fun x hx => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩) (hcq r hr))
      (Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨hCS (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩)
  have hC₃ : C₃.card ≤ (S.filter (fun x => x % p ∈ L ∧ x % q ∉ R)).card :=
    Finset.card_le_card fun x hx => let ⟨hxC, hp, hq⟩ := Finset.mem_filter.mp hx; Finset.mem_filter.mpr ⟨hCS hxC, hp, hq⟩
  exact le_trans (Finset.card_le_card hcov) (le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add_left (Finset.card_union_le _ _) _) (by linarith)))
/-- **Exact mathematical identity:** Fixed-modulus cycle-rank floor (requires nonempty support and nonzero residues on both rails). -/
theorem fixed_fiber_cycle_rank_floor (S : Finset ℕ) (p q κ β₁ : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (_hS : S.Nonempty) (hκ : 1 ≤ κ)
    (hnz : ∀ x ∈ S, x % p ≠ 0 ∧ x % q ≠ 0) (hbal : S.card + κ = (S.image (· % p)).card + (S.image (· % q)).card + β₁) :
    S.card + 1 ≤ (p - 1) + (q - 1) + β₁ ∧ (p = 23 → q = 29 → S.card ≤ 49 + β₁) := by
  have hvp : (S.image (· % p)).card ≤ p - 1 := Nat.card_Ico 1 p ▸ Finset.card_le_card (fun (r : ℕ) hr => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr; exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero (hnz x hx).1, Nat.mod_lt x hp⟩)
  have hvq : (S.image (· % q)).card ≤ q - 1 := Nat.card_Ico 1 q ▸ Finset.card_le_card (fun (r : ℕ) hr => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr; exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero (hnz x hx).2, Nat.mod_lt x hq⟩)
  exact ⟨by linarith, fun hp23 hq29 => by subst hp23; subst hq29; linarith⟩
private theorem erase_unique_residue_card (S : Finset ℕ) (m j : ℕ) (hj : j ∈ S) (hm1 : (S.filter (fun x => x % m = j % m)).card = 1) :
    ((S.erase j).image (· % m)).card + 1 = (S.image (· % m)).card := by
  have him : S.image (· % m) = insert (j % m) ((S.erase j).image (· % m)) := by
    ext r; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun ⟨x, hx, e⟩ => (eq_or_ne x j).elim (fun h => Or.inl (h ▸ e.symm)) (fun hne => Or.inr ⟨x, ⟨hne, hx⟩, e⟩),
      fun h => h.elim (fun e => ⟨j, hj, e.symm⟩) (fun ⟨x, ⟨_, hx⟩, e⟩ => ⟨x, hx, e⟩)⟩
  have hnot : j % m ∉ (S.erase j).image (· % m) := fun hmem => by
    obtain ⟨x, hx, e⟩ := Finset.mem_image.mp hmem; obtain ⟨hne, hxS⟩ := Finset.mem_erase.mp hx; obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hm1
    have hxF : x ∈ S.filter (fun z => z % m = j % m) := Finset.mem_filter.mpr ⟨hxS, e⟩
    have hjF : j ∈ S.filter (fun z => z % m = j % m) := Finset.mem_filter.mpr ⟨hj, rfl⟩
    rw [hy, Finset.mem_singleton] at hxF hjF; exact hne (hxF.trans hjF.symm)
  rw [him, Finset.card_insert_of_notMem hnot]
/-- **Exact mathematical identity:** Leaf removal preserves positive Euler balance `e + κ = v + β₁` with `κ` unchanged. -/
theorem leaf_removal_balance (S : Finset ℕ) (p q j κ β₁ : ℕ) (hj : j ∈ S)
    (hleaf : (S.filter (fun x => x % p = j % p)).card = 1) (hother : 2 ≤ (S.filter (fun x => x % q = j % q)).card)
    (hbal : S.card + κ = (S.image (· % p)).card + (S.image (· % q)).card + β₁) :
    (S.erase j).card + κ = ((S.erase j).image (· % p)).card + ((S.erase j).image (· % q)).card + β₁ := by
  have him_q : (S.erase j).image (· % q) = S.image (· % q) := by
    ext r; simp only [Finset.mem_image, Finset.mem_erase]
    refine ⟨fun ⟨x, ⟨_, hx⟩, e⟩ => ⟨x, hx, e⟩, fun ⟨x, hx, e⟩ => (eq_or_ne x j).elim (fun h => ?_) (fun hne => ⟨x, ⟨hne, hx⟩, e⟩)⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hother)
    exact (eq_or_ne a j).elim (fun haj => ⟨b, ⟨haj ▸ hab.symm, (Finset.mem_filter.mp hb).1⟩, by rw [← e, h, (Finset.mem_filter.mp hb).2]⟩)
      (fun han => ⟨a, ⟨han, (Finset.mem_filter.mp ha).1⟩, by rw [← e, h, (Finset.mem_filter.mp ha).2]⟩)
  have hc_e := Finset.card_erase_add_one hj; have hc_vp := erase_unique_residue_card S p j hj hleaf; rw [him_q]; linarith
/-- **Exact mathematical identity:** Isolated-edge removal updates `(e, v, κ) ↦ (e-1, v-2, κ-1)` preserving `e + κ = v + β₁`. -/
theorem isolated_edge_removal_balance (S : Finset ℕ) (p q j κ β₁ : ℕ) (hj : j ∈ S) (hκ : 1 ≤ κ)
    (hp1 : (S.filter (fun x => x % p = j % p)).card = 1) (hq1 : (S.filter (fun x => x % q = j % q)).card = 1)
    (hbal : S.card + κ = (S.image (· % p)).card + (S.image (· % q)).card + β₁) :
    (S.erase j).card + (κ - 1) = ((S.erase j).image (· % p)).card + ((S.erase j).image (· % q)).card + β₁ := by
  have hc_e := Finset.card_erase_add_one hj; have hc_vp := erase_unique_residue_card S p j hj hp1
  have hc_vq := erase_unique_residue_card S q j hj hq1; have hc_k := Nat.sub_add_cancel hκ; linarith
/-- **Exact mathematical identity:** Bipartite 2-core lower bound `e ≥ β₁ + 3 * κ` (`R2-PF06`, `PF37-01`, `0 Classical.choice`). -/
theorem bipartite_twocore_edge_lower_bound {e v κ β₁ : ℕ} (hv : 4 * κ ≤ v) (hbal : e + κ = v + β₁) : β₁ + 3 * κ ≤ e := by linarith
/-- **Exact mathematical identity:** Peeling-to-residual capacitated cut (`PF37-R1-PEEL`). -/
theorem peel_residual_cut (S S_res C L R : Finset ℕ) (p q : ℕ) (cp cq : ℕ → ℕ) (_hres : S_res ⊆ S) (hCS : C ⊆ S)
    (hcp : ∀ r ∈ S_res.image (· % p), ((C ∩ S_res).filter (fun x => x % p = r)).card ≤ cp r)
    (hcq : ∀ r ∈ R, ((C ∩ S_res).filter (fun x => x % q = r)).card ≤ cq r) :
    let a := ∑ r ∈ (S_res.image (· % p)).filter (fun r => r ∉ L), min (cp r) ((S_res.filter (fun x => x % p = r)).card)
    let b := ∑ r ∈ R, min (cq r) ((S_res.filter (fun x => x % q = r)).card)
    C.card ≤ (C ∩ (S \ S_res)).card + (a + b + (S_res.filter (fun x => x % p ∈ L ∧ x % q ∉ R)).card) := by
  have hcov : C ⊆ (C ∩ (S \ S_res)) ∪ (C ∩ S_res) := fun x hx => by
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; by_cases hxr : x ∈ S_res; exact Or.inr ⟨hx, hxr⟩; exact Or.inl ⟨hx, hCS hx, hxr⟩
  exact le_trans (Finset.card_le_card hcov) (le_trans (Finset.card_union_le _ _)
    (Nat.add_le_add_left (physical_residue_cut_card_bound S_res (C ∩ S_res) L R p q cp cq Finset.inter_subset_right hcp hcq) _))
/-- **Exact mathematical identity:** Resolved + residual union bound (`PF37-R1-PEEL`). -/
theorem resolved_residual_union_bound (C₁ C₂ : Finset ℕ) {a b : ℕ} (h1 : C₁.card ≤ a) (h2 : C₂.card ≤ b) : (C₁ ∪ C₂).card ≤ a + b := le_trans (Finset.card_union_le C₁ C₂) (Nat.add_le_add h1 h2)
/-- **Exact mathematical identity:** Source-multiplicity balance (`P37-B`, `PF37-R1-MULT`) on actual cover fibers. -/
theorem source_multiplicity_balance {α : Type*} [DecidableEq α] (Hits : Finset α) (dest : α → ℕ) :
    let S := Hits.image dest; let m : ℕ → ℕ := fun x => (Hits.filter (fun h => dest h = x)).card
    (∀ x ∈ S, 1 ≤ m x) ∧ ∑ x ∈ S, m x = S.card + ∑ x ∈ S, (m x - 1) := by
  dsimp only; set S := Hits.image dest; set m : ℕ → ℕ := fun x => (Hits.filter (fun h => dest h = x)).card
  have hge : ∀ x ∈ S, 1 ≤ m x := fun x hx => let ⟨h, hh, e⟩ := Finset.mem_image.mp hx; Finset.card_pos.mpr ⟨h, Finset.mem_filter.mpr ⟨hh, e⟩⟩
  exact ⟨hge, by rw [show S.card = ∑ _x ∈ S, 1 by simp, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x hx => (Nat.add_sub_of_le (hge x hx)).symm⟩

-- Section 3: Simultaneous Pven Frame-Intersection & Disjoint-Subset Survivor Rank
def waveInterval (A δ j : ℕ) : Finset ℕ := Finset.Ico (j * A + δ) ((j + 1) * A + δ)
def waveIsDead (A δ j : ℕ) : Prop := ∀ x ∈ waveInterval A δ j, ¬ Nat.Prime x
def translatedCoset (A δ : ℕ) : Finset ℕ := (Finset.range A).filter (fun a => Nat.Coprime (δ + a) A)
def phaseSlotCovered (A δ B a j : ℕ) : Prop :=
  ∃ q : ℕ, Nat.Prime q ∧ ¬ (q ∣ A) ∧ q * q ≤ B ∧ q * q ≤ j * A + δ + a ∧ q ∣ j * A + δ + a
private theorem waveInterval_exists_prime {A δ j : ℕ} (hlive : ¬ waveIsDead A δ j) : ∃ p ∈ waveInterval A δ j, Nat.Prime p := by
  have hne : ((waveInterval A δ j).filter Nat.Prime).card ≠ 0 := fun h0 =>
    hlive fun x hx hp => (Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp h0)) hx hp
  obtain ⟨p, hpF⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne); exact ⟨p, (Finset.mem_filter.mp hpF).1, (Finset.mem_filter.mp hpF).2⟩
theorem waveInterval_zero_eq_waveGridFinset (A j : ℕ) : waveInterval A 0 j = waveGridFinset A j := by unfold waveInterval waveGridFinset; simp only [Nat.add_zero]
theorem mem_waveInterval_waveIndex0 {A δ j x : ℕ} (hA : 0 < A) (hx : x ∈ waveInterval A δ j) : waveIndex0 A (x - δ) = j := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hx
  have h1 : j * A ≤ x - δ := Nat.le_sub_of_add_le (by linarith)
  have h2 : x - δ < (j + 1) * A := Nat.sub_lt_left_of_lt_add (Nat.le_trans (Nat.le_add_left δ (j * A)) hlo) (by linarith)
  unfold waveIndex0; exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hA).mpr h2)) ((Nat.le_div_iff_mul_le hA).mpr h1)
/-- **Exact mathematical identity:** Dead wave forces every translated coset slot into an LPF phase strike. -/
theorem dead_forces_slot_phase {A δ B j a : ℕ} (h2 : 2 ≤ j * A + δ) (hB : (j + 1) * A + δ ≤ B + 1)
    (ha : a ∈ translatedCoset A δ) (hdead : waveIsDead A δ j) : phaseSlotCovered A δ B a j := by
  obtain ⟨haA, hcop⟩ := Finset.mem_filter.mp ha; set x := j * A + δ + a
  have hx_lt : x < (j + 1) * A + δ := by dsimp only [x]; linarith [Finset.mem_range.mp haA, (by ring : (j + 1) * A + δ = j * A + δ + A)]
  have hnp := hdead x (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ a, hx_lt⟩); have hx2 : 2 ≤ x := Nat.le_trans h2 (Nat.le_add_right _ a)
  obtain ⟨_, hd_le, hd_dvd, hd_pr, _⟩ := minDiv_spec hx2
  have hsq : minDiv x * minDiv x ≤ x := minDiv_sq_le_of_lt hx2 ((Nat.eq_or_lt_of_le hd_le).elim (fun heq => absurd (heq ▸ hd_pr) hnp) id)
  have hndvd : ¬ (minDiv x ∣ A) := fun hdA => hd_pr.not_dvd_one
    (hcop.gcd_eq_one ▸ Nat.dvd_gcd ((Nat.dvd_add_right (dvd_mul_of_dvd_right hdA j)).mp (by rw [← add_assoc]; exact hd_dvd)) hdA)
  exact ⟨minDiv x, hd_pr, hndvd, le_trans hsq (Nat.lt_succ_iff.mp (lt_of_lt_of_le hx_lt hB)), hsq, hd_dvd⟩
/-- **Exact mathematical identity:** Selected live slot band avoids all dead waves. -/
theorem selected_slot_band_live {A δ B j₀ j₁ : ℕ} (S : Finset ℕ) (hS : S ⊆ translatedCoset A δ)
    (h2 : 2 ≤ j₀ * A + δ) (hB : (j₁ + 1) * A + δ ≤ B + 1) (huncov : ∀ j ∈ Finset.Icc j₀ j₁, ∃ a ∈ S, ¬ phaseSlotCovered A δ B a j) :
    ∀ j ∈ Finset.Icc j₀ j₁, ¬ waveIsDead A δ j := fun j hj hdead => by
  obtain ⟨hj0, hj1⟩ := Finset.mem_Icc.mp hj; obtain ⟨a, haS, ha_uncov⟩ := huncov j hj
  exact ha_uncov (dead_forces_slot_phase (le_trans h2 (Nat.add_le_add_right (Nat.mul_le_mul_right A hj0) δ))
    (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right A (Nat.succ_le_succ hj1)) δ) hB) (hS haS) hdead)
/-- **Exact mathematical identity:** Disjoint subset obstruction deficiency forces survivor rank `k`. -/
theorem disjoint_subset_deficiency_survivor_rank {ι : Type*} [DecidableEq ι] {A δ B : ℕ} (I : Finset ι) (S : ι → Finset ℕ) (j : ℕ)
    (hsub : ∀ i ∈ I, S i ⊆ translatedCoset A δ) (hpw : Set.PairwiseDisjoint (↑I : Set ι) S)
    (h2 : 2 ≤ j * A + δ) (hB : (j + 1) * A + δ ≤ B + 1) (hdef : ∀ i ∈ I, ∃ a ∈ S i, ¬ phaseSlotCovered A δ B a j) :
    I.card ≤ ((waveInterval A δ j).filter Nat.Prime).card := by
  have him_prime : ∀ i ∈ I, ∃ a ∈ S i, Nat.Prime (j * A + δ + a) := fun i hi => by
    obtain ⟨a, haS, hunc⟩ := hdef i hi; set x := j * A + δ + a; have hx2 : 2 ≤ x := Nat.le_trans h2 (Nat.le_add_right _ a)
    obtain ⟨_, hd_le, hd_dvd, hd_pr, _⟩ := minDiv_spec hx2
    refine ⟨a, haS, (Nat.eq_or_lt_of_le hd_le).elim (fun heq => by dsimp only [x] at heq; rw [← heq]; exact hd_pr) (fun hlt => ?_)⟩
    obtain ⟨haA, hcop⟩ := Finset.mem_filter.mp (hsub i hi haS); have hsq := minDiv_sq_le_of_lt hx2 hlt
    have hxB : x ≤ B := Nat.lt_succ_iff.mp (lt_of_lt_of_le (by dsimp only [x]; linarith [Finset.mem_range.mp haA, (by ring : (j + 1) * A + δ = j * A + δ + A)]) hB)
    have hndvd : ¬ (minDiv x ∣ A) := fun hdA => hd_pr.not_dvd_one
      (hcop.gcd_eq_one ▸ Nat.dvd_gcd ((Nat.dvd_add_right (dvd_mul_of_dvd_right hdA j)).mp (by rw [← add_assoc]; exact hd_dvd)) hdA)
    exact absurd ⟨minDiv x, hd_pr, hndvd, le_trans hsq hxB, hsq, hd_dvd⟩ hunc
  have hpwF : Set.PairwiseDisjoint (↑I : Set ι) (fun i => (S i).filter (fun a => Nat.Prime (j * A + δ + a))) :=
    fun i₁ hi₁ i₂ hi₂ hne => Finset.disjoint_left.mpr fun a h₁ h₂ =>
      Finset.disjoint_left.mp (hpw hi₁ hi₂ hne) (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1
  have hsum : I.card ≤ (I.biUnion (fun i => (S i).filter (fun a => Nat.Prime (j * A + δ + a)))).card := by
    rw [Finset.card_biUnion hpwF]; exact le_trans (by simp) (Finset.sum_le_sum fun i hi =>
      let ⟨a, ha, hp⟩ := him_prime i hi; Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hp⟩⟩)
  refine le_trans hsum ?_; rw [← Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨i, hi, haF⟩ := Finset.mem_biUnion.mp ha; obtain ⟨haS, hp⟩ := Finset.mem_filter.mp haF
  have haA := Finset.mem_range.mp (Finset.mem_filter.mp (hsub i hi haS)).1
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.le_add_right _ a, by linarith [(by ring : (j + 1) * A + δ = j * A + δ + A)]⟩, hp⟩
/-- **Conditional receiver:** Live wave frame inside `(N^2, (N+1)^2)` yields a Legendre prime witness. -/
theorem live_frame_to_legendre {N A δ j : ℕ} (hlo : N * N < j * A + δ) (hhi : (j + 1) * A + δ ≤ (N + 1) * (N + 1)) (hlive : ¬ waveIsDead A δ j) :
    ∃ p : ℕ, Nat.Prime p ∧ N * N < p ∧ p < (N + 1) * (N + 1) := by
  obtain ⟨p, hpI, hpP⟩ := waveInterval_exists_prime hlive; obtain ⟨hpl, hph⟩ := Finset.mem_Ico.mp hpI; exact ⟨p, hpP, lt_of_lt_of_le hlo hpl, lt_of_lt_of_le hph hhi⟩

-- Section 4: 5UP Prime-Gap Rounds 1–3 Core (`PF37-03`, `PG-PF-01`)
/-- **Exact mathematical identity:** `P_{n+1}` cyclic gap run-merge transition & guarded `D_W < 2 * q` specialization. -/
theorem pnPlusOne_cyclic_gap_max_transition {m W q : ℕ} (hm : 1 ≤ m) (_hW : 0 < W) (hq : Nat.Prime q)
    (hndvdW : ¬ (q ∣ W)) (d : ℕ → ℕ) (hd_pos : ∀ i, 0 < d i) (_hd_per : ∀ i, d (i + m) = d i)
    (hsum : ∑ i ∈ Finset.range m, d i = W) (R : ℕ → ℕ) (hR_step : ∀ t, R (t + 1) = R t + d (t % m)) :
    (∀ t : ℕ, q ∣ R t → (q ∣ R (t + 1) ↔ q ∣ d (t % m))) ∧ (∃ i₀ < m, ¬ (q ∣ d i₀)) ∧
    (∀ a b : ℕ, a + 2 ≤ b → ¬ (q ∣ d (a % m)) → ¬ (q ∣ d ((b - 1) % m)) → (∀ t : ℕ, a < t → t + 1 < b → q ∣ d (t % m)) →
      ∃ t0 : ℕ, ¬ (q ∣ R t0) ∧ ¬ (q ∣ R (t0 + (b - a))) ∧ (∀ s : ℕ, 0 < s → s < b - a → q ∣ R (t0 + s)) ∧
        R (t0 + (b - a)) - R t0 = ∑ u ∈ Finset.Ico a b, d (u % m)) ∧
    ((∀ i < m, d i < q) → ∀ i : ℕ, ∃ t0 : ℕ, ¬ (q ∣ R t0) ∧ (q ∣ R (t0 + 1)) ∧ ¬ (q ∣ R (t0 + 2)) ∧
      R (t0 + 2) - R t0 = d (i % m) + d ((i + 1) % m)) := by
  have hR_sum : ∀ s len : ℕ, R (s + len) = R s + ∑ u ∈ Finset.range len, d ((s + u) % m) := fun s len => by
    induction len with | zero => simp | succ l ih => rw [← add_assoc, hR_step (s + l), ih, Finset.sum_range_succ, add_assoc]
  have hR_per : ∀ t : ℕ, R (t + m) = R t + W := fun t => by
    rw [hR_sum t m]; congr 1
    have hshift : ∀ k : ℕ, ∑ u ∈ Finset.range m, d ((k + u) % m) = ∑ i ∈ Finset.range m, d i := fun k => by
      induction k with | zero => exact Finset.sum_congr rfl fun x hx => by rw [Nat.zero_add, Nat.mod_eq_of_lt (Finset.mem_range.mp hx)] | succ k ih =>
        set m' := m - 1; have hm' : m = m' + 1 := (Nat.sub_add_cancel hm).symm
        rw [← ih, hm', Finset.sum_range_succ, Finset.sum_range_succ', Nat.add_zero]
        have h1 : d ((k + 1 + m') % (m' + 1)) = d (k % (m' + 1)) := by rw [show k + 1 + m' = k + (m' + 1) by ring, Nat.add_mod_right]
        have h2 : ∑ x ∈ Finset.range m', d ((k + 1 + x) % (m' + 1)) = ∑ x ∈ Finset.range m', d ((k + (x + 1)) % (m' + 1)) :=
          Finset.sum_congr rfl fun x _ => by rw [show k + 1 + x = k + (x + 1) by ring]
        rw [h1, h2, Nat.add_zero k, add_comm]
    have hred : ∑ u ∈ Finset.range m, d ((t + u) % m) = ∑ u ∈ Finset.range m, d ((t % m + u) % m) :=
      Finset.sum_congr rfl fun u _ => by rw [← Nat.mod_add_mod]
    rw [hred, hshift (t % m), hsum]
  have hR_mul : ∀ t j : ℕ, R (t + j * m) = R t + j * W := fun t j => by
    induction j with | zero => simp | succ j ih => rw [Nat.succ_mul, ← add_assoc, hR_per, ih]; ring
  have hq_step : ∀ t : ℕ, q ∣ R t → (q ∣ R (t + 1) ↔ q ∣ d (t % m)) := fun t hqt => by
    rw [hR_step t]; exact ⟨fun hq1 => (Nat.dvd_add_right hqt).mp hq1, fun hqd => dvd_add hqt hqd⟩
  have hex_ndvd : ∃ i₀ < m, ¬ (q ∣ d i₀) := by
    have hne : ((Finset.range m).filter (fun i => ¬ (q ∣ d i))).card ≠ 0 := fun h0 => hndvdW
      (hsum ▸ Finset.dvd_sum fun i hi => if h : q ∣ d i then h else absurd h ((Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp h0)) hi))
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    exact ⟨i₀, Finset.mem_range.mp (Finset.mem_filter.mp hi₀).1, (Finset.mem_filter.mp hi₀).2⟩
  have hex_copy : ∀ v : ℕ, ∃ j < q, q ∣ R (v + j * m) := fun v => by
    have hcop : Nat.Coprime W q := (constructive_coprime_of_prime_not_dvd hq hndvdW).symm
    have hinj : Set.InjOn (fun j => R (v + j * m) % q) (↑(Finset.range q) : Set ℕ) := fun j₁ hj₁ j₂ hj₂ heq => by
      have aux : ∀ a b : ℕ, a < q → b < q → a < b → R (v + a * m) % q = R (v + b * m) % q → False := fun a b _ hb hab hmeq => by
        rw [hR_mul, hR_mul] at hmeq; have hle : R v + a * W ≤ R v + b * W := Nat.add_le_add_left (Nat.mul_le_mul_right W (le_of_lt hab)) _
        have hd : q ∣ (R v + b * W) - (R v + a * W) := ⟨(R v + b * W) / q - (R v + a * W) / q, by
          have := Nat.div_add_mod (R v + a * W) q; have := Nat.div_add_mod (R v + b * W) q; have := Nat.sub_add_cancel hle
          have hsub : q * ((R v + b * W) / q - (R v + a * W) / q) + q * ((R v + a * W) / q) = q * ((R v + b * W) / q) := by
            rw [← mul_add, Nat.sub_add_cancel (Nat.div_le_div_right hle)]
          linarith⟩
        have hdiff : (R v + b * W) - (R v + a * W) = (b - a) * W := Nat.sub_eq_of_eq_add
          (calc R v + b * W = R v + ((b - a) + a) * W := by rw [Nat.sub_add_cancel (le_of_lt hab)]
            _ = (b - a) * W + (R v + a * W) := by ring)
        exact Nat.not_lt_of_ge (Nat.le_of_dvd (Nat.sub_pos_of_lt hab) (hcop.symm.dvd_of_dvd_mul_right (hdiff ▸ hd))) (lt_of_le_of_lt (Nat.sub_le b a) hb)
      exact (lt_trichotomy j₁ j₂).elim (fun h => False.elim (aux j₁ j₂ (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂) h heq))
        (fun h => h.elim id fun h => False.elim (aux j₂ j₁ (Finset.mem_range.mp hj₂) (Finset.mem_range.mp hj₁) h heq.symm))
    have hsub : (Finset.range q).image (fun j => R (v + j * m) % q) ⊆ Finset.range q := fun _ hx =>
      let ⟨_, _, e⟩ := Finset.mem_image.mp hx; e ▸ Finset.mem_range.mpr (Nat.mod_lt _ hq.pos)
    obtain ⟨j, hj, hj0⟩ := Finset.mem_image.mp ((Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj])).symm ▸ Finset.mem_range.mpr hq.pos)
    exact ⟨j, Finset.mem_range.mp hj, Nat.dvd_of_mod_eq_zero hj0⟩
  refine ⟨hq_step, hex_ndvd, fun a b hab hnda hndb hint => ?_, fun hsmall i => ?_⟩
  · obtain ⟨j, _, hj_dvd⟩ := hex_copy (a + 1); set t0 := a + j * m; have ht0_1 : t0 + 1 = (a + 1) + j * m := by dsimp only [t0]; ring
    have ht0_ndvd : ¬ (q ∣ R t0) := fun ht0 => hnda ((show t0 % m = a % m by change (a + j * m) % m = a % m; exact Nat.add_mul_mod_self_right a j m) ▸ (hq_step t0 ht0).mp (ht0_1 ▸ hj_dvd))
    have hmid : ∀ s : ℕ, 0 < s → s < b - a → q ∣ R (t0 + s) := fun s hs_pos hs_lt => by
      induction s with | zero => exact absurd hs_pos (Nat.lt_irrefl 0) | succ s' ih =>
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hs_pos) with h1 | hgt
        · rw [← h1, ht0_1]; exact hj_dvd
        · rw [← add_assoc]; refine (hq_step (t0 + s') (ih (Nat.lt_of_succ_lt_succ hgt) (Nat.lt_trans (Nat.lt_succ_self s') hs_lt))).mpr ?_
          rw [show (t0 + s') % m = (a + s') % m by change (a + j * m + s') % m = (a + s') % m; rw [show a + j * m + s' = (a + s') + j * m by ring, Nat.add_mul_mod_self_right]]
          have := Nat.sub_add_cancel (by linarith : a ≤ b); exact hint (a + s') (by linarith [Nat.lt_of_succ_lt_succ hgt]) (by linarith)
    have hba1 : 1 ≤ b - a := Nat.le_sub_of_add_le (by linarith)
    have hlast_dvd : q ∣ R (t0 + (b - a - 1)) := hmid (b - a - 1) (by have := Nat.sub_add_cancel (by linarith : a ≤ b); have := Nat.sub_add_cancel hba1; linarith) (by have := Nat.sub_add_cancel hba1; linarith)
    have hba_ndvd : ¬ (q ∣ R (t0 + (b - a))) := fun hbad => by
      have heq_b : a + (b - a - 1) = b - 1 := by have := Nat.sub_add_cancel (by linarith : a ≤ b); have := Nat.sub_add_cancel hba1; have := Nat.sub_add_cancel (by linarith : 1 ≤ b); linarith
      have hm1 : (t0 + (b - a - 1)) % m = (b - 1) % m := by change (a + j * m + (b - a - 1)) % m = (b - 1) % m; rw [show a + j * m + (b - a - 1) = (a + (b - a - 1)) + j * m by ring, heq_b, Nat.add_mul_mod_self_right]
      exact hndb (hm1 ▸ (hq_step _ hlast_dvd).mp (by rw [add_assoc, Nat.sub_add_cancel hba1]; exact hbad))
    have hsum_eq : R (t0 + (b - a)) - R t0 = ∑ u ∈ Finset.Ico a b, d (u % m) := by
      rw [hR_sum t0 (b - a), Nat.add_sub_cancel_left]
      have hbij : Finset.Ico a b = (Finset.range (b - a)).image (fun u => a + u) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨hx1, hx2⟩ => ⟨x - a, by have := Nat.sub_add_cancel hx1; have := Nat.sub_add_cancel (by linarith : a ≤ b); linarith, Nat.add_sub_of_le hx1⟩,
          fun ⟨u, hu, e⟩ => ⟨by linarith, by have := Nat.sub_add_cancel (by linarith : a ≤ b); linarith⟩⟩
      rw [hbij, Finset.sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)]
      exact Finset.sum_congr rfl fun u _ => by change d ((a + j * m + u) % m) = d ((a + u) % m); rw [show a + j * m + u = (a + u) + j * m by ring, Nat.add_mul_mod_self_right]
    exact ⟨t0, ht0_ndvd, hba_ndvd, hmid, hsum_eq⟩
  · have hnd : ∀ k : ℕ, ¬ (q ∣ d (k % m)) := fun k hd => Nat.not_lt_of_ge (Nat.le_of_dvd (hd_pos _) hd) (hsmall (k % m) (Nat.mod_lt k hm))
    obtain ⟨j, _, hj_dvd⟩ := hex_copy (i + 1); set t0 := i + j * m; have ht0_1 : t0 + 1 = (i + 1) + j * m := by dsimp only [t0]; ring
    have hdiff : R (t0 + 2) - R t0 = d (i % m) + d ((i + 1) % m) := by
      rw [show t0 + 2 = (t0 + 1) + 1 by ring, hR_step (t0 + 1), hR_step t0, add_assoc, Nat.add_sub_cancel_left]
      change d ((i + j * m) % m) + d ((i + j * m + 1) % m) = _; rw [Nat.add_mul_mod_self_right, show i + j * m + 1 = (i + 1) + j * m by ring, Nat.add_mul_mod_self_right]
    exact ⟨t0, fun ht0 => hnd t0 ((hq_step t0 ht0).mp (ht0_1 ▸ hj_dvd)), ht0_1 ▸ hj_dvd,
      fun ht2 => hnd (t0 + 1) ((hq_step (t0 + 1) (ht0_1 ▸ hj_dvd)).mp (by rw [add_assoc]; exact ht2)), hdiff⟩
/-- **Exact mathematical identity:** Staggered live-phase prime-gap ceiling `g_max ≤ W + D_S - 2 ≤ 2 * W - 2 * m`. -/
theorem staggered_wave_gap_ceiling {W D_S m p₁ p₂ δ j : ℕ} (hW_even : W % 2 = 0) (hDS_even : D_S % 2 = 0) (hDS_le : D_S + 2 * (m - 1) ≤ W)
    (hp1_odd : p₁ % 2 = 1) (hp2_odd : p₂ % 2 = 1) (hp12 : p₁ < p₂) (hconsec : ∀ x : ℕ, p₁ < x → x < p₂ → ¬ Nat.Prime x)
    (hstart_lo : p₁ + 2 ≤ j * W + δ) (hstart_hi : j * W + δ ≤ p₁ + D_S) (_hδ_even : δ % 2 = 0) (hlive : ¬ waveIsDead W δ j) :
    p₂ - p₁ ≤ W + D_S - 2 ∧ W + D_S - 2 ≤ 2 * W - 2 * m := by
  obtain ⟨q, hqI, hqP⟩ := waveInterval_exists_prime hlive; obtain ⟨hql, hqh⟩ := Finset.mem_Ico.mp hqI
  have hp2_le_q : p₂ ≤ q := (Nat.lt_or_ge q p₂).elim (fun hlt => absurd hqP (hconsec q (by linarith) hlt)) id
  have htop : (j + 1) * W + δ = j * W + δ + W := by ring
  have hle1 : p₂ - p₁ ≤ W + D_S - 1 := by have hq_succ : q + 1 ≤ (j + 1) * W + δ := hqh; have := Nat.sub_add_cancel (le_of_lt hp12); exact Nat.le_sub_of_add_le (by linarith)
  have hev_gap : (p₂ - p₁) % 2 = 0 := by
    have hm := congrArg (· % 2) (Nat.sub_add_cancel (le_of_lt hp12)); rw [Nat.add_mod, hp1_odd, hp2_odd] at hm
    exact (Nat.mod_two_eq_zero_or_one (p₂ - p₁)).elim id (fun h1 => by rw [h1] at hm; exact absurd hm (by norm_num))
  have hWD_pos : 2 ≤ W + D_S := by linarith
  have hodd_WD : (W + D_S - 1) % 2 = 1 := by
    have ha : W + D_S = 2 * ((W + D_S) / 2) := (Nat.div_add_mod (W + D_S) 2).symm.trans (by rw [Nat.add_mod, hW_even, hDS_even]; rfl)
    have ha1 : 1 ≤ (W + D_S) / 2 := by linarith
    rw [ha, Nat.sub_eq_of_eq_add (by have := Nat.sub_add_cancel ha1; linarith : 2 * ((W + D_S) / 2) = 2 * ((W + D_S) / 2 - 1) + 1 + 1), Nat.mul_add_mod]
  have hle2 : p₂ - p₁ ≤ W + D_S - 2 := (Nat.eq_or_lt_of_le hle1).elim (fun heq => by rw [← heq, hev_gap] at hodd_WD; exact absurd hodd_WD (by norm_num)) (fun hlt => by linarith [Nat.sub_add_cancel hWD_pos, Nat.sub_add_cancel (by linarith : 1 ≤ W + D_S)])
  refine ⟨hle2, ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · exact le_trans (Nat.sub_le (W + D_S) 2) (by rw [Nat.mul_zero, Nat.sub_zero]; linarith)
  · have := Nat.sub_add_cancel hm1; have := Nat.sub_add_cancel (by linarith : 2 * m ≤ 2 * W); have := Nat.sub_add_cancel hWD_pos; linarith
/-- **Exact mathematical identity:** Palindrome-symmetric unit-coset rank ceiling (`PG-PF-01`). -/
theorem coset_rank_gap_global_ceiling {W h k : ℕ} (a : ℕ → ℕ) (hk1 : 1 ≤ k) (hkh : k ≤ h)
    (hmono : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ h → a i < a j)
    (hpal : ∀ m : ℕ, 1 ≤ m → m ≤ h → a (h + 1 - m) = W - a m) (ha_lt : a h < W) :
    (∀ (j ℓ f : ℕ), j * W + a k ≤ ℓ → f ≤ (j + 1) * W + a (h + 1 - k) → f - ℓ ≤ 2 * (W - a k)) ∧
    (∀ (j : ℕ) (x : ℕ → ℕ) (m : ℕ), k ≤ m → (∀ t : ℕ, 1 ≤ t → t ≤ m → ∃ u, 1 ≤ u ∧ u ≤ h ∧ x t = j * W + a u) →
      (∀ t₁ t₂ : ℕ, 1 ≤ t₁ → t₁ < t₂ → t₂ ≤ m → x t₁ < x t₂) → ∀ t : ℕ, 1 ≤ t → t < m →
        (k = 1 → x (t + 1) - x t ≤ 2 * (W - a 1)) ∧ (2 ≤ k → ∃ i : ℕ, 1 ≤ i ∧ i ≤ k - 1 ∧ x (t + 1) - x t ≤ W - a i - a (k - i))) := by
  have hle_mono : ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ h → a i ≤ a j := fun i j hi hij hj =>
    (Nat.eq_or_lt_of_le hij).elim (fun e => e ▸ le_rfl) (fun hlt => le_of_lt (hmono i j hi hlt hj))
  have ha_le_W : ∀ u : ℕ, 1 ≤ u → u ≤ h → a u ≤ W := fun u hu huh => le_trans (hle_mono u h hu huh le_rfl) (le_of_lt ha_lt)
  refine ⟨fun j ℓ f hℓ hf => ?_, fun j x m hm hx_coset hx_mono t ht1 htm => ?_⟩
  · rw [hpal k hk1 hkh] at hf; have := Nat.sub_add_cancel (ha_le_W k hk1 hkh)
    exact (le_or_gt ℓ f).elim (fun hlf => by have := Nat.sub_add_cancel hlf; linarith) (fun hfl => by rw [Nat.sub_eq_zero_of_le (le_of_lt hfl)]; exact Nat.zero_le _)
  have hidx_mono : ∀ t₁ t₂ u₁ u₂ : ℕ, 1 ≤ t₁ → t₁ < t₂ → t₂ ≤ m → 1 ≤ u₁ → u₁ ≤ h → 1 ≤ u₂ → u₂ ≤ h →
      x t₁ = j * W + a u₁ → x t₂ = j * W + a u₂ → u₁ < u₂ := fun t₁ t₂ u₁ u₂ ht₁ hlt ht₂ hu₁ hh₁ hu₂ hh₂ e₁ e₂ =>
    (Nat.lt_or_ge u₁ u₂).elim id fun hge => absurd (hx_mono t₁ t₂ ht₁ hlt ht₂) (by have := hle_mono u₂ u₁ hu₂ hge hh₁; linarith)
  have hxt_bnd : ∀ t0 u0 : ℕ, 1 ≤ t0 → t0 ≤ m → 1 ≤ u0 → u0 ≤ h → x t0 = j * W + a u0 → t0 ≤ u0 ∧ u0 + (m - t0) ≤ h := fun t0 u0 ht0 hm0 hu0 hh0 e0 => by
    have hlo : t0 ≤ u0 := by
      induction t0 generalizing u0 with | zero => exact absurd ht0 (Nat.not_lt_zero 0) | succ t' ih => cases t' with | zero => exact hu0 | succ t'' =>
        obtain ⟨u', hu1', huh', ex'⟩ := hx_coset (t'' + 1) (Nat.succ_pos _) (le_trans (Nat.le_succ _) hm0)
        exact Nat.le_trans (Nat.succ_le_succ (ih u' (Nat.succ_pos _) (le_trans (Nat.le_succ _) hm0) hu1' huh' ex'))
          (hidx_mono (t'' + 1) (t'' + 2) u' u0 (Nat.succ_pos _) (Nat.lt_succ_self _) hm0 hu1' huh' hu0 hh0 ex' e0)
    have hhi : u0 + (m - t0) ≤ h := by
      have hstep : ∀ d' : ℕ, t0 + d' ≤ m → ∀ u' : ℕ, 1 ≤ u' → u' ≤ h → x (t0 + d') = j * W + a u' → u0 + d' ≤ u' := fun d' => by
        induction d' with
        | zero => intro _ u' hu1' huh' e'; rw [Nat.add_zero, e0] at e'; exact (Nat.lt_or_ge u0 u').elim le_of_lt fun h =>
            (Nat.eq_or_lt_of_le h).elim (fun eq => eq ▸ le_rfl) fun hgt => absurd (hmono u' u0 hu1' hgt hh0) (by linarith)
        | succ d'' ih =>
          intro htd u' hu1' huh' e'
          obtain ⟨up, hup1, huph, ep⟩ := hx_coset (t0 + d'') (by linarith) (by linarith)
          linarith [ih (by linarith) up hup1 huph ep, hidx_mono (t0 + d'') (t0 + d'' + 1) up u' (by linarith) (Nat.lt_succ_self _) htd hup1 huph hu1' huh' ep e']
      obtain ⟨um, hum1, humh, em⟩ := hx_coset m (le_trans hk1 hm) le_rfl; have hdm : t0 + (m - t0) = m := Nat.add_sub_cancel' hm0
      exact le_trans (hstep (m - t0) (le_of_eq hdm) um hum1 humh (by rw [hdm]; exact em)) humh
    exact ⟨hlo, hhi⟩
  obtain ⟨u₁, hu1, huh1, ex1⟩ := hx_coset t ht1 (le_of_lt htm); obtain ⟨u₂, hu2, huh2, ex2⟩ := hx_coset (t + 1) (Nat.succ_pos t) htm
  obtain ⟨ht_u1, _⟩ := hxt_bnd t u₁ ht1 (le_of_lt htm) hu1 huh1 ex1; obtain ⟨_, hu2_m⟩ := hxt_bnd (t + 1) u₂ (Nat.succ_pos t) htm hu2 huh2 ex2
  have hgap_le : ∀ p1 p2 : ℕ, 1 ≤ p1 → p1 ≤ u₁ → 1 ≤ p2 → u₂ ≤ h + 1 - p2 → p2 ≤ h → x (t + 1) - x t ≤ W - a p1 - a p2 := fun p1 p2 hp1 hu1_ge hp2 hu2_le hp2h => by
    have hlo := hle_mono p1 u₁ hp1 hu1_ge huh1; have hhi := hle_mono u₂ (h + 1 - p2) hu2 hu2_le (Nat.sub_le_of_le_add (by linarith))
    rw [hpal p2 hp2 hp2h] at hhi; have := Nat.sub_add_cancel (ha_le_W p2 hp2 hp2h); have := Nat.sub_add_cancel (le_of_lt (hx_mono t (t + 1) ht1 (Nat.lt_succ_self t) htm))
    exact Nat.le_sub_of_add_le (Nat.le_sub_of_add_le (by linarith))
  refine ⟨fun hk_eq => ?_, fun hk2 => ?_⟩
  · subst hk_eq; have h1 := hle_mono 1 u₁ le_rfl hu1 huh1; have h2 := hle_mono u₂ h hu2 huh2 le_rfl; have hp1 : a h = W - a 1 := by simpa using hpal 1 le_rfl hkh
    have := Nat.sub_add_cancel (ha_le_W 1 le_rfl hkh); have := Nat.sub_add_cancel (le_of_lt (hx_mono t (t + 1) ht1 (Nat.lt_succ_self t) htm)); linarith
  · rcases Nat.lt_or_ge t k with htk | hkt
    · refine ⟨t, ht1, Nat.le_sub_of_add_le (by linarith), hgap_le t (k - t) ht1 ht_u1 (Nat.le_sub_of_add_le (by linarith))
        (Nat.le_sub_of_add_le (by have := Nat.sub_add_cancel htm; have := Nat.sub_add_cancel (le_of_lt htk); linarith)) (le_trans (Nat.sub_le k t) hkh)⟩
    · refine ⟨1, le_rfl, Nat.le_sub_of_add_le (by linarith), ?_⟩
      have hb := hgap_le (k - 1) 1 (Nat.le_sub_of_add_le (by linarith)) (le_trans (Nat.sub_le k 1) (le_trans hkt ht_u1)) le_rfl (by simpa using huh2) (le_trans hk1 hkh)
      rwa [Nat.sub_sub, add_comm (a (k - 1)) (a 1), ← Nat.sub_sub] at hb
/-- **Exact mathematical identity:** Antitone odd-cofactor packing (`PF37-R1-GAP`, `0 Classical.choice`). -/
theorem antitone_cofactor_odd_packing {t A L U r : ℕ} (ht : 0 < t) (h2t : A ≤ 2 * t)
    (x q c : ℕ → ℕ) (hx_rng : ∀ i < r, L ≤ x i ∧ x i < L + A ∧ x i ≤ U) (hx_mul : ∀ i < r, x i = q i * c i)
    (hq_odd : ∀ i < r, q i % 2 = 1) (hc_odd : ∀ i < r, c i % 2 = 1) (hq_ge : ∀ i < r, t ≤ q i)
    (hqc : ∀ i < r, q i ≤ c i) (hq_mono : ∀ i j : ℕ, i < j → j < r → q i < q j) :
    (∀ i j : ℕ, i < j → j < r → c j + 2 ≤ c i) ∧ (1 ≤ r → r ≤ 1 + (U / t - t) / 4) ∧ (U < t * t → r = 0) := by
  have hc_anti : ∀ i j : ℕ, i < j → j < r → c j + 2 ≤ c i := fun i j hij hj => by
    have hi : i < r := lt_trans hij hj; have hq_step := odd_succ_le (hq_odd i hi) (hq_odd j hj) (hq_mono i j hij hj)
    have hc_lt : c j < c i := (Nat.lt_or_ge (c j) (c i)).elim id fun hci => by
      have h1 : q i * c i + 2 * c i = (q i + 2) * c i := by ring
      have h2 : (q i + 2) * c i ≤ q j * c j := le_trans (Nat.mul_le_mul_right (c i) hq_step) (Nat.mul_le_mul_left (q j) hci)
      have ht_c : t ≤ c i := le_trans (hq_ge i hi) (hqc i hi); have := (hx_rng i hi).1; have := (hx_rng j hj).2.1; rw [hx_mul i hi, hx_mul j hj] at *; linarith
    exact odd_succ_le (hc_odd j hj) (hc_odd i hi) hc_lt
  have hq_step_ge : ∀ i < r, t + 2 * i ≤ q i := fun i hi => by
    induction i with | zero => exact hq_ge 0 hi | succ m ih => have hm_lt := lt_trans (Nat.lt_succ_self m) hi; linarith [ih hm_lt, odd_succ_le (hq_odd m hm_lt) (hq_odd (m + 1) hi) (hq_mono m (m + 1) (Nat.lt_succ_self m) hi)]
  have hc_step_le : ∀ i < r, c i + 2 * i ≤ c 0 := fun i hi => by
    induction i with | zero => simp | succ m ih => have hm_lt := lt_trans (Nat.lt_succ_self m) hi; linarith [hc_anti m (m + 1) (Nat.lt_succ_self m) hi, ih hm_lt]
  refine ⟨hc_anti, fun hr1 => ?_, fun hUtt => (Nat.eq_zero_or_pos r).elim id fun hr0 => by
    have h0 : t * t ≤ x 0 := by rw [hx_mul 0 hr0]; exact Nat.mul_le_mul (hq_ge 0 hr0) (le_trans (hq_ge 0 hr0) (hqc 0 hr0))
    exact absurd (le_trans h0 (hx_rng 0 hr0).2.2) (Nat.not_le_of_gt hUtt)⟩
  have hr_lt : r - 1 < r := Nat.sub_lt hr1 (Nat.succ_pos 0)
  have hsum_le : t + 4 * (r - 1) ≤ c 0 := by linarith [hq_step_ge (r - 1) hr_lt, hqc (r - 1) hr_lt, hc_step_le (r - 1) hr_lt]
  have hdiv_le : t + 4 * (r - 1) ≤ U / t := (Nat.le_div_iff_mul_le ht).mpr (by rw [mul_comm]; exact le_trans (Nat.mul_le_mul (hq_ge 0 hr1) hsum_le) ((hx_mul 0 hr1) ▸ (hx_rng 0 hr1).2.2))
  have hr_div : r - 1 ≤ (U / t - t) / 4 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).mpr (by linarith [Nat.le_sub_of_add_le (by linarith : 4 * (r - 1) + t ≤ U / t)])
  linarith [Nat.sub_add_cancel hr1]
private theorem post_cubic_gen_aux {s A L U r : ℕ} (h2t : A ≤ 2 * genPrimeAt s) (hcubic : U < genPrimeAt s * genPrimeAt s * genPrimeAt s) (hr : 1 ≤ r) (x q c : ℕ → ℕ)
    (hx_rng : ∀ j < r, L ≤ x j ∧ x j < L + A ∧ x j ≤ U) (hx_mul : ∀ j < r, x j = q j * c j) (hq_odd : ∀ j < r, q j % 2 = 1) (hc_odd : ∀ j < r, c j % 2 = 1)
    (hq_lpf : ∀ j < r, 2 ≤ x j ∧ Nat.Prime (q j) ∧ (∀ d : ℕ, 2 ≤ d → d < q j → ¬ (d ∣ x j))) (hq_ge : ∀ j < r, genPrimeAt s ≤ q j) (hqc : ∀ j < r, q j ≤ c j)
    (hq_mono : ∀ i j : ℕ, i < j → j < r → q i < q j) :
    (∀ j < r, Nat.Prime (c j)) ∧ (∀ i < r, genPrimeAt (s + i) * genPrimeAt (s + 2 * r - 2 - i) ≤ U) ∧
    (q (r - 1) < c (r - 1) → ∀ i < r, genPrimeAt (s + i) * genPrimeAt (s + 2 * r - 1 - i) ≤ U) := by
  set t := genPrimeAt s; have hc_anti := (antitone_cofactor_odd_packing (genPrimeAt_prime s).pos h2t x q c hx_rng hx_mul hq_odd hc_odd hq_ge hqc hq_mono).1
  have hc_prime : ∀ j < r, Nat.Prime (c j) := fun j hj => by
    have hc2 : 2 ≤ c j := le_trans (genPrimeAt_prime s).two_le (le_trans (hq_ge j hj) (hqc j hj)); obtain ⟨hd2, hd_le, hd_dvd, hd_pr, _⟩ := minDiv_spec hc2
    exact (Nat.eq_or_lt_of_le hd_le).elim (fun e => e ▸ hd_pr) (fun hlt => by
      have hqd : q j ≤ minDiv (c j) := (Nat.lt_or_ge (minDiv (c j)) (q j)).elim (fun hltq => absurd (dvd_trans hd_dvd ⟨q j, by rw [mul_comm, ← hx_mul j hj]⟩) ((hq_lpf j hj).2.2 (minDiv (c j)) hd2 hltq)) id
      have hbad : t * t * t ≤ U := calc t * t * t = t * (t * t) := by ring
        _ ≤ q j * (minDiv (c j) * minDiv (c j)) := Nat.mul_le_mul (hq_ge j hj) (Nat.mul_le_mul (le_trans (hq_ge j hj) hqd) (le_trans (hq_ge j hj) hqd))
        _ ≤ q j * c j := Nat.mul_le_mul_left (q j) (minDiv_sq_le_of_lt hc2 hlt)
        _ ≤ U := (hx_mul j hj) ▸ (hx_rng j hj).2.2
      exact absurd hbad (Nat.not_le_of_gt hcubic))
  have hle_gp : ∀ u v : ℕ, genPrimeAt u ≤ genPrimeAt v → u ≤ v := fun u v huv => (le_or_gt u v).elim id fun hgt => absurd (genPrimeAt_strictMono hgt) (Nat.not_lt_of_ge huv)
  have hlt_gp : ∀ u v : ℕ, genPrimeAt u < genPrimeAt v → u < v := fun u v huv => (Nat.lt_or_ge u v).elim id fun hge => absurd huv (Nat.not_lt_of_ge (genPrimeAt_strictMono.monotone hge))
  have ha_step : ∀ i < r, ∀ a, genPrimeAt a = q i → s + i ≤ a := fun i hi a ha => by
    induction i generalizing a with | zero => exact hle_gp s a (ha ▸ hq_ge 0 hi) | succ m ih =>
      obtain ⟨am, ham⟩ := genPrimeAt_surj_prime (hq_lpf m (lt_trans (Nat.lt_succ_self m) hi)).2.1
      linarith [ih (lt_trans (Nat.lt_succ_self m) hi) am ham, hlt_gp am a (by rw [ham, ha]; exact hq_mono m (m + 1) (Nat.lt_succ_self m) hi)]
  have hb_step : ∀ d i : ℕ, i + d < r → ∀ b₁ b₂ : ℕ, genPrimeAt b₁ = c i → genPrimeAt b₂ = c (i + d) → b₂ + d ≤ b₁ := fun d => by
    induction d with | zero => intro i _ b₁ b₂ h1 h2; rw [Nat.add_zero] at h2; exact hle_gp b₂ b₁ (by rw [h1, h2]) | succ d' ih =>
      intro i hid b₁ b₂ h1 h2; obtain ⟨bm, hbm⟩ := genPrimeAt_surj_prime (hc_prime (i + d') (lt_trans (Nat.lt_succ_self _) hid))
      linarith [ih i (lt_trans (Nat.lt_succ_self _) hid) b₁ bm h1 hbm, hlt_gp b₂ bm (by rw [h2, hbm]; exact Nat.lt_of_lt_of_le (by norm_num : c (i + (d' + 1)) < c (i + (d' + 1)) + 2) (hc_anti (i + d') (i + (d' + 1)) (Nat.lt_succ_self _) hid))]
  have hpack : ∀ off : ℕ, (∀ ar br, genPrimeAt ar = q (r - 1) → genPrimeAt br = c (r - 1) → ar + off ≤ br) →
      ∀ i < r, genPrimeAt (s + i) * genPrimeAt (s + (r - 1) + off + (r - 1 - i)) ≤ U := fun off hoff i hi => by
    obtain ⟨ai, hai⟩ := genPrimeAt_surj_prime (hq_lpf i hi).2.1; obtain ⟨bi, hbi⟩ := genPrimeAt_surj_prime (hc_prime i hi)
    obtain ⟨ar, har⟩ := genPrimeAt_surj_prime (hq_lpf (r - 1) (Nat.sub_lt hr (Nat.succ_pos 0))).2.1; obtain ⟨br, hbr⟩ := genPrimeAt_surj_prime (hc_prime (r - 1) (Nat.sub_lt hr (Nat.succ_pos 0)))
    have hadd_r : i + (r - 1 - i) = r - 1 := Nat.add_sub_cancel' (Nat.le_pred_of_lt hi); have hbr' : genPrimeAt br = c (i + (r - 1 - i)) := by rw [hadd_r]; exact hbr
    have hbi_ge : s + (r - 1) + off + (r - 1 - i) ≤ bi := by linarith [ha_step (r - 1) (Nat.sub_lt hr (Nat.succ_pos 0)) ar har, hoff ar br har hbr, hb_step (r - 1 - i) i (by rw [hadd_r]; exact Nat.sub_lt hr (Nat.succ_pos 0)) bi br hbi hbr']
    exact le_trans (Nat.mul_le_mul (genPrimeAt_strictMono.monotone (ha_step i hi ai hai)) (genPrimeAt_strictMono.monotone hbi_ge)) (by rw [hai, hbi, ← hx_mul i hi]; exact (hx_rng i hi).2.2)
  refine ⟨hc_prime, fun i hi => ?_, fun hlt i hi => ?_⟩
  · have h1 := hpack 0 (fun ar br har hbr => hle_gp ar br (by rw [har, hbr]; exact hqc (r - 1) (Nat.sub_lt hr (Nat.succ_pos 0)))) i hi
    have := Nat.sub_add_cancel hr; have := Nat.sub_add_cancel (show i ≤ r - 1 from Nat.le_sub_of_add_le (by linarith))
    have := Nat.sub_add_cancel (show 2 ≤ s + 2 * r by linarith); have := Nat.sub_add_cancel (show i ≤ s + 2 * r - 2 by linarith)
    rwa [show s + (r - 1) + 0 + (r - 1 - i) = s + 2 * r - 2 - i by linarith] at h1
  · have h1 := hpack 1 (fun ar br har hbr => hlt_gp ar br (by rw [har, hbr]; exact hlt)) i hi
    have := Nat.sub_add_cancel hr; have := Nat.sub_add_cancel (show i ≤ r - 1 from Nat.le_sub_of_add_le (by linarith))
    have := Nat.sub_add_cancel (show 1 ≤ s + 2 * r by linarith); have := Nat.sub_add_cancel (show i ≤ s + 2 * r - 1 by linarith)
    rwa [show s + (r - 1) + 1 + (r - 1 - i) = s + 2 * r - 1 - i by linarith] at h1
/-- **Exact mathematical identity:** 0-based post-cubic prime-index packing + prime-square negative control (`PF37-03`). -/
theorem post_cubic_prime_index_packing {s A L U r : ℕ} (h2t : A ≤ 2 * nativePrimeAt s)
    (hcubic : U < nativePrimeAt s * nativePrimeAt s * nativePrimeAt s) (hr : 1 ≤ r) (x q c : ℕ → ℕ)
    (hx_rng : ∀ j < r, L ≤ x j ∧ x j < L + A ∧ x j ≤ U) (hx_mul : ∀ j < r, x j = q j * c j) (hq_odd : ∀ j < r, q j % 2 = 1) (hc_odd : ∀ j < r, c j % 2 = 1)
    (hq_lpf : ∀ j < r, 2 ≤ x j ∧ Nat.Prime (q j) ∧ (∀ d : ℕ, 2 ≤ d → d < q j → ¬ (d ∣ x j))) (hq_ge : ∀ j < r, nativePrimeAt s ≤ q j) (hqc : ∀ j < r, q j ≤ c j) (hq_mono : ∀ i j : ℕ, i < j → j < r → q i < q j) :
    (∀ j < r, Nat.Prime (c j)) ∧ (∀ i < r, nativePrimeAt (s + i) * nativePrimeAt (s + 2 * r - 2 - i) ≤ U) ∧
    (nativePrimeAt 1 = 3 ∧ nativePrimeAt 2 = 5 ∧ nativePrimeAt (1 + 0) * nativePrimeAt (1 + 2 * 1 - 2 - 0) ≤ 9 ∧ ¬ (nativePrimeAt (1 + 0) * nativePrimeAt (1 + 2 * 1 - 1 - 0) ≤ 9)) := by
  have hg := post_cubic_gen_aux (genPrimeAt_eq_nativePrimeAt s ▸ h2t) (genPrimeAt_eq_nativePrimeAt s ▸ hcubic) hr x q c hx_rng hx_mul hq_odd hc_odd hq_lpf (fun j hj => genPrimeAt_eq_nativePrimeAt s ▸ hq_ge j hj) hqc hq_mono
  have h1 : nativePrimeAt 1 = 3 := (genPrimeAt_eq_nativePrimeAt 1).symm; have h2 : nativePrimeAt 2 = 5 := (genPrimeAt_eq_nativePrimeAt 2).symm
  exact ⟨hg.1, fun i hi => by simpa [genPrimeAt_eq_nativePrimeAt] using hg.2.1 i hi, h1, h2, by rw [h1], by rw [h1, h2]; norm_num⟩
/-- **Exact mathematical identity:** 0-based post-cubic strict-mix (`q < c`) prime-index packing (`PF37-03`). -/
theorem post_cubic_prime_index_packing_strict_mix {s A L U r : ℕ} (h2t : A ≤ 2 * nativePrimeAt s)
    (hcubic : U < nativePrimeAt s * nativePrimeAt s * nativePrimeAt s) (hr : 1 ≤ r) (x q c : ℕ → ℕ)
    (hx_rng : ∀ j < r, L ≤ x j ∧ x j < L + A ∧ x j ≤ U) (hx_mul : ∀ j < r, x j = q j * c j) (hq_odd : ∀ j < r, q j % 2 = 1) (hc_odd : ∀ j < r, c j % 2 = 1)
    (hq_lpf : ∀ j < r, 2 ≤ x j ∧ Nat.Prime (q j) ∧ (∀ d : ℕ, 2 ≤ d → d < q j → ¬ (d ∣ x j))) (hq_ge : ∀ j < r, nativePrimeAt s ≤ q j) (hqc : ∀ j < r, q j ≤ c j)
    (hq_mono : ∀ i j : ℕ, i < j → j < r → q i < q j) (hmix : q (r - 1) < c (r - 1)) :
    ∀ i < r, nativePrimeAt (s + i) * nativePrimeAt (s + 2 * r - 1 - i) ≤ U := by
  have hg := post_cubic_gen_aux (genPrimeAt_eq_nativePrimeAt s ▸ h2t) (genPrimeAt_eq_nativePrimeAt s ▸ hcubic) hr x q c hx_rng hx_mul hq_odd hc_odd hq_lpf (fun j hj => genPrimeAt_eq_nativePrimeAt s ▸ hq_ge j hj) hqc hq_mono
  exact fun i hi => by simpa [genPrimeAt_eq_nativePrimeAt] using hg.2.2 hmix i hi
def nMaxHorizon (A δ L : ℕ) : ℕ := Nat.sqrt (A * (L - 1) + δ - 1)
/-- **Conditional receiver:** Continuous wave-to-wave handoff `N_max(A, δ) ≥ B - 1` → Legendre on `[A, N_max]`. -/
theorem wave_to_wave_handoff_legendre {A B δ L : ℕ} (hA2 : 2 ≤ A) (_hAB : A < B) (hδ : δ < A) (hL : 1 ≤ L)
    (hhandoff : (B - 1) * (B - 1) + 1 ≤ A * (L - 1) + δ) (hlive : ∀ j : ℕ, 1 ≤ j → j < L → ¬ waveIsDead A δ j) :
    B - 1 ≤ nMaxHorizon A δ L ∧ ∀ N : ℕ, A ≤ N → N ≤ nMaxHorizon A δ L →
      let j := ((N * N + 1 - δ) + A - 1) / A
      1 ≤ j ∧ j < L ∧ N * N < j * A + δ ∧ (j + 1) * A + δ ≤ (N + 1) * (N + 1) ∧ (∃ p : ℕ, Nat.Prime p ∧ N * N < p ∧ p < (N + 1) * (N + 1)) := by
  have h1 : 1 ≤ A * (L - 1) + δ := le_trans (Nat.le_add_left 1 _) hhandoff
  refine ⟨Nat.le_sqrt.mpr (Nat.le_sub_of_add_le (by linarith)), fun N hAN hN_max => ?_⟩
  have hN_add : N * N + 1 ≤ A * (L - 1) + δ := by linarith [Nat.le_sqrt.mp hN_max, Nat.sub_add_cancel h1]
  have hδ_le : δ ≤ N * N + 1 := by nlinarith
  set m := N * N + 1 - δ; set j := (m + A - 1) / A; have hm_eq : m + δ = N * N + 1 := Nat.sub_add_cancel hδ_le
  have hm1 : 1 ≤ m := by nlinarith [Nat.le_mul_self N]
  have hA_pos : 0 < A := by linarith
  have hsub_mA := Nat.sub_add_cancel (by linarith : 1 ≤ m + A); have hj1 : 1 ≤ j := (Nat.le_div_iff_mul_le hA_pos).mpr (by linarith)
  have hmulL : L * A = A * (L - 1) + A := by rw [mul_comm, ← Nat.mul_add_one, Nat.sub_add_cancel hL]
  have hjL : j < L := (Nat.div_lt_iff_lt_mul hA_pos).mpr (by linarith)
  have hdm : j * A + (m + A - 1) % A = m + A - 1 := by rw [mul_comm]; exact Nat.div_add_mod (m + A - 1) A
  have hjA_lo : N * N < j * A + δ := by have := Nat.mod_lt (m + A - 1) hA_pos; linarith
  have hmul : j * A ≤ m + A - 1 := by rw [mul_comm]; exact Nat.mul_div_le (m + A - 1) A
  have hjA_step : (j + 1) * A = j * A + A := by ring
  have hN_sq : (N + 1) * (N + 1) = N * N + 2 * N + 1 := by ring
  have hjA_hi : (j + 1) * A + δ ≤ (N + 1) * (N + 1) := by linarith
  exact ⟨hj1, hjL, hjA_lo, hjA_hi, live_frame_to_legendre hjA_lo hjA_hi (hlive j hj1 hjL)⟩
def sqResidues (A : ℕ) : Finset ℕ := (Finset.range A).image (fun n => (n * n) % A)
def sqDisp (A δ r : ℕ) : ℕ := 1 + (δ + A - 1 - r) % A
def sqPhaseMinDisp (A : ℕ) (S : Finset ℕ) (r : ℕ) (hS : S.Nonempty) : ℕ := S.inf' hS (fun δ => sqDisp A δ r)
def squarePhaseDisplacement (A : ℕ) (S : Finset ℕ) (hS : S.Nonempty) (hR : (sqResidues A).Nonempty) : ℕ :=
  (sqResidues A).sup' hR (fun r => sqPhaseMinDisp A S r hS)
private theorem exists_mem_eq_inf'_nat : ∀ (S : Finset ℕ) (hS : S.Nonempty) (f : ℕ → ℕ), ∃ a ∈ S, f a = S.inf' hS f := by
  intro S hS f; induction S using Finset.induction_on with | empty => exact absurd hS Finset.not_nonempty_empty | @insert x s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs; exact ⟨x, Finset.mem_insert_self x ∅, by simp⟩
    obtain ⟨a, ha, hfa⟩ := ih hs; rw [Finset.inf'_insert hs]
    rcases le_total (f x) (s.inf' hs f) with hle | hge; exact ⟨x, Finset.mem_insert_self x s, (min_eq_left hle).symm⟩
    exact ⟨a, Finset.mem_insert_of_mem ha, by rw [min_eq_right hge, hfa]⟩
/-- **Conditional receiver:** Square-phase displacement `D_□(A, S)` bound, zero-loss frame index, & placement receiver. -/
theorem square_phase_displacement_placement {A D_S : ℕ} (hA : 0 < A) (S : Finset ℕ) (hS : S.Nonempty)
    (hSA : ∀ δ ∈ S, δ < A) (hR : (sqResidues A).Nonempty) (hDS : ∀ r ∈ sqResidues A, ∃ δ ∈ S, sqDisp A δ r ≤ D_S) :
    squarePhaseDisplacement A S hS hR ≤ D_S ∧ ∀ N : ℕ, A ≤ N → ∃ δ ∈ S, let r := (N * N) % A; let d := sqDisp A δ r
      1 ≤ d ∧ d ≤ squarePhaseDisplacement A S hS hR ∧ A ∣ (N * N + d - δ) ∧ (N * N + d - δ) / A = ((N * N + 1 - δ) + A - 1) / A ∧
      (A + squarePhaseDisplacement A S hS hR ≤ 2 * N + 1 → ¬ waveIsDead A δ ((N * N + d - δ) / A) →
        ∃ p : ℕ, Nat.Prime p ∧ N * N < p ∧ p < (N + 1) * (N + 1)) := by
  refine ⟨Finset.sup'_le hR _ fun r hr => let ⟨δ, hδS, hδD⟩ := hDS r hr; le_trans (Finset.inf'_le (fun d => sqDisp A d r) hδS) hδD, fun N hAN => ?_⟩
  set r := (N * N) % A; have hr_mem : r ∈ sqResidues A := Finset.mem_image.mpr ⟨N % A, Finset.mem_range.mpr (Nat.mod_lt N hA), by rw [← Nat.mul_mod]⟩
  obtain ⟨δ, hδS, hδ_eq⟩ := exists_mem_eq_inf'_nat S hS (fun d => sqDisp A d r); refine ⟨δ, hδS, ?_⟩; dsimp only; set d := sqDisp A δ r
  have hr_lt : r < A := Nat.mod_lt (N * N) hA; have hd_ge1 : 1 ≤ d := Nat.le_add_right 1 _
  have hd_le_D : d ≤ squarePhaseDisplacement A S hS hR := hδ_eq ▸ Finset.le_sup' (fun r' => sqPhaseMinDisp A S r' hS) hr_mem
  have hd_le_A : d ≤ A := by have := Nat.mod_lt (δ + A - 1 - r) hA; dsimp only [d, sqDisp]; linarith
  have hδ_lt : δ < A := hSA δ hδS; have hδ_le_NN : δ ≤ N * N := le_trans (le_of_lt hδ_lt) (le_trans hAN (Nat.le_mul_self N))
  have hrem_eq : (δ + A - 1 - r) % A = if r < δ then δ - 1 - r else δ + A - 1 - r := by
    have hr_le : r ≤ A - 1 := Nat.le_pred_of_lt hr_lt; have := Nat.sub_add_cancel hA
    rcases lt_or_ge r δ with hlt | hge
    · have := Nat.sub_add_cancel (show 1 ≤ δ from by linarith); have := Nat.sub_add_cancel (show r ≤ δ - 1 by linarith)
      have := Nat.sub_add_cancel (show 1 ≤ δ + A by linarith); have := Nat.sub_add_cancel (show r ≤ δ + A - 1 by linarith)
      rw [ite_eq_left hlt, show δ + A - 1 - r = (δ - 1 - r) + A by linarith, Nat.add_mod_right, Nat.mod_eq_of_lt (by linarith [Nat.sub_le (δ - 1) r])]
    · have := Nat.sub_add_cancel (show 1 ≤ δ + A by linarith); have := Nat.sub_add_cancel (show r ≤ δ + A - 1 by linarith)
      rw [ite_eq_right (Nat.not_lt.mpr hge)]; exact Nat.mod_eq_of_lt (by linarith)
  have hdm : (N * N) / A * A + r = N * N := by rw [mul_comm]; exact Nat.div_add_mod (N * N) A
  have hd_add : N * N + d - δ = (if r < δ then (N * N) / A else (N * N) / A + 1) * A := by
    rcases lt_or_ge r δ with hlt | hge
    · rw [ite_eq_left hlt]; unfold d sqDisp; rw [hrem_eq, ite_eq_left hlt]
      have := Nat.sub_add_cancel (show 1 ≤ δ from by linarith); have := Nat.sub_add_cancel (show r ≤ δ - 1 by linarith); have := Nat.sub_add_cancel (show δ ≤ N * N + (1 + (δ - 1 - r)) by linarith); linarith
    · rw [ite_eq_right (Nat.not_lt.mpr hge)]; unfold d sqDisp; rw [hrem_eq, ite_eq_right (Nat.not_lt.mpr hge)]
      have := Nat.sub_add_cancel (show 1 ≤ δ + A by linarith); have := Nat.sub_add_cancel (show r ≤ δ + A - 1 by linarith); have := Nat.sub_add_cancel (show δ ≤ N * N + (1 + (δ + A - 1 - r)) by linarith); linarith
  have hdvd : A ∣ (N * N + d - δ) := ⟨_, by rw [hd_add, mul_comm]⟩
  have hdiv_eq : (N * N + d - δ) / A = ((N * N + 1 - δ) + A - 1) / A := by
    set j := (N * N + d - δ) / A; have hj_mul : j * A = N * N + d - δ := Nat.div_mul_cancel hdvd
    have := Nat.sub_add_cancel (show δ ≤ N * N + 1 from le_trans hδ_le_NN (Nat.le_add_right _ 1))
    have := Nat.sub_add_cancel (show 1 ≤ N * N + 1 - δ + A by linarith); have := Nat.sub_add_cancel (show δ ≤ N * N + d by linarith)
    have := Nat.sub_add_cancel (show 1 ≤ A from hA)
    exact le_antisymm (Nat.le_div_iff_mul_le hA |>.mpr (by linarith)) (Nat.lt_succ_iff.mp (Nat.div_lt_iff_lt_mul hA |>.mpr (by linarith)))
  refine ⟨hd_ge1, hd_le_D, hdvd, hdiv_eq, fun hplace hlive => ?_⟩
  set j := (N * N + d - δ) / A; have hjm : j * A = N * N + d - δ := Nat.div_mul_cancel hdvd
  have hj_eq : j * A + δ = N * N + d := by have := Nat.sub_add_cancel (show δ ≤ N * N + d by linarith); linarith
  exact live_frame_to_legendre (by linarith) (by linarith [(by ring : (j + 1) * A = j * A + A), (by ring : (N + 1) * (N + 1) = N * N + 2 * N + 1)]) hlive
private def maxPrimeBelow : ℕ → ℕ | 0 => 0 | n + 1 => if 2 ≤ n ∧ minDiv n = n then n else maxPrimeBelow n
private theorem maxPrimeBelow_spec : ∀ n : ℕ, 3 ≤ n → let p := maxPrimeBelow n; p < n ∧ Nat.Prime p ∧ (∀ q : ℕ, Nat.Prime q → q < n → q ≤ p) := by
  intro n hn; induction n with | zero => exact absurd hn (by norm_num) | succ m ih =>
    unfold maxPrimeBelow; by_cases hc : 2 ≤ m ∧ minDiv m = m
    · rw [ite_eq_left hc]; exact ⟨Nat.lt_succ_self m, hc.2 ▸ (minDiv_spec hc.1).2.2.2.1, fun q _ hqm => Nat.lt_succ_iff.mp hqm⟩
    · rw [ite_eq_right hc]; rcases Nat.eq_or_lt_of_le (Nat.succ_le_iff.mp hn) with hm2 | hm3
      · have hm2' : 2 = m := Nat.succ.inj hm2; subst hm2'; exact absurd ⟨le_rfl, rfl⟩ hc
      · obtain ⟨h1, h2, h3⟩ := ih (Nat.lt_of_succ_lt_succ hm3); refine ⟨Nat.lt_succ_of_lt h1, h2, fun q hq hqm => ?_⟩
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hqm) with rfl | hlt
        · have hmin : minDiv q = q := (Nat.eq_or_lt_of_le (minDiv_spec hq.two_le).2.1).elim id fun hlt2 =>
            absurd (minDiv_spec hq.two_le).2.2.1 (fun hd => (hq.eq_one_or_self_of_dvd (minDiv q) hd).elim (minDiv_spec hq.two_le).2.2.2.1.ne_one (fun e => Nat.lt_irrefl q (by rw [e] at hlt2; exact hlt2)))
          exact absurd ⟨hq.two_le, hmin⟩ hc
        · exact h3 q hq hlt
/-- **Conditional receiver:** `∀ p prime, (nextPrime p - p)^2 ≤ 4 * p` implies Legendre (`0 Classical.choice`). -/
theorem sq_gap_le_4p_implies_legendre (hgap : ∀ p : ℕ, Nat.Prime p → ∃ q : ℕ, Nat.Prime q ∧ p < q ∧ (q - p) * (q - p) ≤ 4 * p)
    {N : ℕ} (hN : 2 ≤ N) : ∃ q : ℕ, Nat.Prime q ∧ N * N < q ∧ q < (N + 1) * (N + 1) := by
  obtain ⟨hp_lt, hp_pr, hp_max⟩ := maxPrimeBelow_spec (N * N) (by nlinarith); set p := maxPrimeBelow (N * N)
  obtain ⟨q, hq_pr, hlt_pq, hsq⟩ := hgap p hp_pr
  have hNN_le_q : N * N ≤ q := (Nat.lt_or_ge q (N * N)).elim (fun hlt => absurd (hp_max q hq_pr hlt) (Nat.not_le_of_gt hlt_pq)) id
  have hNN_lt_q : N * N < q := (Nat.eq_or_lt_of_le hNN_le_q).elim (fun heq => (hq_pr.eq_one_or_self_of_dvd N ⟨N, heq.symm⟩).elim
    (fun h1 => by linarith) (fun hN_eq => by have h1 : N * 1 < N * N := Nat.mul_lt_mul_of_pos_left hN (by linarith); rw [mul_one, heq, ← hN_eq] at h1; exact absurd h1 (Nat.lt_irrefl _))) id
  have hdiff_lt : q - p < 2 * N := (Nat.lt_or_ge (q - p) (2 * N)).elim id fun hge => absurd (le_trans (Nat.mul_le_mul hge hge) hsq) (Nat.not_le_of_gt (by nlinarith))
  have := Nat.sub_add_cancel (le_of_lt hlt_pq); exact ⟨q, hq_pr, hNN_lt_q, by nlinarith⟩
/-- **Exact mathematical identity:** Exact pronic frame endpoints partitioning `(N^2, (N+1)^2)`. -/
theorem pronic_frame_endpoints (N : ℕ) :
    waveInterval N 1 N = Finset.Ico (N * N + 1) (N * (N + 1) + 1) ∧ waveInterval N 1 (N + 1) = Finset.Ico (N * (N + 1) + 1) ((N + 1) * (N + 1)) ∧
    Disjoint (waveInterval N 1 N) (waveInterval N 1 (N + 1)) ∧ waveInterval N 1 N ∪ waveInterval N 1 (N + 1) = Finset.Ioo (N * N) ((N + 1) * (N + 1)) := by
  have h1 : waveInterval N 1 N = Finset.Ico (N * N + 1) (N * (N + 1) + 1) := by unfold waveInterval; rw [show (N + 1) * N + 1 = N * (N + 1) + 1 by ring]
  have h2 : waveInterval N 1 (N + 1) = Finset.Ico (N * (N + 1) + 1) ((N + 1) * (N + 1)) := by unfold waveInterval; rw [show (N + 1) * N + 1 = N * (N + 1) + 1 by ring, show (N + 1 + 1) * N + 1 = (N + 1) * (N + 1) by ring]
  refine ⟨h1, h2, by rw [h1, h2]; exact Finset.disjoint_left.mpr fun _ hx₁ hx₂ => Nat.not_le_of_gt (Finset.mem_Ico.mp hx₁).2 (Finset.mem_Ico.mp hx₂).1, ?_⟩
  rw [h1, h2]; ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioo]
  exact ⟨fun h => h.elim (fun ⟨a, b⟩ => ⟨a, by nlinarith⟩) (fun ⟨a, b⟩ => ⟨by nlinarith, b⟩), fun ⟨a, b⟩ => (lt_or_ge x (N * (N + 1) + 1)).elim (fun h => Or.inl ⟨a, h⟩) (fun h => Or.inr ⟨h, b⟩)⟩
/-- **Conditional receiver:** Unit-shifted frame `I_{N,1}(N)` / `I_{N,1}(N+1)` implies Legendre & Oppermann. -/
theorem unit_shifted_frame_legendre_and_oppermann {N : ℕ} (hN : 2 ≤ N) :
    (¬ waveIsDead N 1 N → ∃ p : ℕ, Nat.Prime p ∧ N * N < p ∧ p < N * (N + 1) ∧ p < (N + 1) * (N + 1)) ∧
    (¬ waveIsDead N 1 N → ¬ waveIsDead N 1 (N + 1) →
      (∃ p₁ : ℕ, Nat.Prime p₁ ∧ N * N < p₁ ∧ p₁ < N * (N + 1)) ∧ (∃ p₂ : ℕ, Nat.Prime p₂ ∧ N * (N + 1) < p₂ ∧ p₂ < (N + 1) * (N + 1))) := by
  have hnp_pronic : ¬ Nat.Prime (N * (N + 1)) := fun hp =>
    (hp.eq_one_or_self_of_dvd N (dvd_mul_right N (N + 1))).elim (fun h1 => by linarith)
      (fun heq => by have hlt : N * 1 < N * (N + 1) := Nat.mul_lt_mul_of_pos_left (by linarith) (by linarith); rw [mul_one, ← heq] at hlt; exact Nat.lt_irrefl N hlt)
  have hfirst : ¬ waveIsDead N 1 N → ∃ p : ℕ, Nat.Prime p ∧ N * N < p ∧ p < N * (N + 1) ∧ p < (N + 1) * (N + 1) := fun hlive => by
    obtain ⟨p, hpI, hpP⟩ := waveInterval_exists_prime hlive; rw [(pronic_frame_endpoints N).1, Finset.mem_Ico] at hpI
    exact ⟨p, hpP, hpI.1, (Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hpI.2)).elim (fun heq => absurd (heq ▸ hpP) hnp_pronic) id, by nlinarith⟩
  refine ⟨hfirst, fun hl1 hl2 => ⟨let ⟨p₁, hp1, ha, hb, _⟩ := hfirst hl1; ⟨p₁, hp1, ha, hb⟩, ?_⟩⟩
  obtain ⟨p₂, hpI, hpP⟩ := waveInterval_exists_prime hl2; rw [(pronic_frame_endpoints N).2.1, Finset.mem_Ico] at hpI; exact ⟨p₂, hpP, hpI.1, hpI.2⟩
end
end ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
