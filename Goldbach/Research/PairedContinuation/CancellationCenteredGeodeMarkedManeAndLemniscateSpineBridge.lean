module
public import LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker
public import LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge
public import Goldbach.Research.PairedContinuation.SpeciesResolvedFussGeodeAndCototientBoundaryBridge
public import Goldbach.Research.PairedContinuation.KFlexpCrossoversAndKlein4Mod12Bridge
public import Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
import Goldbach.Research.PairedContinuation.NonSingletonMacroStripAndPrefixSufficiencyBridge
public import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
set_option autoImplicit false
namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CancellationCenteredGeodeMarkedManeAndLemniscateSpineBridge
open scoped BigOperators
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker (ProperFlicker HeadRough)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge
  (headOnlyMinAnchor minKorialLength headOnlyMinAnchor_two_three_separation)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SpeciesResolvedFussGeodeAndCototientBoundaryBridge
  (risingProd factorial_mul_risingProd)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KFlexpCrossoversAndKlein4Mod12Bridge (kFlexp)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge (korial)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NonSingletonMacroStripAndPrefixSufficiencyBridge
  (CurvWall curvature_wall_N1M_15811)
@[expose] public section
theorem rationalSlope_mirrored_phase_shift_allDepth (q0 u0 b c β_q β_u m : ℤ) :
    let T : ℤ := c * q0 + b * u0
    (∀ j : ℤ, c * (q0 + b * j) + b * (u0 - c * j) = T) ∧
    (b * β_q ≡ -q0 [ZMOD m] → c * β_u ≡ u0 [ZMOD m] → b * c * (β_u - β_q) ≡ T [ZMOD m]) ∧
    (b * β_q ≡ -q0 [ZMOD m] → c * β_u ≡ u0 [ZMOD m] → IsCoprime (b * c) m → (m ∣ T ↔ β_u ≡ β_q [ZMOD m])) := by
  dsimp only
  have hshift : b * β_q ≡ -q0 [ZMOD m] → c * β_u ≡ u0 [ZMOD m] → b * c * (β_u - β_q) ≡ c * q0 + b * u0 [ZMOD m] := by
    intro hq hu; obtain ⟨k1, hk1⟩ := Int.modEq_iff_dvd.mp hq; obtain ⟨k2, hk2⟩ := Int.modEq_iff_dvd.mp hu
    rw [Int.modEq_iff_dvd]
    exact ⟨b * k2 - c * k1, by calc (c * q0 + b * u0) - b * c * (β_u - β_q) = b * (u0 - c * β_u) - c * (-q0 - b * β_q) := by ring
      _ = m * (b * k2 - c * k1) := by rw [hk2, hk1]; ring⟩
  refine ⟨fun _ => by ring, hshift, fun hq hu hcop => ?_⟩
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (hshift hq hu); obtain ⟨x, y, hxy⟩ := hcop; rw [Int.modEq_iff_dvd]
  refine ⟨fun ⟨t, ht⟩ => ?_, fun ⟨r, hr⟩ => ⟨k - b * c * r, by
    calc c * q0 + b * u0 = ((c * q0 + b * u0) - b * c * (β_u - β_q)) - b * c * (β_q - β_u) := by ring
      _ = m * (k - b * c * r) := by rw [hk, hr]; ring⟩⟩
  have hbc : b * c * (β_q - β_u) = m * (k - t) := by
    calc b * c * (β_q - β_u) = ((c * q0 + b * u0) - b * c * (β_u - β_q)) - (c * q0 + b * u0) := by ring
      _ = m * (k - t) := by rw [hk, ht]; ring
  exact ⟨x * (k - t) + y * (β_q - β_u), by
    calc β_q - β_u = (x * (b * c) + y * m) * (β_q - β_u) := by rw [hxy, one_mul]
      _ = x * (b * c * (β_q - β_u)) + m * (y * (β_q - β_u)) := by ring
      _ = m * (x * (k - t) + y * (β_q - β_u)) := by rw [hbc]; ring⟩
theorem rationalSlope_guarded_reduced_clock (q0 b : ℤ) (m : ℕ) (hm : 0 < m) :
    let g : ℕ := Nat.gcd b.natAbs m
    ((¬ ((g : ℤ) ∣ q0)) → ∀ j : ℤ, ¬ ((m : ℤ) ∣ q0 + b * j)) ∧
    (∀ j1 j2 : ℤ, (m : ℤ) ∣ q0 + b * j1 → (m : ℤ) ∣ q0 + b * j2 → ((m / g : ℕ) : ℤ) ∣ j1 - j2) ∧
    (∀ j k : ℤ, (m : ℤ) ∣ q0 + b * j → (m : ℤ) ∣ q0 + b * (j + k * ((m / g : ℕ) : ℤ))) := by
  dsimp only; set g : ℕ := Nat.gcd b.natAbs m
  have hg_pos := Nat.gcd_pos_of_pos_right b.natAbs hm
  have hg_neZ : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg_pos)
  have hgm : (g : ℤ) * ((m / g : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right b.natAbs m)
  have hgb_nat : (g : ℤ) * ((b.natAbs / g : ℕ) : ℤ) = (b.natAbs : ℤ) := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left b.natAbs m)
  obtain ⟨σ, hσ, hσsq⟩ : ∃ σ : ℤ, b = σ * (b.natAbs : ℤ) ∧ σ * σ = 1 :=
    (Int.natAbs_eq b).elim (fun h => ⟨1, by rw [one_mul]; exact h, by ring⟩) (fun h => ⟨-1, by rw [neg_one_mul]; exact h, by ring⟩)
  have hgb : (g : ℤ) ∣ b := ⟨σ * ((b.natAbs / g : ℕ) : ℤ), by
    calc b = σ * (b.natAbs : ℤ) := hσ
      _ = σ * ((g : ℤ) * ((b.natAbs / g : ℕ) : ℤ)) := by rw [← hgb_nat]
      _ = (g : ℤ) * (σ * ((b.natAbs / g : ℕ) : ℤ)) := by ring⟩
  refine ⟨fun hng j hmj => ?_, fun j1 j2 h1 h2 => ?_, fun j k hj => ?_⟩
  · have hsub := Int.dvd_sub (dvd_trans ⟨((m / g : ℕ) : ℤ), hgm.symm⟩ hmj) (dvd_mul_of_dvd_left hgb j)
    rw [show q0 + b * j - b * j = q0 by ring] at hsub; exact hng hsub
  · obtain ⟨t, ht⟩ : (m : ℤ) ∣ b * (j1 - j2) := by
      have hsub := Int.dvd_sub h1 h2; rwa [show (q0 + b * j1) - (q0 + b * j2) = b * (j1 - j2) by ring] at hsub
    have hbez : (1 : ℤ) = ((b.natAbs / g : ℕ) : ℤ) * Nat.gcdA (b.natAbs / g) (m / g) +
        ((m / g : ℕ) : ℤ) * Nat.gcdB (b.natAbs / g) (m / g) := by
      have h := Nat.gcd_eq_gcd_ab (b.natAbs / g) (m / g); rw [(Nat.coprime_div_gcd_div_gcd hg_pos).gcd_eq_one, Nat.cast_one] at h; exact h
    have hred : ((b.natAbs / g : ℕ) : ℤ) * (j1 - j2) = ((m / g : ℕ) : ℤ) * (σ * t) := mul_left_cancel₀ hg_neZ (by
      calc (g : ℤ) * (((b.natAbs / g : ℕ) : ℤ) * (j1 - j2)) = (σ * σ) * (((g : ℤ) * ((b.natAbs / g : ℕ) : ℤ)) * (j1 - j2)) := by rw [hσsq]; ring
        _ = σ * (b * (j1 - j2)) := by
          rw [hgb_nat]; conv_rhs => rw [hσ]
          ring
        _ = (g : ℤ) * (((m / g : ℕ) : ℤ) * (σ * t)) := by rw [ht, ← hgm]; ring)
    exact ⟨σ * t * Nat.gcdA (b.natAbs / g) (m / g) + (j1 - j2) * Nat.gcdB (b.natAbs / g) (m / g), by
      calc j1 - j2 = (1 : ℤ) * (j1 - j2) := (one_mul _).symm
        _ = (((b.natAbs / g : ℕ) : ℤ) * (j1 - j2)) * Nat.gcdA (b.natAbs / g) (m / g) +
              ((m / g : ℕ) : ℤ) * ((j1 - j2) * Nat.gcdB (b.natAbs / g) (m / g)) := by rw [hbez]; ring
        _ = ((m / g : ℕ) : ℤ) * (σ * t * Nat.gcdA (b.natAbs / g) (m / g) + (j1 - j2) * Nat.gcdB (b.natAbs / g) (m / g)) := by rw [hred]; ring⟩
  · obtain ⟨q, hq⟩ := hgb
    have hsum := dvd_add hj (⟨q * k, by calc b * (k * ((m / g : ℕ) : ℤ)) = ((g : ℤ) * ((m / g : ℕ) : ℤ)) * (q * k) := by rw [hq]; ring
      _ = (m : ℤ) * (q * k) := by rw [hgm]⟩ : (m : ℤ) ∣ b * (k * ((m / g : ℕ) : ℤ)))
    rwa [show (q0 + b * j) + b * (k * ((m / g : ℕ) : ℤ)) = q0 + b * (j + k * ((m / g : ℕ) : ℤ)) by ring] at hsum
theorem rationalSlope_resonant_phase_union_count (j0 J m β_q β_u : ℕ) :
    let I := Finset.Ico j0 (j0 + J)
    let L := I.filter (fun j => j % m = β_q % m); let U := I.filter (fun j => j % m = β_u % m)
    (β_u % m = β_q % m → L ∪ U = L ∧ (L ∪ U).card = L.card) ∧
    (β_u % m ≠ β_q % m → Disjoint L U ∧ (L ∪ U).card = L.card + U.card) := by
  dsimp only; refine ⟨fun heq => ?_, fun hne => ?_⟩
  · have hLU : (Finset.Ico j0 (j0 + J)).filter (fun j => j % m = β_u % m) = (Finset.Ico j0 (j0 + J)).filter (fun j => j % m = β_q % m) := by rw [heq]
    rw [hLU, Finset.union_self]; exact ⟨rfl, rfl⟩
  · have hd : Disjoint ((Finset.Ico j0 (j0 + J)).filter (fun j => j % m = β_q % m)) ((Finset.Ico j0 (j0 + J)).filter (fun j => j % m = β_u % m)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h2.symm.trans h1)
    exact ⟨hd, Finset.card_union_of_disjoint hd⟩
theorem rationalSlope_joint_head_filter_transport (S : Finset ℕ) (q u : ℕ → ℕ)
    (P_head : ℕ → Prop) [DecidablePred P_head] (a U : ℕ) (hS : ∀ j ∈ S, a ≤ q j * u j ∧ q j * u j ≤ U ∧ q j ≤ u j) :
    let S' := S.filter (fun j => P_head (q j) ∧ P_head (u j))
    S' ⊆ S ∧ S' = S.filter (P_head ∘ q) ∩ S.filter (P_head ∘ u) ∧
    (∀ j ∈ S', a ≤ q j * u j ∧ q j * u j ≤ U ∧ q j ≤ u j ∧ P_head (q j) ∧ P_head (u j)) := by
  dsimp only; refine ⟨Finset.filter_subset _ S, ?_, fun j hj => ?_⟩
  · ext j; simp only [Finset.mem_filter, Finset.mem_inter, Function.comp_apply]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, ⟨h1, h3⟩⟩, fun ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ => ⟨h1, h2, h3⟩⟩
  · obtain ⟨hjS, hq, hu⟩ := Finset.mem_filter.mp hj; obtain ⟨h1, h2, h3⟩ := hS j hjS; exact ⟨h1, h2, h3, hq, hu⟩
end
public section
inductive OrderedTree : Type | node (children : List OrderedTree) : OrderedTree
private def OrderedTree.isLeaf : OrderedTree → Bool | .node [] => true | .node (_ :: _) => false
mutual
  def postorderCut : OrderedTree → Option (List (ℕ × List OrderedTree) × ℕ) | .node cs => postorderCutList cs
  def postorderCutList : List OrderedTree → Option (List (ℕ × List OrderedTree) × ℕ)
    | [] => none
    | t :: rest => match postorderCut t with
        | some (p, k) => some ((0, rest) :: p, k)
        | none => match postorderCutList rest with
            | none => some ([], 1) | some ([], k) => some ([], k + 1)
            | some ((l, right) :: p, k) => some ((l + 1, right) :: p, k)
end
def postorderReinsert : List (ℕ × List OrderedTree) → ℕ → OrderedTree
  | [], k => OrderedTree.node (List.replicate k (OrderedTree.node []))
  | (l, right) :: p, k => OrderedTree.node (List.replicate l (OrderedTree.node []) ++ postorderReinsert p k :: right)
def postorderReplaceLeaf : List (ℕ × List OrderedTree) → OrderedTree
  | [] => OrderedTree.node []
  | (l, right) :: p => OrderedTree.node (List.replicate l (OrderedTree.node []) ++ postorderReplaceLeaf p :: right)
private theorem postorderCut_node (cs : List OrderedTree) : postorderCut (OrderedTree.node cs) = postorderCutList cs := by simp only [postorderCut]
private theorem postorderCutList_nil : postorderCutList [] = none := by simp only [postorderCutList]
private theorem postorderCut_leaf : postorderCut (OrderedTree.node []) = none := by rw [postorderCut_node, postorderCutList_nil]
private theorem postorderCutList_cons (t : OrderedTree) (rest : List OrderedTree) :
    postorderCutList (t :: rest) = match postorderCut t with
      | some (p, k) => some ((0, rest) :: p, k)
      | none => match postorderCutList rest with
          | none => some ([], 1) | some ([], k) => some ([], k + 1)
          | some ((l, right) :: p, k) => some ((l + 1, right) :: p, k) := by simp only [postorderCutList]
private theorem postorderCutList_replicate_leaf : ∀ k : ℕ, 1 ≤ k → postorderCutList (List.replicate k (OrderedTree.node [])) = some ([], k)
  | 0, hk => False.elim (Nat.not_lt_zero 0 hk)
  | 1, _ => by change postorderCutList [OrderedTree.node []] = some ([], 1); rw [postorderCutList_cons, postorderCut_leaf, postorderCutList_nil]
  | k + 2, _ => by rw [List.replicate_succ, postorderCutList_cons, postorderCut_leaf, postorderCutList_replicate_leaf (k + 1) (Nat.succ_pos k)]
private theorem postorderCutList_replicate_append (t : OrderedTree) (right : List OrderedTree) (p : List (ℕ × List OrderedTree)) (k : ℕ)
    (hcut : postorderCut t = some (p, k)) : ∀ l : ℕ, postorderCutList (List.replicate l (OrderedTree.node []) ++ t :: right) = some ((l, right) :: p, k)
  | 0 => by change postorderCutList (t :: right) = some ((0, right) :: p, k); rw [postorderCutList_cons, hcut]
  | l + 1 => by rw [List.replicate_succ, List.cons_append, postorderCutList_cons, postorderCut_leaf, postorderCutList_replicate_append t right p k hcut l]
private theorem postorderCut_postorderReinsert_aux : ∀ (p : List (ℕ × List OrderedTree)) (k : ℕ), 1 ≤ k → postorderCut (postorderReinsert p k) = some (p, k)
  | [], k, hk => by rw [postorderReinsert, postorderCut_node]; exact postorderCutList_replicate_leaf k hk
  | (l, right) :: p, k, hk => by rw [postorderReinsert, postorderCut_node]; exact postorderCutList_replicate_append (postorderReinsert p k) right p k (postorderCut_postorderReinsert_aux p k hk) l
private theorem postorderCutList_sound_aux : ∀ (n : ℕ) (cs : List OrderedTree), sizeOf cs ≤ n →
    (cs = [] → postorderCutList cs = none) ∧
    (cs ≠ [] → ∃ p k, postorderCutList cs = some (p, k) ∧ 1 ≤ k ∧ postorderReinsert p k = OrderedTree.node cs) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro cs hsz; refine ⟨fun h => by rw [h, postorderCutList_nil], fun hne => ?_⟩
    cases cs with | nil => exact False.elim (hne rfl) | cons t rest =>
      cases t with | node children => cases children with
      | nil => cases rest with
        | nil => exact ⟨[], 1, by rw [postorderCutList_cons, postorderCut_leaf, postorderCutList_nil], le_rfl, rfl⟩
        | cons r rs =>
          obtain ⟨p, k, hcut_r, hk1, hrein_r⟩ := (ih (sizeOf (r :: rs)) (by simp at hsz ⊢; linarith) (r :: rs) le_rfl).2 (fun h => by cases h)
          cases p with
          | nil =>
            have hreq : r :: rs = List.replicate k (OrderedTree.node []) := OrderedTree.node.inj hrein_r.symm
            exact ⟨[], k + 1, by rw [postorderCutList_cons, postorderCut_leaf, hcut_r], Nat.succ_pos k, by rw [postorderReinsert, List.replicate_succ, ← hreq]⟩
          | cons head tail =>
            rcases head with ⟨l, right⟩
            have hreq : r :: rs = List.replicate l (OrderedTree.node []) ++ postorderReinsert tail k :: right := OrderedTree.node.inj hrein_r.symm
            exact ⟨(l + 1, right) :: tail, k, by rw [postorderCutList_cons, postorderCut_leaf, hcut_r], hk1, by rw [postorderReinsert, List.replicate_succ, List.cons_append, ← hreq]⟩
      | cons c cs' =>
        obtain ⟨p, k, hcut_c, hk1, hrein_c⟩ := (ih (sizeOf (c :: cs')) (by simp at hsz ⊢; linarith [Nat.zero_le (sizeOf rest)]) (c :: cs') le_rfl).2 (fun h => by cases h)
        refine ⟨(0, rest) :: p, k, by rw [postorderCutList_cons, postorderCut_node, hcut_c], hk1, ?_⟩
        rw [postorderReinsert]; change OrderedTree.node (postorderReinsert p k :: rest) = _; rw [hrein_c]
private theorem append_cons_inj {α : Type} : ∀ (xs : List α) {a b : α} {ys : List α}, xs ++ a :: ys = xs ++ b :: ys → a = b
  | [], _, _, _, h => (List.cons.inj h).1
  | _ :: xs, _, _, _, h => append_cons_inj xs (List.cons.inj h).2
theorem postorderCut_bijection :
    (∀ t : OrderedTree, postorderCut t = none ↔ t = OrderedTree.node []) ∧
    (∀ (t : OrderedTree) (p : List (ℕ × List OrderedTree)) (k : ℕ), postorderCut t = some (p, k) → 1 ≤ k ∧ postorderReinsert p k = t) ∧
    (∀ (p : List (ℕ × List OrderedTree)) (k : ℕ), 1 ≤ k → postorderCut (postorderReinsert p k) = some (p, k)) ∧
    (∀ t : OrderedTree, t ≠ OrderedTree.node [] → ∃ p k, postorderCut t = some (p, k) ∧ 1 ≤ k ∧ postorderReinsert p k = t) ∧
    (∀ (p : List (ℕ × List OrderedTree)) (k : ℕ), 1 ≤ k → postorderReplaceLeaf p ≠ postorderReinsert p k) := by
  have hTree : ∀ t : OrderedTree, t ≠ OrderedTree.node [] → ∃ p k, postorderCut t = some (p, k) ∧ 1 ≤ k ∧ postorderReinsert p k = t := fun t ht => by
    cases t with | node cs =>
      obtain ⟨p, k, hc, hk, hr⟩ := (postorderCutList_sound_aux (sizeOf cs) cs le_rfl).2 (fun h => ht (by rw [h]))
      exact ⟨p, k, by rw [postorderCut_node]; exact hc, hk, hr⟩
  have hneq : ∀ (p : List (ℕ × List OrderedTree)) (k : ℕ), 1 ≤ k → postorderReplaceLeaf p ≠ postorderReinsert p k := by
    intro p; induction p with
    | nil => intro k hk h; cases k with
      | zero => exact Nat.not_lt_zero 0 hk
      | succ k' => rw [postorderReplaceLeaf, postorderReinsert, List.replicate_succ] at h; cases (OrderedTree.node.inj h)
    | cons hd p' ih =>
      rcases hd with ⟨l, right⟩; intro k hk h; rw [postorderReplaceLeaf, postorderReinsert] at h
      exact ih k hk (append_cons_inj (List.replicate l (OrderedTree.node [])) (OrderedTree.node.inj h))
  refine ⟨fun t => ⟨fun h => ?_, fun h => by rw [h, postorderCut_leaf]⟩, fun t p k h => ?_, postorderCut_postorderReinsert_aux, hTree, hneq⟩
  · cases t with | node cs => cases cs with | nil => rfl | cons c cs' =>
      obtain ⟨_, _, hc, _, _⟩ := hTree (OrderedTree.node (c :: cs')) (fun he => by cases (OrderedTree.node.inj he)); rw [hc] at h; cases h
  · cases t with | node cs => cases cs with
    | nil => rw [postorderCut_leaf] at h; cases h
    | cons c cs' =>
      obtain ⟨p', k', hc, hk, hr⟩ := hTree (OrderedTree.node (c :: cs')) (fun he => by cases (OrderedTree.node.inj he)); rw [hc] at h; injection h with hpair
      have hp : p' = p := congrArg Prod.fst hpair; have hk' : k' = k := congrArg Prod.snd hpair; subst hp; subst hk'; exact ⟨hk, hr⟩
end
@[expose] public section
private theorem binom_icc_expand (D : ℕ) (t : ℕ → ℚ) (u v : ℚ) :
    (∑ k ∈ Finset.Icc 2 D, t k * (u + v) ^ k * v ^ (D - k)) =
      ∑ j ∈ Finset.range (D + 1), (∑ k ∈ Finset.Icc 2 D, (Nat.choose k j : ℚ) * t k) * u ^ j * v ^ (D - j) := by
  have hbin : ∀ k ∈ Finset.Icc 2 D, t k * (u + v) ^ k * v ^ (D - k) =
      ∑ j ∈ Finset.range (D + 1), (Nat.choose k j : ℚ) * t k * u ^ j * v ^ (D - j) := fun k hk => by
    have hkD := (Finset.mem_Icc.mp hk).2
    calc t k * (u + v) ^ k * v ^ (D - k) = (t k * v ^ (D - k)) * ∑ j ∈ Finset.range (k + 1), u ^ j * v ^ (k - j) * (Nat.choose k j : ℚ) := by rw [add_pow]; ring
      _ = ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℚ) * t k * u ^ j * v ^ (D - j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
            have hexp : (k - j) + (D - k) = D - j := Nat.eq_sub_of_add_eq
              (by have := Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hj)); have := Nat.sub_add_cancel hkD; linarith)
            calc t k * v ^ (D - k) * (u ^ j * v ^ (k - j) * (Nat.choose k j : ℚ)) = (Nat.choose k j : ℚ) * t k * u ^ j * (v ^ (k - j) * v ^ (D - k)) := by ring
              _ = (Nat.choose k j : ℚ) * t k * u ^ j * v ^ (D - j) := by rw [← pow_add, hexp]
      _ = ∑ j ∈ Finset.range (D + 1), (Nat.choose k j : ℚ) * t k * u ^ j * v ^ (D - j) :=
            Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkD)) fun j _ hjk => by
              rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le (Nat.le_of_not_lt fun h' => hjk (Finset.mem_range.mpr h'))), Nat.cast_zero, zero_mul, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl hbin, Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_mul, ← Finset.sum_mul]
theorem cancellation_centered_mixed_degree (D : ℕ) (t : ℕ → ℚ) :
    let T : ℚ := ∑ k ∈ Finset.Icc 2 D, t k
    let M : ℕ → ℚ := fun j => ∑ k ∈ Finset.Icc 2 D, (Nat.choose k j : ℚ) * t k; let d : ℚ := 1 - M 1
    (∀ h : ℚ, 1 + (∑ k ∈ Finset.Icc 2 D, t k * (1 + h) ^ k) - (1 + h) = T - d * h + ∑ j ∈ Finset.Icc 2 D, M j * h ^ j) ∧
    (d ≠ 0 → T ≠ 0 → ∀ W : ℚ,
      (1 + (∑ k ∈ Finset.Icc 2 D, t k * (1 + (T / d) * W) ^ k) = 1 + (T / d) * W) ↔
        W = 1 + ∑ j ∈ Finset.Icc 2 D, (M j * T ^ (j - 1) / d ^ j) * W ^ j) ∧
    (∀ W : ℚ, (∑ k ∈ Finset.Icc 2 D, t k * (d + T * W) ^ k * d ^ (D - k)) - T * W * d ^ (D - 1) =
        T * ((1 - W) * d ^ D + ∑ j ∈ Finset.Icc 2 D, M j * T ^ (j - 1) * W ^ j * d ^ (D - j))) := by
  dsimp only; set T : ℚ := ∑ k ∈ Finset.Icc 2 D, t k
  set M : ℕ → ℚ := fun j => ∑ k ∈ Finset.Icc 2 D, (Nat.choose k j : ℚ) * t k; set d : ℚ := 1 - M 1
  have hM0 : M 0 = T := Finset.sum_congr rfl fun _ _ => by rw [Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hsmall : D < 2 → Finset.Icc 2 D = ∅ ∧ T = 0 ∧ d = 1 := fun hD => by
    have hemp := Finset.Icc_eq_empty (Nat.not_le_of_gt hD)
    exact ⟨hemp, by change ∑ k ∈ Finset.Icc 2 D, t k = 0; simp only [hemp, Finset.sum_empty],
      by change 1 - ∑ k ∈ Finset.Icc 2 D, (Nat.choose k 1 : ℚ) * t k = 1; simp only [hemp, Finset.sum_empty, sub_zero]⟩
  have hsplit : ∀ (D' : ℕ) (f : ℕ → ℚ), (∑ j ∈ Finset.range (D' + 3), f j) = f 0 + f 1 + ∑ j ∈ Finset.Icc 2 (D' + 2), f j := fun D' f => by
    have hsh : (∑ j ∈ Finset.range (D' + 1), f (j + 2)) = ∑ j ∈ Finset.Icc 2 (D' + 2), f j :=
      Finset.sum_bij (fun j _ => j + 2) (fun j hj => Finset.mem_Icc.mpr ⟨Nat.le_add_left 2 j, by have := Finset.mem_range.mp hj; linarith⟩)
        (fun _ _ _ _ heq => by linarith)
        (fun y hy => ⟨y - 2, Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hy).2; have := Nat.sub_add_cancel (Finset.mem_Icc.mp hy).1; linarith),
          Nat.sub_add_cancel (Finset.mem_Icc.mp hy).1⟩) (fun _ _ => rfl)
    rw [Finset.sum_range_succ' f (D' + 2), Finset.sum_range_succ' (fun j => f (j + 1)) (D' + 1)]
    have hcong : (∑ j ∈ Finset.range (D' + 1), f (j + 1 + 1)) = ∑ j ∈ Finset.range (D' + 1), f (j + 2) := rfl
    rw [hcong, hsh]; ring
  have hexp : ∀ h : ℚ, 1 + (∑ k ∈ Finset.Icc 2 D, t k * (1 + h) ^ k) - (1 + h) = T - d * h + ∑ j ∈ Finset.Icc 2 D, M j * h ^ j := fun h => by
    rcases Nat.lt_or_ge D 2 with hD | hD
    · obtain ⟨hemp, hT0, hd1⟩ := hsmall hD; simp only [hemp, Finset.sum_empty, hT0, hd1]; ring
    · obtain ⟨D', rfl⟩ : ∃ D', D = D' + 2 := ⟨D - 2, (Nat.sub_add_cancel hD).symm⟩
      have hb := binom_icc_expand (D' + 2) t h 1; simp only [one_pow, mul_one] at hb; rw [add_comm h 1] at hb
      change (∑ k ∈ Finset.Icc 2 (D' + 2), t k * (1 + h) ^ k) = ∑ j ∈ Finset.range (D' + 3), M j * h ^ j at hb
      rw [hb, hsplit D' (fun j => M j * h ^ j), hM0, pow_zero, mul_one, pow_one, show d = 1 - M 1 from rfl]; ring
  refine ⟨hexp, fun hd hT W => ?_, fun W => ?_⟩
  · have hterm : (∑ j ∈ Finset.Icc 2 D, M j * ((T / d) * W) ^ j) = T * ∑ j ∈ Finset.Icc 2 D, (M j * T ^ (j - 1) / d ^ j) * W ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
      have hTj : T ^ j = T * T ^ (j - 1) := by rw [← pow_succ', Nat.sub_add_cancel (le_trans (by norm_num : 1 ≤ 2) (Finset.mem_Icc.mp hj).1)]
      rw [mul_pow, div_pow, hTj]; ring
    have hfac : 1 + (∑ k ∈ Finset.Icc 2 D, t k * (1 + (T / d) * W) ^ k) - (1 + (T / d) * W) =
        T * (1 - W + ∑ j ∈ Finset.Icc 2 D, (M j * T ^ (j - 1) / d ^ j) * W ^ j) := by
      have hdc : d * ((T / d) * W) = T * W := by rw [← mul_assoc, mul_div_cancel₀ T hd]
      rw [hexp ((T / d) * W), hterm, hdc]; ring
    exact ⟨fun heq => by have := (mul_eq_zero.mp (by rw [← hfac]; linarith : T * _ = 0)).resolve_left hT; linarith,
      fun hW => by
        have hz : 1 + (∑ k ∈ Finset.Icc 2 D, t k * (1 + (T / d) * W) ^ k) - (1 + (T / d) * W) = 0 := by
          rw [hfac, show 1 - W + ∑ j ∈ Finset.Icc 2 D, (M j * T ^ (j - 1) / d ^ j) * W ^ j = 0 by linarith, mul_zero]
        linarith⟩
  · rcases Nat.lt_or_ge D 2 with hD | hD
    · obtain ⟨hemp, hT0, _⟩ := hsmall hD; simp only [hemp, Finset.sum_empty, hT0]; ring
    · obtain ⟨D', rfl⟩ : ∃ D', D = D' + 2 := ⟨D - 2, (Nat.sub_add_cancel hD).symm⟩
      have hb := binom_icc_expand (D' + 2) t (T * W) d; rw [add_comm (T * W) d] at hb
      change (∑ k ∈ Finset.Icc 2 (D' + 2), t k * (d + T * W) ^ k * d ^ (D' + 2 - k)) = ∑ j ∈ Finset.range (D' + 3), M j * (T * W) ^ j * d ^ (D' + 2 - j) at hb
      have htail : (∑ j ∈ Finset.Icc 2 (D' + 2), M j * (T * W) ^ j * d ^ (D' + 2 - j)) = T * ∑ j ∈ Finset.Icc 2 (D' + 2), M j * T ^ (j - 1) * W ^ j * d ^ (D' + 2 - j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
        rw [mul_pow, show T ^ j = T * T ^ (j - 1) by rw [← pow_succ', Nat.sub_add_cancel (le_trans (by norm_num : 1 ≤ 2) (Finset.mem_Icc.mp hj).1)]]; ring
      rw [hb, hsplit D' (fun j => M j * (T * W) ^ j * d ^ (D' + 2 - j)), hM0, Nat.sub_zero, pow_zero, mul_one, pow_one,
        show D' + 2 - 1 = D' + 1 by rfl, htail, show d ^ (D' + 2) = d * d ^ (D' + 1) by rw [pow_succ']]
      calc T * (d * d ^ (D' + 1)) + M 1 * (T * W) * d ^ (D' + 1) +
            T * ∑ j ∈ Finset.Icc 2 (D' + 2), M j * T ^ (j - 1) * W ^ j * d ^ (D' + 2 - j) - T * W * d ^ (D' + 1)
          = T * (d * d ^ (D' + 1)) + (M 1 - 1) * (T * W * d ^ (D' + 1)) + T * ∑ j ∈ Finset.Icc 2 (D' + 2), M j * T ^ (j - 1) * W ^ j * d ^ (D' + 2 - j) := by ring
        _ = T * ((1 - W) * (d * d ^ (D' + 1)) + ∑ j ∈ Finset.Icc 2 (D' + 2), M j * T ^ (j - 1) * W ^ j * d ^ (D' + 2 - j)) := by
            rw [show M 1 - 1 = -d by change M 1 - 1 = -(1 - M 1); ring]; ring
theorem geometric_face_factor (S : ℚ) (k : ℕ) : (S - 1) * (∑ j ∈ Finset.range k, S ^ j) = S ^ k - 1 := by
  induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
theorem geode_division_receiver (G H : ℚ) (h : (1 - H) * G = 1) : G = 1 + G * H := by linarith
theorem hidden_geode_at_cancellation (G M : ℚ) (hd : 1 - M ≠ 0) (h : (1 - M) * G = 1) : G = 1 / (1 - M) := (eq_div_iff hd).2 (by rw [mul_comm]; exact h)
theorem centered_cubic_cleared (t₂ t₃ w : ℚ) :
    let T := t₂ + t₃; let d := 1 - 2 * t₂ - 3 * t₃
    T * w * d ^ 2 - t₂ * (d + T * w) ^ 2 * d - t₃ * (d + T * w) ^ 3 =
      T * ((w - 1) * d ^ 3 - (t₂ + 3 * t₃) * T * w ^ 2 * d - t₃ * T ^ 2 * w ^ 3) := by dsimp only; ring
end
public section
def signedStrideKFlexp (H b D : ℤ) (F : ℕ) : ℤ := b * ∏ j ∈ Finset.range (F - 1), (H + b - ((j : ℤ) + 1) * D)
theorem signedStrideKFlexp_one (H b D : ℤ) : signedStrideKFlexp H b D 1 = b := by simp [signedStrideKFlexp]
theorem signedStrideKFlexp_step (H b D : ℤ) (F : ℕ) :
    signedStrideKFlexp H b D (F + 2) = signedStrideKFlexp H b D (F + 1) * (H + b - ((F : ℤ) + 1) * D) := by
  simp only [signedStrideKFlexp, Nat.add_sub_cancel, show F + 2 - 1 = F + 1 by rw [show F + 2 = (F + 1) + 1 by ring, Nat.add_sub_cancel], Finset.prod_range_succ]; ring
theorem signedStrideKFlexp_eq_nat_korial {H b F : ℕ} (hF : 1 ≤ F) (hle : F - 1 ≤ H + b) :
    signedStrideKFlexp (H : ℤ) (b : ℤ) 1 F = (b : ℤ) * (korial (H + b + 1 - F) (F - 1) : ℤ) := by
  set m := F - 1; have hle' : m ≤ H + b := hle
  have hstart : H + b + 1 - F = H + b - m := by rw [(Nat.sub_add_cancel hF).symm]; exact Nat.succ_sub_succ (H + b) m
  unfold signedStrideKFlexp korial; rw [hstart]
  change (b : ℤ) * (∏ j ∈ Finset.range m, ((H : ℤ) + (b : ℤ) - ((j : ℤ) + 1) * 1)) = (b : ℤ) * ((∏ i ∈ Finset.range m, (H + b - m + i) : ℕ) : ℤ)
  rw [Nat.cast_prod]; congr 1
  refine Finset.prod_bij (fun j _ => m - 1 - j)
    (fun j hj => Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le (m - 1) j) (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le j) (Finset.mem_range.mp hj)) (Nat.succ_pos 0))))
    (fun _ hj1 _ hj2 heq => by have := Nat.sub_add_cancel (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj1)); have := Nat.sub_add_cancel (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj2)); linarith)
    (fun i hi => ⟨m - 1 - i, Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le (m - 1) i) (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le i) (Finset.mem_range.mp hi)) (Nat.succ_pos 0))),
      Nat.sub_eq_of_eq_add (by have := Nat.sub_add_cancel (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)); linarith)⟩)
    (fun j hj => by
      have hjm := Finset.mem_range.mp hj
      have hnat : (H + b - m + (m - 1 - j)) + (j + 1) = H + b := by
        have := Nat.sub_add_cancel hle'; have := Nat.sub_add_cancel (Nat.le_sub_one_of_lt hjm)
        have := Nat.sub_add_cancel (lt_of_le_of_lt (Nat.zero_le j) hjm); linarith
      have hint := congrArg (fun x : ℕ => (x : ℤ)) hnat; simp only [Nat.cast_add, Nat.cast_one] at hint ⊢; linarith)
theorem signedStrideKFlexp_eq_nat_kFlexp {H b F : ℕ} (hF : 2 ≤ F) (hle : F - 1 ≤ H + b) :
    signedStrideKFlexp (H : ℤ) (b : ℤ) 1 F = (b : ℤ) * (kFlexp (H + b - 1) (F - 2) : ℤ) := by
  have hF1 : 1 ≤ F := le_trans (by norm_num) hF; rw [signedStrideKFlexp_eq_nat_korial hF1 hle]; congr 1; unfold kFlexp
  have hlen : F - 2 + 1 = F - 1 := by have := Nat.sub_add_cancel hF; have := Nat.sub_add_cancel hF1; linarith
  have hF_eq : F = (F - 1) + 1 := (Nat.sub_add_cancel hF1).symm
  have hbase : H + b - 1 - (F - 2) = H + b + 1 - F := by
    rw [Nat.sub_sub, show 1 + (F - 2) = F - 1 by linarith]
    calc H + b - (F - 1) = (H + b + 1) - ((F - 1) + 1) := (Nat.succ_sub_succ (H + b) (F - 1)).symm
      _ = H + b + 1 - F := by rw [← hF_eq]
  rw [hlen, hbase]
theorem tutrank_unary_factor (a u : ℕ) : a.factorial * risingProd a u = (a + u).factorial := factorial_mul_risingProd a u
theorem grade_readout {ι κ : Type} [DecidableEq κ] (I : Finset ι) (H : Finset κ) (grade : ι → κ) (w : ι → ℚ) (f : κ → ℚ)
    (cover : ∀ i ∈ I, grade i ∈ H) : (∑ i ∈ I, w i * f (grade i)) = ∑ h ∈ H, (∑ i ∈ I, if grade i = h then w i else 0) * f h := by
  simp only [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single (grade i)]
  · simp only [↓reduceIte]
  · intro _ _ hb; simp only [Ne.symm hb, ↓reduceIte, zero_mul]
  · intro hn; exact (hn (cover i hi)).elim
theorem grade_readout_pow_step {ι κ : Type} [DecidableEq κ] (I : Finset ι) (H : Finset κ) (grade : ι → κ) (w : ι → ℚ) (f : κ → ℚ) (n : ℕ)
    (cover : ∀ i ∈ I, grade i ∈ H) :
    ((∑ i ∈ I, w i * (f (grade i)) ^ n) = ∑ h ∈ H, (∑ i ∈ I, if grade i = h then w i else 0) * (f h) ^ n) ∧
    ((∑ i ∈ I, (w i * f (grade i)) * (f (grade i)) ^ n) = ∑ h ∈ H, (∑ i ∈ I, if grade i = h then w i else 0) * (f h) ^ (n + 1)) := by
  refine ⟨grade_readout I H grade w (fun h => (f h) ^ n) cover, ?_⟩
  calc (∑ i ∈ I, (w i * f (grade i)) * (f (grade i)) ^ n) = ∑ i ∈ I, w i * (f (grade i)) ^ (n + 1) := Finset.sum_congr rfl fun i _ => by rw [pow_succ']; ring
    _ = ∑ h ∈ H, (∑ i ∈ I, if grade i = h then w i else 0) * (f h) ^ (n + 1) := grade_readout I H grade w (fun h => (f h) ^ (n + 1)) cover
theorem euler_grades (F M : ℤ) : (2 + M - F) - (1 + M) + F = 1 := by ring
theorem contraction_residual (x s fx ρ : ℚ) (hρ : ρ < 1) (hlip : |fx - s| ≤ ρ * |x - s|) : |x - s| ≤ |x - fx| / (1 - ρ) := by
  have ht := abs_sub_le x fx s; exact (le_div_iff₀ (sub_pos.mpr hρ)).2 (by linarith)
theorem contraction_perturbation (x y z ρ B : ℚ) (hρ : ρ < 1) (h1 : |x - z| ≤ B) (h2 : |z - y| ≤ ρ * |x - y|) : |x - y| ≤ B / (1 - ρ) := by
  have ht := abs_sub_le x z y; exact (le_div_iff₀ (sub_pos.mpr hρ)).2 (by linarith)
theorem reciprocal_quintic_chart (x : ℚ) (hx : x ^ 5 + x = 32) : (x / 2) ^ 5 = 1 - (x / 2) / 16 := by
  linarith only [hx, show (x / 2) ^ 5 = x ^ 5 / 32 by ring]
theorem geode_g8_chiral_loss_175_245_and_A24_pole_controls :
    (175 = 5 ^ 2 * 7 ∧ 245 = 5 * 7 ^ 2 ∧ 175 % 4 = 3 ∧ 245 % 4 = 1) ∧
    (∀ f : ℕ → ℚ, (∑ x ∈ ({175, 245} : Finset ℕ), (if x = 175 then (-1 : ℚ) else 1) * f 2) = 0) ∧
    signedStrideKFlexp (-5) 2 3 4 = -1296 ∧ (1 : ℚ) - 1 = 0 ∧ (1 : ℚ) / (1 - 1 / 12) = 12 / 11 := by
  refine ⟨by norm_num, fun f => ?_, ?_, by norm_num, by norm_num⟩
  · rw [Finset.sum_pair (by norm_num : (175 : ℕ) ≠ 245)]; simp only [↓reduceIte, show (245 : ℕ) ≠ 175 by norm_num]; ring
  · unfold signedStrideKFlexp; rw [show 4 - 1 = 3 by norm_num, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]; norm_num
def lemniscateFactorPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 2 n).filter (fun d => d ∣ n ∧ d * d ≤ n)).image (fun d => (d, n / d))
theorem mem_lemniscateFactorPairs_iff {n d q : ℕ} : (d, q) ∈ lemniscateFactorPairs n ↔ 2 ≤ d ∧ d ≤ q ∧ d * q = n := by
  unfold lemniscateFactorPairs; constructor
  · intro h; obtain ⟨d', hd', heq⟩ := Finset.mem_image.mp h
    have hd_eq : d' = d := congrArg Prod.fst heq; have hq_eq : n / d' = q := congrArg Prod.snd heq; subst hd_eq; subst hq_eq
    obtain ⟨hIcc, hdvd, hsq⟩ := Finset.mem_filter.mp hd'
    have hd2 := (Finset.mem_Icc.mp hIcc).1; have hmul := Nat.mul_div_cancel' hdvd
    exact ⟨hd2, le_of_mul_le_mul_left (by rw [hmul]; exact hsq) (lt_of_lt_of_le (Nat.succ_pos 1) hd2), hmul⟩
  · rintro ⟨hd2, hdq, hmul⟩
    have hdn : d ≤ n := by rw [← hmul]; exact le_trans (Nat.le_of_eq (Nat.mul_one d).symm) (Nat.mul_le_mul_left d (le_trans (le_trans (Nat.le_succ 1) hd2) hdq))
    exact Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd2, hdn⟩, ⟨q, hmul.symm⟩,
      by rw [← hmul]; exact Nat.mul_le_mul_left d hdq⟩, by rw [← hmul, Nat.mul_div_right q (lt_of_lt_of_le (Nat.succ_pos 1) hd2)]⟩
private theorem eq_natSqrt_of_mul_self {n d : ℕ} (h : d * d = n) : d = Nat.sqrt n :=
  (le_or_gt (Nat.sqrt n) d).elim (le_antisymm (Nat.le_sqrt.mpr (le_of_eq h))) fun hlt => False.elim (by
    have h2 := Nat.mul_le_mul (Nat.succ_le_of_lt hlt) (Nat.succ_le_of_lt hlt); have h3 := Nat.sqrt_le n
    have h4 : (d + 1) * (d + 1) = d * d + 2 * d + 1 := by ring
    linarith)
theorem natSqrt_mul_self_iff_isSquare (n : ℕ) : Nat.sqrt n * Nat.sqrt n = n ↔ IsSquare n :=
  ⟨fun h => ⟨Nat.sqrt n, h.symm⟩, fun ⟨_, hr⟩ => by rw [← eq_natSqrt_of_mul_self hr.symm, hr]⟩
theorem lemniscateFactorPairs_burnside_card {n : ℕ} (hn : 2 ≤ n) :
    2 * (lemniscateFactorPairs n).card + 2 = (Nat.divisors n).card + if Nat.sqrt n * Nat.sqrt n = n then 1 else 0 := by
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.succ_pos 1) hn; have hn0 : n ≠ 0 := Nat.ne_of_gt hn_pos
  let P := (Nat.divisors n).filter (fun d => 2 ≤ d ∧ d < n); let L := P.filter (fun d => d * d ≤ n); let U := P.filter (fun d => n ≤ d * d)
  have hdisj_P : Disjoint ({1, n} : Finset ℕ) P := Finset.disjoint_left.mpr fun d hd1 hd2 => by
    obtain ⟨_, hd2', hdn⟩ := Finset.mem_filter.mp hd2
    rcases Finset.mem_insert.mp hd1 with rfl | h1; · linarith
    · rw [Finset.mem_singleton.mp h1] at hdn; exact Nat.lt_irrefl n hdn
  have hunion_P : ({1, n} : Finset ℕ) ∪ P = Nat.divisors n := by
    ext d; simp only [P, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Nat.mem_divisors]
    refine ⟨fun h => h.elim (fun h1 => h1.elim (fun e => e.symm ▸ ⟨one_dvd n, hn0⟩) (fun e => e.symm ▸ ⟨dvd_refl n, hn0⟩)) And.left, fun ⟨hdvd, _⟩ => ?_⟩
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => by rcases hdvd with ⟨k, hk⟩; rw [h0, Nat.zero_mul] at hk; exact hn0 hk
    exact (eq_or_lt_of_le hd1).elim (fun e => Or.inl (Or.inl e.symm)) fun hd2 =>
      (eq_or_lt_of_le (Nat.le_of_dvd hn_pos hdvd)).elim (fun e => Or.inl (Or.inr e)) fun hlt => Or.inr ⟨⟨hdvd, hn0⟩, hd2, hlt⟩
  have hdiv_card : (Nat.divisors n).card = 2 + P.card := by
    rw [← hunion_P, Finset.card_union_of_disjoint hdisj_P, Finset.card_pair (Nat.ne_of_lt (lt_of_lt_of_le (Nat.lt_succ_self 1) hn))]
  have hL_eq : L = (Finset.Icc 2 n).filter (fun d => d ∣ n ∧ d * d ≤ n) := by
    ext d; simp only [L, P, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    exact ⟨fun ⟨⟨⟨hd, _⟩, hd2, hlt⟩, hsq⟩ => ⟨⟨hd2, Nat.le_of_lt hlt⟩, hd, hsq⟩,
      fun ⟨⟨hd2, _⟩, hd, hsq⟩ => ⟨⟨⟨hd, hn0⟩, hd2, by have := Nat.mul_le_mul_left d hd2; linarith⟩, hsq⟩⟩
  have hc_pairs : (lemniscateFactorPairs n).card = L.card := by
    unfold lemniscateFactorPairs; rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), ← hL_eq]
  have hLU_union : L ∪ U = P := by
    ext d; simp only [L, U, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun hd => (le_total (d * d) n).elim (fun h => Or.inl ⟨hd, h⟩) (fun h => Or.inr ⟨hd, h⟩)⟩
  have hc_eq : (L ∩ U).card = if Nat.sqrt n * Nat.sqrt n = n then 1 else 0 := by
    have hLU_inter : ∀ d, d ∈ L ∩ U ↔ d ∈ P ∧ d * d = n := fun d => by
      simp only [L, U, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨⟨hP, h1⟩, ⟨_, h2⟩⟩ => ⟨hP, le_antisymm h1 h2⟩, fun ⟨hP, e⟩ => ⟨⟨hP, le_of_eq e⟩, ⟨hP, le_of_eq e.symm⟩⟩⟩
    match (inferInstance : Decidable (Nat.sqrt n * Nat.sqrt n = n)) with
    | Decidable.isTrue hsq =>
      have hs2 : 2 ≤ Nat.sqrt n := (Nat.lt_or_ge (Nat.sqrt n) 2).elim (fun hlt => False.elim (by have h1 := Nat.le_of_lt_succ hlt; have := Nat.mul_le_mul h1 h1; linarith)) id
      have hset : L ∩ U = {Nat.sqrt n} := by
        ext d; rw [hLU_inter, Finset.mem_singleton]; simp only [P, Finset.mem_filter, Nat.mem_divisors]
        exact ⟨fun ⟨_, hdd⟩ => eq_natSqrt_of_mul_self hdd, fun e => by subst e; exact ⟨⟨⟨⟨Nat.sqrt n, hsq.symm⟩, hn0⟩, hs2, by have := Nat.mul_le_mul_left (Nat.sqrt n) hs2; linarith⟩, hsq⟩⟩
      rw [hset, Finset.card_singleton]; simp only [hsq, ↓reduceIte]
    | Decidable.isFalse hnsq =>
      have hset : L ∩ U = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun d hd => by have hdd := ((hLU_inter d).mp hd).2; exact hnsq (eq_natSqrt_of_mul_self hdd ▸ hdd)
      rw [hset, Finset.card_empty]; simp only [hnsq, ↓reduceIte]
  have hc_LU : L.card = U.card := by
    refine Finset.card_bij (fun d _ => n / d) ?_ ?_ ?_
    · intro d hd; obtain ⟨hP, hsq⟩ := Finset.mem_filter.mp hd; obtain ⟨hd_div, hd2, _⟩ := Finset.mem_filter.mp hP
      have hmul := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd_div).1
      have hdq : d ≤ n / d := le_of_mul_le_mul_left (by rw [hmul]; exact hsq) (lt_of_lt_of_le (Nat.succ_pos 1) hd2)
      have hq_pos : 0 < n / d := lt_of_lt_of_le (Nat.succ_pos 1) (le_trans hd2 hdq)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨d, by rw [mul_comm, hmul]⟩, hn0⟩, le_trans hd2 hdq,
        by calc n / d = 1 * (n / d) := (Nat.one_mul _).symm
          _ < d * (n / d) := Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (Nat.lt_succ_self 1) hd2) hq_pos
          _ = n := hmul⟩, by calc n = d * (n / d) := hmul.symm
            _ ≤ (n / d) * (n / d) := Nat.mul_le_mul_right (n / d) hdq⟩
    · intro d1 h1 d2 h2 heq; obtain ⟨h1P, h1sq⟩ := Finset.mem_filter.mp h1; obtain ⟨h2P, _⟩ := Finset.mem_filter.mp h2
      have hm1 := Nat.mul_div_cancel' (Nat.mem_divisors.mp (Finset.mem_filter.mp h1P).1).1; have hm2 := Nat.mul_div_cancel' (Nat.mem_divisors.mp (Finset.mem_filter.mp h2P).1).1
      have hd1_2 := (Finset.mem_filter.mp h1P).2.1
      have hq1_pos : 0 < n / d1 := lt_of_lt_of_le (Nat.succ_pos 1) (le_trans hd1_2 (le_of_mul_le_mul_left (by rw [hm1]; exact h1sq) (lt_of_lt_of_le (Nat.succ_pos 1) hd1_2)))
      exact Nat.eq_of_mul_eq_mul_right hq1_pos (calc d1 * (n / d1) = n := hm1
        _ = d2 * (n / d2) := hm2.symm
        _ = d2 * (n / d1) := by rw [heq])
    · intro q hq; obtain ⟨hP, hsq⟩ := Finset.mem_filter.mp hq; obtain ⟨hq_div, hq2, hq_lt⟩ := Finset.mem_filter.mp hP
      have hmul := Nat.mul_div_cancel' (Nat.mem_divisors.mp hq_div).1
      have hd_pos : 0 < n / q := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hmul; exact hn0 hmul.symm
      have hd2 : 2 ≤ n / q := (eq_or_lt_of_le hd_pos).elim (fun h1 => False.elim (by have h1' : n / q = 1 := h1.symm; rw [h1', Nat.mul_one] at hmul; exact Nat.ne_of_lt hq_lt hmul)) id
      have hdq : n / q ≤ q := le_of_mul_le_mul_left (by rw [hmul]; exact hsq) (lt_of_lt_of_le (Nat.succ_pos 1) hq2)
      exact ⟨n / q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨q, by rw [mul_comm, hmul]⟩, hn0⟩, hd2, lt_of_le_of_lt hdq hq_lt⟩,
        by calc (n / q) * (n / q) ≤ (n / q) * q := Nat.mul_le_mul_left _ hdq
          _ = n := by rw [mul_comm, hmul]⟩,
        calc n / (n / q) = ((n / q) * q) / (n / q) := by rw [mul_comm (n / q) q, hmul]
          _ = q := Nat.mul_div_right q hd_pos⟩
  have hinc := Finset.card_union_add_card_inter L U; rw [hLU_union, hc_eq, ← hc_LU] at hinc; rw [hc_pairs, hdiv_card]; linarith
theorem lemniscate_properFlicker_and_minFac_bijection {n : ℕ} (hn : 2 ≤ n) :
    (lemniscateFactorPairs n = ∅ ↔ n.Prime) ∧ (∀ p : ℕ, p.Prime → (ProperFlicker p n ↔ (p, n / p) ∈ lemniscateFactorPairs n)) ∧
    (¬ n.Prime → (n.minFac, n / n.minFac) ∈ lemniscateFactorPairs n ∧ ∀ pq ∈ lemniscateFactorPairs n, n.minFac ≤ pq.1) := by
  have hmin_mem : ¬ n.Prime → (n.minFac, n / n.minFac) ∈ lemniscateFactorPairs n := fun hnp => by
    have hpr := Nat.minFac_prime (Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self 1) hn)); have hmul := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    have hsq : n.minFac * n.minFac ≤ n := by have h := Nat.minFac_sq_le_self (lt_of_lt_of_le (Nat.succ_pos 1) hn) hnp; rwa [pow_two] at h
    exact mem_lemniscateFactorPairs_iff.mpr ⟨hpr.two_le, le_of_mul_le_mul_left (by rw [hmul]; exact hsq) hpr.pos, hmul⟩
  refine ⟨⟨fun hemp => ?_, fun hp => ?_⟩, fun p hp => ?_, fun hnp => ⟨hmin_mem hnp, fun pq hpq => ?_⟩⟩
  · match Nat.decidablePrime n with
    | Decidable.isTrue hp => exact hp
    | Decidable.isFalse hnp => have hmem := hmin_mem hnp; rw [hemp] at hmem; exact False.elim (Finset.notMem_empty _ hmem)
  · refine Finset.eq_empty_iff_forall_notMem.mpr fun ⟨d, q⟩ hmem => ?_
    obtain ⟨hd2, hdq, hmul⟩ := mem_lemniscateFactorPairs_iff.mp hmem
    rcases hp.eq_one_or_self_of_dvd d ⟨q, hmul.symm⟩ with h1 | hdn; · linarith
    · rw [hdn] at hmul hdq; have := Nat.mul_le_mul_left n (le_trans hn hdq); linarith
  · rw [mem_lemniscateFactorPairs_iff]; unfold ProperFlicker
    exact ⟨fun ⟨_, hdvd, hsq⟩ => have hm := Nat.mul_div_cancel' hdvd; ⟨hp.two_le, le_of_mul_le_mul_left (by rw [hm]; exact hsq) hp.pos, hm⟩,
      fun ⟨_, hle, hm⟩ => ⟨hp, ⟨n / p, hm.symm⟩, by rw [← hm]; exact Nat.mul_le_mul_left p hle⟩⟩
  · obtain ⟨hd2, _, hmul⟩ := mem_lemniscateFactorPairs_iff.mp hpq; exact Nat.minFac_le_of_dvd hd2 ⟨pq.2, hmul.symm⟩
theorem lemniscate_prime_seven_control : lemniscateFactorPairs 7 = ∅ ∧ (2 : ℚ) * (7 / 2) = 7 ∧ (2 : ℚ) ^ 2 + (7 / 2) ^ 2 < 1 + 7 ^ 2 :=
  ⟨(lemniscate_properFlicker_and_minFac_bijection (by norm_num : 2 ≤ 7)).1.mpr (by norm_num), by norm_num, by norm_num⟩
theorem strengthened_lemniscate_wall :
    (∀ c d q : ℕ, c ≤ d → d ≤ q → c ^ 2 * (d ^ 2 + q ^ 2) ≤ (d * q) ^ 2 + c ^ 4) ∧
    (∀ d q : ℕ, 2 ≤ d → d ≤ q → 17 * (d ^ 2 + q ^ 2) ≤ 8 * (1 + (d * q) ^ 2)) := by
  have hgen : ∀ c d q : ℕ, c ≤ d → d ≤ q → c ^ 2 * (d ^ 2 + q ^ 2) ≤ (d * q) ^ 2 + c ^ 4 := fun c d q hcd hdq => by
    have hsq : ∀ x : ℕ, c ≤ x → (0 : ℤ) ≤ (x : ℤ) ^ 2 - (c : ℤ) ^ 2 := fun x hx => by
      rw [show (x : ℤ) ^ 2 - (c : ℤ) ^ 2 = ((x : ℤ) - (c : ℤ)) * ((x : ℤ) + (c : ℤ)) by ring]
      exact mul_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr hx)) (add_nonneg (Int.natCast_nonneg x) (Int.natCast_nonneg c))
    have hprod := mul_nonneg (hsq d hcd) (hsq q (le_trans hcd hdq))
    have hdiff : ((d : ℤ) * (q : ℤ)) ^ 2 + (c : ℤ) ^ 4 - (c : ℤ) ^ 2 * ((d : ℤ) ^ 2 + (q : ℤ) ^ 2) = ((d : ℤ) ^ 2 - (c : ℤ) ^ 2) * ((q : ℤ) ^ 2 - (c : ℤ) ^ 2) := by ring
    exact Int.ofNat_le.mp (by push_cast; linarith)
  refine ⟨hgen, fun d q hd2 hdq => ?_⟩
  have h4 := hgen 2 d q hd2 hdq; have hdq4 := Nat.mul_le_mul hd2 (le_trans hd2 hdq)
  have hsq16 : 16 ≤ (d * q) ^ 2 := by rw [pow_two]; exact le_trans (by norm_num : 16 ≤ (2 * 2) * (2 * 2)) (Nat.mul_le_mul hdq4 hdq4)
  exact le_of_mul_le_mul_left (by linarith : 4 * (17 * (d ^ 2 + q ^ 2)) ≤ 4 * (8 * (1 + (d * q) ^ 2))) (by norm_num)
theorem rational_lpf_radial_order (a b n : ℤ) :
    (b - a) * (n ^ 2 - a * b) = b * (a ^ 2 + n ^ 2) - a * (b ^ 2 + n ^ 2) ∧ (a < b → a * b < n ^ 2 → a * (b ^ 2 + n ^ 2) < b * (a ^ 2 + n ^ 2)) := by
  have hid : (b - a) * (n ^ 2 - a * b) = b * (a ^ 2 + n ^ 2) - a * (b ^ 2 + n ^ 2) := by ring
  exact ⟨hid, fun hab hprod => by have := mul_pos (sub_pos.mpr hab) (sub_pos.mpr hprod); linarith⟩
theorem rational_chart_rotation_uv (d q : ℤ) :
    let U : ℤ := d + q; let V : ℤ := q - d; let n : ℤ := d * q
    U ^ 2 + V ^ 2 = 2 * (d ^ 2 + q ^ 2) ∧ U ^ 2 - V ^ 2 = 4 * n ∧ n * (U ^ 2 + V ^ 2) ^ 2 = (d ^ 2 + q ^ 2) ^ 2 * (U ^ 2 - V ^ 2) := ⟨by ring, by ring, by ring⟩
theorem lemniscate_open_shell_strip {N x : ℕ} (hN : 1 ≤ N) (hlo : N ^ 2 + 1 ≤ x) (hhi : x ≤ N ^ 2 + 2 * N) :
    ¬ x.Prime ↔ ∃ d q : ℕ, 2 ≤ d ∧ d ≤ N ∧ d < q ∧ d * q = x := by
  have hx2 : 2 ≤ x := le_trans (Nat.add_le_add_right (by rw [pow_two]; exact Nat.mul_le_mul hN hN) 1) hlo
  have hgtN : ∀ r : ℕ, N < r → x < r * r := fun r hgt => by
    have h2 := Nat.mul_le_mul (Nat.succ_le_of_lt hgt) (Nat.succ_le_of_lt hgt)
    have h3 : (N + 1) * (N + 1) = N ^ 2 + 2 * N + 1 := by ring
    linarith
  constructor
  · intro hnp; set d := x.minFac; have hd_pr := Nat.minFac_prime (Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self 1) hx2))
    have hmul := Nat.mul_div_cancel' (Nat.minFac_dvd x)
    have hdsq : d * d ≤ x := by have h := Nat.minFac_sq_le_self (lt_of_lt_of_le (Nat.succ_pos 1) hx2) hnp; rwa [pow_two] at h
    have hdN : d ≤ N := (le_or_gt d N).elim id fun hgt => False.elim (Nat.not_lt_of_ge hdsq (hgtN d hgt))
    have hd_lt_q : d < x / d := (eq_or_lt_of_le (le_of_mul_le_mul_left (by rw [hmul]; exact hdsq) hd_pr.pos)).elim
      (fun heq => False.elim (by have h1 := Nat.mul_le_mul hdN hdN; rw [← pow_two] at h1; rw [← heq] at hmul; linarith)) id
    exact ⟨d, x / d, hd_pr.two_le, hdN, hd_lt_q, hmul⟩
  · rintro ⟨d, q, hd2, _, hdq, hmul⟩ hp
    have hmem := mem_lemniscateFactorPairs_iff.mpr ⟨hd2, Nat.le_of_lt hdq, hmul⟩
    rw [(lemniscate_properFlicker_and_minFac_bijection hx2).1.mpr hp] at hmem; exact Finset.notMem_empty _ hmem
def skillG8PromotionReady : Bool := false
theorem run46_w1_and_wset_guardrails_certified :
    skillG8PromotionReady = false ∧ headOnlyMinAnchor 2 3 = 4 ∧ minKorialLength 2 3 = 4 ∧
    lemniscateFactorPairs 7 = ∅ ∧ (1294 : ℕ) + 5 + 76648 = 77947 ∧ (77947 : ℕ) - 60491 + 51 = 17507 ∧
    (68877 : ℕ) + 54600 + 756860 = 880337 ∧ (1601 : ℕ) - 1475 = 126 ∧ (3889 : ℕ) * 2797273 = 10878594697 := by
  obtain ⟨hA4, _, hL4, _⟩ := headOnlyMinAnchor_two_three_separation
  exact ⟨rfl, hA4, hL4, lemniscate_prime_seven_control.1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
def GeodeLemniscateAndMurStripsBundle : Prop :=
  (∀ q0 u0 b c β_q β_u m : ℤ, b * β_q ≡ -q0 [ZMOD m] → c * β_u ≡ u0 [ZMOD m] → b * c * (β_u - β_q) ≡ c * q0 + b * u0 [ZMOD m]) ∧
  (∀ (q0 b : ℤ) (m : ℕ), 0 < m → ¬ ((Nat.gcd b.natAbs m : ℤ) ∣ q0) → ∀ j : ℤ, ¬ ((m : ℤ) ∣ q0 + b * j)) ∧
  (∀ p k, 1 ≤ k → postorderCut (postorderReinsert p k) = some (p, k) ∧ postorderReplaceLeaf p ≠ postorderReinsert p k) ∧
  (∀ (D : ℕ) (t : ℕ → ℚ) (h : ℚ), 1 + (∑ k ∈ Finset.Icc 2 D, t k * (1 + h) ^ k) - (1 + h) =
    (∑ k ∈ Finset.Icc 2 D, t k) - (1 - ∑ k ∈ Finset.Icc 2 D, (Nat.choose k 1 : ℚ) * t k) * h +
      ∑ j ∈ Finset.Icc 2 D, (∑ k ∈ Finset.Icc 2 D, (Nat.choose k j : ℚ) * t k) * h ^ j) ∧
  (∀ H b F : ℕ, 2 ≤ F → F - 1 ≤ H + b → signedStrideKFlexp (H : ℤ) (b : ℤ) 1 F = (b : ℤ) * (kFlexp (H + b - 1) (F - 2) : ℤ)) ∧
  (∀ n : ℕ, 2 ≤ n → 2 * (lemniscateFactorPairs n).card + 2 = (Nat.divisors n).card + if Nat.sqrt n * Nat.sqrt n = n then 1 else 0) ∧
  (∀ d q : ℕ, 2 ≤ d → d ≤ q → 17 * (d ^ 2 + q ^ 2) ≤ 8 * (1 + (d * q) ^ 2)) ∧
  (∀ N x : ℕ, 1 ≤ N → N ^ 2 + 1 ≤ x → x ≤ N ^ 2 + 2 * N → (¬ x.Prime ↔ ∃ d q : ℕ, 2 ≤ d ∧ d ≤ N ∧ d < q ∧ d * q = x)) ∧
  (skillG8PromotionReady = false ∧ headOnlyMinAnchor 2 3 = 4 ∧ minKorialLength 2 3 = 4)
theorem geodeLemniscateAndMurStripsBundle_holds : GeodeLemniscateAndMurStripsBundle := by
  obtain ⟨_, _, hcut_re, _, hneq⟩ := postorderCut_bijection
  obtain ⟨hready, hA4, hL4, _⟩ := run46_w1_and_wset_guardrails_certified
  exact ⟨fun q0 u0 b c β_q β_u m => (rationalSlope_mirrored_phase_shift_allDepth q0 u0 b c β_q β_u m).2.1,
    fun q0 b m hm => (rationalSlope_guarded_reduced_clock q0 b m hm).1,
    fun p k hk => ⟨hcut_re p k hk, hneq p k hk⟩,
    fun D t h => (cancellation_centered_mixed_degree D t).1 h, fun _ _ _ hF hle => signedStrideKFlexp_eq_nat_kFlexp hF hle,
    fun _ hn => lemniscateFactorPairs_burnside_card hn, strengthened_lemniscate_wall.2,
    fun _ _ hN hlo hhi => lemniscate_open_shell_strip hN hlo hhi, ⟨hready, hA4, hL4⟩⟩
end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CancellationCenteredGeodeMarkedManeAndLemniscateSpineBridge
