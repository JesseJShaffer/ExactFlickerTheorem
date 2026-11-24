import Topologies.EuclideanFractionSignatures
import Goldbach.Research.PairedContinuation.BurauAnchoredSemiprimeExclusion
import Goldbach.Research.PairedContinuation.PtolemyPythagorasEnergyPincerAndMomentFloor

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TilePlacementBurauGateAndMomentFloor

open scoped BigOperators
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures
  (FractionPair RationalPincer terminalConvergent euclideanFractionSigExec
   kempnerDepthExec pincerWidthQ ef21_reciprocal_pair_readout ef22_reciprocal_pair_kempner_ceiling)
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (factorialExec)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
  (HasGoldbachPair)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet
  (FactorialCosetSteppingSurvivalGate
   binary_goldbach_of_factorial_coset_stepping_above_fact7_sq
   binary_goldbach_of_factorial_coset_stepping_above_fact6_sq)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BurauAnchoredSemiprimeExclusion
  (burauScreenedRadii burauSemiprimeCatalog burauScreened_sdiff_yields_goldbach
   adjSteps maxStep quadEnergy exists_mem_eq_maxStep exists_consecutive_of_mem_adjSteps
   exists_mem_open_of_maxStep_lt)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PtolemyPythagorasEnergyPincerAndMomentFloor
  (qmGapEnergy f3ConeGapEnergy cmPtolemyGapEnergy
   qm_and_f3_insertion_drop_ge cm_ptolemy_insertion_drop_eq_and_nonneg
   rat_sq_sum_le_card_mul_sum_sq)

/-!
# `H2` — Unified Five-Channel Tile-Level Gap-Placement Burau Gate (`oldB ∨ totB ∨ Q_M ∨ F_3 ∨ C_M`),
  Quantitative Cauchy–Schwarz Multi-Witness Floor & `#150` Reciprocal Harmonic Bridge

`LAW-5`-clean (`< 900` lines, pure discrete `ℕ`/`ℤ`/`ℚ`, zero forbidden tokens or overrides):
1. **Universal Subadditive Refinement Monotonicity on Any Tile `[a, b]`:**
   For ANY kernel `K : ℕ → ℕ → ℚ` subadditive on `[a, b]` (`K x y + K y z ≤ K x z`), refining a
   sorted anchored tile `A ⊆ B` can only decrease `listPairSum K`.
2. **Universal `ℚ^3` Chord-Energy Multi-Witness Cauchy–Schwarz Floor:**
   For ANY 3-component rational embedding `Φ : ℕ → ℚ × ℚ × ℚ` whose squared chord norm
   `E_Φ(x, y) = ‖Φ(y) - Φ(x)‖^2` is subadditive on `[a, b]`:
   `E_Φ(anchoredTile a b S_tile) ≤ (|R_tile \ S_tile| + 1) * E_Φ(anchoredTile a b R_tile)`.
   Unifies `totB` (`Φ_B`), 2D Pythagorean `Q_M` (`Φ_Q`), 3D Euclidean-Cone `F_3` (`Φ_{F3}`),
   and 2D Ptolemaic unit-circle `C_M` (`Φ_C`) in ONE theorem!
3. **Unified Five-Channel Tile-Level Exclusion (`oldB ∨ totB ∨ Q_M ∨ F_3 ∨ C_M`):**
   Strict energy victory on ANY tile `[a, b] ⊆ [0, M - 2]` in ANY of the five channels
   unconditionally certifies `(R_tile \ S_tile).Nonempty` and `HasGoldbachPair (2 * M)`.
4. **Stage-1 `#150` Synergy (`EuclideanFractionSignatures`):**
   Wires `ef21`/`ef22` directly to the reciprocal harmonic leg `2 / H = 1/p + 1/q = 2M / (p * q)`
   of any Goldbach pair `(p, q)` and exposes a pure-`ℚ` `RationalPincer` ratio bracket.
5. **Main-Chain Capstone Wiring:** Connects `UnifiedFiveChannelTileBurauGate` into both the
   `(7!)^2 = 25,401,600` and `(6!)^2 = 518,400` unconditional Goldbach capstones.
-/

-- ============================================================================
-- Section 1: Tile Sorting, Subadditive Monotonicity & `ℚ^3` Cauchy–Schwarz Floor
-- ============================================================================

/-- Sorted anchored list on tile `[a, b]` augmenting `S` with shared boundary markers `a` and `b`. -/
def anchoredTile (a b : ℕ) (S : Finset ℕ) : List ℕ :=
  (insert a (insert b S)).sort (· ≤ ·)

/-- Adjacent-pair sum `∑ K(L[i], L[i+1])` along a sorted list of tile coordinates. -/
def listPairSum (K : ℕ → ℕ → ℚ) : List ℕ → ℚ
  | x :: y :: rest => K x y + listPairSum K (y :: rest)
  | _ => 0

/-- Squared Euclidean chord norm `‖Φ(y) - Φ(x)‖^2` in `ℚ^3` for any embedding `Φ`. -/
def chordKernel (Φ : ℕ → ℚ × ℚ × ℚ) (x y : ℕ) : ℚ :=
  let a := Φ x; let b := Φ y
  (b.1 - a.1) ^ 2 + (b.2.1 - a.2.1) ^ 2 + (b.2.2 - a.2.2) ^ 2

private theorem chordKernel_nonneg (Φ : ℕ → ℚ × ℚ × ℚ) (x y : ℕ) : 0 ≤ chordKernel Φ x y := by
  unfold chordKernel; positivity

private theorem listPairSum_chord_nonneg (Φ : ℕ → ℚ × ℚ × ℚ) :
    ∀ L : List ℕ, 0 ≤ listPairSum (chordKernel Φ) L
  | [] => le_refl 0
  | [_] => le_refl 0
  | x :: y :: rest => add_nonneg (chordKernel_nonneg Φ x y) (listPairSum_chord_nonneg Φ (y :: rest))

private def insertSortedNat (y : ℕ) : List ℕ → List ℕ
  | [] => [y]
  | x :: xs => if y ≤ x then y :: x :: xs else x :: insertSortedNat y xs

private theorem sort_pairwise_lt (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup S (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle ⊢
  intro i j hi hj hij
  have hne : (S.sort (· ≤ ·))[i] ≠ (S.sort (· ≤ ·))[j] := fun heq =>
    (Nat.ne_of_lt hij) ((List.Nodup.getElem_inj_iff hnd).mp heq)
  exact lt_of_le_of_ne (hle i j hi hj hij) hne

private theorem insertSortedNat_perm (y : ℕ) (L : List ℕ) :
    (insertSortedNat y L).Perm (y :: L) := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    unfold insertSortedNat; split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons x ih).trans (List.Perm.swap y x xs)

private theorem insertSortedNat_pairwise_le (y : ℕ) :
    ∀ {L : List ℕ}, L.Pairwise (· ≤ ·) → (insertSortedNat y L).Pairwise (· ≤ ·)
  | [], _ => List.pairwise_singleton _ _
  | x :: xs, hpw => by
    unfold insertSortedNat
    obtain ⟨hx_le, hxs⟩ := List.pairwise_cons.mp hpw
    split_ifs with hyx
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hpw⟩
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact hyx
      · exact le_trans hyx (hx_le z hmem)
    · have hxy : x ≤ y := le_of_not_ge hyx
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, insertSortedNat_pairwise_le y hxs⟩
      rcases List.mem_cons.mp ((insertSortedNat_perm y xs).mem_iff.mp hz) with rfl | hmem
      · exact hxy
      · exact hx_le z hmem

private theorem sort_insert_eq_insertSortedNat {S : Finset ℕ} {y : ℕ} (hy : y ∉ S) :
    (insert y S).sort (· ≤ ·) = insertSortedNat y (S.sort (· ≤ ·)) := by
  have hperm1 : ((insert y S).sort (· ≤ ·)).Perm (y :: S.sort (· ≤ ·)) := by
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      (List.nodup_cons.mpr ⟨fun hm => hy ((Finset.mem_sort _).mp hm), Finset.sort_nodup _ _⟩)).mpr fun z => ?_
    simp [Finset.mem_sort]
  exact (hperm1.trans (insertSortedNat_perm y _).symm).eq_of_pairwise
    (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) (Finset.pairwise_sort _ _)
    (insertSortedNat_pairwise_le y (Finset.pairwise_sort _ _))

private theorem listPairSum_insertSortedNat_le {K : ℕ → ℕ → ℚ} {a b : ℕ}
    (hsub : ∀ x y z : ℕ, a ≤ x → x ≤ y → y ≤ z → z ≤ b → K x y + K y z ≤ K x z) :
    ∀ {L : List ℕ} {y : ℕ},
      L.Pairwise (· < ·) →
      (∀ x ∈ L, a ≤ x ∧ x ≤ b) →
      (∃ u ∈ L, u < y) →
      (∃ v ∈ L, y < v) →
      listPairSum K (insertSortedNat y L) ≤ listPairSum K L
  | [], _, _, _, ⟨_, hu, _⟩, _ => False.elim (List.not_mem_nil hu)
  | [x], y, _, _, ⟨u, hu, huy⟩, ⟨v, hv, hyv⟩ => by
    have h1 := List.mem_singleton.mp hu; have h2 := List.mem_singleton.mp hv
    subst h1; subst h2; lia
  | x :: w :: rest, y, hpw, hbd, ⟨u, hu, huy⟩, ⟨v, hv, hyv⟩ => by
    obtain ⟨hx_lt, hw_pw⟩ := List.pairwise_cons.mp hpw
    have hxy : x < y := by
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact huy
      · exact lt_trans (hx_lt u hmem) huy
    have hnotyx : ¬ (y ≤ x) := not_le_of_gt hxy
    simp only [insertSortedNat, hnotyx, ↓reduceIte]
    by_cases hyw : y ≤ w
    · simp only [hyw, ↓reduceIte, listPairSum]
      have htri := hsub x y w (hbd x List.mem_cons_self).1 (le_of_lt hxy) hyw
        (hbd w (List.mem_cons_of_mem x List.mem_cons_self)).2
      linarith
    · simp only [hyw, ↓reduceIte, listPairSum]
      have hwy : w < y := lt_of_not_ge hyw
      have hv_in : ∃ v' ∈ w :: rest, y < v' := by
        rcases List.mem_cons.mp hv with rfl | hmem
        · lia
        · exact ⟨v, hmem, hyv⟩
      have hrec := listPairSum_insertSortedNat_le hsub hw_pw
        (fun z hz => hbd z (List.mem_cons_of_mem x hz)) ⟨w, List.mem_cons_self, hwy⟩ hv_in
      simp only [insertSortedNat, hyw, ↓reduceIte] at hrec
      linarith

/-- **Universal Subadditive Tile Refinement Monotonicity:**
    If `K` is subadditive on `[a, b]` and `A ⊆ B ⊆ [a, b]` with `a, b ∈ A`, then refining `A` to `B`
    never increases `listPairSum K`. -/
theorem listPairSum_sort_anti_of_subset {K : ℕ → ℕ → ℚ} {a b : ℕ}
    (hsub : ∀ x y z : ℕ, a ≤ x → x ≤ y → y ≤ z → z ≤ b → K x y + K y z ≤ K x z)
    {A B : Finset ℕ} (hAB : A ⊆ B) (haA : a ∈ A) (hbA : b ∈ A)
    (hBbd : ∀ x ∈ B, a ≤ x ∧ x ≤ b) :
    listPairSum K (B.sort (· ≤ ·)) ≤ listPairSum K (A.sort (· ≤ ·)) := by
  have hdiff_eq : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset hAB
  rw [← hdiff_eq]
  have hDsub : B \ A ⊆ B := Finset.sdiff_subset
  have hDdisj : Disjoint A (B \ A) := Finset.disjoint_sdiff
  generalize hD : B \ A = D at hDsub hDdisj ⊢
  clear hdiff_eq hD
  induction D using Finset.induction_on with
  | empty => simp
  | insert y D' hyD' ih =>
    have hD'sub : D' ⊆ B := Finset.Subset.trans (Finset.subset_insert y D') hDsub
    have hD'disj : Disjoint A D' := Disjoint.mono_right (Finset.subset_insert y D') hDdisj
    have hyB : y ∈ B := hDsub (Finset.mem_insert_self y D')
    have hyA : y ∉ A := fun h => Finset.disjoint_left.mp hDdisj h (Finset.mem_insert_self y D')
    have hyNot : y ∉ A ∪ D' := fun h => (Finset.mem_union.mp h).elim hyA hyD'
    have hrew : A ∪ insert y D' = insert y (A ∪ D') := by ext z; simp
    rw [hrew, sort_insert_eq_insertSortedNat hyNot]
    have hya : a < y := lt_of_le_of_ne (hBbd y hyB).1 (fun heq => hyA (heq ▸ haA))
    have hyb : y < b := lt_of_le_of_ne (hBbd y hyB).2 (fun heq => hyA (heq ▸ hbA))
    have hstep := listPairSum_insertSortedNat_le hsub (sort_pairwise_lt (A ∪ D'))
      (fun z hz => ((Finset.mem_union.mp ((Finset.mem_sort _).mp hz)).elim
        (fun h => hBbd z (hAB h)) (fun h => hBbd z (hD'sub h))))
      ⟨a, (Finset.mem_sort _).mpr (Finset.mem_union_left D' haA), hya⟩
      ⟨b, (Finset.mem_sort _).mpr (Finset.mem_union_left D' hbA), hyb⟩
    exact le_trans hstep (ih hD'sub hD'disj)

private theorem listPairSum_append_cons (K : ℕ → ℕ → ℚ) (u v : ℕ) :
    ∀ (mid rest : List ℕ),
      listPairSum K (u :: (mid ++ v :: rest)) =
        listPairSum K (u :: (mid ++ [v])) + listPairSum K (v :: rest)
  | [], rest => by simp [listPairSum]
  | w :: ms, rest => by
    simp only [List.cons_append, listPairSum]
    rw [listPairSum_append_cons K w v ms rest]; ring

/-- Cauchy–Schwarz telescoping on a single chord run `u :: mid ++ [v]` in `ℚ^3`:
    `chordKernel Φ u v ≤ (mid.length + 1) * listPairSum (chordKernel Φ) (u :: (mid ++ [v]))`. -/
private theorem chordKernel_le_run_mul_listPairSum (Φ : ℕ → ℚ × ℚ × ℚ) (u v : ℕ) (mid : List ℕ) :
    chordKernel Φ u v ≤
      ((mid.length + 1 : ℕ) : ℚ) * listPairSum (chordKernel Φ) (u :: (mid ++ [v])) := by
  set L := u :: (mid ++ [v])
  have hlen : L.length = mid.length + 2 := by simp [L]
  set f : ℕ → ℚ × ℚ × ℚ := fun i => if h : i < L.length then Φ (L[i]'h) else Φ v
  set dx : ℕ → ℚ := fun i => (f (i + 1)).1 - (f i).1
  set dy : ℕ → ℚ := fun i => (f (i + 1)).2.1 - (f i).2.1
  set dz : ℕ → ℚ := fun i => (f (i + 1)).2.2 - (f i).2.2
  have hf0 : f 0 = Φ u := by dsimp [f, L]
  have hfm : f (mid.length + 1) = Φ v := by
    have hlt : mid.length + 1 < L.length := by rw [hlen]; lia
    dsimp [f]; rw [dite_eq_left hlt]
    have hidx : L[mid.length + 1]'hlt = v := by
      simp [L, List.getElem_append_right (le_refl mid.length)]
    rw [hidx]
  have htel : ∀ (m : ℕ) (g : ℕ → ℚ), ∑ i ∈ Finset.range m, (g (i + 1) - g i) = g m - g 0 := by
    intro m g; induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  have hsumx : ∑ i ∈ Finset.range (mid.length + 1), dx i = (Φ v).1 - (Φ u).1 := by
    simpa [dx, hf0, hfm] using htel (mid.length + 1) (fun i => (f i).1)
  have hsumy : ∑ i ∈ Finset.range (mid.length + 1), dy i = (Φ v).2.1 - (Φ u).2.1 := by
    simpa [dy, hf0, hfm] using htel (mid.length + 1) (fun i => (f i).2.1)
  have hsumz : ∑ i ∈ Finset.range (mid.length + 1), dz i = (Φ v).2.2 - (Φ u).2.2 := by
    simpa [dz, hf0, hfm] using htel (mid.length + 1) (fun i => (f i).2.2)
  have hpairSum : ∀ (l : List ℕ),
      listPairSum (chordKernel Φ) l =
        ∑ i ∈ Finset.range (l.length - 1),
          if h : i + 1 < l.length then chordKernel Φ (l[i]'(Nat.lt_of_succ_lt h)) (l[i + 1]'h) else 0 := by
    intro l; induction l with
    | nil => simp [listPairSum]
    | cons a tl ih =>
      cases tl with
      | nil => simp [listPairSum]
      | cons b tl' =>
        simp only [listPairSum, List.length_cons, Nat.add_sub_cancel] at ih ⊢
        rw [Finset.sum_range_succ', dite_eq_left (by lia : 0 + 1 < tl'.length + 1 + 1)]
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        rw [add_comm, ih]; congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt : i < tl'.length := Finset.mem_range.mp hi
        rw [dite_eq_left (by lia : i + 1 + 1 < tl'.length + 1 + 1), dite_eq_left (by lia : i + 1 < tl'.length + 1)]; rfl
  have hsum_eq : ∑ i ∈ Finset.range (mid.length + 1), ((dx i) ^ 2 + (dy i) ^ 2 + (dz i) ^ 2) =
      listPairSum (chordKernel Φ) L := by
    rw [hpairSum L, show L.length - 1 = mid.length + 1 by rw [hlen]; lia]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < mid.length + 1 := Finset.mem_range.mp hi
    have h1 : i + 1 < L.length := by rw [hlen]; lia
    have h0 : i < L.length := Nat.lt_of_succ_lt h1
    rw [dite_eq_left h1]; dsimp [dx, dy, dz, f, chordKernel]; rw [dite_eq_left h1, dite_eq_left h0]
  have hcx := rat_sq_sum_le_card_mul_sum_sq (Finset.range (mid.length + 1)) dx
  have hcy := rat_sq_sum_le_card_mul_sum_sq (Finset.range (mid.length + 1)) dy
  have hcz := rat_sq_sum_le_card_mul_sum_sq (Finset.range (mid.length + 1)) dz
  rw [Finset.card_range, hsumx] at hcx
  rw [Finset.card_range, hsumy] at hcy
  rw [Finset.card_range, hsumz] at hcz
  have hinner : ∑ i ∈ Finset.range (mid.length + 1), ((dx i) ^ 2 + (dy i) ^ 2 + (dz i) ^ 2) =
      (∑ i ∈ Finset.range (mid.length + 1), (dx i) ^ 2) +
      (∑ i ∈ Finset.range (mid.length + 1), (dy i) ^ 2) +
      (∑ i ∈ Finset.range (mid.length + 1), (dz i) ^ 2) := by simp [Finset.sum_add_distrib]
  change chordKernel Φ u v ≤ ((mid.length + 1 : ℕ) : ℚ) * listPairSum (chordKernel Φ) L
  rw [← hsum_eq, hinner]; unfold chordKernel; linarith

private theorem split_at_first_pred (p : ℕ → Bool) :
    ∀ L : List ℕ,
      L.filter p = [] ∨
      ∃ (mid rest : List ℕ) (v : ℕ),
        L = mid ++ v :: rest ∧ (∀ z ∈ mid, p z = false) ∧ p v = true
  | [] => Or.inl rfl
  | x :: xs => by
    cases hpx : p x with
    | true => exact Or.inr ⟨[], xs, x, rfl, fun _ h => False.elim (List.not_mem_nil h), hpx⟩
    | false =>
      rcases split_at_first_pred p xs with hnil | ⟨mid, rest, v, hEq, hmid, hpv⟩
      · left; simp [hpx, hnil]
      · right; refine ⟨x :: mid, rest, v, by simp [hEq], ?_, hpv⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact hpx
        · exact hmid z hmem

/-- **Structural Sublist Cauchy–Schwarz Bound:**
    Filtering a list `u :: L` by a boolean predicate `p` increases `listPairSum (chordKernel Φ)` by
    at most `(k + 1)` where `k = (L.filter (fun z => !p z)).length`! -/
private theorem listPairSum_filter_le_mul (Φ : ℕ → ℚ × ℚ × ℚ) (p : ℕ → Bool) :
    ∀ (n : ℕ) (L : List ℕ) (u : ℕ), L.length ≤ n →
      listPairSum (chordKernel Φ) (u :: L.filter p) ≤
        (((L.filter (fun z => !p z)).length + 1 : ℕ) : ℚ) * listPairSum (chordKernel Φ) (u :: L)
  | 0, L, u, hlen => by
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil; simp [listPairSum]
  | n + 1, L, u, hlen => by
    rcases split_at_first_pred p L with hnil | ⟨mid, rest, v, hEq, hmid, hpv⟩
    · rw [hnil]; simp only [listPairSum]
      exact mul_nonneg (by positivity) (listPairSum_chord_nonneg Φ (u :: L))
    · subst hEq
      have hmid_f : mid.filter p = [] := List.filter_eq_nil_iff.mpr fun z hz => by simp [hmid z hz]
      have hmid_nf : mid.filter (fun z => !p z) = mid :=
        List.filter_eq_self.mpr fun z hz => by simp [hmid z hz]
      have hfilt : (mid ++ v :: rest).filter p = v :: rest.filter p := by
        rw [List.filter_append, hmid_f, List.nil_append, List.filter_cons, hpv]; rfl
      have hneg_len : ((mid ++ v :: rest).filter (fun z => !p z)).length =
          mid.length + (rest.filter (fun z => !p z)).length := by
        rw [List.filter_append, hmid_nf, List.filter_cons, hpv]; simp
      have hrest_len : rest.length ≤ n := by simp at hlen; lia
      have hrec := listPairSum_filter_le_mul Φ p n rest v hrest_len
      have hrun := chordKernel_le_run_mul_listPairSum Φ u v mid
      have hsplit := listPairSum_append_cons (chordKernel Φ) u v mid rest
      rw [hfilt, listPairSum, hsplit, hneg_len]
      have h1 : ((mid.length + 1 : ℕ) : ℚ) ≤ ((mid.length + (rest.filter (fun z => !p z)).length + 1 : ℕ) : ℚ) := by
        exact_mod_cast (by lia : mid.length + 1 ≤ mid.length + (rest.filter (fun z => !p z)).length + 1)
      have h2 : (((rest.filter (fun z => !p z)).length + 1 : ℕ) : ℚ) ≤
          ((mid.length + (rest.filter (fun z => !p z)).length + 1 : ℕ) : ℚ) := by
        exact_mod_cast (by lia : (rest.filter (fun z => !p z)).length + 1 ≤
          mid.length + (rest.filter (fun z => !p z)).length + 1)
      have hA : chordKernel Φ u v ≤
          ((mid.length + (rest.filter (fun z => !p z)).length + 1 : ℕ) : ℚ) *
            listPairSum (chordKernel Φ) (u :: (mid ++ [v])) :=
        le_trans hrun (mul_le_mul_of_nonneg_right h1 (listPairSum_chord_nonneg Φ _))
      have hB : listPairSum (chordKernel Φ) (v :: rest.filter p) ≤
          ((mid.length + (rest.filter (fun z => !p z)).length + 1 : ℕ) : ℚ) *
            listPairSum (chordKernel Φ) (v :: rest) :=
        le_trans hrec (mul_le_mul_of_nonneg_right h2 (listPairSum_chord_nonneg Φ _))
      linarith

private def memBool (S : Finset ℕ) (z : ℕ) : Bool :=
  if z ∈ S then true else false

private theorem memBool_eq_true_iff (S : Finset ℕ) (z : ℕ) : memBool S z = true ↔ z ∈ S := by
  unfold memBool; split_ifs with h <;> simp [h]

private theorem memBool_eq_false_iff (S : Finset ℕ) (z : ℕ) : memBool S z = false ↔ z ∉ S := by
  unfold memBool; split_ifs with h <;> simp [h]

private theorem filter_sort_eq_sort_inter (R S : Finset ℕ) :
    (R.sort (· ≤ ·)).filter (memBool S) = (R ∩ S).sort (· ≤ ·) := by
  have hperm : ((R.sort (· ≤ ·)).filter (memBool S)).Perm ((R ∩ S).sort (· ≤ ·)) := by
    refine (List.perm_ext_iff_of_nodup ((Finset.sort_nodup R _).filter _) (Finset.sort_nodup _ _)).mpr fun z => ?_
    simp [Finset.mem_sort, memBool_eq_true_iff]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    ((Finset.pairwise_sort R (· ≤ ·)).filter _) (Finset.pairwise_sort (R ∩ S) (· ≤ ·))

private theorem filter_not_sort_length (R S : Finset ℕ) :
    ((R.sort (· ≤ ·)).filter (fun z => !memBool S z)).length = (R \ S).card := by
  have hperm : ((R.sort (· ≤ ·)).filter (fun z => !memBool S z)).Perm ((R \ S).sort (· ≤ ·)) := by
    refine (List.perm_ext_iff_of_nodup ((Finset.sort_nodup R _).filter _) (Finset.sort_nodup _ _)).mpr fun z => ?_
    simp [Finset.mem_sort, memBool_eq_false_iff]
  rw [hperm.length_eq, Finset.length_sort]

/-- **UNIVERSAL `ℚ^3` CHORD-ENERGY MULTI-WITNESS CAUCHY–SCHWARZ FLOOR (`H2` Core):**
    For ANY tile `[a, b]` (`a < b`), ANY candidate & obstruction sets `R_tile, S_tile ⊆ Finset.Ioo a b`,
    and ANY 3-component embedding `Φ : ℕ → ℚ × ℚ × ℚ` whose squared chord norm is subadditive on `[a, b]`:
    `listPairSum (chordKernel Φ) (anchoredTile a b S_tile) ≤
      (|R_tile \ S_tile| + 1) * listPairSum (chordKernel Φ) (anchoredTile a b R_tile)`. -/
theorem tile_chord_energy_witness_floor {Φ : ℕ → ℚ × ℚ × ℚ} {a b : ℕ} (hab : a < b)
    (hsub : ∀ x y z : ℕ, a ≤ x → x ≤ y → y ≤ z → z ≤ b →
      chordKernel Φ x y + chordKernel Φ y z ≤ chordKernel Φ x z)
    {R_tile S_tile : Finset ℕ}
    (hR : ∀ r ∈ R_tile, a < r ∧ r < b) (hS : ∀ s ∈ S_tile, a < s ∧ s < b) :
    listPairSum (chordKernel Φ) (anchoredTile a b S_tile) ≤
      (((R_tile \ S_tile).card + 1 : ℕ) : ℚ) *
        listPairSum (chordKernel Φ) (anchoredTile a b R_tile) := by
  set AR := insert a (insert b R_tile)
  set AS := insert a (insert b S_tile)
  set Aeff := AR ∩ AS
  have ha_eff : a ∈ Aeff := Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
  have hb_eff : b ∈ Aeff := Finset.mem_inter.mpr
    ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  have hstep1 : listPairSum (chordKernel Φ) (AS.sort (· ≤ ·)) ≤
      listPairSum (chordKernel Φ) (Aeff.sort (· ≤ ·)) := by
    refine listPairSum_sort_anti_of_subset hsub Finset.inter_subset_right ha_eff hb_eff fun x hx => ?_
    rcases Finset.mem_insert.mp hx with hxa | hx'
    · rw [hxa]; exact ⟨le_refl a, le_of_lt hab⟩
    · rcases Finset.mem_insert.mp hx' with hxb | hx''
      · rw [hxb]; exact ⟨le_of_lt hab, le_refl b⟩
      · exact ⟨le_of_lt (hS x hx'').1, le_of_lt (hS x hx'').2⟩
  have ha_head : ∃ tl, AR.sort (· ≤ ·) = a :: tl := by
    cases hs : AR.sort (· ≤ ·) with
    | nil =>
      have := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self a (insert b R_tile))
      rw [hs] at this; exact False.elim (List.not_mem_nil this)
    | cons x tl =>
      have hxAR : x ∈ AR := (Finset.mem_sort (· ≤ ·)).mp (hs ▸ List.mem_cons_self)
      have hax : a ≤ x := by
        rcases Finset.mem_insert.mp hxAR with hxa | hx'
        · rw [hxa]
        · rcases Finset.mem_insert.mp hx' with hxb | hx''
          · rw [hxb]; exact le_of_lt hab
          · exact le_of_lt (hR x hx'').1
      have hxa : x ≤ a := by
        have ha_in : a ∈ x :: tl := hs ▸ (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self _ _)
        rcases List.mem_cons.mp ha_in with hax_eq | hmem
        · rw [hax_eq]
        · exact (List.pairwise_cons.mp (hs ▸ Finset.pairwise_sort AR (· ≤ ·))).1 a hmem
      exact ⟨tl, by rw [le_antisymm hxa hax]⟩
  obtain ⟨tl, htl⟩ := ha_head
  have hfilt_eq : Aeff.sort (· ≤ ·) = a :: tl.filter (memBool AS) := by
    rw [← filter_sort_eq_sort_inter AR AS, htl, List.filter_cons]
    have haAS : memBool AS a = true := (memBool_eq_true_iff AS a).mpr (Finset.mem_insert_self _ _)
    rw [haAS]; rfl
  have hdiff_card : (tl.filter (fun z => !memBool AS z)).length = (R_tile \ S_tile).card := by
    have h1 := filter_not_sort_length AR AS
    rw [htl, List.filter_cons] at h1
    have haAS : memBool AS a = true := (memBool_eq_true_iff AS a).mpr (Finset.mem_insert_self _ _)
    simp only [haAS, Bool.not_true] at h1; dsimp at h1
    have hsdiff_eq : AR \ AS = R_tile \ S_tile := by
      ext z; simp only [AR, AS, Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | rfl | hzR, hnot⟩
        · exact False.elim (hnot (Or.inl rfl))
        · exact False.elim (hnot (Or.inr (Or.inl rfl)))
        · exact ⟨hzR, fun hzS => hnot (Or.inr (Or.inr hzS))⟩
      · rintro ⟨hzR, hzNotS⟩
        refine ⟨Or.inr (Or.inr hzR), fun h => ?_⟩
        rcases h with rfl | rfl | hzS
        · exact lt_irrefl _ (hR z hzR).1
        · exact lt_irrefl _ (hR z hzR).2
        · exact hzNotS hzS
    rw [hsdiff_eq] at h1; exact h1
  have hstep2 := listPairSum_filter_le_mul Φ (memBool AS) tl.length tl a (le_refl _)
  rw [← hfilt_eq, hdiff_card, ← htl] at hstep2
  exact le_trans hstep1 hstep2

-- ============================================================================
-- Section 2: Unified Five-Channel Tile-Level Exclusion (`oldB ∨ totB ∨ Q_M ∨ F_3 ∨ C_M`)
-- ============================================================================

/-- 1D Burau embedding `Φ_B(r) = (r, 0, 0)` giving `‖Φ_B(y) - Φ_B(x)‖^2 = (y - x)^2`. -/
def embedBurau (r : ℕ) : ℚ × ℚ × ℚ := ((r : ℚ), 0, 0)

/-- 2D Pythagorean semicircle embedding `Φ_Q(r) = (2 M r, r^2, 0)` giving `Q_M(x, y)`. -/
def embedQM (M r : ℕ) : ℚ × ℚ × ℚ := (2 * (M : ℚ) * (r : ℚ), (r : ℚ) ^ 2, 0)

/-- 3D Euclidean-Cone embedding `Φ_{F3}(r) = (2 M r, r^2, r^2)` giving `F_3(x, y)`. -/
def embedF3 (M r : ℕ) : ℚ × ℚ × ℚ := (2 * (M : ℚ) * (r : ℚ), (r : ℚ) ^ 2, (r : ℚ) ^ 2)

/-- 2D Ptolemaic unit-circle embedding `Φ_C(r) = ((M^2 - r^2)/(M^2 + r^2), (2 M r)/(M^2 + r^2), 0)`. -/
def embedCM (M r : ℕ) : ℚ × ℚ × ℚ :=
  let mq : ℚ := (M : ℚ); let rq : ℚ := (r : ℚ); let d : ℚ := mq ^ 2 + rq ^ 2
  ((mq ^ 2 - rq ^ 2) / d, 2 * mq * rq / d, 0)

/-- Exact chord-kernel identities matching `totB`, `Q_M`, `F_3`, and `C_M` verbatim. -/
theorem chordKernel_identities {M x y : ℕ} (hM : 0 < M) :
    chordKernel embedBurau x y = ((y : ℚ) - (x : ℚ)) ^ 2 ∧
    chordKernel (embedQM M) x y = (qmGapEnergy (M : ℤ) (x : ℤ) (y : ℤ) : ℚ) ∧
    chordKernel (embedF3 M) x y = (f3ConeGapEnergy (M : ℤ) (x : ℤ) (y : ℤ) : ℚ) ∧
    chordKernel (embedCM M) x y = cmPtolemyGapEnergy (M : ℚ) (x : ℚ) (y : ℚ) := by
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  refine ⟨by unfold chordKernel embedBurau; ring,
    by unfold chordKernel embedQM qmGapEnergy; push_cast; ring,
    by unfold chordKernel embedF3 f3ConeGapEnergy; push_cast; ring, ?_⟩
  unfold chordKernel embedCM cmPtolemyGapEnergy
  have hx : (M : ℚ) ^ 2 + (x : ℚ) ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hy : (M : ℚ) ^ 2 + (y : ℚ) ^ 2 ≠ 0 := ne_of_gt (by positivity)
  field_simp; ring

/-- Subadditivity of all four chord embeddings on `[a, b] ⊆ [0, M]` (`0 < M`). -/
theorem all_four_chordKernels_subadditive {M a b : ℕ} (hM : 0 < M) (hbM : b ≤ M) :
    (∀ x y z : ℕ, a ≤ x → x ≤ y → y ≤ z → z ≤ b →
      chordKernel embedBurau x y + chordKernel embedBurau y z ≤ chordKernel embedBurau x z) ∧
    (∀ x y z : ℕ, a ≤ x → x ≤ y → y ≤ z → z ≤ b →
      chordKernel (embedQM M) x y + chordKernel (embedQM M) y z ≤ chordKernel (embedQM M) x z) ∧
    (∀ x y z : ℕ, a ≤ x → x ≤ y → y ≤ z → z ≤ b →
      chordKernel (embedF3 M) x y + chordKernel (embedF3 M) y z ≤ chordKernel (embedF3 M) x z) ∧
    (∀ x y z : ℕ, a ≤ x → x ≤ y → y ≤ z → z ≤ b →
      chordKernel (embedCM M) x y + chordKernel (embedCM M) y z ≤ chordKernel (embedCM M) x z) := by
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  refine ⟨fun x y z _ hxy hyz _ => ?_, fun x y z _ hxy hyz hzb => ?_,
    fun x y z _ hxy hyz hzb => ?_, fun x y z _ hxy hyz hzb => ?_⟩
  · rw [(chordKernel_identities hM).1, (chordKernel_identities hM).1, (chordKernel_identities hM).1]
    have h1 : (x : ℚ) ≤ (y : ℚ) := by exact_mod_cast hxy
    have h2 : (y : ℚ) ≤ (z : ℚ) := by exact_mod_cast hyz
    nlinarith
  · rw [(chordKernel_identities hM).2.1, (chordKernel_identities hM).2.1, (chordKernel_identities hM).2.1]
    have hdrop := (qm_and_f3_insertion_drop_ge (M := (M : ℤ)) (x := (x : ℤ)) (y := (y : ℤ)) (z := (z : ℤ))
      (by lia) (by exact_mod_cast hxy) (by exact_mod_cast hyz) (by exact_mod_cast le_trans hzb hbM)).2.1
    have hnn : (0 : ℤ) ≤ 6 * (M : ℤ) ^ 2 * ((y : ℤ) - (x : ℤ)) * ((z : ℤ) - (y : ℤ)) := by
      have h1 : (0 : ℤ) ≤ (y : ℤ) - (x : ℤ) := by lia
      have h2 : (0 : ℤ) ≤ (z : ℤ) - (y : ℤ) := by lia
      positivity
    have hZ : qmGapEnergy (M : ℤ) (x : ℤ) (y : ℤ) + qmGapEnergy (M : ℤ) (y : ℤ) (z : ℤ) ≤
        qmGapEnergy (M : ℤ) (x : ℤ) (z : ℤ) := by linarith
    exact_mod_cast hZ
  · rw [(chordKernel_identities hM).2.2.1, (chordKernel_identities hM).2.2.1, (chordKernel_identities hM).2.2.1]
    have hdrop := (qm_and_f3_insertion_drop_ge (M := (M : ℤ)) (x := (x : ℤ)) (y := (y : ℤ)) (z := (z : ℤ))
      (by lia) (by exact_mod_cast hxy) (by exact_mod_cast hyz) (by exact_mod_cast le_trans hzb hbM)).2.2.2
    have hnn : (0 : ℤ) ≤ 4 * (M : ℤ) ^ 2 * ((y : ℤ) - (x : ℤ)) * ((z : ℤ) - (y : ℤ)) := by
      have h1 : (0 : ℤ) ≤ (y : ℤ) - (x : ℤ) := by lia
      have h2 : (0 : ℤ) ≤ (z : ℤ) - (y : ℤ) := by lia
      positivity
    have hZ : f3ConeGapEnergy (M : ℤ) (x : ℤ) (y : ℤ) + f3ConeGapEnergy (M : ℤ) (y : ℤ) (z : ℤ) ≤
        f3ConeGapEnergy (M : ℤ) (x : ℤ) (z : ℤ) := by linarith
    exact_mod_cast hZ
  · rw [(chordKernel_identities hM).2.2.2, (chordKernel_identities hM).2.2.2, (chordKernel_identities hM).2.2.2]
    have hxyQ : (x : ℚ) ≤ (y : ℚ) := by exact_mod_cast hxy
    have hyzQ : (y : ℚ) ≤ (z : ℚ) := by exact_mod_cast hyz
    have hzM : (z : ℚ) ≤ (M : ℚ) := by exact_mod_cast le_trans hzb hbM
    have hdrop := (cm_ptolemy_insertion_drop_eq_and_nonneg hMpos
      (by linarith [show (0 : ℚ) ≤ (x : ℚ) by positivity]) hxyQ hyzQ hzM).2
    linarith

/-- Tile-level `oldB` max-gap exclusion on any tile `[a, b]` (`a < b`). -/
theorem tile_maxGap_exclusion {a b : ℕ} (hab : a < b) {R_tile S_tile : Finset ℕ}
    (hR : ∀ r ∈ R_tile, a < r ∧ r < b) (hS : ∀ s ∈ S_tile, a < s ∧ s < b)
    (hgap : maxStep (adjSteps (anchoredTile a b R_tile)) <
            maxStep (adjSteps (anchoredTile a b S_tile))) :
    (R_tile \ S_tile).Nonempty := by
  have hSpos : 0 < maxStep (adjSteps (anchoredTile a b S_tile)) :=
    lt_of_le_of_lt (Nat.zero_le _) hgap
  obtain ⟨d, hd_mem, hd_eq⟩ := exists_mem_eq_maxStep hSpos
  obtain ⟨u, v, huS, hvS, huv, hdiff, hnoneS⟩ :=
    exists_consecutive_of_mem_adjSteps (sort_pairwise_lt (insert a (insert b S_tile))) hd_mem
  have hv_le_b : v ≤ b := by
    have hv := (Finset.mem_sort (· ≤ ·)).mp hvS
    rcases Finset.mem_insert.mp hv with hva | hv'
    · have hu := (Finset.mem_sort (· ≤ ·)).mp huS
      rcases Finset.mem_insert.mp hu with hua | hu'
      · lia
      · rcases Finset.mem_insert.mp hu' with hub | hu''
        · lia
        · have := (hS u hu'').1; lia
    · rcases Finset.mem_insert.mp hv' with hvb | hv''
      · rw [hvb]
      · exact le_of_lt (hS v hv'').2
  have ha_le_u : a ≤ u := by
    have hu := (Finset.mem_sort (· ≤ ·)).mp huS
    rcases Finset.mem_insert.mp hu with hua | hu'
    · rw [hua]
    · rcases Finset.mem_insert.mp hu' with hub | hu''
      · lia
      · exact le_of_lt (hS u hu'').1
  have haR : a ∈ anchoredTile a b R_tile :=
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self a (insert b R_tile))
  have hbR : b ∈ anchoredTile a b R_tile :=
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self b R_tile))
  obtain ⟨r, hr_mem, hur, hrv⟩ := exists_mem_open_of_maxStep_lt (anchoredTile a b R_tile) u v
    (sort_pairwise_lt (insert a (insert b R_tile))) ⟨a, haR, ha_le_u⟩ ⟨b, hbR, hv_le_b⟩
    (by rw [hdiff, hd_eq]; exact hgap)
  have hr_in : r ∈ R_tile := by
    have hr := (Finset.mem_sort (· ≤ ·)).mp hr_mem
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · lia
    · rcases Finset.mem_insert.mp hr' with rfl | hr''
      · lia
      · exact hr''
  have hr_notS : r ∉ S_tile := fun hrS =>
    hnoneS r ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hrS))) ⟨hur, hrv⟩
  exact ⟨r, Finset.mem_sdiff.mpr ⟨hr_in, hr_notS⟩⟩

/-- **Unified Five-Channel Tile-Level Gap-Placement Exclusion (`oldB ∨ totB ∨ Q_M ∨ F_3 ∨ C_M`):**
    On ANY tile `[a, b] ⊆ [0, M]` (`a < b`, `M ≥ 4`), if the screened radii `R_tile = burauScreenedRadii M ∩ Ioo a b`
    strictly beat the coarse semiprime catalog `S_tile = burauSemiprimeCatalog M ∩ Ioo a b` in ANY
    of the five channels (`oldB`, `totB`, `Q_M`, `F_3`, or `C_M`), then `(R_tile \ S_tile).Nonempty`
    and `HasGoldbachPair (2 * M)`! -/
theorem tile_five_channel_goldbach_exclusion {M a b : ℕ} (hM : 4 ≤ M) (hab : a < b) (hbM : b ≤ M)
    (hwin :
      let R_t := (burauScreenedRadii M).filter (fun r => a < r ∧ r < b)
      let S_t := (burauSemiprimeCatalog M).filter (fun r => a < r ∧ r < b)
      maxStep (adjSteps (anchoredTile a b R_t)) < maxStep (adjSteps (anchoredTile a b S_t)) ∨
      listPairSum (chordKernel embedBurau) (anchoredTile a b R_t) <
        listPairSum (chordKernel embedBurau) (anchoredTile a b S_t) ∨
      listPairSum (chordKernel (embedQM M)) (anchoredTile a b R_t) <
        listPairSum (chordKernel (embedQM M)) (anchoredTile a b S_t) ∨
      listPairSum (chordKernel (embedF3 M)) (anchoredTile a b R_t) <
        listPairSum (chordKernel (embedF3 M)) (anchoredTile a b S_t) ∨
      listPairSum (chordKernel (embedCM M)) (anchoredTile a b R_t) <
        listPairSum (chordKernel (embedCM M)) (anchoredTile a b S_t)) :
    (burauScreenedRadii M \ burauSemiprimeCatalog M).Nonempty ∧ HasGoldbachPair (2 * M) := by
  set R_t := (burauScreenedRadii M).filter (fun r => a < r ∧ r < b)
  set S_t := (burauSemiprimeCatalog M).filter (fun r => a < r ∧ r < b)
  have hRbd : ∀ r ∈ R_t, a < r ∧ r < b := fun r hr => (Finset.mem_filter.mp hr).2
  have hSbd : ∀ s ∈ S_t, a < s ∧ s < b := fun s hs => (Finset.mem_filter.mp hs).2
  obtain ⟨hsubB, hsubQ, hsubF, hsubC⟩ := all_four_chordKernels_subadditive (by lia : 0 < M) hbM
  have hne_tile : (R_t \ S_t).Nonempty := by
    have hcard_pos_of : ∀ {Φ : ℕ → ℚ × ℚ × ℚ},
        (∀ x y z : ℕ, a ≤ x → x ≤ y → y ≤ z → z ≤ b →
          chordKernel Φ x y + chordKernel Φ y z ≤ chordKernel Φ x z) →
        listPairSum (chordKernel Φ) (anchoredTile a b R_t) <
          listPairSum (chordKernel Φ) (anchoredTile a b S_t) → (R_t \ S_t).Nonempty := by
      intro Φ hsubΦ hlt
      have hcs := tile_chord_energy_witness_floor hab hsubΦ hRbd hSbd
      by_contra hempty
      have h0 : (R_t \ S_t).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hempty)
      rw [h0] at hcs; norm_num at hcs; linarith
    rcases hwin with h1 | h2 | h3 | h4 | h5
    · exact tile_maxGap_exclusion hab hRbd hSbd h1
    · exact hcard_pos_of hsubB h2
    · exact hcard_pos_of hsubQ h3
    · exact hcard_pos_of hsubF h4
    · exact hcard_pos_of hsubC h5
  obtain ⟨r, hr⟩ := hne_tile
  obtain ⟨hrR_t, hrNotS_t⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hrR, hrbd⟩ := Finset.mem_filter.mp hrR_t
  have hrNotS : r ∉ burauSemiprimeCatalog M := fun h => hrNotS_t (Finset.mem_filter.mpr ⟨h, hrbd⟩)
  have hrDiff : r ∈ burauScreenedRadii M \ burauSemiprimeCatalog M := Finset.mem_sdiff.mpr ⟨hrR, hrNotS⟩
  exact ⟨⟨r, hrDiff⟩, (burauScreened_sdiff_yields_goldbach hM hrDiff).2⟩

/-- **Quantitative Multi-Witness Producer on Any Tile (`m` Distinct Goldbach Witnesses):**
    If `m * E_Φ(R_t) < E_Φ(S_t)` in ANY of `totB`, `Q_M`, `F_3`, or `C_M` on tile `[a, b] ⊆ [0, M]`,
    then the tile contains **AT LEAST `m` distinct surviving `PA-PA` Goldbach witness radii**! -/
theorem tile_chord_multi_witness_floor {M a b m : ℕ} {Φ : ℕ → ℚ × ℚ × ℚ}
    (hab : a < b)
    (hsub : ∀ x y z : ℕ, a ≤ x → x ≤ y → y ≤ z → z ≤ b →
      chordKernel Φ x y + chordKernel Φ y z ≤ chordKernel Φ x z)
    (hdrop :
      let R_t := (burauScreenedRadii M).filter (fun r => a < r ∧ r < b)
      let S_t := (burauSemiprimeCatalog M).filter (fun r => a < r ∧ r < b)
      (m : ℚ) * listPairSum (chordKernel Φ) (anchoredTile a b R_t) <
        listPairSum (chordKernel Φ) (anchoredTile a b S_t)) :
    m ≤ (((burauScreenedRadii M).filter (fun r => a < r ∧ r < b)) \
         ((burauSemiprimeCatalog M).filter (fun r => a < r ∧ r < b))).card := by
  set R_t := (burauScreenedRadii M).filter (fun r => a < r ∧ r < b)
  set S_t := (burauSemiprimeCatalog M).filter (fun r => a < r ∧ r < b)
  have hcs := tile_chord_energy_witness_floor hab hsub (R_tile := R_t) (S_tile := S_t)
    (fun r hr => (Finset.mem_filter.mp hr).2) (fun s hs => (Finset.mem_filter.mp hs).2)
  have hER_nn : 0 ≤ listPairSum (chordKernel Φ) (anchoredTile a b R_t) := listPairSum_chord_nonneg Φ _
  by_contra hlt
  have hle : (R_t \ S_t).card + 1 ≤ m := by lia
  have hleQ : (((R_t \ S_t).card + 1 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast hle
  have hmul : (((R_t \ S_t).card + 1 : ℕ) : ℚ) * listPairSum (chordKernel Φ) (anchoredTile a b R_t) ≤
      (m : ℚ) * listPairSum (chordKernel Φ) (anchoredTile a b R_t) :=
    mul_le_mul_of_nonneg_right hleQ hER_nn
  linarith

-- ============================================================================
-- Section 3: Stage-1 `#150` Synergy (Reciprocal Harmonic Leg & `RationalPincer`)
-- ============================================================================

/-- **Pythagorean `(A, G, H, C)` Goldbach Reciprocal Harmonic Signature (`#150` `ef21`–`ef22`):**
    For any Goldbach pair `p + q = 2 * M` (`0 < p, q`), the Stage-1 `EuclideanFractionSignatures`
    carrier for `(p + q) / (p * q) = 2 * M / (p * q) = 2 / H(p, q)` satisfies:
    1. Exact rational decomposition `Rat.divInt (2 * M) (p * q) = 1 / p + 1 / q`;
    2. Reduced Euclidean convergent denominator divides `Nat.lcm p q`;
    3. Exact Kempner factorial termination depth obeys `K(cDen) ≤ max (K p) (K q)`. -/
theorem goldbach_pair_harmonic_reciprocal_signature {M p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hsum : p + q = 2 * M) :
    let x : FractionPair := { u := ((2 * M : ℕ) : ℤ), v := p * q, hv := Nat.mul_pos hp hq }
    let cDen := (terminalConvergent (euclideanFractionSigExec x)).cDen
    cDen ∣ Nat.lcm p q ∧
    Rat.divInt ((2 * M : ℕ) : ℤ) ((p * q : ℕ) : ℤ) = Rat.divInt 1 (p : ℤ) + Rat.divInt 1 (q : ℤ) ∧
    kempnerDepthExec cDen ≤ max (kempnerDepthExec p) (kempnerDepthExec q) := by
  have h21 := ef21_reciprocal_pair_readout p q hp hq
  have h22 := ef22_reciprocal_pair_kempner_ceiling p q hp hq
  dsimp only at h21 h22 ⊢
  rw [← hsum]
  exact ⟨h21.1, h21.2, h22⟩

/-- Explicit Stage-1 `RationalPincer` bracketing a positive integer witness ratio `[m / 1, (k + 1) / 1]`
    with exact rational width `(k + 1 - m) / 1` (pure discrete `ℕ`/`ℤ`/`ℚ`, `LAW-4`). -/
def witnessCountPincer (m k : ℕ) (hmk : m ≤ k + 1) : RationalPincer where
  loNum := (m : ℤ)
  loDen := 1
  hiNum := ((k + 1 : ℕ) : ℤ)
  hiDen := 1
  hlo := Nat.zero_lt_one
  hhi := Nat.zero_lt_one
  hord := by simp; exact_mod_cast hmk

theorem witnessCountPincer_width (m k : ℕ) (hmk : m ≤ k + 1) :
    pincerWidthQ (witnessCountPincer m k hmk) = Rat.divInt (((k + 1 : ℕ) : ℤ) - (m : ℤ)) 1 := by
  unfold pincerWidthQ witnessCountPincer; simp

-- ============================================================================
-- Section 4: Main-Chain Unified Five-Channel Tile Burau Gate & `(7!)^2`/`(6!)^2` Capstones
-- ============================================================================

/-- Main-chain Unified Five-Channel Tile-Level Burau Survival Gate above `(N₀!)^2`:
    For every `2 * M ≥ (N₀!)^2`, there exists SOME tile `[a, b] ⊆ [0, M]` on which at least ONE
    of the five gap-placement channels (`oldB ∨ totB ∨ Q_M ∨ F_3 ∨ C_M`) strictly separates `R_t` from `S_t`. -/
def UnifiedFiveChannelTileBurauGate (N₀ : ℕ) : Prop :=
  ∀ M : ℕ, (factorialExec N₀) ^ 2 ≤ 2 * M →
    ∃ a b : ℕ, a < b ∧ b ≤ M ∧
      let R_t := (burauScreenedRadii M).filter (fun r => a < r ∧ r < b)
      let S_t := (burauSemiprimeCatalog M).filter (fun r => a < r ∧ r < b)
      maxStep (adjSteps (anchoredTile a b R_t)) < maxStep (adjSteps (anchoredTile a b S_t)) ∨
      listPairSum (chordKernel embedBurau) (anchoredTile a b R_t) <
        listPairSum (chordKernel embedBurau) (anchoredTile a b S_t) ∨
      listPairSum (chordKernel (embedQM M)) (anchoredTile a b R_t) <
        listPairSum (chordKernel (embedQM M)) (anchoredTile a b S_t) ∨
      listPairSum (chordKernel (embedF3 M)) (anchoredTile a b R_t) <
        listPairSum (chordKernel (embedF3 M)) (anchoredTile a b S_t) ∨
      listPairSum (chordKernel (embedCM M)) (anchoredTile a b R_t) <
        listPairSum (chordKernel (embedCM M)) (anchoredTile a b S_t)

private theorem six_le_factorialExec {N₀ : ℕ} (hN : 3 ≤ N₀) : 6 ≤ factorialExec N₀ := by
  induction N₀, hN using Nat.le_induction with
  | base => norm_num [factorialExec]
  | succ k _ ih =>
    change 6 ≤ (k + 1) * factorialExec k
    exact le_trans ih (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))

theorem factorialCosetStepping_of_unifiedFiveChannelTileGate {N₀ : ℕ} (hN : 3 ≤ N₀)
    (hG : UnifiedFiveChannelTileBurauGate N₀) :
    FactorialCosetSteppingSurvivalGate N₀ := by
  intro E hE hEven
  obtain ⟨M, rfl⟩ := hEven
  have hM4 : 4 ≤ M := by have := six_le_factorialExec hN; nlinarith
  obtain ⟨a, b, hab, hbM, hwin⟩ := hG M hE
  obtain ⟨⟨r, hr⟩, _⟩ := tile_five_channel_goldbach_exclusion hM4 hab hbM hwin
  have hw := (burauScreened_sdiff_yields_goldbach hM4 hr).1
  exact ⟨Finset.Icc 3 M, by rw [Nat.mul_div_right M (by norm_num)], ⟨M - r, hw⟩⟩

/-- **Main-Chain Capstone (`(7!)^2 = 25,401,600`):** Discharging `UnifiedFiveChannelTileBurauGate 7`
    proves binary Goldbach for all even `E ≥ 4`. -/
theorem binary_goldbach_of_unified_five_channel_tile_gate_above_fact7_sq
    (hG : UnifiedFiveChannelTileBurauGate 7) :
    ∀ E : ℕ, 4 ≤ E → 2 ∣ E → HasGoldbachPair E :=
  binary_goldbach_of_factorial_coset_stepping_above_fact7_sq
    (factorialCosetStepping_of_unifiedFiveChannelTileGate (by norm_num) hG)

/-- **Main-Chain Capstone (`(6!)^2 = 518,400`):** Discharging `UnifiedFiveChannelTileBurauGate 6`
    proves binary Goldbach for all even `E ≥ 4`. -/
theorem binary_goldbach_of_unified_five_channel_tile_gate_above_fact6_sq
    (hG : UnifiedFiveChannelTileBurauGate 6) :
    ∀ E : ℕ, 4 ≤ E → 2 ∣ E → HasGoldbachPair E :=
  binary_goldbach_of_factorial_coset_stepping_above_fact6_sq
    (factorialCosetStepping_of_unifiedFiveChannelTileGate (by norm_num) hG)

#print axioms listPairSum_sort_anti_of_subset
#print axioms tile_chord_energy_witness_floor
#print axioms chordKernel_identities
#print axioms all_four_chordKernels_subadditive
#print axioms tile_maxGap_exclusion
#print axioms tile_five_channel_goldbach_exclusion
#print axioms tile_chord_multi_witness_floor
#print axioms goldbach_pair_harmonic_reciprocal_signature
#print axioms witnessCountPincer_width
#print axioms factorialCosetStepping_of_unifiedFiveChannelTileGate
#print axioms binary_goldbach_of_unified_five_channel_tile_gate_above_fact7_sq
#print axioms binary_goldbach_of_unified_five_channel_tile_gate_above_fact6_sq

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TilePlacementBurauGateAndMomentFloor
