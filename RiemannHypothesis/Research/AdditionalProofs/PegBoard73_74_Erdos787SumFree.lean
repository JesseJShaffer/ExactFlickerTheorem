import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite

set_option autoImplicit false

/-!
# Peg Board Points #74–#75 — Erdős Problem 787 (Sum-Avoiding Subsets)

Unconditional Lean 4.36 proofs of two unclaimed variants from
`FormalConjectures/ErdosProblems/787.lean`:

1. `Erdos787.erdos_787.variants.integers (n : ℕ) : g ℤ n = g ℝ n` (Choi)
2. `Erdos787.erdos_787.variants.klarner : ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c * Real.log n ≤ (g ℝ n : ℝ)` (Klarner)

Definitions (`Finset.restrictedSumset`, `Erdos787.g`) match `FormalConjectures` verbatim.
-/

namespace Finset

/--
The restricted sumset of a set $S$, denoted $S \hat{+} S$, is the set
$\lbrace s_1 + s_2 : s_1, s_2 \in S, s_1 \neq s_2 \rbrace$.
-/
def restrictedSumset {α : Type*} [Add α] [DecidableEq α] (S : Finset α) : Finset α :=
  S.offDiag.image (fun p => p.1 + p.2)

end Finset

open Filter

namespace Erdos787

/--
`g G n` is the largest `m` such that every set `A` of `n` elements of `G` has a subset `B` with
$\lvert B\rvert \geq m$ and $b_1 + b_2 \notin A$ for all distinct $b_1, b_2 \in B$.
-/
noncomputable def g (G : Type*) [Add G] [DecidableEq G] (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∀ A : Finset G, A.card = n →
    ∃ B ⊆ A, m ≤ B.card ∧ Disjoint B.restrictedSumset A}

private lemma disjoint_restrictedSumset_iff {G : Type*} [Add G] [DecidableEq G]
    (A B : Finset G) :
    Disjoint B.restrictedSumset A ↔ ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → b₁ + b₂ ∉ A := by
  unfold Finset.restrictedSumset
  rw [Finset.disjoint_left]
  constructor
  · intro h b₁ hb₁ b₂ hb₂ hne hmem
    have hmem' : b₁ + b₂ ∈ Finset.image (fun p : G × G => p.1 + p.2) B.offDiag :=
      Finset.mem_image.2 ⟨(b₁, b₂), Finset.mem_offDiag.2 ⟨hb₁, hb₂, hne⟩, rfl⟩
    exact h hmem' hmem
  · intro h x hx hxA
    obtain ⟨⟨b₁, b₂⟩, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hb₁, hb₂, hne⟩ := Finset.mem_offDiag.1 hp
    exact h b₁ hb₁ b₂ hb₂ hne hxA

private lemma bddAbove_gSet (G : Type*) [Add G] [DecidableEq G] [Infinite G] (n : ℕ) :
    BddAbove {m : ℕ | ∀ A : Finset G, A.card = n →
      ∃ B ⊆ A, m ≤ B.card ∧ Disjoint B.restrictedSumset A} := by
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨A, hA⟩ := Infinite.exists_subset_card_eq G n
  obtain ⟨B, hBA, hmB, _⟩ := hm A hA
  exact hmB.trans ((Finset.card_le_card hBA).trans_eq hA)

private lemma nonempty_gSet (G : Type*) [Add G] [DecidableEq G] (n : ℕ) :
    ({m : ℕ | ∀ A : Finset G, A.card = n →
      ∃ B ⊆ A, m ≤ B.card ∧ Disjoint B.restrictedSumset A}).Nonempty := by
  refine ⟨0, fun A _ => ⟨∅, Finset.empty_subset A, Nat.zero_le _, ?_⟩⟩
  rw [disjoint_restrictedSumset_iff]
  intro b₁ hb₁
  exact absurd hb₁ (Finset.notMem_empty b₁)

/-! ### Part 1: Reduction from `ℝ` to `ℤ` (`g ℤ n = g ℝ n`) -/

private lemma base_repr_eq_zero :
    ∀ (d : ℕ) (M : ℤ) (a : Fin d → ℤ),
      (∀ i, |a i| < M) → (∑ i : Fin d, a i * M ^ i.val = 0) → ∀ i, a i = 0
  | 0, _, _, _, _, i => Fin.elim0 i
  | d + 1, M, a, hlt, hsum, i => by
    rw [Fin.sum_univ_succ] at hsum
    have hMpos : 0 < M := lt_of_le_of_lt (abs_nonneg (a 0)) (hlt 0)
    have hpow : ∑ j : Fin d, a j.succ * M ^ (j.val + 1) =
        M * ∑ j : Fin d, a j.succ * M ^ j.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ']
      ring
    have hsum' : a 0 + M * ∑ j : Fin d, a j.succ * M ^ j.val = 0 := by
      simpa [pow_zero, mul_one, hpow] using hsum
    have hdvd : M ∣ a 0 := by
      refine ⟨-(∑ j : Fin d, a j.succ * M ^ j.val), ?_⟩
      linarith
    have ha0 : a 0 = 0 := by
      rcases hdvd with ⟨k, hk⟩
      by_contra hne
      have hk0 : k ≠ 0 := fun h => hne (by simp [hk, h])
      have hk1 : 1 ≤ |k| := Int.one_le_abs hk0
      have hge : M ≤ |a 0| := by
        rw [hk, abs_mul, abs_of_pos hMpos]
        exact le_mul_of_one_le_right (le_of_lt hMpos) hk1
      exact not_lt_of_ge hge (hlt 0)
    have htail : ∑ j : Fin d, a j.succ * M ^ j.val = 0 := by
      rw [ha0, zero_add, mul_eq_zero] at hsum'
      exact hsum'.resolve_left (ne_of_gt hMpos)
    refine Fin.cases ha0 (fun j => ?_) i
    exact base_repr_eq_zero d M (fun j => a j.succ) (fun j => hlt j.succ) htail j

private lemma exists_freiman_to_int (A : Finset ℝ) :
    ∃ φ : ℝ → ℤ, Set.InjOn φ (A : Set ℝ) ∧
      ∀ a ∈ A, ∀ b ∈ A, a + b ∈ A → φ a + φ b = φ (a + b) := by
  classical
  let V : Submodule ℚ ℝ := Submodule.span ℚ (A : Set ℝ)
  have : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ A.finite_toSet
  let d : ℕ := Module.finrank ℚ V
  let bas : Module.Basis (Fin d) ℚ V := Module.finBasis ℚ V
  let coord : ℝ → Fin d → ℚ := fun x i =>
    if hx : x ∈ A then bas.repr ⟨x, Submodule.subset_span hx⟩ i else 0
  let D : ℕ := ∏ x ∈ A, ∏ i : Fin d, (coord x i).den
  have hDpos : 0 < D :=
    Finset.prod_pos fun x _ => Finset.prod_pos fun i _ => (coord x i).pos
  let zc : ℝ → Fin d → ℤ := fun x i =>
    ((D / (coord x i).den : ℕ) : ℤ) * (coord x i).num
  have hzc_cast : ∀ x ∈ A, ∀ i : Fin d, (zc x i : ℚ) = (D : ℚ) * coord x i := by
    intro x hx i
    have hdvd_inner : (coord x i).den ∣ ∏ j : Fin d, (coord x j).den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hdvd : (coord x i).den ∣ D :=
      dvd_trans hdvd_inner (Finset.dvd_prod_of_mem _ hx)
    have hmul : (D / (coord x i).den) * (coord x i).den = D := Nat.div_mul_cancel hdvd
    have hmul_q : ((D / (coord x i).den : ℕ) : ℚ) * ((coord x i).den : ℚ) = (D : ℚ) := by
      exact_mod_cast hmul
    calc
      (zc x i : ℚ) = ((D / (coord x i).den : ℕ) : ℚ) * ((coord x i).num : ℚ) := by
        simp only [zc, Int.cast_mul, Int.cast_natCast]
      _ = ((D / (coord x i).den : ℕ) : ℚ) * (coord x i * ((coord x i).den : ℚ)) := by
        rw [Rat.mul_den_eq_num]
      _ = (((D / (coord x i).den : ℕ) : ℚ) * ((coord x i).den : ℚ)) * coord x i := by ring
      _ = (D : ℚ) * coord x i := by rw [hmul_q]
  let K : ℕ := A.sup fun x => Finset.univ.sup fun i : Fin d => (zc x i).natAbs
  let M : ℤ := 2 * (K : ℤ) + 1
  let φ : ℝ → ℤ := fun x => ∑ i : Fin d, zc x i * M ^ i.val
  have hzc_le : ∀ x ∈ A, ∀ i : Fin d, |zc x i| ≤ (K : ℤ) := by
    intro x hx i
    have h1 : (zc x i).natAbs ≤ Finset.univ.sup (fun j : Fin d => (zc x j).natAbs) :=
      Finset.le_sup (f := fun j : Fin d => (zc x j).natAbs) (Finset.mem_univ i)
    have h2 : Finset.univ.sup (fun j : Fin d => (zc x j).natAbs) ≤ K :=
      Finset.le_sup (f := fun y => Finset.univ.sup fun j : Fin d => (zc y j).natAbs) hx
    have h3 : (zc x i).natAbs ≤ K := le_trans h1 h2
    rw [← Int.natCast_natAbs]
    exact_mod_cast h3
  refine ⟨φ, ?_, ?_⟩
  · intro x hx y hy hxy
    have hxA : x ∈ A := hx
    have hyA : y ∈ A := hy
    have hdiff : ∑ i : Fin d, (zc x i - zc y i) * M ^ i.val = 0 := by
      have : ∑ i : Fin d, (zc x i - zc y i) * M ^ i.val = φ x - φ y := by
        simp only [φ, sub_mul, Finset.sum_sub_distrib]
      rw [this, hxy, sub_self]
    have hlt : ∀ i : Fin d, |zc x i - zc y i| < M := by
      intro i
      have htri : |zc x i - zc y i| ≤ |zc x i| + |zc y i| := abs_sub (zc x i) (zc y i)
      have hbx := hzc_le x hxA i
      have hby := hzc_le y hyA i
      linarith
    have hzeq : ∀ i : Fin d, zc x i = zc y i := fun i =>
      sub_eq_zero.mp (base_repr_eq_zero d M (fun j => zc x j - zc y j) hlt hdiff i)
    have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hDpos)
    have hrepr : bas.repr ⟨x, Submodule.subset_span hxA⟩ =
        bas.repr ⟨y, Submodule.subset_span hyA⟩ := by
      ext i
      have hq : (D : ℚ) * coord x i = (D : ℚ) * coord y i := by
        rw [← hzc_cast x hxA i, ← hzc_cast y hyA i, hzeq i]
      have hci : coord x i = coord y i := mul_left_cancel₀ hDne hq
      have hx' : coord x i = bas.repr ⟨x, Submodule.subset_span hxA⟩ i := by
        simp [coord, hxA]
      have hy' : coord y i = bas.repr ⟨y, Submodule.subset_span hyA⟩ i := by
        simp [coord, hyA]
      rw [← hx', ← hy']
      exact hci
    have hveq : (⟨x, Submodule.subset_span hxA⟩ : V) = ⟨y, Submodule.subset_span hyA⟩ :=
      bas.repr.injective hrepr
    exact congrArg Subtype.val hveq
  · intro a ha b hb hab
    have hadd_i : ∀ i : Fin d, zc a i + zc b i = zc (a + b) i := by
      intro i
      have hveq : (⟨a, Submodule.subset_span ha⟩ : V) + ⟨b, Submodule.subset_span hb⟩ =
          ⟨a + b, Submodule.subset_span hab⟩ := rfl
      have ha' : coord a i = bas.repr ⟨a, Submodule.subset_span ha⟩ i := by simp [coord, ha]
      have hb' : coord b i = bas.repr ⟨b, Submodule.subset_span hb⟩ i := by simp [coord, hb]
      have hab' : coord (a + b) i = bas.repr ⟨a + b, Submodule.subset_span hab⟩ i := by
        simp [coord, hab]
      have hci : coord a i + coord b i = coord (a + b) i := by
        rw [ha', hb', hab', ← hveq, map_add, Finsupp.add_apply]
      have hq : ((zc a i + zc b i : ℤ) : ℚ) = ((zc (a + b) i : ℤ) : ℚ) := by
        push_cast
        rw [hzc_cast a ha i, hzc_cast b hb i, hzc_cast (a + b) hab i, ← mul_add, hci]
      exact_mod_cast hq
    simp only [φ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul, hadd_i i]

/--
This function was considered by Erdős and Moser. Choi observed that, without loss of generality,
one can assume that $A\subset \mathbb{Z}$.

Here this means that sets of integers give the same value $g(n)$ as sets of reals.
-/
theorem erdos_787.variants.integers (n : ℕ) : g ℤ n = g ℝ n := by
  apply le_antisymm
  · refine csSup_le (nonempty_gSet ℤ n) fun m hm => ?_
    refine le_csSup (bddAbove_gSet ℝ n) fun A hA => ?_
    obtain ⟨φ, hinj, hadd⟩ := exists_freiman_to_int A
    let A' : Finset ℤ := A.image φ
    have hA'card : A'.card = n := by
      rw [Finset.card_image_of_injOn hinj, hA]
    obtain ⟨B', hB'sub, hmB', hdisj'⟩ := hm A' hA'card
    let B : Finset ℝ := A.filter (fun x => φ x ∈ B')
    have hBsub : B ⊆ A := Finset.filter_subset _ A
    have hBimg : B.image φ = B' := by
      ext z
      simp only [Finset.mem_image, B, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hxz⟩, rfl⟩
        exact hxz
      · intro hz
        obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp (hB'sub hz)
        exact ⟨x, ⟨hxA, hz⟩, rfl⟩
    have hBcard : B.card = B'.card := by
      have hinjB : Set.InjOn φ (B : Set ℝ) := hinj.mono (by exact_mod_cast hBsub)
      rw [← hBimg, Finset.card_image_of_injOn hinjB]
    refine ⟨B, hBsub, hBcard ▸ hmB', ?_⟩
    rw [disjoint_restrictedSumset_iff] at hdisj' ⊢
    intro b₁ hb₁ b₂ hb₂ hne hmem
    have hb₁A : b₁ ∈ A := hBsub hb₁
    have hb₂A : b₂ ∈ A := hBsub hb₂
    have hb₁' : φ b₁ ∈ B' := (Finset.mem_filter.mp hb₁).2
    have hb₂' : φ b₂ ∈ B' := (Finset.mem_filter.mp hb₂).2
    have hne' : φ b₁ ≠ φ b₂ := fun h => hne (hinj hb₁A hb₂A h)
    have hmem' : φ b₁ + φ b₂ ∈ A' := by
      rw [hadd b₁ hb₁A b₂ hb₂A hmem]
      exact Finset.mem_image_of_mem φ hmem
    exact hdisj' (φ b₁) hb₁' (φ b₂) hb₂' hne' hmem'
  · refine csSup_le (nonempty_gSet ℝ n) fun m hm => ?_
    refine le_csSup (bddAbove_gSet ℤ n) fun A hA => ?_
    let A' : Finset ℝ := A.image (Int.cast : ℤ → ℝ)
    have hA'card : A'.card = n := by
      rw [Finset.card_image_of_injective A Int.cast_injective, hA]
    obtain ⟨B', hB'sub, hmB', hdisj'⟩ := hm A' hA'card
    let B : Finset ℤ := A.filter (fun z => (z : ℝ) ∈ B')
    have hBsub : B ⊆ A := Finset.filter_subset _ A
    have hBimg : B.image (Int.cast : ℤ → ℝ) = B' := by
      ext r
      simp only [Finset.mem_image, B, Finset.mem_filter]
      constructor
      · rintro ⟨z, ⟨_, hzr⟩, rfl⟩
        exact hzr
      · intro hr
        obtain ⟨z, hzA, rfl⟩ := Finset.mem_image.mp (hB'sub hr)
        exact ⟨z, ⟨hzA, hr⟩, rfl⟩
    have hBcard : B.card = B'.card := by
      rw [← hBimg, Finset.card_image_of_injective B Int.cast_injective]
    refine ⟨B, hBsub, hBcard ▸ hmB', ?_⟩
    rw [disjoint_restrictedSumset_iff] at hdisj' ⊢
    intro b₁ hb₁ b₂ hb₂ hne hmem
    have hb₁' : (b₁ : ℝ) ∈ B' := (Finset.mem_filter.mp hb₁).2
    have hb₂' : (b₂ : ℝ) ∈ B' := (Finset.mem_filter.mp hb₂).2
    have hne' : (b₁ : ℝ) ≠ (b₂ : ℝ) := fun h => hne (Int.cast_injective h)
    have hmem' : (b₁ : ℝ) + (b₂ : ℝ) ∈ A' := by
      have : ((b₁ + b₂ : ℤ) : ℝ) ∈ A' := Finset.mem_image_of_mem _ hmem
      simpa using this
    exact hdisj' (b₁ : ℝ) hb₁' (b₂ : ℝ) hb₂' hne' hmem'

/-! ### Part 2: Klarner's greedy logarithmic lower bound -/

private lemma greedy_pos_step (A : Finset ℝ) :
    ∀ k : ℕ, 2 ^ k ≤ (A.filter (0 < ·)).card + 1 →
      ∃ B S : Finset ℝ,
        B ⊆ A.filter (0 < ·) ∧ S ⊆ A.filter (0 < ·) ∧
        B.card = k ∧ ((A.filter (0 < ·)) \ S).card ≤ 2 ^ k - 1 ∧
        (∀ b ∈ B, ∀ s ∈ S, s < b ∧ s + b ∉ A) ∧
        Disjoint B.restrictedSumset A := by
  classical
  set P : Finset ℝ := A.filter (0 < ·)
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨∅, P, Finset.empty_subset P, subset_rfl, rfl, by simp,
      fun b hb => absurd hb (Finset.notMem_empty b), ?_⟩
    rw [disjoint_restrictedSumset_iff]
    intro b₁ hb₁
    exact absurd hb₁ (Finset.notMem_empty b₁)
  | succ k ih =>
    intro hpow
    have hk_le : 2 ^ k ≤ P.card + 1 := by
      have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
      exact le_trans this hpow
    obtain ⟨B, S, hBP, hSP, hBcard, hScard, hBS, hdisj⟩ := ih hk_le
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have hSnonempty : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sdiff_empty] at hScard
      have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      have hsub : 2 ^ k = (2 ^ k - 1) + 1 := (Nat.sub_add_cancel h2k_pos).symm
      linarith
    let b : ℝ := S.max' hSnonempty
    have hbS : b ∈ S := Finset.max'_mem S hSnonempty
    have hbP : b ∈ P := hSP hbS
    have hbpos : 0 < b := (Finset.mem_filter.mp hbP).2
    have hb_not_B : b ∉ B := fun hbB => lt_irrefl b (hBS b hbB b hbS).1
    let B' : Finset ℝ := insert b B
    let S' : Finset ℝ := (S.erase b).filter (fun s => s + b ∉ A)
    have hB'P : B' ⊆ P := Finset.insert_subset hbP hBP
    have hS'S : S' ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset b S)
    have hS'P : S' ⊆ P := hS'S.trans hSP
    have hB'card : B'.card = k + 1 := by
      rw [Finset.card_insert_of_notMem hb_not_B, hBcard]
    let bad : Finset ℝ := (S.erase b).filter (fun s => s + b ∈ A)
    have hbad_sub : bad.image (fun s => s + b) ⊆ P \ S := by
      intro y hy
      obtain ⟨s, hsbad, rfl⟩ := Finset.mem_image.mp hy
      have hs_erase : s ∈ S.erase b := (Finset.mem_filter.mp hsbad).1
      have hsbA : s + b ∈ A := (Finset.mem_filter.mp hsbad).2
      have hsS : s ∈ S := Finset.mem_of_mem_erase hs_erase
      have hspos : 0 < s := (Finset.mem_filter.mp (hSP hsS)).2
      have hsb_gt : b < s + b := by linarith
      have hsb_not_S : s + b ∉ S := fun h =>
        not_lt_of_ge (Finset.le_max' S (s + b) h) hsb_gt
      have hsbP : s + b ∈ P := Finset.mem_filter.mpr ⟨hsbA, by linarith⟩
      exact Finset.mem_sdiff.mpr ⟨hsbP, hsb_not_S⟩
    have hbad_card : bad.card ≤ (P \ S).card := by
      have hinj : Function.Injective (fun s : ℝ => s + b) := add_left_injective b
      rw [← Finset.card_image_of_injective bad hinj]
      exact Finset.card_le_card hbad_sub
    have hsdiff_sub : P \ S' ⊆ (P \ S) ∪ insert b bad := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxP, hx_not_S'⟩
      by_cases hxS : x ∈ S
      · by_cases hxb : x = b
        · exact Finset.mem_union_right _ (by simp [hxb])
        · have hx_erase : x ∈ S.erase b := Finset.mem_erase.mpr ⟨hxb, hxS⟩
          have hxbA : x + b ∈ A := by
            by_contra hnot
            exact hx_not_S' (Finset.mem_filter.mpr ⟨hx_erase, hnot⟩)
          exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨hx_erase, hxbA⟩))
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxP, hxS⟩)
    have hS'card : (P \ S').card ≤ 2 ^ (k + 1) - 1 := by
      have h1 : (P \ S').card ≤ ((P \ S) ∪ insert b bad).card := Finset.card_le_card hsdiff_sub
      have h2 : ((P \ S) ∪ insert b bad).card ≤ (P \ S).card + (insert b bad).card :=
        Finset.card_union_le _ _
      have h3 : (insert b bad).card ≤ bad.card + 1 := Finset.card_insert_le b bad
      have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      have h2k_ge : 1 ≤ 2 ^ k := h2k_pos
      have hmul : 2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by
        have hsub : 2 ^ k = (2 ^ k - 1) + 1 := (Nat.sub_add_cancel h2k_ge).symm
        have : 2 ^ (k + 1) = (2 * (2 ^ k - 1) + 1) + 1 := by linarith
        exact (Nat.sub_eq_of_eq_add this).symm
      linarith
    have hB'S' : ∀ x ∈ B', ∀ s ∈ S', s < x ∧ s + x ∉ A := by
      intro x hx s hs
      have hs_erase : s ∈ S.erase b := (Finset.mem_filter.mp hs).1
      have hsb_notA : s + b ∉ A := (Finset.mem_filter.mp hs).2
      have hs_ne_b : s ≠ b := (Finset.mem_erase.mp hs_erase).1
      have hsS : s ∈ S := Finset.mem_of_mem_erase hs_erase
      rcases Finset.mem_insert.mp hx with rfl | hxB
      · exact ⟨lt_of_le_of_ne (Finset.le_max' S s hsS) hs_ne_b, hsb_notA⟩
      · exact hBS x hxB s hsS
    have hdisj' : Disjoint B'.restrictedSumset A := by
      rw [disjoint_restrictedSumset_iff] at hdisj ⊢
      intro x hx y hy hne
      rcases Finset.mem_insert.mp hx with rfl | hxB
      · rcases Finset.mem_insert.mp hy with rfl | hyB
        · exact absurd rfl hne
        · exact (hBS y hyB b hbS).2
      · rcases Finset.mem_insert.mp hy with rfl | hyB
        · rw [add_comm]
          exact (hBS x hxB b hbS).2
        · exact hdisj x hxB y hyB hne
    exact ⟨B', S', hB'P, hS'P, hB'card, hS'card, hB'S', hdisj'⟩

private lemma exists_subset_of_pos_card (A : Finset ℝ) (k : ℕ)
    (hpow : 2 ^ k ≤ (A.filter (0 < ·)).card + 1) :
    ∃ B ⊆ A, k ≤ B.card ∧ Disjoint B.restrictedSumset A := by
  obtain ⟨B, _, hBP, _, hBcard, _, _, hdisj⟩ := greedy_pos_step A k hpow
  exact ⟨B, hBP.trans (Finset.filter_subset _ A), le_of_eq hBcard.symm, hdisj⟩

private lemma exists_subset_of_card (A : Finset ℝ) (n : ℕ) (hA : A.card = n) (hn : 16 ≤ n) :
    ∃ B ⊆ A, Nat.log 2 ((n - 1) / 2) ≤ B.card ∧ Disjoint B.restrictedSumset A := by
  classical
  let P : Finset ℝ := A.filter (0 < ·)
  let N : Finset ℝ := A.filter (· < 0)
  have hcover : A ⊆ P ∪ N ∪ {0} := by
    intro x hx
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hlt⟩))
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self 0)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hgt⟩))
  have hcard_le : n ≤ P.card + N.card + 1 := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le (P ∪ N) {0}
    have h3 := Finset.card_union_le P N
    simp only [Finset.card_singleton] at h2
    linarith
  set m : ℕ := (n - 1) / 2 with hm_def
  have hm_pos : 1 ≤ m := by
    have hsub : 15 ≤ n - 1 := by
      have : n = (n - 1) + 1 := (Nat.sub_add_cancel (by linarith)).symm
      linarith
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
  have hpow_m : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (ne_of_gt hm_pos)
  have hside : m ≤ P.card ∨ m ≤ N.card := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hP, hN⟩
    have hP1 : P.card + 1 ≤ m := hP
    have hN1 : N.card + 1 ≤ m := hN
    have hdiv : 2 * m ≤ n - 1 := by
      rw [hm_def]
      exact Nat.mul_div_le (n - 1) 2
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel (by linarith)).symm
    linarith
  rcases hside with hPm | hNm
  · exact exists_subset_of_pos_card A (Nat.log 2 m) (by linarith)
  · let A' : Finset ℝ := A.image Neg.neg
    have hNsub : N.image Neg.neg ⊆ A'.filter (0 < ·) := by
      intro y hy
      obtain ⟨x, hxN, rfl⟩ := Finset.mem_image.mp hy
      have hxA : x ∈ A := (Finset.mem_filter.mp hxN).1
      have hxneg : x < 0 := (Finset.mem_filter.mp hxN).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem Neg.neg hxA, neg_pos.mpr hxneg⟩
    have hP'card : N.card ≤ (A'.filter (0 < ·)).card := by
      rw [← Finset.card_image_of_injective N neg_injective]
      exact Finset.card_le_card hNsub
    obtain ⟨B', hB'sub, hkB', hdisj'⟩ :=
      exists_subset_of_pos_card A' (Nat.log 2 m) (by linarith)
    let B : Finset ℝ := B'.image Neg.neg
    have hBsub : B ⊆ A := by
      intro x hx
      obtain ⟨y, hyB', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hzA, rfl⟩ := Finset.mem_image.mp (hB'sub hyB')
      simpa using hzA
    have hBcard : B.card = B'.card := Finset.card_image_of_injective B' neg_injective
    refine ⟨B, hBsub, hBcard ▸ hkB', ?_⟩
    rw [disjoint_restrictedSumset_iff] at hdisj' ⊢
    intro b₁ hb₁ b₂ hb₂ hne hmem
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hb₁
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hb₂
    have hyne : y₁ ≠ y₂ := fun h => hne (congrArg Neg.neg h)
    have hymem : y₁ + y₂ ∈ A' := by
      have hneg : -(-y₁ + -y₂) = y₁ + y₂ := by ring
      rw [← hneg]
      exact Finset.mem_image_of_mem Neg.neg hmem
    exact hdisj' y₁ hy₁ y₂ hy₂ hyne hymem

/--
Klarner proved $g(n) \gg \log n$ (indeed, a greedy construction suffices).
-/
theorem erdos_787.variants.klarner :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c * Real.log n ≤ (g ℝ n : ℝ) := by
  refine ⟨1 / 3, by norm_num, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨16, fun n hn => ?_⟩
  set m : ℕ := (n - 1) / 2 with hm_def
  set k : ℕ := Nat.log 2 m
  have hkg : k ≤ g ℝ n :=
    le_csSup (bddAbove_gSet ℝ n) fun A hA => exists_subset_of_card A n hA hn
  have hm4 : 4 ≤ m := by
    have hsub : 15 ≤ n - 1 := by
      have : n = (n - 1) + 1 := (Nat.sub_add_cancel (by linarith)).symm
      linarith
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
  have hk2 : 2 ≤ k := by
    have hpow2 : 2 ^ 2 ≤ m := by norm_num; linarith
    exact Nat.le_log_of_pow_le (by norm_num) hpow2
  have hn_lt_4m : n ≤ 4 * m := by
    have hdiv : 2 * m + (n - 1) % 2 = n - 1 := by
      rw [hm_def]
      exact Nat.div_add_mod (n - 1) 2
    have hmod : (n - 1) % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt (n - 1) (by norm_num))
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel (by linarith)).symm
    linarith
  have hm_lt : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hn_le_pow : (n : ℝ) ≤ (2 : ℝ) ^ (k + 3) := by
    have hnat : n ≤ 2 ^ (k + 3) := by
      have hpow : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by
        rw [show k + 3 = (k + 1) + 2 from rfl, pow_add]
        norm_num
        ring
      linarith
    exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by linarith)
  have hlog_le : Real.log (n : ℝ) ≤ ((k + 3 : ℕ) : ℝ) * Real.log 2 := by
    have h1 := Real.log_le_log hn_pos hn_le_pow
    rwa [Real.log_pow] at h1
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hk3_le : ((k + 3 : ℕ) : ℝ) ≤ 3 * (k : ℝ) := by
    have hnat : k + 3 ≤ 3 * k := by linarith
    exact_mod_cast hnat
  have hkg_real : (k : ℝ) ≤ (g ℝ n : ℝ) := by exact_mod_cast hkg
  have hk3_nonneg : (0 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlog_le2 : Real.log (n : ℝ) ≤ 3 * (k : ℝ) := by
    calc
      Real.log (n : ℝ) ≤ ((k + 3 : ℕ) : ℝ) * Real.log 2 := hlog_le
      _ ≤ ((k + 3 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 hk3_nonneg
      _ = ((k + 3 : ℕ) : ℝ) := mul_one _
      _ ≤ 3 * (k : ℝ) := hk3_le
  linarith

end Erdos787
