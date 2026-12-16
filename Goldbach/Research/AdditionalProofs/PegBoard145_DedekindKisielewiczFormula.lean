import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Antichain
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Peg Board #145 — Kisielewicz's Formula for Dedekind Numbers (`Wikipedia/DedekindNumber.lean`)

Full pure-discrete formalization of Kisielewicz's (1988) exact closed-form arithmetic formula
for the Dedekind numbers `M(n)`, closing the sole unclaimed `research solved` target in
`FormalConjectures/Wikipedia/DedekindNumber.lean`:
- `M_eq_kisielewiczFormula` (`M = kisielewiczFormula`).

Proof architecture:
1. Establish the exact bijection `equivMonotoneSperner n` between monotone Boolean functions
   `(Fin n → Bool) → Bool` and Sperner families (antichains) of subsets of `Fin n`, proving
   `M = M'`.
2. Build an explicit recursive bitmask bijection `encodeSet n : Finset (Fin n) → ℕ` /
   `decodeSet n : ℕ → Finset (Fin n)` onto `Fin (2 ^ n)` satisfying `s ⊆ t → encodeSet n s ≤ encodeSet n t`
   and `(encodeSet n s).testBit m = (if h : m < n then (⟨m, h⟩ ∈ s) else false)`.
3. Lift to families `Fin (2 ^ (2 ^ n)) ≃ Finset (Finset (Fin n))` and prove that for every
   `k < 2 ^ (2 ^ n)`, Kisielewicz's nested product equals `1` if the encoded family is Sperner
   and `0` otherwise.

Companion open problems in the same upstream file (`M_eq` and `Dedekind_10`) remain explicitly
**OPEN** and are not claimed here.
-/

open Finset

namespace PegBoard145_DedekindKisielewiczFormula

/-! ### Part 1: Exact upstream definitions -/

instance piFinBoolDecidableLE {n : ℕ} :
    DecidableRel (fun (a b : Fin n → Bool) => a ≤ b) :=
  fun a b => show Decidable (a ≤ b) from by
    rw [Pi.le_def]
    exact Fintype.decidableForallFintype

/-- `M n` is the number of monotone Boolean functions on `n` variables. -/
def M (n : ℕ) : ℕ :=
  Fintype.card {f : (Fin n → Bool) → Bool // Monotone f}

/-- A Sperner family (antichain) of subsets of `Fin n`. -/
def IsSperner {n : ℕ} (A : Finset (Finset (Fin n))) : Prop :=
  IsAntichain (fun s t => s ⊆ t) (A : Set (Finset (Fin n)))

instance isSpernerDecidable {n : ℕ} :
    DecidablePred (fun A : Finset (Finset (Fin n)) => IsSperner A) :=
  fun A => by
    unfold IsSperner IsAntichain Set.Pairwise
    simp only [Finset.mem_coe, Pi.compl_apply, compl_iff_not]
    exact inferInstance

/-- `M' n` is the number of antichains (Sperner families) of subsets of `Fin n`. -/
def M' (n : ℕ) : ℕ :=
  Fintype.card {A : Finset (Finset (Fin n)) // IsSperner A}

/-- Kisielewicz's (1988) closed-form arithmetic formula for the Dedekind numbers. -/
def kisielewiczFormula (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (2 ^ (2 ^ n)), ∏ j ∈ Finset.Icc 1 (2 ^ n), ∏ i ∈ Finset.range j,
    (1 - (k.testBit i).toNat * (k.testBit j).toNat * ∏ m ∈ Finset.range (i.log2 + 1),
      (1 - (i.testBit m).toNat + (i.testBit m).toNat * (j.testBit m).toNat))

/-! ### Part 2: Bijection between monotone Boolean functions and Sperner families (`M = M'`) -/

private def indBool {n : ℕ} (s : Finset (Fin n)) : Fin n → Bool :=
  fun i => if i ∈ s then true else false

private def supp {n : ℕ} (v : Fin n → Bool) : Finset (Fin n) :=
  univ.filter (fun i => v i = true)

private def toSperner {n : ℕ} (f : (Fin n → Bool) → Bool) : Finset (Finset (Fin n)) :=
  univ.filter (fun s =>
    f (indBool s) = true ∧ ∀ t : Finset (Fin n), t ⊆ s → f (indBool t) = true → s ⊆ t)

private def fromSperner {n : ℕ} (A : Finset (Finset (Fin n))) (v : Fin n → Bool) : Bool :=
  if ∃ s ∈ A, ∀ i ∈ s, v i = true then true else false

private lemma indBool_supp {n : ℕ} (v : Fin n → Bool) : indBool (supp v) = v := by
  funext i
  unfold indBool supp
  cases h : v i <;> simp [h]

private lemma indBool_le_iff {n : ℕ} (s t : Finset (Fin n)) :
    indBool s ≤ indBool t ↔ s ⊆ t := by
  rw [Pi.le_def, Finset.subset_iff]
  constructor
  · intro h i hi
    have hi' := h i
    unfold indBool at hi'
    simp only [hi, ↓reduceIte] at hi'
    by_contra hnt
    simp only [hnt, ↓reduceIte] at hi'
    exact Bool.noConfusion (le_antisymm hi' (Bool.false_le true))
  · intro h i
    unfold indBool
    by_cases hi : i ∈ s
    · simp only [hi, h hi, ↓reduceIte, le_refl]
    · simp only [hi, ↓reduceIte, Bool.false_le]

private lemma toSperner_isSperner {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsSperner (toSperner f) := by
  intro s hs t ht hne hsub
  simp only [mem_coe, toSperner, mem_filter, mem_univ, true_and] at hs ht
  exact hne (Finset.Subset.antisymm hsub (ht.2 s hsub hs.1))

private lemma fromSperner_monotone {n : ℕ} (A : Finset (Finset (Fin n))) :
    Monotone (fromSperner A) := by
  intro v w hvw
  unfold fromSperner
  split_ifs with hv hw
  · exact le_refl true
  · exfalso; apply hw
    obtain ⟨s, hsA, hs⟩ := hv
    refine ⟨s, hsA, fun i hi => ?_⟩
    have hvi := hs i hi
    have hle := hvw i
    rw [hvi] at hle
    exact le_antisymm (Bool.le_true _) hle
  · exact Bool.false_le true
  · exact le_refl false

private lemma exists_minimal_true_subset {n : ℕ} {f : (Fin n → Bool) → Bool}
    {s : Finset (Fin n)} (hs : f (indBool s) = true) :
    ∃ t, t ⊆ s ∧ f (indBool t) = true ∧ ∀ u, u ⊆ t → f (indBool u) = true → t ⊆ u := by
  let S := s.powerset.filter (fun t => f (indBool t) = true)
  have hSne : S.Nonempty := ⟨s, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl s), hs⟩⟩
  obtain ⟨t, htS, hmin⟩ := S.exists_min_image Finset.card hSne
  obtain ⟨htsub, httrue⟩ := mem_filter.mp htS
  refine ⟨t, mem_powerset.mp htsub, httrue, fun u hut hu => ?_⟩
  have huS : u ∈ S := mem_filter.mpr ⟨mem_powerset.mpr (hut.trans (mem_powerset.mp htsub)), hu⟩
  have hcle : t.card ≤ u.card := hmin u huS
  have heq : u = t := eq_of_subset_of_card_le hut hcle
  rw [heq]

private lemma fromSperner_toSperner {n : ℕ} (f : (Fin n → Bool) → Bool) (hf : Monotone f) :
    fromSperner (toSperner f) = f := by
  funext v
  unfold fromSperner
  cases hfv : f v
  · split_ifs with hex
    · exfalso
      obtain ⟨s, hs, hvs⟩ := hex
      simp only [toSperner, mem_filter, mem_univ, true_and] at hs
      have hle : indBool s ≤ v := by
        intro i; unfold indBool
        by_cases hi : i ∈ s
        · simp only [hi, ↓reduceIte, hvs i hi, le_refl]
        · simp only [hi, ↓reduceIte, Bool.false_le]
      have h1 := hf hle
      rw [hs.1, hfv] at h1
      exact Bool.noConfusion (le_antisymm h1 (Bool.false_le true))
    · rfl
  · split_ifs with hex
    · rfl
    · exfalso; apply hex
      have hsupp : f (indBool (supp v)) = true := by rw [indBool_supp, hfv]
      obtain ⟨t, htsub, httrue, htmin⟩ := exists_minimal_true_subset hsupp
      refine ⟨t, mem_filter.mpr ⟨mem_univ _, httrue, htmin⟩, fun i hi => ?_⟩
      exact (mem_filter.mp (htsub hi)).2

private lemma toSperner_fromSperner {n : ℕ} (A : Finset (Finset (Fin n))) (hA : IsSperner A) :
    toSperner (fromSperner A) = A := by
  ext s
  simp only [toSperner, mem_filter, mem_univ, true_and]
  have hiff : ∀ t : Finset (Fin n), fromSperner A (indBool t) = true ↔ ∃ u ∈ A, u ⊆ t := by
    intro t
    unfold fromSperner
    constructor
    · intro h
      split_ifs at h with hex
      · obtain ⟨u, huA, hut⟩ := hex
        refine ⟨u, huA, fun i hi => ?_⟩
        have := hut i hi
        unfold indBool at this
        by_contra hnt
        simp only [hnt, ↓reduceIte] at this
        exact Bool.noConfusion this
    · rintro ⟨u, huA, hut⟩
      have hex : ∃ u ∈ A, ∀ i ∈ u, indBool t i = true := by
        refine ⟨u, huA, fun i hi => ?_⟩
        unfold indBool; simp only [hut hi, ↓reduceIte]
      simp only [hex, ↓reduceIte]
  constructor
  · rintro ⟨hs, hmin⟩
    obtain ⟨u, huA, hus⟩ := (hiff s).mp hs
    have hsu : s ⊆ u := hmin u hus ((hiff u).mpr ⟨u, huA, Subset.refl u⟩)
    rw [Subset.antisymm hsu hus]
    exact huA
  · intro hsA
    refine ⟨(hiff s).mpr ⟨s, hsA, Subset.refl s⟩, fun t hts ht => ?_⟩
    obtain ⟨u, huA, hut⟩ := (hiff t).mp ht
    have hus : u ⊆ s := hut.trans hts
    by_cases heq : u = s
    · rw [← heq]; exact hut
    · exact absurd hus (hA (mem_coe.mpr huA) (mem_coe.mpr hsA) heq)

/-- Exact bijection between monotone Boolean functions and Sperner families on `Fin n`. -/
def equivMonotoneSperner (n : ℕ) :
    {f : (Fin n → Bool) → Bool // Monotone f} ≃
      {A : Finset (Finset (Fin n)) // IsSperner A} where
  toFun := fun ⟨f, _⟩ => ⟨toSperner f, toSperner_isSperner f⟩
  invFun := fun ⟨A, _⟩ => ⟨fromSperner A, fromSperner_monotone A⟩
  left_inv := fun ⟨f, hf⟩ => Subtype.ext (fromSperner_toSperner f hf)
  right_inv := fun ⟨A, hA⟩ => Subtype.ext (toSperner_fromSperner A hA)

theorem M_eq_M' : M = M' := by
  funext n
  exact Fintype.card_congr (equivMonotoneSperner n)

/-! ### Part 3: Bitmask encoding of subsets and families -/

private def encodeSet : (n : ℕ) → Finset (Fin n) → ℕ
  | 0, _ => 0
  | n + 1, s =>
      (if (0 : Fin (n + 1)) ∈ s then 1 else 0) +
        2 * encodeSet n (univ.filter fun i : Fin n => i.succ ∈ s)

private def decodeSet (n : ℕ) (k : ℕ) : Finset (Fin n) :=
  univ.filter fun m : Fin n => k.testBit m.val = true

private lemma encodeSet_lt : ∀ (n : ℕ) (s : Finset (Fin n)), encodeSet n s < 2 ^ n
  | 0, _ => by simp [encodeSet]
  | n + 1, s => by
      simp only [encodeSet, pow_succ']
      have ih := encodeSet_lt n (univ.filter fun i : Fin n => i.succ ∈ s)
      split_ifs <;> linarith

private lemma testBit_zero_add_two_mul (b : Bool) (q : ℕ) :
    (b.toNat + 2 * q).testBit 0 = b := by
  rw [Nat.testBit_zero]
  cases b <;> simp [Nat.add_mul_mod_self_left]

private lemma testBit_succ_add_two_mul (b : Bool) (q m : ℕ) :
    (b.toNat + 2 * q).testBit (m + 1) = q.testBit m := by
  rw [Nat.testBit_succ]
  cases b
  · simp [Nat.mul_div_right q (by norm_num : 0 < 2)]
  · have hdiv : (1 + 2 * q) / 2 = q := by
      rw [Nat.add_mul_div_left 1 q (by norm_num : 0 < 2)]
      simp
    simp [hdiv]

private lemma testBit_encodeSet : ∀ (n : ℕ) (s : Finset (Fin n)) (m : ℕ),
    (encodeSet n s).testBit m =
      if h : m < n then (if (⟨m, h⟩ : Fin n) ∈ s then true else false) else false
  | 0, _, m => by simp [encodeSet]
  | n + 1, s, 0 => by
      have hb : (if (0 : Fin (n + 1)) ∈ s then 1 else 0) =
          (if (0 : Fin (n + 1)) ∈ s then true else false).toNat := by split_ifs <;> rfl
      simp only [encodeSet, Nat.zero_lt_succ, ↓reduceDIte]
      rw [hb, testBit_zero_add_two_mul]; rfl
  | n + 1, s, m + 1 => by
      have hb : (if (0 : Fin (n + 1)) ∈ s then 1 else 0) =
          (if (0 : Fin (n + 1)) ∈ s then true else false).toNat := by split_ifs <;> rfl
      simp only [encodeSet]
      rw [hb, testBit_succ_add_two_mul, testBit_encodeSet n]
      by_cases h : m < n
      · have h' : m + 1 < n + 1 := Nat.succ_lt_succ h
        simp only [h, h', ↓reduceDIte, mem_filter, mem_univ, true_and]
        rfl
      · have h' : ¬ m + 1 < n + 1 := fun hc => h (Nat.lt_of_succ_lt_succ hc)
        simp only [h, h', ↓reduceDIte]

private lemma decodeSet_encodeSet (n : ℕ) (s : Finset (Fin n)) :
    decodeSet n (encodeSet n s) = s := by
  ext m
  simp only [decodeSet, mem_filter, mem_univ, true_and, testBit_encodeSet, m.isLt, ↓reduceDIte]
  split_ifs with h <;> simp [h]

private lemma encodeSet_decodeSet : ∀ (n k : ℕ), k < 2 ^ n → encodeSet n (decodeSet n k) = k
  | 0, k, hk => by
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
      subst hk0; rfl
  | n + 1, k, hk => by
      have hsub : (univ.filter fun i : Fin n => i.succ ∈ decodeSet (n + 1) k) =
          decodeSet n (k / 2) := by
        ext i
        simp only [decodeSet, mem_filter, mem_univ, true_and, Fin.val_succ, Nat.testBit_succ]
      have hk2 : k / 2 < 2 ^ n := by
        rw [pow_succ'] at hk
        exact Nat.div_lt_of_lt_mul hk
      simp only [encodeSet, hsub, encodeSet_decodeSet n (k / 2) hk2]
      simp only [decodeSet, mem_filter, mem_univ, true_and, Fin.val_zero, Nat.testBit_zero]
      have hmod := Nat.mod_lt k (by norm_num : 0 < 2)
      have hdm := Nat.div_add_mod k 2
      by_cases h0 : k % 2 = 0
      · simp [h0]; linarith
      · have h1 : k % 2 = 1 := le_antisymm (Nat.le_of_lt_succ hmod) (Nat.pos_of_ne_zero h0)
        simp [h1]; linarith

private lemma encodeSet_mono : ∀ (n : ℕ) {s t : Finset (Fin n)},
    s ⊆ t → encodeSet n s ≤ encodeSet n t
  | 0, _, _, _ => le_refl 0
  | n + 1, s, t, hst => by
      simp only [encodeSet]
      have hsub : (univ.filter fun i : Fin n => i.succ ∈ s) ⊆
          (univ.filter fun i : Fin n => i.succ ∈ t) := fun i hi =>
        mem_filter.mpr ⟨mem_univ _, hst (mem_filter.mp hi).2⟩
      have ih := encodeSet_mono n hsub
      split_ifs with hs ht
      · linarith
      · exact absurd (hst hs) ht
      · linarith
      · linarith

private lemma testBit_eq_false_of_lt_pow : ∀ (m i : ℕ), i < 2 ^ m → i.testBit m = false
  | 0, i, hi => by
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
      subst hi0; simp
  | m + 1, i, hi => by
      rw [Nat.testBit_succ]
      apply testBit_eq_false_of_lt_pow m (i / 2)
      rw [pow_succ'] at hi
      exact Nat.div_lt_of_lt_mul hi

private lemma lt_two_pow_log2_succ (i : ℕ) : i < 2 ^ (i.log2 + 1) := by
  by_cases hi : i = 0
  · subst hi; norm_num
  · exact (Nat.log2_lt hi).mp (Nat.lt_succ_self i.log2)

private lemma testBit_eq_false_of_log2_lt {i m : ℕ} (hm : i.log2 < m) : i.testBit m = false := by
  apply testBit_eq_false_of_lt_pow
  exact lt_of_lt_of_le (lt_two_pow_log2_succ i) (Nat.pow_le_pow_right (by norm_num) hm)

/-! ### Part 4: Evaluation of Kisielewicz's nested product -/

private lemma bit_imp_factor (a b : Bool) :
    1 - a.toNat + a.toNat * b.toNat = if (a = true → b = true) then 1 else 0 := by
  cases a <;> cases b <;> norm_num

private lemma prod_bit_imp_eq_indicator {n i j : ℕ} (hi : i < 2 ^ n) (_hj : j < 2 ^ n) :
    (∏ m ∈ Finset.range (i.log2 + 1),
      (1 - (i.testBit m).toNat + (i.testBit m).toNat * (j.testBit m).toNat)) =
      if decodeSet n i ⊆ decodeSet n j then 1 else 0 := by
  have hsub_iff : decodeSet n i ⊆ decodeSet n j ↔
      ∀ m ∈ Finset.range (i.log2 + 1), i.testBit m = true → j.testBit m = true := by
    constructor
    · intro hsub m _ him
      by_cases hmn : m < n
      · exact (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ (⟨m, hmn⟩ : Fin n), him⟩))).2
      · exfalso
        have hge : n ≤ m := le_of_not_gt hmn
        have hlt : i < 2 ^ m := lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) hge)
        rw [testBit_eq_false_of_lt_pow m i hlt] at him
        exact Bool.noConfusion him
    · intro h m hm
      have him : i.testBit m.val = true := (mem_filter.mp hm).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_cases hml : m.val < i.log2 + 1
      · exact h m.val (mem_range.mpr hml) him
      · exfalso
        rw [testBit_eq_false_of_log2_lt (Nat.lt_of_succ_le (le_of_not_gt hml))] at him
        exact Bool.noConfusion him
  have hterm : ∀ m ∈ Finset.range (i.log2 + 1),
      1 - (i.testBit m).toNat + (i.testBit m).toNat * (j.testBit m).toNat =
        if (i.testBit m = true → j.testBit m = true) then 1 else 0 := fun m _ =>
    bit_imp_factor (i.testBit m) (j.testBit m)
  rw [Finset.prod_congr rfl hterm]
  split_ifs with hsub
  · refine Finset.prod_eq_one fun m hm => ?_
    exact ite_eq_left_iff.mpr fun h => absurd (hsub_iff.mp hsub m hm) h
  · have hnot : ¬ ∀ m ∈ Finset.range (i.log2 + 1), i.testBit m = true → j.testBit m = true :=
      fun hall => hsub (hsub_iff.mpr hall)
    push Not at hnot
    obtain ⟨m, hm, him, hjm⟩ := hnot
    refine Finset.prod_eq_zero hm ?_
    have hf : ¬ (i.testBit m = true → j.testBit m = true) := fun hp => hjm (hp him)
    exact ite_eq_right_iff.mpr fun h => absurd h hf

private def decodeFamily (n : ℕ) (k : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter fun s : Finset (Fin n) => k.testBit (encodeSet n s) = true

private def encodeFamily (n : ℕ) (A : Finset (Finset (Fin n))) : ℕ :=
  encodeSet (2 ^ n) (univ.filter fun idx : Fin (2 ^ n) => decodeSet n idx.val ∈ A)

private lemma encodeFamily_lt (n : ℕ) (A : Finset (Finset (Fin n))) :
    encodeFamily n A < 2 ^ (2 ^ n) :=
  encodeSet_lt (2 ^ n) _

private lemma decodeFamily_encodeFamily (n : ℕ) (A : Finset (Finset (Fin n))) :
    decodeFamily n (encodeFamily n A) = A := by
  ext s
  simp only [decodeFamily, encodeFamily, mem_filter, mem_univ, true_and,
    testBit_encodeSet, encodeSet_lt n s, ↓reduceDIte, decodeSet_encodeSet]
  split_ifs with h <;> simp [h]

private lemma encodeFamily_decodeFamily (n k : ℕ) (hk : k < 2 ^ (2 ^ n)) :
    encodeFamily n (decodeFamily n k) = k := by
  unfold encodeFamily
  have hfilt : (univ.filter fun idx : Fin (2 ^ n) => decodeSet n idx.val ∈ decodeFamily n k) =
      decodeSet (2 ^ n) k := by
    ext idx
    simp only [decodeFamily, mem_filter, mem_univ, true_and]
    rw [encodeSet_decodeSet n idx.val idx.isLt]
    simp [decodeSet]
  rw [hfilt]
  exact encodeSet_decodeSet (2 ^ n) k hk

private lemma isSperner_decodeFamily_iff {n k : ℕ} (hk : k < 2 ^ (2 ^ n)) :
    IsSperner (decodeFamily n k) ↔
      ∀ j ∈ Finset.Icc 1 (2 ^ n), ∀ i ∈ Finset.range j,
        ¬ (k.testBit i = true ∧ k.testBit j = true ∧ decodeSet n i ⊆ decodeSet n j) := by
  constructor
  · intro hsp j hj i hi ⟨hki, hkj, hsub⟩
    have hj_lt : j < 2 ^ n := by
      by_contra hge
      have hge' : 2 ^ n ≤ j := le_of_not_gt hge
      have hlt : k < 2 ^ j := lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) hge')
      rw [testBit_eq_false_of_lt_pow j k hlt] at hkj
      exact Bool.noConfusion hkj
    have hi_lt : i < j := mem_range.mp hi
    have hi_lt' : i < 2 ^ n := lt_trans hi_lt hj_lt
    have hsi : decodeSet n i ∈ decodeFamily n k := by
      simp only [decodeFamily, mem_filter, mem_univ, true_and, encodeSet_decodeSet n i hi_lt', hki]
    have hsj : decodeSet n j ∈ decodeFamily n k := by
      simp only [decodeFamily, mem_filter, mem_univ, true_and, encodeSet_decodeSet n j hj_lt, hkj]
    have hne : decodeSet n i ≠ decodeSet n j := by
      intro heq
      have h1 := congrArg (encodeSet n) heq
      rw [encodeSet_decodeSet n i hi_lt', encodeSet_decodeSet n j hj_lt] at h1
      exact ne_of_lt hi_lt h1
    exact hsp (mem_coe.mpr hsi) (mem_coe.mpr hsj) hne hsub
  · intro hall s hs t ht hne hsub
    simp only [mem_coe, decodeFamily, mem_filter, mem_univ, true_and] at hs ht
    set i := encodeSet n s
    set j := encodeSet n t
    have hi_lt : i < 2 ^ n := encodeSet_lt n s
    have hj_lt : j < 2 ^ n := encodeSet_lt n t
    have hij_le : i ≤ j := encodeSet_mono n hsub
    have hij_ne : i ≠ j := fun heq => by
      have h1 := congrArg (decodeSet n) heq
      rw [decodeSet_encodeSet, decodeSet_encodeSet] at h1
      exact hne h1
    have hij_lt : i < j := Nat.lt_of_le_of_ne hij_le hij_ne
    have hj_mem : j ∈ Finset.Icc 1 (2 ^ n) :=
      mem_Icc.mpr ⟨Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le i) hij_lt), Nat.le_of_lt hj_lt⟩
    have hi_mem : i ∈ Finset.range j := mem_range.mpr hij_lt
    have hds : decodeSet n i ⊆ decodeSet n j := by
      rw [decodeSet_encodeSet, decodeSet_encodeSet]; exact hsub
    exact hall j hj_mem i hi_mem ⟨hs, ht, hds⟩

private lemma kisielewicz_term_eq_indicator {n k : ℕ} (hk : k < 2 ^ (2 ^ n)) :
    (∏ j ∈ Finset.Icc 1 (2 ^ n), ∏ i ∈ Finset.range j,
      (1 - (k.testBit i).toNat * (k.testBit j).toNat * ∏ m ∈ Finset.range (i.log2 + 1),
        (1 - (i.testBit m).toNat + (i.testBit m).toNat * (j.testBit m).toNat))) =
      if IsSperner (decodeFamily n k) then 1 else 0 := by
  have hfactor : ∀ j ∈ Finset.Icc 1 (2 ^ n), ∀ i ∈ Finset.range j,
      1 - (k.testBit i).toNat * (k.testBit j).toNat * ∏ m ∈ Finset.range (i.log2 + 1),
        (1 - (i.testBit m).toNat + (i.testBit m).toNat * (j.testBit m).toNat) =
        if ¬ (k.testBit i = true ∧ k.testBit j = true ∧ decodeSet n i ⊆ decodeSet n j) then 1 else 0 := by
    intro j hj i hi
    by_cases hj_lt : j < 2 ^ n
    · have hi_lt : i < 2 ^ n := lt_trans (mem_range.mp hi) hj_lt
      rw [prod_bit_imp_eq_indicator hi_lt hj_lt]
      cases hki : k.testBit i <;> cases hkj : k.testBit j <;>
        by_cases hsub : decodeSet n i ⊆ decodeSet n j <;> simp [hsub]
    · have hge : 2 ^ n ≤ j := le_of_not_gt hj_lt
      have hkj : k.testBit j = false :=
        testBit_eq_false_of_lt_pow j k (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) hge))
      simp [hkj]
  have hrw : (∏ j ∈ Finset.Icc 1 (2 ^ n), ∏ i ∈ Finset.range j,
      (1 - (k.testBit i).toNat * (k.testBit j).toNat * ∏ m ∈ Finset.range (i.log2 + 1),
        (1 - (i.testBit m).toNat + (i.testBit m).toNat * (j.testBit m).toNat))) =
      ∏ j ∈ Finset.Icc 1 (2 ^ n), ∏ i ∈ Finset.range j,
        if ¬ (k.testBit i = true ∧ k.testBit j = true ∧ decodeSet n i ⊆ decodeSet n j) then 1 else 0 :=
    Finset.prod_congr rfl fun j hj => Finset.prod_congr rfl fun i hi => hfactor j hj i hi
  rw [hrw]
  split_ifs with hsp
  · refine Finset.prod_eq_one fun j hj => Finset.prod_eq_one fun i hi => ?_
    exact ite_eq_left_iff.mpr fun h => absurd ((isSperner_decodeFamily_iff hk).mp hsp j hj i hi) h
  · have hnot := mt (isSperner_decodeFamily_iff hk).mpr hsp
    push Not at hnot
    obtain ⟨j, hj, i, hi, hbad⟩ := hnot
    refine Finset.prod_eq_zero hj (Finset.prod_eq_zero hi ?_)
    exact ite_eq_right_iff.mpr fun h => absurd hbad h

/-! ### Part 5: Main theorem (`M = kisielewiczFormula`) -/

/-- **Kisielewicz (1988):** The Dedekind number `M n` equals `kisielewiczFormula n` for every
`n : ℕ`. Exact upstream target `DedekindNumber.M_eq_kisielewiczFormula`. -/
theorem M_eq_kisielewiczFormula : M = kisielewiczFormula := by
  rw [M_eq_M']
  funext n
  unfold M' kisielewiczFormula
  have hsum : (∑ k ∈ Finset.range (2 ^ (2 ^ n)), ∏ j ∈ Finset.Icc 1 (2 ^ n), ∏ i ∈ Finset.range j,
      (1 - (k.testBit i).toNat * (k.testBit j).toNat * ∏ m ∈ Finset.range (i.log2 + 1),
        (1 - (i.testBit m).toNat + (i.testBit m).toNat * (j.testBit m).toNat))) =
      ∑ k ∈ Finset.range (2 ^ (2 ^ n)), if IsSperner (decodeFamily n k) then 1 else 0 :=
    Finset.sum_congr rfl fun k hk => kisielewicz_term_eq_indicator (mem_range.mp hk)
  rw [hsum, Finset.sum_boole, Nat.cast_id]
  symm
  let e : {k // k ∈ (Finset.range (2 ^ (2 ^ n))).filter (fun k => IsSperner (decodeFamily n k))} ≃
      {A : Finset (Finset (Fin n)) // IsSperner A} :=
    { toFun := fun ⟨k, hk⟩ => ⟨decodeFamily n k, (mem_filter.mp hk).2⟩
      invFun := fun ⟨A, hA⟩ => ⟨encodeFamily n A, mem_filter.mpr
        ⟨mem_range.mpr (encodeFamily_lt n A), by rw [decodeFamily_encodeFamily]; exact hA⟩⟩
      left_inv := fun ⟨k, hk⟩ => Subtype.ext (encodeFamily_decodeFamily n k (mem_range.mp (mem_filter.mp hk).1))
      right_inv := fun ⟨A, _⟩ => Subtype.ext (decodeFamily_encodeFamily n A) }
  rw [← Fintype.card_coe]
  exact Fintype.card_congr e

end PegBoard145_DedekindKisielewiczFormula
