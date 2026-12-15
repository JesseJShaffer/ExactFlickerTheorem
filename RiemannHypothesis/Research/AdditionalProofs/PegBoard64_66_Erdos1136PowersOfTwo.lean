import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

/-!
# Peg Board Points #64–#66 — Erdős Problem 1136 (Sets Avoiding Sums of Powers of Two)

Unconditional Lean 4.36 proofs of three unclaimed variants from
`FormalConjectures/ErdosProblems/1136.lean`:

1. `Erdos1136.erdos_1136.variants.multiples_of_three`:
   `AvoidsPowersOfTwo {n : ℕ | 3 ∣ n} ∧ Set.HasDensity {n : ℕ | 3 ∣ n} (1 / 3)`
2. `Erdos1136.erdos_1136.variants.mueller`:
   `AvoidsPowersOfTwo muellerSet ∧ muellerSet.HasDensity (1 / 2)`
3. `Erdos1136.erdos_1136.variants.upper_bound`:
   `∀ (A : Set ℕ), AvoidsPowersOfTwo A → A.lowerDensity ≤ 1 / 2`

The density definitions (`Set.partialDensity`, `Set.lowerDensity`, `Set.HasDensity`) are inlined
verbatim from `FormalConjecturesForMathlib/Data/Set/Density.lean`, and `AvoidsPowersOfTwo` and
`muellerSet` verbatim from `FormalConjectures/ErdosProblems/1136.lean`.
-/

open Filter
open scoped Topology

namespace Set

/--
Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are finite,
we define the partial density of `S` (relative to a set `A`) to be the proportion of elements in
`{x ∈ A | x < b}` that lie in `S ∩ A`.
-/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/--
Given a set `S` in an order `β`, where all intervals bounded above are finite, we define the lower
density of `S` (relative to a set `A`) to be the liminf of the partial densities of `S`
(relative to `A`) for `b → ∞`.
-/
noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

/--
A set `S` in an order `β` where all intervals bounded above are finite is said to have
density `α : ℝ` (relative to a set `A`) if the proportion of `x ∈ S` such that `x < n`
in `A` tends to `α` as `n → ∞`.
-/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

namespace Erdos1136

/--
A set `A` of natural numbers has the property in the question if `a + b ≠ 2 ^ k` for all
`a, b ∈ A` (not necessarily distinct) and all `k ≥ 0`.
-/
def AvoidsPowersOfTwo (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ k : ℕ, a + b ≠ 2 ^ k

/-- The set of all integers congruent to $3\cdot 2^i\pmod{2^{i+2}}$ for some $i\geq 0$. -/
def muellerSet : Set ℕ := {n | ∃ i : ℕ, n ≡ 3 * 2 ^ i [MOD 2 ^ (i + 2)]}

section Helpers

private lemma ncard_univ_inter_Iio (N : ℕ) : (Set.univ ∩ Set.Iio N).ncard = N := by
  rw [Set.univ_inter]
  have h : Set.Iio N = (Finset.range N : Set ℕ) := by
    ext x
    simp
  rw [h, Set.ncard_coe_finset, Finset.card_range]

private lemma partialDensity_nat (S : Set ℕ) (N : ℕ) :
    S.partialDensity Set.univ N = ((S ∩ Set.Iio N).ncard : ℝ) / (N : ℝ) := by
  simp only [Set.partialDensity, Set.inter_univ, ncard_univ_inter_Iio]

private lemma ncard_inter_Iio_eq_filter_card (S : Set ℕ) [DecidablePred (· ∈ S)] (N : ℕ) :
    (S ∩ Set.Iio N).ncard = ((Finset.range N).filter (· ∈ S)).card := by
  have h : S ∩ Set.Iio N = (((Finset.range N).filter (· ∈ S) : Finset ℕ) : Set ℕ) := by
    ext x
    simp [and_comm]
  rw [h, Set.ncard_coe_finset]

private lemma modEq_card_bounds (m r N : ℕ) (hm : 0 < m) :
    N / m ≤ ({n : ℕ | n ≡ r [MOD m]} ∩ Set.Iio N).ncard ∧
    ({n : ℕ | n ≡ r [MOD m]} ∩ Set.Iio N).ncard ≤ N / m + 1 := by
  classical
  rw [ncard_inter_Iio_eq_filter_card]
  set r' : ℕ := r % m
  have hr' : r' < m := Nat.mod_lt r hm
  set F : Finset ℕ := (Finset.range N).filter (· ∈ {n : ℕ | n ≡ r [MOD m]})
  constructor
  · have hinj : Set.InjOn (fun k : ℕ => m * k + r') (Finset.range (N / m) : Set ℕ) := by
      intro a _ b _ hab
      have h1 : m * a = m * b := Nat.add_right_cancel hab
      exact Nat.eq_of_mul_eq_mul_left hm h1
    have hmap : Finset.image (fun k : ℕ => m * k + r') (Finset.range (N / m)) ⊆ F := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · have h1 : m * k + r' < m * k + m := Nat.add_lt_add_left hr' (m * k)
        have h2 : m * k + m = m * (k + 1) := by ring
        have h3 : m * (k + 1) ≤ m * (N / m) := Nat.mul_le_mul_left m hk
        have h4 : m * (N / m) ≤ N := Nat.mul_div_le N m
        exact lt_of_lt_of_le (h2 ▸ h1) (le_trans h3 h4)
      · change m * k + r' ≡ r [MOD m]
        rw [Nat.ModEq, Nat.mul_add_mod, Nat.mod_mod]
    calc
      N / m = (Finset.range (N / m)).card := (Finset.card_range _).symm
      _ = (Finset.image (fun k : ℕ => m * k + r') (Finset.range (N / m))).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ F.card := Finset.card_le_card hmap
  · have hinj : Set.InjOn (fun n : ℕ => n / m) (F : Set ℕ) := by
      intro a ha b hb hab
      have ha' : a % m = r' := (Finset.mem_filter.mp ha).2
      have hb' : b % m = r' := (Finset.mem_filter.mp hb).2
      dsimp only at hab
      calc
        a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
        _ = m * (b / m) + b % m := by rw [hab, ha', hb']
        _ = b := Nat.div_add_mod b m
    have hmap : Finset.image (fun n : ℕ => n / m) F ⊆ Finset.range (N / m + 1) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨n, hn, rfl⟩
      have hnN : n < N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hnN))
    calc
      F.card = (Finset.image (fun n : ℕ => n / m) F).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (N / m + 1)).card := Finset.card_le_card hmap
      _ = N / m + 1 := Finset.card_range _

private lemma modEq_card_real_bounds (m r N : ℕ) (hm : 0 < m) :
    (N : ℝ) / (m : ℝ) - 1 ≤ (({n : ℕ | n ≡ r [MOD m]} ∩ Set.Iio N).ncard : ℝ) ∧
    (({n : ℕ | n ≡ r [MOD m]} ∩ Set.Iio N).ncard : ℝ) ≤ (N : ℝ) / (m : ℝ) + 1 := by
  have hnat := modEq_card_bounds m r N hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmul_le : (m : ℝ) * ((N / m : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.mul_div_le N m
  have hlt_mul : (N : ℝ) < (m : ℝ) * (((N / m : ℕ) : ℝ) + 1) := by
    have h1 : N < m * (N / m + 1) := by
      have h2 := Nat.div_add_mod N m
      have h3 := Nat.mod_lt N hm
      have h4 : m * (N / m + 1) = m * (N / m) + m := by ring
      linarith
    exact_mod_cast h1
  have hlow : (N : ℝ) / (m : ℝ) - 1 ≤ ((N / m : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hm_pos]
    linarith
  have hhigh : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    linarith
  have hcast1 : ((N / m : ℕ) : ℝ) ≤ (({n : ℕ | n ≡ r [MOD m]} ∩ Set.Iio N).ncard : ℝ) :=
    Nat.cast_le.mpr hnat.1
  have hcast2 : (({n : ℕ | n ≡ r [MOD m]} ∩ Set.Iio N).ncard : ℝ) ≤ ((N / m : ℕ) : ℝ) + 1 := by
    exact_mod_cast hnat.2
  exact ⟨le_trans hlow hcast1, le_trans hcast2 (by linarith)⟩

private lemma exists_nat_inv_lt {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, 0 < N ∧ (1 : ℝ) / (N : ℝ) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N + 1, Nat.succ_pos N, ?_⟩
  have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  rw [div_lt_iff₀ hpos]
  have h1 : 1 / ε < ((N + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have h2 : 1 < ε * ((N + 1 : ℕ) : ℝ) := by
    have := (div_lt_iff₀ hε).mp h1
    linarith
  linarith

private lemma modEq_hasDensity (m r : ℕ) (hm : 0 < m) :
    Set.HasDensity {n : ℕ | n ≡ r [MOD m]} (1 / (m : ℝ)) := by
  rw [Set.HasDensity, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀_pos, hN₀⟩ := exists_nat_inv_lt hε
  refine ⟨N₀, fun N hN => ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀_pos hN
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_rpos
  have hb := modEq_card_real_bounds m r N hm
  rw [Real.dist_eq, partialDensity_nat]
  have h1 : (1 : ℝ) / (m : ℝ) - 1 / (N : ℝ) ≤
      (({n : ℕ | n ≡ r [MOD m]} ∩ Set.Iio N).ncard : ℝ) / (N : ℝ) := by
    have := div_le_div_of_nonneg_right hb.1 (le_of_lt hN_rpos)
    have heq : ((N : ℝ) / (m : ℝ) - 1) / (N : ℝ) = 1 / (m : ℝ) - 1 / (N : ℝ) := by
      field_simp [hN_ne]
    rwa [heq] at this
  have h2 : (({n : ℕ | n ≡ r [MOD m]} ∩ Set.Iio N).ncard : ℝ) / (N : ℝ) ≤
      (1 : ℝ) / (m : ℝ) + 1 / (N : ℝ) := by
    have := div_le_div_of_nonneg_right hb.2 (le_of_lt hN_rpos)
    have heq : ((N : ℝ) / (m : ℝ) + 1) / (N : ℝ) = 1 / (m : ℝ) + 1 / (N : ℝ) := by
      field_simp [hN_ne]
    rwa [heq] at this
  have hinv_le : (1 : ℝ) / (N : ℝ) ≤ 1 / (N₀ : ℝ) := by
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hN₀_pos) (Nat.cast_le.mpr hN)
  rw [abs_lt]
  constructor <;> linarith

private lemma odd_dvd_two_pow_eq_one {m k : ℕ} (hm_odd : m % 2 = 1) (hdvd : m ∣ 2 ^ k) :
    m = 1 := by
  obtain ⟨t, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  cases t with
  | zero => rfl
  | succ s =>
    have hev : (2 ^ (s + 1)) % 2 = 0 := by
      rw [pow_succ]
      exact Nat.mul_mod_left (2 ^ s) 2
    linarith

private def muellerFiber (i : ℕ) : Set ℕ :=
  {n : ℕ | n ≡ 3 * 2 ^ i [MOD 2 ^ (i + 2)]}

private lemma mem_muellerFiber_decomp {i n : ℕ} (hn : n ∈ muellerFiber i) :
    ∃ u : ℕ, n = 2 ^ i * (4 * u + 3) := by
  have hlt : 3 * 2 ^ i < 2 ^ (i + 2) := by
    have hpow : 2 ^ (i + 2) = 4 * 2 ^ i := by
      rw [pow_add]
      ring
    have hpos : 0 < 2 ^ i := pow_pos (by norm_num : (0 : ℕ) < 2) i
    linarith
  have hmod : n % 2 ^ (i + 2) = 3 * 2 ^ i := by
    change n % 2 ^ (i + 2) = (3 * 2 ^ i) % 2 ^ (i + 2) at hn
    rwa [Nat.mod_eq_of_lt hlt] at hn
  refine ⟨n / 2 ^ (i + 2), ?_⟩
  have hdiv : 2 ^ (i + 2) * (n / 2 ^ (i + 2)) + 3 * 2 ^ i = n := by
    rw [← hmod]
    exact Nat.div_add_mod n (2 ^ (i + 2))
  have hpow : 2 ^ (i + 2) = 2 ^ i * 4 := by
    rw [pow_add]
    ring
  calc
    n = 2 ^ (i + 2) * (n / 2 ^ (i + 2)) + 3 * 2 ^ i := hdiv.symm
    _ = 2 ^ i * 4 * (n / 2 ^ (i + 2)) + 3 * 2 ^ i := by rw [hpow]
    _ = 2 ^ i * (4 * (n / 2 ^ (i + 2)) + 3) := by ring

private lemma mueller_sum_ne_pow_of_le {a b i j k : ℕ}
    (ha : a ∈ muellerFiber i) (hb : b ∈ muellerFiber j) (hij : i ≤ j) :
    a + b ≠ 2 ^ k := by
  intro heq
  obtain ⟨u, rfl⟩ := mem_muellerFiber_decomp ha
  obtain ⟨v, rfl⟩ := mem_muellerFiber_decomp hb
  rcases eq_or_lt_of_le hij with rfl | hlt
  · set m : ℕ := 2 * (u + v) + 3
    have hfact : 2 ^ i * (4 * u + 3) + 2 ^ i * (4 * v + 3) = 2 ^ (i + 1) * m := by
      rw [pow_succ]
      simp only [m]
      ring
    have hdvd : m ∣ 2 ^ k := ⟨2 ^ (i + 1), by rw [← heq, hfact, mul_comm]⟩
    have hodd : m % 2 = 1 := by
      have hm : m = 2 * (u + v + 1) + 1 := by simp only [m]; ring
      rw [hm, Nat.mul_add_mod]
    have hm1 : m = 1 := odd_dvd_two_pow_eq_one hodd hdvd
    have hm3 : 3 ≤ m := Nat.le_add_left 3 (2 * (u + v))
    linarith
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    set m : ℕ := (4 * u + 3) + 2 * (2 ^ d * (4 * v + 3))
    have hpow : 2 ^ (i + d + 1) = 2 ^ i * (2 * 2 ^ d) := by
      rw [pow_succ, pow_add]
      ring
    have hfact : 2 ^ i * (4 * u + 3) + 2 ^ (i + d + 1) * (4 * v + 3) = 2 ^ i * m := by
      rw [hpow]
      simp only [m]
      ring
    have hdvd : m ∣ 2 ^ k := ⟨2 ^ i, by rw [← heq, hfact, mul_comm]⟩
    have hodd : m % 2 = 1 := by
      have hm : m = 2 * (2 * u + 1 + 2 ^ d * (4 * v + 3)) + 1 := by simp only [m]; ring
      rw [hm, Nat.mul_add_mod]
    have hm1 : m = 1 := odd_dvd_two_pow_eq_one hodd hdvd
    have hm3 : 3 ≤ m :=
      le_trans (Nat.le_add_left 3 (4 * u)) (Nat.le_add_right _ _)
    linarith

private lemma muellerFiber_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (muellerFiber i) (muellerFiber j) := by
  rw [Set.disjoint_left]
  intro n hi hj
  obtain ⟨u, hu⟩ := mem_muellerFiber_decomp hi
  obtain ⟨v, hv⟩ := mem_muellerFiber_decomp hj
  have hne : ∀ {a b p q : ℕ}, a < b → 2 ^ a * (4 * p + 3) ≠ 2 ^ b * (4 * q + 3) := by
    intro a b p q hab heq
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have hpow : 2 ^ (a + d + 1) = 2 ^ a * (2 * 2 ^ d) := by
      rw [pow_succ, pow_add]
      ring
    rw [hpow, mul_assoc] at heq
    have hpos : 0 < 2 ^ a := pow_pos (by norm_num : (0 : ℕ) < 2) a
    have hcancel : 4 * p + 3 = 2 * (2 ^ d * (4 * q + 3)) :=
      Nat.eq_of_mul_eq_mul_left hpos (by linarith)
    have hL : (4 * p + 3) % 2 = 1 := by
      have : 4 * p + 3 = 2 * (2 * p + 1) + 1 := by ring
      rw [this, Nat.mul_add_mod]
    have hR : (2 * (2 ^ d * (4 * q + 3))) % 2 = 0 := Nat.mul_mod_right 2 _
    rw [hcancel] at hL
    linarith
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hne hlt (hu.symm.trans hv)
  · exact hne hgt (hv.symm.trans hu)

private lemma geom_sum_mueller (K : ℕ) :
    ∑ i ∈ Finset.range K, (1 : ℝ) / ((2 ^ (i + 2) : ℕ) : ℝ) =
      1 / 2 - 1 / ((2 ^ (K + 1) : ℕ) : ℝ) := by
  induction K with
  | zero =>
    simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : ((2 ^ (K + 2) : ℕ) : ℝ) = 2 * ((2 ^ (K + 1) : ℕ) : ℝ) := by
      rw [pow_succ]
      push_cast
      ring
    have hne : ((2 ^ (K + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hpow]
    field_simp [hne]
    ring

private lemma mueller_head_ncard (K N : ℕ) :
    ((⋃ i ∈ Finset.range K, muellerFiber i) ∩ Set.Iio N).ncard =
      ∑ i ∈ Finset.range K, (muellerFiber i ∩ Set.Iio N).ncard := by
  classical
  induction K with
  | zero => simp
  | succ K ih =>
    have hunion :
        ((⋃ i ∈ Finset.range (K + 1), muellerFiber i) ∩ Set.Iio N) =
        ((⋃ i ∈ Finset.range K, muellerFiber i) ∩ Set.Iio N) ∪
        (muellerFiber K ∩ Set.Iio N) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_range, Set.mem_union]
      constructor
      · rintro ⟨⟨i, hi, hxi⟩, hxN⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact Or.inl ⟨⟨i, hlt, hxi⟩, hxN⟩
        · exact Or.inr ⟨hxi, hxN⟩
      · rintro (⟨⟨i, hi, hxi⟩, hxN⟩ | ⟨hxK, hxN⟩)
        · exact ⟨⟨i, Nat.lt_succ_of_lt hi, hxi⟩, hxN⟩
        · exact ⟨⟨K, Nat.lt_succ_self K, hxK⟩, hxN⟩
    have hdisj :
        Disjoint ((⋃ i ∈ Finset.range K, muellerFiber i) ∩ Set.Iio N)
          (muellerFiber K ∩ Set.Iio N) := by
      rw [Set.disjoint_left]
      rintro x ⟨hx1, -⟩ ⟨hx2, -⟩
      simp only [Set.mem_iUnion, Finset.mem_range] at hx1
      rcases hx1 with ⟨i, hi, hxi⟩
      exact Set.disjoint_left.mp (muellerFiber_disjoint (ne_of_lt hi)) hxi hx2
    have hfin1 : ((⋃ i ∈ Finset.range K, muellerFiber i) ∩ Set.Iio N).Finite :=
      (Set.finite_Iio N).subset Set.inter_subset_right
    have hfin2 : (muellerFiber K ∩ Set.Iio N).Finite :=
      (Set.finite_Iio N).subset Set.inter_subset_right
    rw [hunion, Set.ncard_union_eq hdisj hfin1 hfin2, ih, Finset.sum_range_succ]

private lemma mueller_density_bounds (K N : ℕ) (hN : 0 < N) :
    |muellerSet.partialDensity Set.univ N - 1 / 2| ≤
      1 / ((2 ^ (K + 1) : ℕ) : ℝ) + ((K + 1 : ℕ) : ℝ) / (N : ℝ) := by
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_rpos
  have hsub_head : (⋃ i ∈ Finset.range K, muellerFiber i) ⊆ muellerSet := by
    intro x hx
    simp only [Set.mem_iUnion, Finset.mem_range] at hx
    rcases hx with ⟨i, -, hxi⟩
    exact ⟨i, hxi⟩
  have hsub_cover : muellerSet ⊆ (⋃ i ∈ Finset.range K, muellerFiber i) ∪
      {n : ℕ | n ≡ 0 [MOD 2 ^ K]} := by
    intro x hx
    rcases hx with ⟨i, hxi⟩
    by_cases hi : i < K
    · exact Or.inl (Set.mem_biUnion (Finset.mem_range.mpr hi) hxi)
    · right
      obtain ⟨u, rfl⟩ := mem_muellerFiber_decomp hxi
      have hKi : K ≤ i := le_of_not_gt hi
      have hdvd : 2 ^ K ∣ 2 ^ i * (4 * u + 3) :=
        dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hKi) _
      change 2 ^ i * (4 * u + 3) ≡ 0 [MOD 2 ^ K]
      rw [Nat.modEq_zero_iff_dvd]
      exact hdvd
  have hfin_mueller : (muellerSet ∩ Set.Iio N).Finite :=
    (Set.finite_Iio N).subset Set.inter_subset_right
  have hfin_head : ((⋃ i ∈ Finset.range K, muellerFiber i) ∩ Set.Iio N).Finite :=
    (Set.finite_Iio N).subset Set.inter_subset_right
  have hfin_tail : ({n : ℕ | n ≡ 0 [MOD 2 ^ K]} ∩ Set.Iio N).Finite :=
    (Set.finite_Iio N).subset Set.inter_subset_right
  have hcard_ge :
      ∑ i ∈ Finset.range K, (muellerFiber i ∩ Set.Iio N).ncard ≤
        (muellerSet ∩ Set.Iio N).ncard := by
    rw [← mueller_head_ncard]
    exact Set.ncard_le_ncard (Set.inter_subset_inter_left _ hsub_head) hfin_mueller
  have hcard_le :
      (muellerSet ∩ Set.Iio N).ncard ≤
        (∑ i ∈ Finset.range K, (muellerFiber i ∩ Set.Iio N).ncard) +
          ({n : ℕ | n ≡ 0 [MOD 2 ^ K]} ∩ Set.Iio N).ncard := by
    have hcov : muellerSet ∩ Set.Iio N ⊆
        ((⋃ i ∈ Finset.range K, muellerFiber i) ∩ Set.Iio N) ∪
          ({n : ℕ | n ≡ 0 [MOD 2 ^ K]} ∩ Set.Iio N) := by
      rw [← Set.union_inter_distrib_right]
      exact Set.inter_subset_inter_left _ hsub_cover
    calc
      (muellerSet ∩ Set.Iio N).ncard
          ≤ (((⋃ i ∈ Finset.range K, muellerFiber i) ∩ Set.Iio N) ∪
              ({n : ℕ | n ≡ 0 [MOD 2 ^ K]} ∩ Set.Iio N)).ncard :=
        Set.ncard_le_ncard hcov (hfin_head.union hfin_tail)
      _ ≤ ((⋃ i ∈ Finset.range K, muellerFiber i) ∩ Set.Iio N).ncard +
            ({n : ℕ | n ≡ 0 [MOD 2 ^ K]} ∩ Set.Iio N).ncard :=
        Set.ncard_union_le _ _
      _ = (∑ i ∈ Finset.range K, (muellerFiber i ∩ Set.Iio N).ncard) +
            ({n : ℕ | n ≡ 0 [MOD 2 ^ K]} ∩ Set.Iio N).ncard := by
        rw [mueller_head_ncard]
  have hsum_low :
      (N : ℝ) * (1 / 2 - 1 / ((2 ^ (K + 1) : ℕ) : ℝ)) - (K : ℝ) ≤
        ((muellerSet ∩ Set.Iio N).ncard : ℝ) := by
    have h1 :
        ∑ i ∈ Finset.range K, ((N : ℝ) / ((2 ^ (i + 2) : ℕ) : ℝ) - 1) ≤
          ∑ i ∈ Finset.range K, ((muellerFiber i ∩ Set.Iio N).ncard : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact (modEq_card_real_bounds (2 ^ (i + 2)) (3 * 2 ^ i) N
        (pow_pos (by norm_num : (0 : ℕ) < 2) _)).1
    have h2 :
        ∑ i ∈ Finset.range K, ((N : ℝ) / ((2 ^ (i + 2) : ℕ) : ℝ) - 1) =
          (N : ℝ) * (1 / 2 - 1 / ((2 ^ (K + 1) : ℕ) : ℝ)) - (K : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hmul :
          ∑ i ∈ Finset.range K, (N : ℝ) / ((2 ^ (i + 2) : ℕ) : ℝ) =
            (N : ℝ) * ∑ i ∈ Finset.range K, (1 : ℝ) / ((2 ^ (i + 2) : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hmul, geom_sum_mueller]
    have h3 : (∑ i ∈ Finset.range K, ((muellerFiber i ∩ Set.Iio N).ncard : ℝ)) ≤
        ((muellerSet ∩ Set.Iio N).ncard : ℝ) := by
      exact_mod_cast hcard_ge
    linarith
  have hsum_high :
      ((muellerSet ∩ Set.Iio N).ncard : ℝ) ≤
        (N : ℝ) * (1 / 2 + 1 / ((2 ^ (K + 1) : ℕ) : ℝ)) + ((K + 1 : ℕ) : ℝ) := by
    have h1 :
        ∑ i ∈ Finset.range K, ((muellerFiber i ∩ Set.Iio N).ncard : ℝ) ≤
          ∑ i ∈ Finset.range K, ((N : ℝ) / ((2 ^ (i + 2) : ℕ) : ℝ) + 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact (modEq_card_real_bounds (2 ^ (i + 2)) (3 * 2 ^ i) N
        (pow_pos (by norm_num : (0 : ℕ) < 2) _)).2
    have h2 :
        ∑ i ∈ Finset.range K, ((N : ℝ) / ((2 ^ (i + 2) : ℕ) : ℝ) + 1) =
          (N : ℝ) * (1 / 2 - 1 / ((2 ^ (K + 1) : ℕ) : ℝ)) + (K : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hmul :
          ∑ i ∈ Finset.range K, (N : ℝ) / ((2 ^ (i + 2) : ℕ) : ℝ) =
            (N : ℝ) * ∑ i ∈ Finset.range K, (1 : ℝ) / ((2 ^ (i + 2) : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hmul, geom_sum_mueller]
    have htail :
        (({n : ℕ | n ≡ 0 [MOD 2 ^ K]} ∩ Set.Iio N).ncard : ℝ) ≤
          (N : ℝ) / ((2 ^ K : ℕ) : ℝ) + 1 :=
      (modEq_card_real_bounds (2 ^ K) 0 N (pow_pos (by norm_num : (0 : ℕ) < 2) K)).2
    have hcast :
        ((muellerSet ∩ Set.Iio N).ncard : ℝ) ≤
          (∑ i ∈ Finset.range K, ((muellerFiber i ∩ Set.Iio N).ncard : ℝ)) +
            (({n : ℕ | n ≡ 0 [MOD 2 ^ K]} ∩ Set.Iio N).ncard : ℝ) := by
      exact_mod_cast hcard_le
    have hpow : ((2 ^ (K + 1) : ℕ) : ℝ) = 2 * ((2 ^ K : ℕ) : ℝ) := by
      rw [pow_succ]
      push_cast
      ring
    have hne : ((2 ^ K : ℕ) : ℝ) ≠ 0 := by positivity
    have hcomb :
        (N : ℝ) * (1 / 2 - 1 / ((2 ^ (K + 1) : ℕ) : ℝ)) + (N : ℝ) / ((2 ^ K : ℕ) : ℝ) =
          (N : ℝ) * (1 / 2 + 1 / ((2 ^ (K + 1) : ℕ) : ℝ)) := by
      rw [hpow]
      field_simp [hne]
      ring
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  rw [partialDensity_nat, abs_le]
  have hdiv_low := div_le_div_of_nonneg_right hsum_low (le_of_lt hN_rpos)
  have hdiv_high := div_le_div_of_nonneg_right hsum_high (le_of_lt hN_rpos)
  have hL_eq :
      ((N : ℝ) * (1 / 2 - 1 / ((2 ^ (K + 1) : ℕ) : ℝ)) - (K : ℝ)) / (N : ℝ) =
        1 / 2 - 1 / ((2 ^ (K + 1) : ℕ) : ℝ) - (K : ℝ) / (N : ℝ) := by
    field_simp [hN_ne]
  have hR_eq :
      ((N : ℝ) * (1 / 2 + 1 / ((2 ^ (K + 1) : ℕ) : ℝ)) + ((K + 1 : ℕ) : ℝ)) / (N : ℝ) =
        1 / 2 + 1 / ((2 ^ (K + 1) : ℕ) : ℝ) + ((K + 1 : ℕ) : ℝ) / (N : ℝ) := by
    field_simp [hN_ne]
  rw [hL_eq] at hdiv_low
  rw [hR_eq] at hdiv_high
  have hK_le : (K : ℝ) / (N : ℝ) ≤ ((K + 1 : ℕ) : ℝ) / (N : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hN_rpos)
    exact Nat.cast_le.mpr (Nat.le_succ K)
  constructor <;> linarith

private lemma ncard_avoids_pow_two_le (A : Set ℕ) (hA : AvoidsPowersOfTwo A) (m : ℕ) (hm : 1 ≤ m) :
    (A ∩ Set.Iio (2 ^ m)).ncard ≤ 2 ^ (m - 1) := by
  classical
  rw [ncard_inter_Iio_eq_filter_card]
  set S : Finset ℕ := (Finset.range (2 ^ m)).filter (· ∈ A)
  set hpow : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    conv_lhs => rw [hm1, pow_succ]
    ring
  set f : ℕ → ℕ := fun x => if x ≤ 2 ^ (m - 1) then x else 2 ^ m - x
  have hnotmid : 2 ^ (m - 1) ∉ S := by
    intro hmem
    have hmidA : 2 ^ (m - 1) ∈ A := (Finset.mem_filter.mp hmem).2
    exact hA (2 ^ (m - 1)) hmidA (2 ^ (m - 1)) hmidA m hpow.symm
  have hmap : S.image f ⊆ Finset.range (2 ^ (m - 1)) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxlt : x < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    rw [Finset.mem_range]
    dsimp only [f]
    split_ifs with hle
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact (hnotmid hx).elim
      · exact hlt
    · have hgt : 2 ^ (m - 1) < x := lt_of_not_ge hle
      exact Nat.sub_lt_left_of_lt_add (le_of_lt hxlt) (by linarith)
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro x hx y hy hxy
    have hxA : x ∈ A := (Finset.mem_filter.mp hx).2
    have hyA : y ∈ A := (Finset.mem_filter.mp hy).2
    have hxlt : x < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hylt : y < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
    dsimp only [f] at hxy
    split_ifs at hxy with h1 h2 h2
    · exact hxy
    · have hsum : x + y = 2 ^ m := by
        rw [hxy]
        exact Nat.sub_add_cancel (le_of_lt hylt)
      exact (hA x hxA y hyA m hsum).elim
    · have hsum : y + x = 2 ^ m := by
        rw [← hxy]
        exact Nat.sub_add_cancel (le_of_lt hxlt)
      exact (hA y hyA x hxA m hsum).elim
    · have h1' : 2 ^ m - x + x = 2 ^ m := Nat.sub_add_cancel (le_of_lt hxlt)
      have h2' : 2 ^ m - y + y = 2 ^ m := Nat.sub_add_cancel (le_of_lt hylt)
      linarith
  calc
    S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (2 ^ (m - 1))).card := Finset.card_le_card hmap
    _ = 2 ^ (m - 1) := Finset.card_range _

end Helpers

/--
Achieving density $1/3$ is trivial, taking $A$ to be all multiples of $3$.
-/
theorem erdos_1136.variants.multiples_of_three :
    AvoidsPowersOfTwo {n : ℕ | 3 ∣ n} ∧ Set.HasDensity {n : ℕ | 3 ∣ n} (1 / 3) := by
  constructor
  · intro a ha b hb k heq
    have h3 : 3 ∣ 2 ^ k := by
      rw [← heq]
      exact dvd_add ha hb
    have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
    have hle : 3 ≤ 2 := Nat.le_of_dvd (by norm_num : 0 < 2) h32
    linarith
  · have heq : ({n : ℕ | 3 ∣ n} : Set ℕ) = {n : ℕ | n ≡ 0 [MOD 3]} := by
      ext n
      exact (Nat.modEq_zero_iff_dvd).symm
    rw [heq]
    simpa using modEq_hasDensity 3 0 (by norm_num : 0 < 3)

/--
Müller [Mu11] settled this question in the affirmative: in fact one can take $A$ to be
the set of all integers congruent to $3\cdot 2^i\pmod{2^{i+2}}$ for any $i\geq 0$, which has
density $1/2$.
-/
theorem erdos_1136.variants.mueller :
    AvoidsPowersOfTwo muellerSet ∧ muellerSet.HasDensity (1 / 2) := by
  constructor
  · intro a ha b hb k
    rcases ha with ⟨i, hi⟩
    rcases hb with ⟨j, hj⟩
    rcases le_total i j with hij | hji
    · exact mueller_sum_ne_pow_of_le hi hj hij
    · rw [add_comm]
      exact mueller_sum_ne_pow_of_le hj hi hji
  · rw [Set.HasDensity, Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨K, hK_pos, hK⟩ := exists_nat_inv_lt hε2
    have hpow_gt : (K : ℝ) < ((2 ^ (K + 1) : ℕ) : ℝ) := by
      have h1 : K < 2 ^ (K + 1) := lt_trans (Nat.lt_succ_self K) (Nat.lt_two_pow_self)
      exact_mod_cast h1
    have hterm1 : 1 / ((2 ^ (K + 1) : ℕ) : ℝ) < ε / 2 := by
      have hle : 1 / ((2 ^ (K + 1) : ℕ) : ℝ) ≤ 1 / (K : ℝ) :=
        one_div_le_one_div_of_le (Nat.cast_pos.mpr hK_pos) (le_of_lt hpow_gt)
      linarith
    obtain ⟨M, hM_pos, hM⟩ := exists_nat_inv_lt (div_pos hε2 (Nat.cast_pos.mpr (Nat.succ_pos K)))
    refine ⟨M, fun N hN => ?_⟩
    have hN_pos : 0 < N := lt_of_lt_of_le hM_pos hN
    have hterm2 : ((K + 1 : ℕ) : ℝ) / (N : ℝ) < ε / 2 := by
      have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K)
      have hinv : (1 : ℝ) / (N : ℝ) ≤ 1 / (M : ℝ) :=
        one_div_le_one_div_of_le (Nat.cast_pos.mpr hM_pos) (Nat.cast_le.mpr hN)
      have hlt : (1 : ℝ) / (N : ℝ) < (ε / 2) / ((K + 1 : ℕ) : ℝ) := lt_of_le_of_lt hinv hM
      have := (lt_div_iff₀ hK1_pos).mp hlt
      calc
        ((K + 1 : ℕ) : ℝ) / (N : ℝ) = (1 / (N : ℝ)) * ((K + 1 : ℕ) : ℝ) := by ring
        _ < ε / 2 := this
    rw [Real.dist_eq]
    have hb := mueller_density_bounds K N hN_pos
    linarith

/--
Müller also proved this is best possible, in that $A$ with the property in the question has
lower density at most $1/2$.
-/
theorem erdos_1136.variants.upper_bound (A : Set ℕ) (hA : AvoidsPowersOfTwo A) :
    A.lowerDensity ≤ 1 / 2 := by
  rw [Set.lowerDensity, Filter.liminf_eq]
  refine Real.sSup_le (fun a ha => ?_) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  change ∀ᶠ n : ℕ in atTop, a ≤ A.partialDensity Set.univ n at ha
  rw [Filter.eventually_atTop] at ha
  obtain ⟨N, hN⟩ := ha
  have hle : N ≤ 2 ^ (N + 1) :=
    le_of_lt (lt_trans (Nat.lt_succ_self N) Nat.lt_two_pow_self)
  have h1 : a ≤ A.partialDensity Set.univ (2 ^ (N + 1)) := hN (2 ^ (N + 1)) hle
  have h2 : A.partialDensity Set.univ (2 ^ (N + 1)) ≤ 1 / 2 := by
    rw [partialDensity_nat]
    have hcard : ((A ∩ Set.Iio (2 ^ (N + 1))).ncard : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) := by
      exact_mod_cast ncard_avoids_pow_two_le A hA (N + 1) (Nat.succ_le_succ (Nat.zero_le N))
    have hpos : (0 : ℝ) < ((2 ^ (N + 1) : ℕ) : ℝ) := by positivity
    have hpow : ((2 ^ (N + 1) : ℕ) : ℝ) = 2 * ((2 ^ N : ℕ) : ℝ) := by
      rw [pow_succ]
      push_cast
      ring
    have hne : ((2 ^ N : ℕ) : ℝ) ≠ 0 := by positivity
    calc
      ((A ∩ Set.Iio (2 ^ (N + 1))).ncard : ℝ) / ((2 ^ (N + 1) : ℕ) : ℝ)
          ≤ ((2 ^ N : ℕ) : ℝ) / ((2 ^ (N + 1) : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hcard (le_of_lt hpos)
      _ = 1 / 2 := by rw [hpow]; field_simp [hne]
  exact le_trans h1 h2

end Erdos1136
