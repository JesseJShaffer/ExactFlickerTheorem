module

public import Goldbach.Research.PairedContinuation.SixSevenEightBandBypassAndRationalScalingBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.AdaptiveTailDepthAndFixedCoreObstructionBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KFlexpCrossoversAndKlein4Mod12Bridge
  (kFlexp)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SixSevenEightBandBypassAndRationalScalingBridge
  (euler_step_factor_eq_kFlexp_ratio)

/-!
# `21-M4` — Adaptive Clip-Exact Tail Depth, Fixed-Core Depth-2 Obstruction & `kFlexp` Absorption

Pure discrete `ℕ / ℤ / ℚ` constructive bridge (`LAW-4` & `LAW-5` clean):
1. Adaptive clip-exact depth `K(b)` product-of-smallest-tail-primes cutoff (`Run 26 B2`):
   whenever every `(K + 1)`-subset of a prime set `S` has product strictly exceeding `b`, every
   `u ∈ (a, b]` has at most `K` prime divisors in `S`, making depth-`K` inclusion-exclusion
   identically exact (zero overcharge), with concrete Run 26 cutoff witnesses;
2. Fixed-core Depth-2 triple-hit lower obstruction algebra (`b2Int`, subset bound `b2Int kL - 1 ≤ b2Int k`,
   exact quadratic identity `2 * S₂(L) = S₁(L)^2 - ∑_{p ∈ L} 1/p^2`, and divergence excess past `S₁ > 2`);
3. `kFlexp` tail-prime absorption law reusing `20-M3`'s `euler_step_factor_eq_kFlexp_ratio`, disjoint
   core-block absorption, and pure-`ℚ` coset-bisected tightness bounds (`> 9998/10000` on `41..61`,
   `> 9985/10000` on `41..97`);
4. Compact Pillar-13 export bundle (`Pillar13AdaptiveTailDepthAndObstructionBundle`).
-/

-- Private Constructive Helpers

private theorem prod_primes_dvd_of_forall_dvd {t : Finset ℕ} {u : ℕ}
    (ht : ∀ p ∈ t, Nat.Prime p) (hdvd : ∀ p ∈ t, p ∣ u) :
    (∏ p ∈ t, p) ∣ u := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
      rw [Finset.prod_insert hps]
      have hp : Nat.Prime p := ht p (Finset.mem_insert_self p s)
      have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => ht q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
        Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes hp (hs q hq)).mpr fun heq => hps (heq ▸ hq)
      exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_insert_self p s))
        (ih hs fun q hq => hdvd q (Finset.mem_insert_of_mem hq))

private theorem prod_primes_dvd_iff {t : Finset ℕ} {u : ℕ} (ht : ∀ p ∈ t, Nat.Prime p) :
    (∏ p ∈ t, p) ∣ u ↔ ∀ p ∈ t, p ∣ u :=
  ⟨fun h _ hp => dvd_trans (Finset.dvd_prod_of_mem (fun x => x) hp) h,
   prod_primes_dvd_of_forall_dvd ht⟩

private theorem divisible_Ioc_card_eq (a b d : ℕ) (hd : 0 < d) :
    ((Finset.Ioc a b).filter (fun u => d ∣ u)).card = b / d - a / d := by
  have hcard :
      ((Finset.Ioc a b).filter (fun u => d ∣ u)).card = (Finset.Ioc (a / d) (b / d)).card := by
    refine (Finset.card_bij (fun k _ => k * d) ?_ (fun _ _ _ _ h => mul_right_cancel₀ hd.ne' h) ?_).symm
    · intro k hk; rw [Finset.mem_Ioc] at hk; rw [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨(Nat.div_lt_iff_lt_mul hd).mp hk.1, (Nat.le_div_iff_mul_le hd).mp hk.2⟩, dvd_mul_left d k⟩
    · intro u hu; rw [Finset.mem_filter, Finset.mem_Ioc] at hu; obtain ⟨k, rfl⟩ := hu.2
      refine ⟨k, Finset.mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr (by simpa [mul_comm] using hu.1.1),
        (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hu.1.2)⟩, mul_comm k d⟩
  rw [hcard, Nat.card_Ioc]

private theorem sum_powerset_neg_one_pow_int (A : Finset ℕ) :
    ∑ t ∈ A.powerset, (-1 : ℤ) ^ t.card = if A = ∅ then 1 else 0 := by
  have h1 : ∏ _ ∈ A, (1 + (-1 : ℤ)) = ∑ t ∈ A.powerset, ∏ _ ∈ t, (-1 : ℤ) :=
    Finset.prod_one_add (s := A) (f := fun _ => (-1 : ℤ))
  have h2 : ∑ t ∈ A.powerset, ∏ _ ∈ t, (-1 : ℤ) = ∑ t ∈ A.powerset, (-1 : ℤ) ^ t.card :=
    Finset.sum_congr rfl fun t _ => Finset.prod_const (-1 : ℤ)
  rw [← h2, ← h1]
  by_cases hA : A = ∅
  · subst hA; simp
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    simp only [hA, ↓reduceIte]
    exact Finset.prod_eq_zero hx (by norm_num)

-- Section 1: Adaptive Clip-Exact Depth `K(b)` Product-of-Smallest-Tail-Primes Cutoff (`Run 26 B2`)

/-- For any finite set of primes `S`, the product of the primes in `S` dividing `u` divides `u`. -/
theorem prod_primeDivisors_dvd {S : Finset ℕ} {u : ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S.filter (fun p => p ∣ u), p) ∣ u :=
  prod_primes_dvd_of_forall_dvd
    (fun p hp => hS p (Finset.mem_filter.mp hp).1)
    (fun _ hp => (Finset.mem_filter.mp hp).2)

/-- Product-of-smallest-tail-primes cutoff: if every `(K + 1)`-element subset `t ⊆ S` of primes
    has product strictly exceeding `b`, then every `u ∈ (0, b]` has at most `K` divisors in `S`. -/
theorem primeDivisors_card_le_of_prod_gt {S : Finset ℕ} {u b K : ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) (hu0 : 0 < u) (hub : u ≤ b)
    (hcut : ∀ t ⊆ S, t.card = K + 1 → b < ∏ p ∈ t, p) :
    (S.filter (fun p => p ∣ u)).card ≤ K := by
  refine Nat.le_of_not_lt fun hlt => ?_
  obtain ⟨t, htSub, htCard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlt)
  have htS : t ⊆ S := Finset.Subset.trans htSub (Finset.filter_subset _ S)
  have hdvd : (∏ p ∈ t, p) ∣ u :=
    prod_primes_dvd_of_forall_dvd (fun p hp => hS p (htS hp))
      (fun p hp => (Finset.mem_filter.mp (htSub hp)).2)
  exact not_lt_of_ge (le_trans (Nat.le_of_dvd hu0 hdvd) hub) (hcut t htS htCard)

/-- Adaptive clip-exact inclusion-exclusion: under the `(K + 1)`-prime product cutoff above `b`,
    depth-`K` inclusion-exclusion on `(a, b]` equals the exact `S`-coprime count with zero overcharge. -/
theorem adaptive_depth_inclusionExclusion_exact {S : Finset ℕ} {a b K : ℕ}
    (hab : a ≤ b) (hS : ∀ p ∈ S, Nat.Prime p)
    (hcut : ∀ t ⊆ S, t.card = K + 1 → b < ∏ p ∈ t, p) :
    (((Finset.Ioc a b).filter (fun u => ∀ p ∈ S, ¬ p ∣ u)).card : ℤ) =
      ∑ t ∈ S.powerset.filter (fun t => t.card ≤ K),
        (-1 : ℤ) ^ t.card * ((b / ∏ p ∈ t, p : ℤ) - (a / ∏ p ∈ t, p : ℤ)) := by
  set T : Finset (Finset ℕ) := S.powerset.filter (fun t => t.card ≤ K)
  have hpt : ∀ u ∈ Finset.Ioc a b,
      (if ∀ p ∈ S, ¬ p ∣ u then (1 : ℤ) else 0) =
        ∑ t ∈ T, if (∏ p ∈ t, p) ∣ u then (-1 : ℤ) ^ t.card else 0 := by
    intro u hu; rw [Finset.mem_Ioc] at hu
    set D : Finset ℕ := S.filter (fun p => p ∣ u)
    have hDcard : D.card ≤ K :=
      primeDivisors_card_le_of_prod_gt hS (Nat.lt_of_le_of_lt (Nat.zero_le a) hu.1) hu.2 hcut
    have hfilt : T.filter (fun t => (∏ p ∈ t, p) ∣ u) = D.powerset := by
      ext t; simp only [T, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun ⟨⟨htS, _⟩, hdvd⟩ p hp => Finset.mem_filter.mpr
          ⟨htS hp, (prod_primes_dvd_iff fun q hq => hS q (htS hq)).mp hdvd p hp⟩,
        fun htD => ?_⟩
      have htS : t ⊆ S := Finset.Subset.trans htD (Finset.filter_subset _ S)
      exact ⟨⟨htS, le_trans (Finset.card_le_card htD) hDcard⟩,
        prod_primes_dvd_of_forall_dvd (fun p hp => hS p (htS hp))
          (fun p hp => (Finset.mem_filter.mp (htD hp)).2)⟩
    have hDempty : (∀ p ∈ S, ¬ p ∣ u) ↔ D = ∅ := by
      simp only [D, Finset.eq_empty_iff_forall_notMem, Finset.mem_filter, not_and]
    rw [← Finset.sum_filter, hfilt, sum_powerset_neg_one_pow_int]; simp only [hDempty]
  have hlhs : (((Finset.Ioc a b).filter (fun u => ∀ p ∈ S, ¬ p ∣ u)).card : ℤ) =
      ∑ u ∈ Finset.Ioc a b, if ∀ p ∈ S, ¬ p ∣ u then (1 : ℤ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hlhs, Finset.sum_congr rfl hpt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htS : t ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
  have hd_pos : 0 < ∏ p ∈ t, p := Finset.prod_pos fun p hp => (hS p (htS hp)).pos
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
    divisible_Ioc_card_eq a b (∏ p ∈ t, p) hd_pos,
    Int.ofNat_sub (Nat.div_le_div_right hab), Int.natCast_ediv, Int.natCast_ediv]

/-- Concrete Run 26 / coset-bisection product-of-smallest-tail-primes cutoff witnesses. -/
theorem adaptive_depth_run26_cutoff_witnesses :
    23 * 29 * 31 = 20677 ∧
    41 * 43 * 47 = 82861 ∧
    23 * 29 * 31 * 37 = 765049 ∧
    23 * 29 * 31 * 37 * 41 = 31367009 ∧
    29 * 31 * 37 * 41 * 43 = 58642669 := by
  norm_num

-- Section 2: Fixed-Core Depth-2 Triple-Hit Lower Obstruction Algebra (`Run 26 B2`)

/-- Exact Depth-2 Bonferroni weight `b₂(k) = 1 - k + C(k, 2)` at `k` tail-prime hits. -/
def b2Int (k : ℕ) : ℤ := 1 - (k : ℤ) + (Nat.choose k 2 : ℤ)

private theorem b2Int_succ (k : ℕ) : b2Int (k + 1) = b2Int k + (k : ℤ) - 1 := by
  unfold b2Int; rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; ring

private theorem b2Int_mono_of_pos {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : b2Int a ≤ b2Int b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction d with
  | zero => simp
  | succ d ih =>
      have hstep : a + (d + 1) = (a + d) + 1 := by ring
      rw [hstep, b2Int_succ (a + d)]
      have haZ : (1 : ℤ) ≤ (a : ℤ) := Int.ofNat_le.mpr ha
      have hdZ : (0 : ℤ) ≤ (d : ℤ) := Int.natCast_nonneg d
      push_cast; linarith

/-- Depth-2 indicator exactness on `{0, 1, 2}` hits: `b₂(0) = 1`, `b₂(1) = 0`, `b₂(2) = 0`. -/
theorem b2Int_zero_one_two : b2Int 0 = 1 ∧ b2Int 1 = 0 ∧ b2Int 2 = 0 := by
  unfold b2Int; norm_num

/-- Nonnegativity of the Depth-2 Bonferroni weight `b₂(k) ≥ 0` for all `k : ℕ`. -/
theorem b2Int_nonneg (k : ℕ) : 0 ≤ b2Int k := by
  cases k with
  | zero => rw [b2Int_zero_one_two.1]; norm_num
  | succ m =>
      have h := b2Int_mono_of_pos (le_refl 1) (Nat.succ_le_succ (Nat.zero_le m))
      rw [b2Int_zero_one_two.2.1] at h; exact h

/-- Every triple-or-higher hit (`k ≥ 3`) incurs strictly positive Depth-2 overcharge `b₂(k) ≥ 1`. -/
theorem b2Int_ge_one_of_ge_three {k : ℕ} (hk : 3 ≤ k) : 1 ≤ b2Int k := by
  have h3 : b2Int 3 = 1 := by unfold b2Int; norm_num
  have h := b2Int_mono_of_pos (by norm_num : 1 ≤ 3) hk
  linarith

/-- Subset monotonicity up to `1`: for all `kL ≤ k`, `b₂(kL) - 1 ≤ b₂(k)` (`Run 26 B2`). -/
theorem b2Int_ge_sub_one_of_le {kL k : ℕ} (hle : kL ≤ k) : b2Int kL - 1 ≤ b2Int k := by
  cases kL with
  | zero => rw [b2Int_zero_one_two.1]; linarith [b2Int_nonneg k]
  | succ m =>
      have h := b2Int_mono_of_pos (Nat.succ_le_succ (Nat.zero_le m)) hle
      linarith

/-- Harmonic tail sum `S₁(L) = ∑_{p ∈ L} 1 / p` over `ℚ`. -/
def tailHarmonicSum (L : Finset ℕ) : ℚ := ∑ p ∈ L, (1 : ℚ) / (p : ℚ)

/-- Squared reciprocal tail sum `∑_{p ∈ L} 1 / p²` over `ℚ`. -/
def tailSqSum (L : Finset ℕ) : ℚ := ∑ p ∈ L, (1 : ℚ) / (p : ℚ) ^ 2

/-- Ordered-pair reciprocal tail sum `S₂(L) = ∑_{p < q ∈ L} 1 / (p * q)` over `ℚ`. -/
def tailPairSum (L : Finset ℕ) : ℚ :=
  ∑ p ∈ L, ∑ q ∈ L.filter (fun q => p < q), (1 : ℚ) / ((p : ℚ) * (q : ℚ))

private theorem tailPairSum_insert {a : ℕ} {s : Finset ℕ} (ha : a ∉ s) :
    tailPairSum (insert a s) = tailPairSum s + ((1 : ℚ) / (a : ℚ)) * tailHarmonicSum s := by
  unfold tailPairSum tailHarmonicSum
  rw [Finset.sum_insert ha, Finset.filter_insert]
  simp only [Nat.lt_irrefl, ↓reduceIte]
  have hinner :
      ∑ p ∈ s, ∑ q ∈ (insert a s).filter (fun q => p < q), (1 : ℚ) / ((p : ℚ) * (q : ℚ)) =
        (∑ p ∈ s, ∑ q ∈ s.filter (fun q => p < q), (1 : ℚ) / ((p : ℚ) * (q : ℚ))) +
          ∑ p ∈ s.filter (fun p => p < a), (1 : ℚ) / ((p : ℚ) * (a : ℚ)) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.filter_insert]
    by_cases hpa : p < a
    · have hanot : a ∉ s.filter (fun q => p < q) := fun h => ha (Finset.mem_filter.mp h).1
      simp only [hpa, ↓reduceIte, Finset.sum_insert hanot, add_comm]
    · simp only [hpa, ↓reduceIte, add_zero]
  have hcross :
      (∑ q ∈ s.filter (fun q => a < q), (1 : ℚ) / ((a : ℚ) * (q : ℚ))) +
        (∑ p ∈ s.filter (fun p => p < a), (1 : ℚ) / ((p : ℚ) * (a : ℚ))) =
        ((1 : ℚ) / (a : ℚ)) * ∑ x ∈ s, (1 : ℚ) / (x : ℚ) := by
    rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hne : x ≠ a := fun heq => ha (heq ▸ hx)
    rcases lt_or_gt_of_ne hne with hxa | hax
    · simp only [not_lt_of_gt hxa, hxa, ↓reduceIte, zero_add]
      rw [one_div_mul_one_div, mul_comm (a : ℚ) (x : ℚ)]
    · simp only [hax, not_lt_of_gt hax, ↓reduceIte, add_zero, one_div_mul_one_div]
  rw [hinner]; linarith [hcross]

/-- Exact `ℚ` quadratic identity `2 * S₂(L) = S₁(L)² - ∑_{p ∈ L} 1 / p²`. -/
theorem two_mul_tailPairSum_eq_sq_sub_sqSum (L : Finset ℕ) :
    2 * tailPairSum L = (tailHarmonicSum L) ^ 2 - tailSqSum L := by
  induction L using Finset.induction_on with
  | empty => simp [tailPairSum, tailHarmonicSum, tailSqSum]
  | insert a s ha ih =>
      have hH : tailHarmonicSum (insert a s) = (1 : ℚ) / (a : ℚ) + tailHarmonicSum s :=
        Finset.sum_insert ha
      have hSq : tailSqSum (insert a s) = (1 : ℚ) / (a : ℚ) ^ 2 + tailSqSum s :=
        Finset.sum_insert ha
      have hsqa : ((1 : ℚ) / (a : ℚ)) ^ 2 = (1 : ℚ) / (a : ℚ) ^ 2 := by rw [one_div_pow]
      rw [tailPairSum_insert ha, hH, hSq]; linear_combination ih - hsqa

/-- Exact fixed-core Depth-2 tail excess identity `S₂(L) - S₁(L) = (S₁(L)(S₁(L) - 2) - ∑ 1/p²) / 2`. -/
theorem tailExcess_ge_of_S1 (L : Finset ℕ) :
    tailPairSum L - tailHarmonicSum L =
      (tailHarmonicSum L * (tailHarmonicSum L - 2) - tailSqSum L) / 2 := by
  have h := two_mul_tailPairSum_eq_sq_sub_sqSum L
  linear_combination h / 2

/-- Positivity of fixed-core Depth-2 excess once `∑ 1/p² < S₁(L) * (S₁(L) - 2)` (so `S₁(L) > 2`). -/
theorem tailExcess_pos_of_S1_gt {L : Finset ℕ}
    (h : tailSqSum L < tailHarmonicSum L * (tailHarmonicSum L - 2)) :
    0 < tailPairSum L - tailHarmonicSum L := by
  rw [tailExcess_ge_of_S1]; linarith

/-- Fixed-core Depth-2 density excess decomposition `1 - S₁(L) + S₂(L) = 1 + (S₂(L) - S₁(L))`. -/
theorem depth2Density_eq_one_add_tailExcess (L : Finset ℕ) :
    1 - tailHarmonicSum L + tailPairSum L = 1 + (tailPairSum L - tailHarmonicSum L) := by ring

-- Section 3: `kFlexp` Tail-Prime Absorption Law & Pure-`ℚ` Coset-Bisected Tightness

/-- Term-by-term `kFlexp` absorption of any finite positive prime block `B` via `20-M3`. -/
theorem sieveDensity_eq_prod_kFlexp_absorption {B : Finset ℕ} (hB : ∀ p ∈ B, 1 ≤ p) :
    ∏ p ∈ B, (((p - 1 : ℕ) : ℚ) / (p : ℚ)) = ∏ p ∈ B, (kFlexp p 1 : ℚ) / (p : ℚ) ^ 2 :=
  Finset.prod_congr rfl fun p hp => euler_step_factor_eq_kFlexp_ratio (hB p hp)

/-- Exact multiplicative absorption of a disjoint positive block `B` into `S_core` via `kFlexp`. -/
theorem sieveDensity_union_disjoint_kFlexp {S_core B : Finset ℕ}
    (hdisj : Disjoint S_core B) (hB : ∀ p ∈ B, 1 ≤ p) :
    ∏ p ∈ S_core ∪ B, (((p - 1 : ℕ) : ℚ) / (p : ℚ)) =
      (∏ p ∈ S_core, (((p - 1 : ℕ) : ℚ) / (p : ℚ))) *
        ∏ p ∈ B, (kFlexp p 1 : ℚ) / (p : ℚ) ^ 2 := by
  rw [Finset.prod_union hdisj, sieveDensity_eq_prod_kFlexp_absorption hB]

/-- Depth-2 truncated sieve block density `1 - S₁(B) + S₂(B)` over `ℚ`. -/
def depth2BlockDensity (B : Finset ℕ) : ℚ := 1 - tailHarmonicSum B + tailPairSum B

/-- Exact Euler product sieve block density `∏_{p ∈ B} (1 - 1 / p)` over `ℚ`. -/
def exactBlockDensity (B : Finset ℕ) : ℚ := ∏ p ∈ B, (1 - (1 : ℚ) / (p : ℚ))

/-- Reduction of `depth2BlockDensity B` to single sums via `two_mul_tailPairSum_eq_sq_sub_sqSum`. -/
theorem depth2BlockDensity_eq_via_sq (B : Finset ℕ) :
    depth2BlockDensity B = 1 - tailHarmonicSum B + ((tailHarmonicSum B) ^ 2 - tailSqSum B) / 2 := by
  unfold depth2BlockDensity; linear_combination (two_mul_tailPairSum_eq_sq_sub_sqSum B) / 2

/-- Link from `exactBlockDensity B` directly to `kFlexp` ratios for any `B` with `∀ p ∈ B, 1 ≤ p`. -/
theorem exactBlockDensity_eq_prod_kFlexp {B : Finset ℕ} (hB : ∀ p ∈ B, 1 ≤ p) :
    exactBlockDensity B = ∏ p ∈ B, (kFlexp p 1 : ℚ) / (p : ℚ) ^ 2 := by
  rw [← sieveDensity_eq_prod_kFlexp_absorption hB]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp1 : 1 ≤ p := hB p hp
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hp1))
  rw [Nat.cast_sub hp1, Nat.cast_one]; field_simp

/-- Coset-bisected Depth-2 outer tail block `{41, 43, 47, 53, 59, 61}` above dual core `37#`. -/
def tailBlock37To61 : Finset ℕ := {41, 43, 47, 53, 59, 61}

/-- Coset-bisected Depth-2 outer tail block `{41, ..., 97}` above dual core `37#`. -/
def tailBlock37To97 : Finset ℕ := {41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97}

private def listStrictlyAsc : List ℕ → Prop
  | [] | [_] => True
  | a :: b :: rest => a < b ∧ listStrictlyAsc (b :: rest)

private theorem listStrictlyAsc_tail : ∀ {a : ℕ} {l : List ℕ},
    listStrictlyAsc (a :: l) → listStrictlyAsc l
  | _, [], _ => trivial
  | _, _ :: _, h => h.2

private theorem listStrictlyAsc_lt_mem : ∀ {a : ℕ} {l : List ℕ},
    listStrictlyAsc (a :: l) → ∀ x ∈ l, a < x
  | _, [], _, _, hx => False.elim (List.not_mem_nil hx)
  | _, _ :: _, h, _, hx =>
      (List.mem_cons.mp hx).elim (fun hxeq => hxeq ▸ h.1) (fun hr => lt_trans h.1 (listStrictlyAsc_lt_mem h.2 _ hr))

private theorem sum_toFinset_of_listStrictlyAsc : ∀ {l : List ℕ},
    listStrictlyAsc l → ∀ (f : ℕ → ℚ), ∑ p ∈ l.toFinset, f p = (l.map f).sum
  | [], _, _ => by simp
  | a :: rest, h, f => by
      have ha : a ∉ rest.toFinset := fun hm => Nat.lt_irrefl a (listStrictlyAsc_lt_mem h a (List.mem_toFinset.mp hm))
      rw [List.toFinset_cons, Finset.sum_insert ha, List.map_cons, List.sum_cons,
        sum_toFinset_of_listStrictlyAsc (listStrictlyAsc_tail h) f]

private theorem prod_toFinset_of_listStrictlyAsc : ∀ {l : List ℕ},
    listStrictlyAsc l → ∀ (f : ℕ → ℚ), ∏ p ∈ l.toFinset, f p = (l.map f).prod
  | [], _, _ => by simp
  | a :: rest, h, f => by
      have ha : a ∉ rest.toFinset := fun hm => Nat.lt_irrefl a (listStrictlyAsc_lt_mem h a (List.mem_toFinset.mp hm))
      rw [List.toFinset_cons, Finset.prod_insert ha, List.map_cons, List.prod_cons,
        prod_toFinset_of_listStrictlyAsc (listStrictlyAsc_tail h) f]

/-- Pure-`ℚ` coset-bisected tightness above dual core `37#` up to `y = 61`: ratio `> 9998 / 10000`. -/
theorem cosetBisected_37_61_depth2_tightness_gt_9998 :
    (9998 : ℚ) / 10000 < exactBlockDensity tailBlock37To61 / depth2BlockDensity tailBlock37To61 := by
  let L : List ℕ := [41, 43, 47, 53, 59, 61]
  have hB : tailBlock37To61 = L.toFinset := by simp [tailBlock37To61, L]
  have hL : listStrictlyAsc L := by dsimp [L, listStrictlyAsc]; norm_num
  rw [hB, depth2BlockDensity_eq_via_sq, exactBlockDensity, tailHarmonicSum, tailSqSum,
    prod_toFinset_of_listStrictlyAsc hL, sum_toFinset_of_listStrictlyAsc hL,
    sum_toFinset_of_listStrictlyAsc hL]
  dsimp [L]; norm_num

/-- Pure-`ℚ` coset-bisected tightness above dual core `37#` up to `y = 97`: ratio `> 9985 / 10000`. -/
theorem cosetBisected_37_97_depth2_tightness_gt_9985 :
    (9985 : ℚ) / 10000 < exactBlockDensity tailBlock37To97 / depth2BlockDensity tailBlock37To97 := by
  let L : List ℕ := [41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
  have hB : tailBlock37To97 = L.toFinset := by simp [tailBlock37To97, L]
  have hL : listStrictlyAsc L := by dsimp [L, listStrictlyAsc]; norm_num
  rw [hB, depth2BlockDensity_eq_via_sq, exactBlockDensity, tailHarmonicSum, tailSqSum,
    prod_toFinset_of_listStrictlyAsc hL, sum_toFinset_of_listStrictlyAsc hL,
    sum_toFinset_of_listStrictlyAsc hL]
  dsimp [L]; norm_num

-- Section 4: Compact Pillar-13 Export Bundle (`def`, not `abbrev`)

/-- Compact Pillar-13 export bundle for `21-M4` (plain `def`, not `abbrev`, for `.olean` budget). -/
def Pillar13AdaptiveTailDepthAndObstructionBundle : Prop :=
  (∀ {S : Finset ℕ} {u b K : ℕ}, (∀ p ∈ S, Nat.Prime p) → 0 < u → u ≤ b →
      (∀ t ⊆ S, t.card = K + 1 → b < ∏ p ∈ t, p) → (S.filter (fun p => p ∣ u)).card ≤ K) ∧
  (∀ {S : Finset ℕ} {a b K : ℕ}, a ≤ b → (∀ p ∈ S, Nat.Prime p) →
      (∀ t ⊆ S, t.card = K + 1 → b < ∏ p ∈ t, p) →
      (((Finset.Ioc a b).filter (fun u => ∀ p ∈ S, ¬ p ∣ u)).card : ℤ) =
        ∑ t ∈ S.powerset.filter (fun t => t.card ≤ K),
          (-1 : ℤ) ^ t.card * ((b / ∏ p ∈ t, p : ℤ) - (a / ∏ p ∈ t, p : ℤ))) ∧
  (23 * 29 * 31 = 20677 ∧ 41 * 43 * 47 = 82861 ∧ 23 * 29 * 31 * 37 = 765049 ∧
    23 * 29 * 31 * 37 * 41 = 31367009 ∧ 29 * 31 * 37 * 41 * 43 = 58642669) ∧
  (∀ {kL k : ℕ}, kL ≤ k → b2Int kL - 1 ≤ b2Int k) ∧
  (∀ L : Finset ℕ, 2 * tailPairSum L = (tailHarmonicSum L) ^ 2 - tailSqSum L) ∧
  (∀ L : Finset ℕ, tailPairSum L - tailHarmonicSum L =
      (tailHarmonicSum L * (tailHarmonicSum L - 2) - tailSqSum L) / 2) ∧
  (∀ {B : Finset ℕ}, (∀ p ∈ B, 1 ≤ p) →
      ∏ p ∈ B, (((p - 1 : ℕ) : ℚ) / (p : ℚ)) = ∏ p ∈ B, (kFlexp p 1 : ℚ) / (p : ℚ) ^ 2) ∧
  (∀ {S_core B : Finset ℕ}, Disjoint S_core B → (∀ p ∈ B, 1 ≤ p) →
      ∏ p ∈ S_core ∪ B, (((p - 1 : ℕ) : ℚ) / (p : ℚ)) =
        (∏ p ∈ S_core, (((p - 1 : ℕ) : ℚ) / (p : ℚ))) *
          ∏ p ∈ B, (kFlexp p 1 : ℚ) / (p : ℚ) ^ 2) ∧
  ((9998 : ℚ) / 10000 < exactBlockDensity tailBlock37To61 / depth2BlockDensity tailBlock37To61) ∧
  ((9985 : ℚ) / 10000 < exactBlockDensity tailBlock37To97 / depth2BlockDensity tailBlock37To97)

/-- Unconditional proof of `Pillar13AdaptiveTailDepthAndObstructionBundle`. -/
theorem pillar13AdaptiveTailDepthAndObstructionBundle_holds :
    Pillar13AdaptiveTailDepthAndObstructionBundle :=
  ⟨primeDivisors_card_le_of_prod_gt,
   adaptive_depth_inclusionExclusion_exact,
   adaptive_depth_run26_cutoff_witnesses,
   b2Int_ge_sub_one_of_le,
   two_mul_tailPairSum_eq_sq_sub_sqSum,
   tailExcess_ge_of_S1,
   sieveDensity_eq_prod_kFlexp_absorption,
   sieveDensity_union_disjoint_kFlexp,
   cosetBisected_37_61_depth2_tightness_gt_9998,
   cosetBisected_37_97_depth2_tightness_gt_9985⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.AdaptiveTailDepthAndFixedCoreObstructionBridge
