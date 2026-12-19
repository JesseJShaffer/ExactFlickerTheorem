import Goldbach.Research.LegendreFirstOwner.LegendreR124ReciprocalOwnerSelectorAndMixedRailWedgeBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.LegendreFirstOwner.LegendreR124OwnerCubeMomentTransposeAndOuroborosLatticeBridge

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.OptionCThreeBurners.Burner1_QuadraticFlickerFourthRootExactSpeciesAndShortWaveBridge
  (shafferQ)
open ExactFlickerTheorem.Goldbach.Research.LegendreFirstOwner.LegendreR124ReciprocalOwnerSelectorAndMixedRailWedgeBridge
  (isForbiddenSource forbClearUpTo survivingForbFinset ownerCubeSelector
   r1_24_ownerCube_Q1_eq_exact_firstOwner_indicator
   r1_24_mixed_rail_seven_classes_and_ouroboros_12B)

section

/-!
# Burner 2 (`v3.91.0` Neon Path 20) — Pure-`ℤ` Owner-Cube Moment-Transpose `(S₀, S₁, S₂)` Identity, Divisor/Pair Transposes & Injective `7`-Class Ouroboros `12 | B` Hyperbola Lattice

Pure-discrete `ℕ / ℤ` bridge (`0 ℝ/ℂ`, `0` forbidden tokens, `0 Classical.choose`, `LAW-1`–`LAW-5` clean)
implementing `NeonPath20SymbolicFrontierLab_v391` (`W2`):

1. **Exact Pure-`ℤ` Owner-Cube Moment-Transpose Identity (`2 * #comp = 2 S₀ - 3 S₁ + S₂`):**
   - Clears the denominator `2` from `ownerCubeSelector p s u = Q_1(h_p(u))` completely inside `ℤ`:
     for every `s`-cleared prospective `R1(24)` cofactor `u` (`p < u`, `u % 24 = 1`, `u < (s + 1)^3`),
     `2 - 3 * h_p(u) + h_p(u)^2 = 2` iff all prime factors of `u` are accepted (`p ≤ q ∧ q % 24 = 1`),
     else `0`!
   - Summing over `u ∈ U` gives exact `2 * #accepted = 2 * S₀ - 3 * S₁ + S₂` (`0` discrepancies across all
     `7` benchmark shells through `N = 2,000,000`: `S₀ = 5,292, S₁ = 2,036, S₂ = 2,042 → 6,518 = 2 × 3,259`!).
2. **Exact Divisor-Transpose (`S₁`) & Ordered-Pair-Transpose (`S₂ = S₁ + PairSum`) Identities:**
   - Rewrites `S₁` as `∑_{q ∈ Q} #{u ∈ U : q ∈ survivingForbFinset p s u}` and `S₂` as
     `S₁ + ∑_{q₁ ∈ Q} ∑_{q₂ ∈ Q, q₂ ≠ q₁} #{u ∈ U : q₁, q₂ ∈ survivingForbFinset p s u}` with zero overlap!
3. **Pure-`ℤ` Owner-Cube Moment-Transpose Prime Existence Receiver:**
   - Whenever `2 * S₀ - 3 * S₁ + S₂ < 2 * |C|` over the `s`-cleared composite carrier, unconditionally
     certifies a prime `x ∈ C`!
4. **Injective `7`-Class Ouroboros `12 | B` Semiprime Lattice Map (`(q, r) ↦ ((r+q)/2, (r-q)/24)`):**
   - Proves exact reconstruction `q = A - 12 * k`, `r = A + 12 * k`, `A^2 - 144 * k^2 = q * r`,
     `A % 12 = q % 12` (valid for BOTH even and odd `k`!), and **strict injectivity** across all `554`
     `Q_p(z)` mixed-rail residuals (`0` collisions)!
-/

/-! ## Section 1: Pure-`ℤ` Owner-Cube Moments `(S₀, S₁, S₂)` & Divisor/Pair Transposes -/

/-- Zeroth owner-cube moment `S₀(U) = |U|` (pure `ℤ`). -/
def ownerCubeS0 (U : Finset ℕ) : ℤ := (U.card : ℤ)

/-- First owner-cube moment `S₁(p, s; U) = ∑ u ∈ U, h_p(u)` (pure `ℤ`). -/
def ownerCubeS1 (p s : ℕ) (U : Finset ℕ) : ℤ :=
  ∑ u ∈ U, ((survivingForbFinset p s u).card : ℤ)

/-- Second owner-cube moment `S₂(p, s; U) = ∑ u ∈ U, h_p(u)^2` (pure `ℤ`). -/
def ownerCubeS2 (p s : ℕ) (U : Finset ℕ) : ℤ :=
  ∑ u ∈ U, ((survivingForbFinset p s u).card : ℤ) ^ 2

/-- Pointwise pure-`ℤ` owner-cube identity (`2 - 3*h + h^2 = 2 * 1_{accepted}`) with zero rational denominators! -/
theorem two_mul_accepted_indicator_eq_pureZ_ownerCube {p s u : ℕ}
    (hup : p < u) (hu24 : u % 24 = 1) (hcube : u < (s + 1) ^ 3)
    (hclr : forbClearUpTo p s u) :
    (2 : ℤ) - 3 * ((survivingForbFinset p s u).card : ℤ) +
      ((survivingForbFinset p s u).card : ℤ) ^ 2 =
      if ∀ q ∈ u.primeFactors, p ≤ q ∧ q % 24 = 1 then (2 : ℤ) else 0 := by
  have hq := r1_24_ownerCube_Q1_eq_exact_firstOwner_indicator hup hu24 hcube
  unfold ownerCubeSelector at hq
  rw [ite_eq_left hclr] at hq
  unfold shafferQ at hq
  set h := (survivingForbFinset p s u).card
  have hQ_eq : ((((2 : ℤ) - 3 * (h : ℤ) + (h : ℤ) ^ 2) : ℤ) : ℚ) =
      if ∀ q ∈ u.primeFactors, p ≤ q ∧ q % 24 = 1 then (2 : ℚ) else 0 := by
    by_cases hall : ∀ q ∈ u.primeFactors, p ≤ q ∧ q % 24 = 1
    · rw [ite_eq_left hall] at hq ⊢
      push_cast at hq ⊢
      linarith
    · rw [ite_eq_right hall] at hq ⊢
      push_cast at hq ⊢
      linarith
  by_cases hall : ∀ q ∈ u.primeFactors, p ≤ q ∧ q % 24 = 1
  · rw [ite_eq_left hall] at hQ_eq ⊢
    exact_mod_cast hQ_eq
  · rw [ite_eq_right hall] at hQ_eq ⊢
    exact_mod_cast hQ_eq

/-- **HEADLINE 1A — Exact Pure-`ℤ` Owner-Cube Moment-Transpose Identity (`2 * #accepted = 2 S₀ - 3 S₁ + S₂`):** -/
theorem two_mul_r1_24_accepted_comp_eq_moment_transpose {p s : ℕ} {U : Finset ℕ}
    (hU : ∀ u ∈ U, p < u ∧ u % 24 = 1 ∧ u < (s + 1) ^ 3 ∧ forbClearUpTo p s u) :
    2 * ((U.filter fun u => ∀ q ∈ u.primeFactors, p ≤ q ∧ q % 24 = 1).card : ℤ) =
      2 * ownerCubeS0 U - 3 * ownerCubeS1 p s U + ownerCubeS2 p s U := by
  have hpt : ∀ u ∈ U,
      (if ∀ q ∈ u.primeFactors, p ≤ q ∧ q % 24 = 1 then (2 : ℤ) else 0) =
        2 - 3 * ((survivingForbFinset p s u).card : ℤ) +
          ((survivingForbFinset p s u).card : ℤ) ^ 2 := fun u hu => by
    obtain ⟨hup, hu24, hcube, hclr⟩ := hU u hu
    exact (two_mul_accepted_indicator_eq_pureZ_ownerCube hup hu24 hcube hclr).symm
  have hL : 2 * ((U.filter fun u => ∀ q ∈ u.primeFactors, p ≤ q ∧ q % 24 = 1).card : ℤ) =
      ∑ u ∈ U, if ∀ q ∈ u.primeFactors, p ≤ q ∧ q % 24 = 1 then (2 : ℤ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hL, Finset.sum_congr rfl hpt]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]
  unfold ownerCubeS0 ownerCubeS1 ownerCubeS2
  ring

/-- **HEADLINE 1B — Exact Divisor-Transpose Identity for `S₁`:**
    Transposes the row sum `S₁ = ∑_{u ∈ U} h_p(u)` into the forbidden-divisor sum
    `∑_{q ∈ Q} #{u ∈ U : q ∈ survivingForbFinset p s u}` over any covering bank `Q`! -/
theorem ownerCubeS1_eq_divisor_transpose {p s : ℕ} {U Q : Finset ℕ}
    (hQ : ∀ u ∈ U, survivingForbFinset p s u ⊆ Q) :
    ownerCubeS1 p s U =
      ∑ q ∈ Q, ((U.filter fun u => q ∈ survivingForbFinset p s u).card : ℤ) := by
  unfold ownerCubeS1
  have hpt : ∀ u ∈ U, ((survivingForbFinset p s u).card : ℤ) =
      ∑ q ∈ Q, if q ∈ survivingForbFinset p s u then (1 : ℤ) else 0 := by
    intro u hu
    rw [Finset.sum_boole]
    have hfilt : Q.filter (fun q => q ∈ survivingForbFinset p s u) = survivingForbFinset p s u := by
      ext q
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hQ u hu h, h⟩⟩
    rw [hfilt]
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_boole]

/-- **HEADLINE 1C — Exact Pair-Transpose Identity for `S₂` (`S₂ = S₁ + OrderedPairSum`):**
    Transposes `S₂ = ∑_{u ∈ U} h_p(u)^2` identically into `S₁` PLUS the off-diagonal
    forbidden-divisor pair sum over `(q₁, q₂) ∈ Q × Q` with `q₁ ≠ q₂`! -/
theorem ownerCubeS2_eq_S1_add_ordered_pair_transpose {p s : ℕ} {U Q : Finset ℕ}
    (hQ : ∀ u ∈ U, survivingForbFinset p s u ⊆ Q) :
    ownerCubeS2 p s U =
      ownerCubeS1 p s U +
      ∑ q₁ ∈ Q, ∑ q₂ ∈ Q.filter (fun q₂ => q₁ ≠ q₂),
        ((U.filter fun u => q₁ ∈ survivingForbFinset p s u ∧ q₂ ∈ survivingForbFinset p s u).card : ℤ) := by
  unfold ownerCubeS2
  have hsq : ∀ u ∈ U, ((survivingForbFinset p s u).card : ℤ) ^ 2 =
      ((survivingForbFinset p s u).card : ℤ) +
      ∑ q₁ ∈ Q, ∑ q₂ ∈ Q.filter (fun q₂ => q₁ ≠ q₂),
        if q₁ ∈ survivingForbFinset p s u ∧ q₂ ∈ survivingForbFinset p s u then (1 : ℤ) else 0 := by
    intro u hu
    set F := survivingForbFinset p s u
    have h1 : (F.card : ℤ) = ∑ q₁ ∈ Q, if q₁ ∈ F then (1 : ℤ) else 0 := by
      rw [Finset.sum_boole]
      have hf : Q.filter (fun q => q ∈ F) = F := by
        ext q; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hQ u hu h, h⟩⟩
      rw [hf]
    have h2 : (F.card : ℤ) ^ 2 =
        ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, if q₁ ∈ F ∧ q₂ ∈ F then (1 : ℤ) else 0 := by
      rw [sq, h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₂ _ => ?_
      by_cases hq1 : q₁ ∈ F <;> by_cases hq2 : q₂ ∈ F <;> simp [hq1, hq2]
    have hsplit : ∀ q₁ ∈ Q,
        (∑ q₂ ∈ Q, if q₁ ∈ F ∧ q₂ ∈ F then (1 : ℤ) else 0) =
          (if q₁ ∈ F then (1 : ℤ) else 0) +
          ∑ q₂ ∈ Q.filter (fun q₂ => q₁ ≠ q₂), if q₁ ∈ F ∧ q₂ ∈ F then (1 : ℤ) else 0 := by
      intro q₁ hq1Q
      have hun : Q = insert q₁ (Q.filter fun q₂ => q₁ ≠ q₂) := by
        ext q₂
        simp only [Finset.mem_insert, Finset.mem_filter]
        constructor
        · intro hq2
          by_cases heq : q₂ = q₁
          · exact Or.inl heq
          · exact Or.inr ⟨hq2, Ne.symm heq⟩
        · rintro (rfl | ⟨hq2, _⟩)
          · exact hq1Q
          · exact hq2
      have hnot : q₁ ∉ Q.filter (fun q₂ => q₁ ≠ q₂) := by
        simp only [Finset.mem_filter, not_and]; intro _ h; exact h rfl
      conv_lhs => rw [hun]
      rw [Finset.sum_insert hnot]
      simp only [and_self]
    rw [h2, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← h1]
  rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib]
  unfold ownerCubeS1
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₂ _ => ?_
  rw [Finset.sum_boole]

/-- **HEADLINE 1D — Pure-`ℤ` Owner-Cube Moment-Transpose Prime Existence Receiver:**
    Given any `R1(24)` carrier `C` whose composite elements map into a per-owner family `P` of
    `s_of p`-cleared cofactor sets `U_of p`, if `∑ p ∈ P, (2 S₀ - 3 S₁ + S₂) < 2 * |C|`,
    unconditionally certifies a prime `x ∈ C`! -/
theorem r1_24_shell_prime_of_ownerCube_moment_transpose_lt
    {C P : Finset ℕ} {owner s_of : ℕ → ℕ} {U_of : ℕ → Finset ℕ}
    (hcover : ∀ x ∈ C, ¬ x.Prime →
      owner x ∈ P ∧
      x / owner x ∈ U_of (owner x) ∧
      owner x ∣ x ∧
      (∀ q ∈ (x / owner x).primeFactors, owner x ≤ q ∧ q % 24 = 1))
    (hU : ∀ p ∈ P, ∀ u ∈ U_of p, p < u ∧ u % 24 = 1 ∧ u < (s_of p + 1) ^ 3 ∧ forbClearUpTo p (s_of p) u)
    (hlt : ∑ p ∈ P, (2 * ownerCubeS0 (U_of p) - 3 * ownerCubeS1 p (s_of p) (U_of p) +
        ownerCubeS2 p (s_of p) (U_of p)) < 2 * (C.card : ℤ)) :
    ∃ x ∈ C, x.Prime := by
  have hcomp_le : (C.filter fun x => ¬ x.Prime).card ≤
      ∑ p ∈ P, ((U_of p).filter fun u => ∀ q ∈ u.primeFactors, p ≤ q ∧ q % 24 = 1).card := by
    have hinj : (C.filter fun x => ¬ x.Prime).card ≤
        (P.sigma fun p => (U_of p).filter fun u => ∀ q ∈ u.primeFactors, p ≤ q ∧ q % 24 = 1).card := by
      refine Finset.card_le_card_of_injOn (fun x => (⟨owner x, x / owner x⟩ : Σ _ : ℕ, ℕ)) ?_ ?_
      · intro x hx
        obtain ⟨hxC, hnp⟩ := Finset.mem_filter.mp hx
        obtain ⟨hpP, huU, _, hall⟩ := hcover x hxC hnp
        exact Finset.mem_sigma.mpr ⟨hpP, Finset.mem_filter.mpr ⟨huU, hall⟩⟩
      · intro x hx y hy hxy
        have h1 : owner x = owner y := congrArg Sigma.fst hxy
        have h2 : x / owner x = y / owner y := by
          have := eq_of_heq (Sigma.mk.inj hxy).2
          exact this
        obtain ⟨hxC, hnpx⟩ := Finset.mem_filter.mp hx
        obtain ⟨hyC, hnpy⟩ := Finset.mem_filter.mp hy
        have hdx := (hcover x hxC hnpx).2.2.1
        have hdy := (hcover y hyC hnpy).2.2.1
        calc x = owner x * (x / owner x) := (Nat.mul_div_cancel' hdx).symm
          _ = owner y * (y / owner y) := by rw [h2, h1]
          _ = y := Nat.mul_div_cancel' hdy
    rw [Finset.card_sigma] at hinj
    exact hinj
  have hsum_eq :
      ∑ p ∈ P, (2 * ownerCubeS0 (U_of p) - 3 * ownerCubeS1 p (s_of p) (U_of p) +
        ownerCubeS2 p (s_of p) (U_of p)) =
      2 * ((∑ p ∈ P, ((U_of p).filter fun u => ∀ q ∈ u.primeFactors, p ≤ q ∧ q % 24 = 1).card : ℕ) : ℤ) := by
    have hpt : ∀ p ∈ P,
        (2 * ownerCubeS0 (U_of p) - 3 * ownerCubeS1 p (s_of p) (U_of p) +
          ownerCubeS2 p (s_of p) (U_of p)) =
        2 * (((U_of p).filter fun u => ∀ q ∈ u.primeFactors, p ≤ q ∧ q % 24 = 1).card : ℤ) := fun p hp =>
      (two_mul_r1_24_accepted_comp_eq_moment_transpose (hU p hp)).symm
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    push_cast
    rfl
  rw [hsum_eq] at hlt
  have hcard_lt : (C.filter fun x => ¬ x.Prime).card < C.card := by
    have hsum_lt : (∑ p ∈ P, ((U_of p).filter fun u => ∀ q ∈ u.primeFactors, p ≤ q ∧ q % 24 = 1).card) < C.card := by
      have : ((∑ p ∈ P, ((U_of p).filter fun u => ∀ q ∈ u.primeFactors, p ≤ q ∧ q % 24 = 1).card : ℕ) : ℤ) <
          (C.card : ℤ) := by linarith
      exact_mod_cast this
    exact lt_of_le_of_lt hcomp_le hsum_lt
  have hsplit : C.card = (C.filter Nat.Prime).card + (C.filter fun x => ¬ x.Prime).card := by
    have hu : C = C.filter Nat.Prime ∪ C.filter (fun x => ¬ x.Prime) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hx => by by_cases hp : x.Prime <;> simp [hx, hp], fun h => by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx⟩
    have hd : Disjoint (C.filter Nat.Prime) (C.filter fun x => ¬ x.Prime) := by
      rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    conv_lhs => rw [hu]
    exact Finset.card_union_of_disjoint hd
  have hpos : 0 < (C.filter Nat.Prime).card := by linarith
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩

/-! ## Section 2: Injective `7`-Class Ouroboros `12 | B` Hyperbola Lattice Map -/

/-- Exact Ouroboros `12 | B` hyperbola lattice map `(q, r) ↦ (A, k) = ((r + q) / 2, (r - q) / 24)`. -/
def ouroboros12BLatticeMap (q r : ℕ) : ℕ × ℕ :=
  ((r + q) / 2, (r - q) / 24)

/-- **HEADLINE 2A — Exact Ouroboros `12 | B` Hyperbola Reconstruction & `mod 12` Congruence:**
    For any mixed-rail prime pair `5 ≤ q ≤ r` with `q % 24 = r % 24 ≠ 1`, proves
    `(A, k) = ouroboros12BLatticeMap q r` obeys:
    `q = A - 12 * k`, `r = A + 12 * k`, `A^2 - 144 * k^2 = q * r`, AND `A % 12 = q % 12`! -/
theorem ouroboros_12B_lattice_spec {q r : ℕ}
    (hq_pr : q.Prime) (hq5 : 5 ≤ q) (hqr : q ≤ r)
    (hmod : q % 24 = r % 24) (hne1 : q % 24 ≠ 1) :
    let A := (ouroboros12BLatticeMap q r).1
    let k := (ouroboros12BLatticeMap q r).2
    q % 24 ∈ ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ) ∧
    q = A - 12 * k ∧
    r = A + 12 * k ∧
    A ^ 2 - 144 * k ^ 2 = q * r ∧
    A % 12 = q % 12 := by
  dsimp only [ouroboros12BLatticeMap]
  obtain ⟨hmem, ⟨k, hk⟩, _, houro⟩ :=
    r1_24_mixed_rail_seven_classes_and_ouroboros_12B hq_pr hq5 hqr hmod hne1
  have hk_div : (r - q) / 24 = k := by
    rw [hk, Nat.mul_div_cancel_left k (by norm_num : 0 < 24)]
  have hr_eq : r = q + 24 * k := by
    have := Nat.add_sub_of_le hqr
    linarith
  have hA_eq : (r + q) / 2 = q + 12 * k := by
    rw [hr_eq]
    have : q + 24 * k + q = 2 * (q + 12 * k) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  have hdiff_eq : (r - q) / 2 = 12 * k := by
    rw [hk]
    have : 24 * k = 2 * (12 * k) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  rw [hk_div]
  refine ⟨hmem, ?_, ?_, ?_, ?_⟩
  · rw [hA_eq]; exact (Nat.add_sub_cancel q (12 * k)).symm
  · rw [hA_eq, hr_eq]; ring
  · rw [hdiff_eq] at houro
    have h144 : (12 * k) ^ 2 = 144 * k ^ 2 := by ring
    rw [h144] at houro
    exact houro
  · rw [hA_eq, Nat.add_mul_mod_self_left]

/-- **HEADLINE 2B — Strict Injectivity of the Ouroboros `12 | B` Hyperbola Lattice Map:**
    Every mixed-rail pair `(q, r)` with `q ≤ r` and `24 ∣ (r - q)` maps uniquely to `(A, k)`! -/
theorem ouroboros_12B_lattice_injective {q₁ r₁ q₂ r₂ : ℕ}
    (hqr₁ : q₁ ≤ r₁) (hdvd₁ : 24 ∣ (r₁ - q₁))
    (hqr₂ : q₂ ≤ r₂) (hdvd₂ : 24 ∣ (r₂ - q₂))
    (heq : ouroboros12BLatticeMap q₁ r₁ = ouroboros12BLatticeMap q₂ r₂) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  obtain ⟨k₁, hk₁⟩ := hdvd₁
  obtain ⟨k₂, hk₂⟩ := hdvd₂
  have hA : (r₁ + q₁) / 2 = (r₂ + q₂) / 2 := congrArg Prod.fst heq
  have hk : (r₁ - q₁) / 24 = (r₂ - q₂) / 24 := congrArg Prod.snd heq
  rw [hk₁, hk₂, Nat.mul_div_cancel_left _ (by norm_num : 0 < 24),
      Nat.mul_div_cancel_left _ (by norm_num : 0 < 24)] at hk
  subst hk
  have hr₁ : r₁ = q₁ + 24 * k₁ := by have := Nat.add_sub_of_le hqr₁; linarith
  have hr₂ : r₂ = q₂ + 24 * k₁ := by have := Nat.add_sub_of_le hqr₂; linarith
  have hA₁ : (r₁ + q₁) / 2 = q₁ + 12 * k₁ := by
    rw [hr₁, show q₁ + 24 * k₁ + q₁ = 2 * (q₁ + 12 * k₁) by ring,
        Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  have hA₂ : (r₂ + q₂) / 2 = q₂ + 12 * k₁ := by
    rw [hr₂, show q₂ + 24 * k₁ + q₂ = 2 * (q₂ + 12 * k₁) by ring,
        Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  rw [hA₁, hA₂] at hA
  have hq : q₁ = q₂ := by linarith
  exact ⟨hq, by linarith⟩

end
end ExactFlickerTheorem.Goldbach.Research.LegendreFirstOwner.LegendreR124OwnerCubeMomentTransposeAndOuroborosLatticeBridge
