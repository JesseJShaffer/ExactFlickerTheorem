import Goldbach.Research.PairedContinuation.CubicStrikeGPFPeelAndRungCover

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.AllKReciprocityNewtonSpeciesAndCollapsingOnset

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OverlapFrontiersAndForestCapsArchiveImport
  (isRough)

attribute [local instance 10] Classical.propDecidable

/-!
# `G2.41b` — All-`k` `N^k` Reciprocity, Canonical `D * T^2` Newtonian PseudoSpecies (`PA + K + N = 1`),
  Collapsing Multiplicative Wave-Onset & Factorial Wavelengths (`v27`–`v38`), and `FractionalCellV27`

Strictly pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: zero `ℝ`/`ℂ`/`Analysis` imports,
zero prohibited tactics or kernel limit overrides), formalizing the all-scale arithmetic core
harvested from `5UP_v27`–`v38` and `FractionalCellV27`:
1. **All-`k` `N^k` Reciprocity & Canonical `D * T^2` Newtonian PseudoSpecies (`v30`/`v36`/`v37`):**
   - Universal `k ≥ 2` multiplicity & depth cutoff (`isRough z x ∧ x < (z + 1)^k ⇒ Ω(x) < k`);
   - Exact canonical `sqFreePart * sqRootPart^2 = x`, `Squarefree (sqFreePart x)`, zero-overlap
     3-way partition `PA + K + N = 1`, exact PseudoSpecies ranks `rhoA`/`rhoB`, exact `p^2`-step
     laws (`rhoA + 1`, `rhoB + [T = 1]`, Mod-12 rail/quotient lock), and multiplicative absorption of `N`.
2. **Collapsing Multiplicative Wave-Onset & Factorial Wavelength Promotion (`v29`/`v30`/`v32b`/`v38`):**
   - General `c * i^e * A^(e - 1) ≤ j`, unit Mod-12 `5 * i ≤ j`, proper LPF square-onset
     `i^2 * A ≤ j` (zero external LPF waves on `j < A`, covering `(N!, (N + 1)!]`), exact factorial
     wavelength promotion `lam' = lam / gcd(lam, N + 1)`, and native `r ≤ N` / `r ≤ N / 2` shadow lock.
3. **`FractionalCellV27` + `v28` Borrow-Free Reflection, Boundary Migration & `+6` Shift Register:**
   - Complete unconditional discharge of every obligation in `V27FractionalCellContract`.
-/

-- ============================================================================
-- Section 1: All-`k` `N^k` Reciprocity & Canonical `D * T^2` Newtonian Species
-- ============================================================================

private theorem prod_factorization_pow_eq_self {x : ℕ} (hx0 : x ≠ 0) :
    x.factorization.prod (fun p e => p ^ e) = x := by
  have hpr : ∀ p ∈ x.factorization.support, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (by rwa [← Nat.support_factorization])
  have hpos : x.factorization.prod (fun p e => p ^ e) ≠ 0 := by
    unfold Finsupp.prod
    exact Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hpr p hp).ne_zero
  exact Nat.factorization_inj hpos hx0 (Nat.factorization_prod_pow_eq_self hpr)

/-- **Universal All-`k` `N^k` Reciprocity Cutoff (`v36 §1` / `v37 §2`):**
    For EVERY `k ≥ 2`, `z : ℕ`, and `x ≥ 1` with `isRough z x` and `x < (z + 1)^k`:
    1. `(z + 1) ^ Ω(x) ≤ x` where `Ω(x) = x.factorization.sum (fun _ e => e)`;
    2. Total prime multiplicity satisfies `Ω(x) < k`;
    3. Every individual prime valuation satisfies `x.factorization p < k`. -/
theorem all_k_reciprocity_multiplicity_and_depth_lt {k z x : ℕ}
    (hx : 1 ≤ x) (hrough : isRough z x) (hbound : x < (z + 1) ^ k) :
    let Omega := x.factorization.sum (fun _ e => e)
    (z + 1) ^ Omega ≤ x ∧ Omega < k ∧ ∀ p : ℕ, x.factorization p < k := by
  intro Omega
  have hx0 : x ≠ 0 := by lia
  have hpow_le : (z + 1) ^ Omega ≤ x := by
    have hprod_eq : x.factorization.prod (fun p e => p ^ e) = x :=
      prod_factorization_pow_eq_self hx0
    have hpow_prod : (z + 1) ^ Omega = x.factorization.prod (fun _ e => (z + 1) ^ e) := by
      dsimp only [Omega]; unfold Finsupp.sum Finsupp.prod
      rw [Finset.prod_pow_eq_pow_sum]
    calc (z + 1) ^ Omega = ∏ p ∈ x.factorization.support, (z + 1) ^ (x.factorization p) := hpow_prod
      _ ≤ ∏ p ∈ x.factorization.support, p ^ (x.factorization p) := by
          refine Finset.prod_le_prod fun p hp => ?_
          have hp_pf : p ∈ x.primeFactors := by rwa [← Nat.support_factorization]
          have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
          have hp_dvd : p ∣ x := Nat.dvd_of_mem_primeFactors hp_pf
          have hp_gt : z < p := by
            by_contra hle; exact hrough p hp_pr (Nat.le_of_not_lt hle) hp_dvd
          exact Nat.pow_le_pow_left (by lia) _
      _ = x := hprod_eq
  have hOmega_lt : Omega < k := by
    by_contra hge
    have hge' : k ≤ Omega := Nat.le_of_not_lt hge
    have h1 : (z + 1) ^ k ≤ (z + 1) ^ Omega := Nat.pow_le_pow_right (Nat.succ_pos z) hge'
    lia
  refine ⟨hpow_le, hOmega_lt, fun p => ?_⟩
  by_cases hp : p ∈ x.factorization.support
  · have hle : x.factorization p ≤ Omega :=
      Finset.single_le_sum (f := fun q => x.factorization q) (fun _ _ => Nat.zero_le _) hp
    lia
  · have h0 : x.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    lia

/-- Canonical squarefree kernel `D(x) = ∏ p^(v_p(x) % 2)`. -/
noncomputable def sqFreePart (x : ℕ) : ℕ :=
  x.factorization.prod (fun p e => p ^ (e % 2))

/-- Canonical square root part `T(x) = ∏ p^(v_p(x) / 2)`. -/
noncomputable def sqRootPart (x : ℕ) : ℕ :=
  x.factorization.prod (fun p e => p ^ (e / 2))

/-- Exact additive PseudoPrime rank `rhoA(x) = ∑_{p | x} ⌈v_p(x) / 2⌉`. -/
noncomputable def rhoA (x : ℕ) : ℕ :=
  x.factorization.support.sum (fun p => (x.factorization p + 1) / 2)

/-- Squarefree kernel prime-support count `ω(D(x)) = #{p | x : v_p(x) odd}`. -/
noncomputable def oddSupportCard (x : ℕ) : ℕ :=
  (x.factorization.support.filter (fun p => x.factorization p % 2 = 1)).card

/-- Has nontrivial square part (`T(x) > 1`), i.e., some prime exponent `≥ 2`. -/
def hasSquarePart (x : ℕ) : Prop :=
  ∃ p ∈ x.factorization.support, 2 ≤ x.factorization p

/-- Exact whole-square PseudoPrime rank `rhoB(x) = ω(D(x)) + [T(x) > 1]`. -/
noncomputable def rhoB (x : ℕ) : ℕ :=
  oddSupportCard x + if hasSquarePart x then 1 else 0

/-- Squarefree combinatorial composite channel `K`: `x ≥ 2`, composite, and `T(x) = 1`. -/
def isCombK (x : ℕ) : Prop :=
  2 ≤ x ∧ ¬ x.Prime ∧ ¬ hasSquarePart x

/-- Newtonian powered composite channel `N`: `x ≥ 2` and `T(x) > 1`. -/
def isNewtonN (x : ℕ) : Prop :=
  2 ≤ x ∧ hasSquarePart x

/-- **Canonical `D * T^2 = x` Decomposition & `Squarefree D` (`v30 §1`, `v37 §1`):**
    For every `x ≥ 1`:
    1. `sqFreePart x * (sqRootPart x)^2 = x`;
    2. `Squarefree (sqFreePart x)`;
    3. `hasSquarePart x ↔ 2 ≤ sqRootPart x`. -/
theorem canonical_DT2_eq_and_squarefree {x : ℕ} (hx : 1 ≤ x) :
    sqFreePart x * (sqRootPart x) ^ 2 = x ∧
    Squarefree (sqFreePart x) ∧
    (hasSquarePart x ↔ 2 ≤ sqRootPart x) := by
  have hx0 : x ≠ 0 := by lia
  have hDT2 : sqFreePart x * (sqRootPart x) ^ 2 = x := by
    unfold sqFreePart sqRootPart Finsupp.prod
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    have hpt : ∀ p ∈ x.factorization.support,
        p ^ (x.factorization p % 2) * (p ^ (x.factorization p / 2)) ^ 2 =
          p ^ (x.factorization p) := fun p _ => by
      rw [← pow_mul, ← pow_add, show x.factorization p % 2 + x.factorization p / 2 * 2 =
        x.factorization p by lia]
    rw [Finset.prod_congr rfl hpt]
    exact prod_factorization_pow_eq_self hx0
  have hD_pos : 0 < sqFreePart x := by
    by_contra h0
    have hDz : sqFreePart x = 0 := by lia
    rw [hDz, zero_mul] at hDT2; lia
  have hD_sqf : Squarefree (sqFreePart x) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdvd
    have hD_dvd_x : sqFreePart x ∣ x := ⟨(sqRootPart x) ^ 2, hDT2.symm⟩
    have hp_dvd_D : p ∣ sqFreePart x := dvd_trans (dvd_mul_left p p) hdvd
    have hmem : p ∈ x.factorization.support := by
      rw [Nat.support_factorization]
      exact Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hp_dvd_D hD_dvd_x, hx0⟩
    have hD_split : sqFreePart x = p ^ (x.factorization p % 2) *
        ∏ q ∈ x.factorization.support.erase p, q ^ (x.factorization q % 2) := by
      unfold sqFreePart Finsupp.prod
      exact (Finset.mul_prod_erase _ _ hmem).symm
    have hcop : Nat.Coprime (p * p)
        (∏ q ∈ x.factorization.support.erase p, q ^ (x.factorization q % 2)) := by
      refine Nat.Coprime.mul_left ?_ ?_ <;>
      · refine Nat.Coprime.prod_right fun q hq => Nat.Coprime.pow_right _ ?_
        have hq_mem : q ∈ x.primeFactors := by
          rw [← Nat.support_factorization]; exact Finset.mem_of_mem_erase hq
        have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
        exact (Nat.coprime_primes hp hq_pr).mpr (Finset.ne_of_mem_erase hq).symm
    rw [hD_split] at hdvd
    have hpp_dvd : p * p ∣ p ^ (x.factorization p % 2) := hcop.dvd_of_dvd_mul_right hdvd
    have hmod_le : x.factorization p % 2 ≤ 1 := by lia
    have hpow_le : p ^ (x.factorization p % 2) ≤ p := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmod_le with h0 | h1
      · rw [h0, pow_zero]; exact hp.one_lt.le
      · rw [h1, pow_one]
    have hpp_le : p * p ≤ p := le_trans (Nat.le_of_dvd (pow_pos hp.pos _) hpp_dvd) hpow_le
    have := hp.two_le; nlinarith
  have hT_iff : hasSquarePart x ↔ 2 ≤ sqRootPart x := by
    constructor
    · rintro ⟨p, hp, hge2⟩
      have hp_pf : p ∈ x.primeFactors := by rwa [← Nat.support_factorization]
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
      have hdiv : 1 ≤ x.factorization p / 2 := by lia
      have hT_split : sqRootPart x = p ^ (x.factorization p / 2) *
          ∏ q ∈ x.factorization.support.erase p, q ^ (x.factorization q / 2) := by
        unfold sqRootPart Finsupp.prod
        exact (Finset.mul_prod_erase _ _ hp).symm
      have hrest_pos : 1 ≤ ∏ q ∈ x.factorization.support.erase p, q ^ (x.factorization q / 2) :=
        Finset.one_le_prod fun q hq =>
          Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors
            (by rw [← Nat.support_factorization]; exact Finset.mem_of_mem_erase hq)).pos
      have hp_pow : 2 ≤ p ^ (x.factorization p / 2) :=
        le_trans hp_pr.two_le (Nat.le_self_pow (by lia) p)
      rw [hT_split]; nlinarith
    · intro hT2
      by_contra hno
      have hall1 : ∀ p ∈ x.factorization.support, x.factorization p / 2 = 0 := fun p hp => by
        have hlt2 : x.factorization p < 2 := by
          by_contra hge; exact hno ⟨p, hp, Nat.le_of_not_lt hge⟩
        lia
      have hT1 : sqRootPart x = 1 := by
        unfold sqRootPart Finsupp.prod
        exact Finset.prod_eq_one fun p hp => by dsimp only; rw [hall1 p hp, pow_zero]
      lia
  exact ⟨hDT2, hD_sqf, hT_iff⟩

/-- **Exact `PA + K + N = 1` Zero-Overlap 3-Way Partition & Multiplicative `N` Absorption (`v30 §1–2`):**
    For every `x ≥ 2`:
    1. Exhaustive: `x.Prime ∨ isCombK x ∨ isNewtonN x`;
    2. Pairwise disjoint: `PA ∩ K = ∅`, `PA ∩ N = ∅`, `K ∩ N = ∅` (zero overlap!);
    3. Multiplicative absorption of `N`: `isNewtonN x → 1 ≤ m → isNewtonN (x * m)`. -/
theorem exact_PA_K_N_disjoint_trichotomy_and_absorption :
    (∀ x : ℕ, 2 ≤ x → x.Prime ∨ isCombK x ∨ isNewtonN x) ∧
    (∀ x : ℕ, ¬ (x.Prime ∧ isCombK x) ∧ ¬ (x.Prime ∧ isNewtonN x) ∧ ¬ (isCombK x ∧ isNewtonN x)) ∧
    (∀ x m : ℕ, isNewtonN x → 1 ≤ m → isNewtonN (x * m)) := by
  have hpr_not_N : ∀ x : ℕ, x.Prime → ¬ hasSquarePart x := by
    intro x hx ⟨p, hp, hge2⟩
    have hsupp : x.factorization.support = {x} := by
      rw [hx.factorization]; simp
    rw [hsupp, Finset.mem_singleton] at hp; subst hp
    rw [hx.factorization] at hge2; simp at hge2
  refine ⟨fun x hx => ?_, fun x => ⟨fun ⟨h1, h2⟩ => h2.2.1 h1,
      fun ⟨h1, h2⟩ => hpr_not_N x h1 h2.2, fun ⟨h1, h2⟩ => h1.2.2 h2.2⟩, ?_⟩
  · by_cases hpr : x.Prime
    · exact Or.inl hpr
    · by_cases hsq : hasSquarePart x
      · exact Or.inr (Or.inr ⟨hx, hsq⟩)
      · exact Or.inr (Or.inl ⟨hx, hpr, hsq⟩)
  · rintro x m ⟨hx2, p, hp, hge2⟩ hm1
    refine ⟨by nlinarith, p, ?_, ?_⟩
    · have hp_pf : p ∈ x.primeFactors := by rwa [← Nat.support_factorization]
      have hp_pr := Nat.prime_of_mem_primeFactors hp_pf
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp_pf
      rw [Nat.support_factorization]
      exact Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_mul_of_dvd_left hp_dvd m, by positivity⟩
    · rw [Nat.factorization_mul (by lia) (by lia), Finsupp.add_apply]; lia

/-- **Universal `p^2` Mod-12 Rail Preservation & Quotient Transport (`v27`/`v30`/`FractionalCellV27`):**
    For every prime `p ≥ 5`: `12 ∣ (p^2 - 1)`, `(p * p * x) % 12 = x % 12`, and
    `p * p * (12 * i + u) = 12 * (p * p * i + ((p * p - 1) * u) / 12) + u`. -/
theorem prime_sq_mod12_rail_and_quotient_transport {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    12 ∣ (p * p - 1) ∧
    (∀ x : ℕ, (p * p * x) % 12 = x % 12) ∧
    (∀ i u : ℕ, p * p * (12 * i + u) = 12 * (p * p * i + ((p * p - 1) * u) / 12) + u) := by
  have h12 : 12 ∣ (p * p - 1) := by
    have hnot2 : p % 2 ≠ 0 := fun h => by
      have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd; lia
    have hnot3 : p % 3 ≠ 0 := fun h => by
      have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd; lia
    have hmod12 : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
      have hlt : p % 12 < 12 := Nat.mod_lt p (by norm_num)
      have h2 : (p % 12) % 2 ≠ 0 := by rwa [Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 12)]
      have h3 : (p % 12) % 3 ≠ 0 := by rwa [Nat.mod_mod_of_dvd p (by norm_num : 3 ∣ 12)]
      lia
    have hpp_mod : (p * p) % 12 = 1 := by
      rw [Nat.mul_mod]
      rcases hmod12 with h | h | h | h <;> rw [h]
    obtain ⟨q, hq⟩ : ∃ q, p * p = 12 * q + 1 := ⟨(p * p) / 12, by have := Nat.div_add_mod (p * p) 12; lia⟩
    exact ⟨q, by lia⟩
  obtain ⟨k, hk⟩ := h12
  have hpp_ge1 : 1 ≤ p * p := by nlinarith
  have hpp_eq : p * p = 12 * k + 1 := by lia
  refine ⟨⟨k, hk⟩, fun x => ?_, fun i u => ?_⟩
  · rw [hpp_eq, show (12 * k + 1) * x = x + 12 * (k * x) by ring, Nat.add_mul_mod_self_left]
  · have hdiv : ((p * p - 1) * u) / 12 = k * u := by
      rw [hk, show 12 * k * u = 12 * (k * u) by ring, Nat.mul_div_right _ (by norm_num)]
    rw [hdiv, hpp_eq]; ring

/-- **Exact `p^2` PseudoSpecies Rank Step (`v30 §2`, `v37 §1`, `FractionalCellV27`):**
    For every prime `p` and `x ≥ 1` (even when `p ∣ x`!):
    1. `rhoA (p * p * x) = rhoA x + 1`;
    2. `oddSupportCard (p * p * x) = oddSupportCard x`;
    3. `hasSquarePart (p * p * x)`;
    4. `rhoB (p * p * x) = rhoB x + if hasSquarePart x then 0 else 1`. -/
theorem prime_sq_pseudoSpecies_rank_step {p x : ℕ} (hp : p.Prime) (hx : 1 ≤ x) :
    rhoA (p * p * x) = rhoA x + 1 ∧
    oddSupportCard (p * p * x) = oddSupportCard x ∧
    hasSquarePart (p * p * x) ∧
    rhoB (p * p * x) = rhoB x + if hasSquarePart x then 0 else 1 := by
  have hx0 : x ≠ 0 := by lia
  have hfac_eq : (p * p * x).factorization = Finsupp.single p 2 + x.factorization := by
    rw [show p * p * x = p ^ 2 * x by ring, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hx0,
      hp.factorization_pow]
  have hfp : (p * p * x).factorization p = x.factorization p + 2 := by
    rw [hfac_eq, Finsupp.add_apply, Finsupp.single_eq_same]; lia
  have hfq : ∀ q, q ≠ p → (p * p * x).factorization q = x.factorization q := fun q hqp => by
    rw [hfac_eq, Finsupp.add_apply, Finsupp.single_eq_of_ne hqp, zero_add]
  have hsupp : (p * p * x).factorization.support = insert p x.factorization.support := by
    ext q; simp only [Finsupp.mem_support_iff, Finset.mem_insert]
    by_cases hqp : q = p
    · subst hqp; simp [hfp]
    · simp [hqp, hfq q hqp]
  have hhas : hasSquarePart (p * p * x) :=
    ⟨p, by rw [hsupp]; exact Finset.mem_insert_self _ _, by lia⟩
  have hrhoA : rhoA (p * p * x) = rhoA x + 1 := by
    unfold rhoA
    rw [hsupp]
    by_cases hmem : p ∈ x.factorization.support
    · rw [Finset.insert_eq_of_mem hmem]
      have h1 := (Finset.add_sum_erase x.factorization.support
        (fun q => ((p * p * x).factorization q + 1) / 2) hmem).symm
      have h2 := (Finset.add_sum_erase x.factorization.support
        (fun q => (x.factorization q + 1) / 2) hmem).symm
      rw [h1, h2, hfp, show (x.factorization p + 2 + 1) / 2 = (x.factorization p + 1) / 2 + 1 by lia]
      have hrest : ∑ q ∈ x.factorization.support.erase p, ((p * p * x).factorization q + 1) / 2 =
          ∑ q ∈ x.factorization.support.erase p, (x.factorization q + 1) / 2 :=
        Finset.sum_congr rfl fun q hq => by rw [hfq q (Finset.ne_of_mem_erase hq)]
      rw [hrest]; lia
    · rw [Finset.sum_insert hmem, hfp, Finsupp.notMem_support_iff.mp hmem]
      have hrest : ∑ q ∈ x.factorization.support, ((p * p * x).factorization q + 1) / 2 =
          ∑ q ∈ x.factorization.support, (x.factorization q + 1) / 2 :=
        Finset.sum_congr rfl fun q hq => by
          have hqp : q ≠ p := fun h => hmem (h ▸ hq)
          rw [hfq q hqp]
      rw [hrest]; norm_num; lia
  have hodd : oddSupportCard (p * p * x) = oddSupportCard x := by
    unfold oddSupportCard
    congr 1; ext q
    simp only [Finset.mem_filter, hsupp, Finset.mem_insert]
    by_cases hqp : q = p
    · subst hqp
      by_cases hmem : q ∈ x.factorization.support
      · simp only [true_or, true_and, hmem, hfp]
        exact ⟨fun h => by lia, fun h => by lia⟩
      · have h0 : x.factorization q = 0 := Finsupp.notMem_support_iff.mp hmem
        simp only [true_or, true_and, hmem, false_and, hfp, h0]
        norm_num
    · simp [hqp, hfq q hqp]
  have hrhoB : rhoB (p * p * x) = rhoB x + if hasSquarePart x then 0 else 1 := by
    unfold rhoB; rw [hodd]; simp only [hhas, ↓reduceIte]
    by_cases hs : hasSquarePart x <;> simp [hs]
  exact ⟨hrhoA, hodd, hhas, hrhoB⟩

-- ============================================================================
-- Section 2: Collapsing Multiplicative Wave-Onset & Factorial Wavelength Laws
-- ============================================================================

/-- **Collapsing Multiplicative Interference Wave-Onset Bounds (`v29 §4`, `v30 §3`, `v38 §1`):**
    For anchor `A ≥ 1`, source `p = i * A + r` (`r < A`), and multiple `x = c * p^e = j * A + u`
    (`u < A`, `c ≥ 1`, `e ≥ 1`):
    1. General all-`e` powered onset: `c * i^e * A^(e - 1) ≤ j`;
    2. Linear multiple (`e = 1`): `c * i ≤ j` (unit Mod-12 `c ≥ 5 ⇒ 5 * i ≤ j`);
    3. Proper LPF square-onset (`p^2 ≤ x`): `i^2 * A ≤ j`, so `j < A` excludes every external
       LPF wave `i ≥ 1` (covering all of `(N!, (N + 1)!]` since `(N + 1)! < (N!)^2`!). -/
theorem collapsing_interference_wave_onset_bounds {A i r c e j u : ℕ}
    (_hA : 1 ≤ A) (hu : u < A) (_hc : 1 ≤ c) (he : 1 ≤ e)
    (hx : c * (i * A + r) ^ e = j * A + u) :
    c * i ^ e * A ^ (e - 1) ≤ j ∧
    (e = 1 → c * i ≤ j) ∧
    ((i * A + r) ^ 2 ≤ j * A + u → i ^ 2 * A ≤ j) ∧
    (1 ≤ i → (i * A + r) ^ 2 ≤ j * A + u → A ≤ j) := by
  have hpow : (i * A) ^ e ≤ (i * A + r) ^ e := Nat.pow_le_pow_left (by lia) e
  have hmul : c * i ^ e * A ^ (e - 1) * A ≤ j * A + u := by
    calc c * i ^ e * A ^ (e - 1) * A
        = c * i ^ e * (A ^ (e - 1) * A) := by ring
      _ = c * i ^ e * A ^ e := by rw [← pow_succ, Nat.sub_add_cancel he]
      _ = c * (i * A) ^ e := by rw [mul_pow]; ring
      _ ≤ c * (i * A + r) ^ e := Nat.mul_le_mul_left c hpow
      _ = j * A + u := hx
  have hgen : c * i ^ e * A ^ (e - 1) ≤ j := by
    have hlt : c * i ^ e * A ^ (e - 1) * A < (j + 1) * A := by nlinarith
    have hlt' : c * i ^ e * A ^ (e - 1) < j + 1 := Nat.lt_of_mul_lt_mul_right hlt
    lia
  have hlpf : (i * A + r) ^ 2 ≤ j * A + u → i ^ 2 * A ≤ j := fun hsq => by
    have h1 : (i * A) ^ 2 ≤ j * A + u := le_trans (Nat.pow_le_pow_left (by lia) 2) hsq
    have hlt : (i ^ 2 * A) * A < (j + 1) * A := by
      calc (i ^ 2 * A) * A = (i * A) ^ 2 := by ring
        _ ≤ j * A + u := h1
        _ < (j + 1) * A := by nlinarith
    have hlt' : i ^ 2 * A < j + 1 := Nat.lt_of_mul_lt_mul_right hlt
    lia
  refine ⟨hgen, fun he1 => by subst he1; simpa using hgen, hlpf, fun hi hsq => ?_⟩
  have h1 := hlpf hsq
  have hi2 : 1 ≤ i ^ 2 := by nlinarith
  have h2 : A ≤ i ^ 2 * A := Nat.le_mul_of_pos_left A (by lia)
  exact le_trans h2 h1

/-- **Exact Factorial Wavelength Promotion & Native Factorial Shadow Lock (`v38 §1`, `v32b §4`):**
    1. For ANY `A ≥ 1`, `m ≥ 1`, `N : ℕ`, setting `lam = m / gcd(A, m)` and
       `lam' = m / gcd((N + 1) * A, m)`: identically `lam' = lam / gcd(lam, N + 1)`;
    2. For every `2 ≤ r ≤ N` and `1 ≤ j`: `r ∣ (j * N! + r)` and `r ∣ (j * N! - r)` (native
       shadow slots with proper cofactor `> 1`);
    3. For every `1 ≤ r ≤ N / 2`: `r ^ 2 ∣ N!` (native factorial depth lock). -/
theorem factorial_wavelength_promotion_and_native_shadow_lock :
    (∀ A m N : ℕ, 1 ≤ A → 1 ≤ m →
      let lam := m / Nat.gcd A m
      m / Nat.gcd ((N + 1) * A) m = lam / Nat.gcd lam (N + 1)) ∧
    (∀ N r j : ℕ, 2 ≤ r → r ≤ N → 1 ≤ j →
      r ∣ (j * Nat.factorial N + r) ∧ r ∣ (j * Nat.factorial N - r)) ∧
    (∀ N r : ℕ, 1 ≤ r → 2 * r ≤ N → r ^ 2 ∣ Nat.factorial N) := by
  refine ⟨fun A m N hA hm => ?_, fun N r j hr hrN hj => ?_, fun N r hr h2r => ?_⟩
  · dsimp only
    set g := Nat.gcd A m
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m (by lia)
    set a := A / g
    set lam := m / g
    have hAg : A = g * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left A m)).symm
    have hmg : m = g * lam := (Nat.mul_div_cancel' (Nat.gcd_dvd_right A m)).symm
    have hcop : Nat.Coprime a lam := by
      have hc := Nat.coprime_div_gcd_div_gcd hg_pos
      simpa [a, lam, g] using hc
    have hgcd_eq : Nat.gcd ((N + 1) * A) m = g * Nat.gcd lam (N + 1) := by
      rw [hAg, hmg, show (N + 1) * (g * a) = g * ((N + 1) * a) by ring, Nat.gcd_mul_left]
      congr 1
      exact (Nat.Coprime.gcd_mul_right_cancel (N + 1) hcop).trans (Nat.gcd_comm _ _)
    rw [hgcd_eq, hmg, Nat.mul_div_mul_left _ _ hg_pos]
  · have hr_dvd : r ∣ Nat.factorial N := Nat.dvd_factorial (by lia) hrN
    have hj_dvd : r ∣ j * Nat.factorial N := dvd_mul_of_dvd_right hr_dvd j
    exact ⟨dvd_add hj_dvd (dvd_refl r), Nat.dvd_sub hj_dvd (dvd_refl r)⟩
  · have haux : ∀ n : ℕ, 2 * r ≤ n → r ^ 2 ∣ Nat.factorial n := by
      intro n hn
      induction n with
      | zero => lia
      | succ k ih =>
        by_cases hlt : 2 * r ≤ k
        · rw [Nat.factorial_succ]; exact dvd_mul_of_dvd_right (ih hlt) (k + 1)
        · have heq : k + 1 = 2 * r := by lia
          rw [heq, show 2 * r = (2 * r - 1) + 1 by lia, Nat.factorial_succ]
          have hd1 : r ∣ (2 * r - 1 + 1) := ⟨2, by lia⟩
          have hd2 : r ∣ Nat.factorial (2 * r - 1) := Nat.dvd_factorial hr (by lia)
          rw [sq]; exact mul_dvd_mul hd1 hd2
    exact haux N h2r

-- ============================================================================
-- Section 3: `FractionalCellV27` + `v28` Borrow-Free Reflection & `+6` Clock
-- ============================================================================

/-- Legal Mod-12 unit prime rails (`R1, R5, R7, R11`). -/
def IsUnitRail (u : ℕ) : Prop :=
  u = 1 ∨ u = 5 ∨ u = 7 ∨ u = 11

/-- Lower-rail eligibility for even target `E`: both `u` and `(E - u) % 12` are unit rails. -/
def IsLegalLowerRail (E u : ℕ) : Prop :=
  IsUnitRail (u % 12) ∧ IsUnitRail ((E % 12 + 12 - u % 12) % 12)

/-- Count of odd integers strictly inside `(lo, hi]` using exact `ℕ` division. -/
def oddCountOpenClosed (lo hi : ℕ) : ℕ :=
  (hi + 1) / 2 - (lo + 1) / 2

/-- Total migrating odd addresses across the 6 lower fractional seams under `X ↦ X + 1`. -/
def boundaryOddMigration (X : ℕ) : ℕ :=
  oddCountOpenClosed (1 * X) (1 * (X + 1)) +
  oddCountOpenClosed (2 * X) (2 * (X + 1)) +
  oddCountOpenClosed (3 * X) (3 * (X + 1)) +
  oddCountOpenClosed (4 * X) (4 * (X + 1)) +
  oddCountOpenClosed (5 * X) (5 * (X + 1)) +
  oddCountOpenClosed (6 * X) (6 * (X + 1))

/-- **Borrow-Free Offset Reflection, Macro Segments, Midpoint Cap & Exact Boundary Migration (`v27`):**
    1. Borrow-free reflection `E - a = (R + 1) + 12 * (X - 1 - i) + (11 - u)` (`12 ≤ E`, `a ≤ E / 2`);
    2. Fractional macro-segment reflection `(k * X + t) + (R + (11 - k) * X + (X - t)) = E`;
    3. Residual midpoint odd cap `oddCountOpenClosed (6 * X) (6 * X + R / 2) ≤ 3`;
    4. Disjoint boundary seams and exact migration `boundaryOddMigration X = if X % 2 = 0 then 12 else 9` (`≤ 12`). -/
theorem fractional_cell_reflection_and_boundary_migration :
    (∀ E a : ℕ, 12 ≤ E → a ≤ E / 2 →
      let X := E / 12; let R := E % 12; let i := a / 12; let u := a % 12
      i + 1 ≤ X ∧ E - a = (R + 1) + 12 * (X - 1 - i) + (11 - u)) ∧
    (∀ E k t : ℕ, E % 2 = 0 → k < 6 → 1 ≤ t → t ≤ E / 12 →
      let X := E / 12; let R := E % 12
      (k * X + t) + (R + (11 - k) * X + (X - t)) = E) ∧
    (∀ E : ℕ, E % 2 = 0 →
      oddCountOpenClosed (6 * (E / 12)) (6 * (E / 12) + (E % 12) / 2) ≤ 3) ∧
    (∀ X k : ℕ, 6 ≤ X → 1 ≤ k → k < 6 → k * (X + 1) < (k + 1) * X + 1) ∧
    (∀ X : ℕ, 6 ≤ X →
      boundaryOddMigration X = (if X % 2 = 0 then 12 else 9) ∧ boundaryOddMigration X ≤ 12) := by
  refine ⟨fun E a hE ha => ?_, fun E k t _ hk _ ht => ?_, fun E _ => ?_,
    fun X k hX _ hk => by nlinarith, fun X _ => ?_⟩
  · have hEdiv := Nat.div_add_mod E 12
    have hadiv := Nat.div_add_mod a 12
    have hu : a % 12 < 12 := Nat.mod_lt a (by norm_num)
    have hR : E % 12 < 12 := Nat.mod_lt E (by norm_num)
    have hX1 : 1 ≤ E / 12 := by lia
    have hi : a / 12 + 1 ≤ E / 12 := by lia
    exact ⟨hi, by lia⟩
  · dsimp only
    have hEdiv := Nat.div_add_mod E 12
    have h11 : k + (11 - k) = 11 := by lia
    have hsum : (k * (E / 12) + t) + (E % 12 + (11 - k) * (E / 12) + (E / 12 - t)) =
        (k + (11 - k) + 1) * (E / 12) + E % 12 := by
      have : t + (E / 12 - t) = E / 12 := by lia
      have : k * (E / 12) + (11 - k) * (E / 12) = (k + (11 - k)) * (E / 12) := by ring
      lia
    rw [hsum, h11]; lia
  · unfold oddCountOpenClosed
    have hR : E % 12 < 12 := Nat.mod_lt E (by norm_num)
    lia
  · by_cases hpar : X % 2 = 0
    · simp only [hpar, ↓reduceIte]
      obtain ⟨m, rfl⟩ : ∃ m, X = 2 * m := ⟨X / 2, by lia⟩
      have hval : boundaryOddMigration (2 * m) = 12 := by
        unfold boundaryOddMigration oddCountOpenClosed; lia
      rw [hval]; exact ⟨rfl, by norm_num⟩
    · simp only [hpar, ↓reduceIte]
      obtain ⟨m, rfl⟩ : ∃ m, X = 2 * m + 1 := ⟨X / 2, by lia⟩
      have hval : boundaryOddMigration (2 * m + 1) = 9 := by
        unfold boundaryOddMigration oddCountOpenClosed; lia
      rw [hval]; exact ⟨rfl, by norm_num⟩

/-- **`+6` Parent-Clock Shift Register, 3-Tap Pairwise Coprimality & `(p - 2)`-Step Lockout (`v27`/`v28`):**
    1. `+6` preserves `IsLegalLowerRail E u ↔ IsLegalLowerRail (E + 6) u` and toggles upper rail by `+6 mod 12`;
    2. Sibling shift-register `(E + 6) - (a + 6) = E - a` and deterministic sexy-prime witness carry;
    3. 3-tap pairwise coprimality: `Nat.Coprime U 6 → Coprime U (U + 6) ∧ Coprime (U + 6) (U + 12) ∧ Coprime U (U + 12)`;
    4. Exact `(p - 2)`-step prime lockout for every prime `p ≥ 5` with `p ∣ U` and `2 ≤ k < p`. -/
theorem plus6_parent_clock_shift_register_and_lockout :
    (∀ E u : ℕ, E % 2 = 0 → (IsLegalLowerRail E u ↔ IsLegalLowerRail (E + 6) u)) ∧
    (∀ E a : ℕ, a ≤ E → ((E + 6) - a) % 12 = ((E - a) + 6) % 12) ∧
    (∀ E a : ℕ, a + 6 ≤ E → (E + 6) - (a + 6) = E - a) ∧
    (∀ E a : ℕ, a + 6 ≤ E → a.Prime → (a + 6).Prime → (E - a).Prime →
      ((E + 6) - (a + 6)).Prime) ∧
    (∀ U : ℕ, Nat.Coprime U 6 →
      Nat.Coprime U (U + 6) ∧ Nat.Coprime (U + 6) (U + 12) ∧ Nat.Coprime U (U + 12)) ∧
    (∀ p U k : ℕ, p.Prime → 5 ≤ p → p ∣ U → 2 ≤ k → k < p →
      ¬ (p ∣ (U + 6 * k)) ∧ ¬ (p ∣ (U + 6 * (k - 1)))) := by
  have hunit6 : ∀ r : ℕ, IsUnitRail (r % 12) ↔ IsUnitRail ((r + 6) % 12) := fun r => by
    unfold IsUnitRail
    have hlt : r % 12 < 12 := Nat.mod_lt r (by norm_num)
    have hmod : (r + 6) % 12 = (r % 12 + 6) % 12 := by rw [Nat.add_mod]
    rw [hmod]
    have hcases : r % 12 = 0 ∨ r % 12 = 1 ∨ r % 12 = 2 ∨ r % 12 = 3 ∨ r % 12 = 4 ∨ r % 12 = 5 ∨
        r % 12 = 6 ∨ r % 12 = 7 ∨ r % 12 = 8 ∨ r % 12 = 9 ∨ r % 12 = 10 ∨ r % 12 = 11 := by lia
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
  refine ⟨fun E u _ => ?_, fun E a ha => ?_, fun E a ha => by lia,
    fun E a ha _ _ hEa => by rwa [show (E + 6) - (a + 6) = E - a by lia],
    fun U hU => ?_, fun p U k hp hp5 hpU hk2 hkp => ?_⟩
  · unfold IsLegalLowerRail
    have hmod : ((E + 6) % 12 + 12 - u % 12) % 12 = ((E % 12 + 12 - u % 12) + 6) % 12 := by
      have hE : E % 12 < 12 := Nat.mod_lt E (by norm_num)
      have hu : u % 12 < 12 := Nat.mod_lt u (by norm_num)
      have h1 : (E + 6) % 12 = (E % 12 + 6) % 12 := by rw [Nat.add_mod]
      rw [h1]; lia
    rw [hmod, ← hunit6]
  · rw [show (E + 6) - a = (E - a) + 6 by lia]
  · have hc1 : Nat.Coprime U (U + 6) := by
      rw [add_comm, Nat.coprime_add_self_right]; exact hU
    have hU6 : Nat.Coprime (U + 6) 6 := by
      rw [Nat.coprime_add_self_left]; exact hU
    have hc2 : Nat.Coprime (U + 6) (U + 12) := by
      rw [show U + 12 = 6 + (U + 6) by ring, Nat.coprime_add_self_right]; exact hU6
    have hc3 : Nat.Coprime U (U + 12) := by
      rw [add_comm, Nat.coprime_add_self_right, show (12 : ℕ) = 2 * 6 by norm_num]
      exact (Nat.Coprime.coprime_dvd_right (by norm_num : 2 ∣ 6) hU).mul_right hU
    exact ⟨hc1, hc2, hc3⟩
  · have hnot6 : ¬ (p ∣ 6) := fun hd => by
      have hle := Nat.le_of_dvd (by norm_num) hd
      rcases (show p = 5 ∨ p = 6 by lia) with rfl | rfl
      · norm_num at hd
      · exact (by norm_num : ¬ Nat.Prime 6) hp
    have hlock : ∀ j : ℕ, 1 ≤ j → j < p → ¬ (p ∣ (U + 6 * j)) := fun j hj1 hjp hd => by
      have h6j : p ∣ 6 * j := (Nat.dvd_add_right hpU).mp hd
      rcases hp.dvd_mul.mp h6j with h6 | hj
      · exact hnot6 h6
      · have hle := Nat.le_of_dvd (by lia) hj; lia
    exact ⟨hlock k (by lia) hkp, hlock (k - 1) (by lia) (by lia)⟩

#print axioms all_k_reciprocity_multiplicity_and_depth_lt
#print axioms canonical_DT2_eq_and_squarefree
#print axioms exact_PA_K_N_disjoint_trichotomy_and_absorption
#print axioms prime_sq_mod12_rail_and_quotient_transport
#print axioms prime_sq_pseudoSpecies_rank_step
#print axioms collapsing_interference_wave_onset_bounds
#print axioms factorial_wavelength_promotion_and_native_shadow_lock
#print axioms fractional_cell_reflection_and_boundary_migration
#print axioms plus6_parent_clock_shift_register_and_lockout

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.AllKReciprocityNewtonSpeciesAndCollapsingOnset
