import LimitsAndBounds.GPFownershipRules
import Goldbach.Research.PairedContinuation.DiscreteAbelAndPincerCalculus
import Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet
import Goldbach.Research.PairedContinuation.WideBandGuardedBipartiteGapCap

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CubicStrikeGPFPeelAndRungCover

open scoped BigOperators
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)
open ExactFlickerTheorem.LimitsAndBounds.GPFownershipRules
  (gpfOf gpfCofactor mem_primeSupportFinset_iff mem_primeSupport_le_gpfOf gpfOf_prime_and_dvd)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
  (HasGoldbachPair)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BitmapShearCompulsoryCrossingCredit
  (strikeMult pairCrossingSum sum_raw_strikes_eq_sum_strikeMult
   bs2_symmetric_rcap_pairwise_witness_floor)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.DiscreteAbelAndPincerCalculus
  (fwdDiff partialSum abel_sum_le_of_partialSum_upper_Q)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootBipartiteLegendreIdentity
  (primeBand)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WideBandGuardedBipartiteGapCap
  (guardedOwnerFiber guardedPairFiber isGuardedRough
   wide_band_guarded_fourthRoot_bipartite_exact_identity)

/-!
# `G2.37` — Exact GPF Active-Support Peel, Cubic `R = 2` Zero-Overlap Abel Transfer,
  Multiplicity-Defect (`GB-GUARD-08`), Bin Saturation, Gap-Free `(N!, (N+1)!]` Rung Cover
  & Legendre `H1` Ambient Dense/Sparse Split

Pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean, zero forbidden tactics/overrides):
1. **Canonical GPF Peel & Proper-Square-Onset Active Support (`v11` + Batch 4 `R = 2`):**
   - Exact active-support formula `A(dg) = supp(d) ∪ ({g} if g ≤ d else ∅)` and multiplicity
     `m(dg) = ω(d) + 1_{g ≤ d ∧ g ∤ d}` for every composite `b = d * g` (`g = GPF(b)`).
   - Instant `R = 2` cubic collapse (`b < (z + 1)^3` `z`-rough composite ⇒ `A(b) = {gpfCofactor b}`,
     exact multiplicity `1`, and automatic cofactor primality `(b / p).Prime`).
2. **Exact `R = 2` Cubic Zero-Overlap & Pure-`ℚ` `(1 - η)` / Abel Witness Transfer:**
   - Proves `P_2 = 0`, `W + U = |F|` identically, exact `BS-2` floor `2W`, pure-`ℚ`
     `(U ≤ (1 - η)|F| ⇒ η|F| ≤ W ∧ HasGoldbachPair E)`, and Abel partial-sum conductor transfer
     wired directly to `DiscreteAbelAndPincerCalculus`.
3. **Multiplicity-Defect Identity (`GB-GUARD-08`) & Rational Bin-Saturation / Single-Hit Guard:**
   - Exact `U - 2C = n_1 - J` and fixed-carrier temporal half-credit iff `Δn_1 ≤ ΔJ`.
   - Exact pure-`ℚ` bin-saturation identity `R_i = R_0 - D_i + G_i` and geometric single-hit
     `q`-bin extinction guards (`2pq > hi - lo` and Mod-12 `12pq > hi - lo`).
4. **Gap-Free Factorial Rung Cover `(N!, (N+1)!]` Keeping Coset Anchor `A = N!` Fixed (`v9`):**
   - Even `3/2`-ratio rung cover of `(N!, (N+1)!]` with zero holes and `(N + 1)! < (N!)^2` (`N ≥ 5`).
5. **Legendre `H1` Ambient Dense/Sparse Edge Split (`B4-T2`/`B5-T3`):**
   - Exact split `|T| - S_{AB} + P_dense + P_sparse = |T ∩ ℙ|` and ambient dense-only prime floor.
-/

-- ============================================================================
-- Section 1: Canonical GPF Peel & Proper-Square-Onset Active Support
-- ============================================================================

/-- Proper-square-onset active prime divisors `A(b) = {p ∈ primeSupportFinset b | p^2 ≤ b}`. -/
def activeSquareDivisors (b : ℕ) : Finset ℕ :=
  (primeSupportFinset b).filter (fun p => p ^ 2 ≤ b)

theorem mem_activeSquareDivisors_iff {b p : ℕ} (hb : 1 ≤ b) :
    p ∈ activeSquareDivisors b ↔ p.Prime ∧ p ∣ b ∧ p ^ 2 ≤ b := by
  unfold activeSquareDivisors
  rw [Finset.mem_filter, mem_primeSupportFinset_iff hb, and_assoc]

/-- **Exact Square-Guarded Active Support Under Canonical GPF Peel (`v11 §1`):**
    For every `d ≥ 2` and prime `g` with `g ≥ r` for all prime divisors `r ∣ d`:
    1. Every prime divisor `r ∣ d` automatically satisfies `r^2 ≤ d * g`;
    2. `A(d * g) = supp(d) ∪ (if g ≤ d then {g} else ∅)`;
    3. `|A(d * g)| = |supp(d)| + (if g ≤ d ∧ ¬ g ∣ d then 1 else 0)`. -/
theorem gpf_peel_active_square_support_exact {d g : ℕ}
    (hd : 2 ≤ d) (hg : g.Prime) (hmax : ∀ r : ℕ, r.Prime → r ∣ d → r ≤ g) :
    (∀ r ∈ primeSupportFinset d, r ^ 2 ≤ d * g) ∧
    activeSquareDivisors (d * g) = primeSupportFinset d ∪ (if g ≤ d then {g} else ∅) ∧
    (activeSquareDivisors (d * g)).card =
      (primeSupportFinset d).card + (if g ≤ d ∧ ¬ g ∣ d then 1 else 0) := by
  have hd1 : 1 ≤ d := by lia
  have hdg1 : 1 ≤ d * g := Nat.mul_pos (by lia) hg.pos
  have hall_d : ∀ r ∈ primeSupportFinset d, r ^ 2 ≤ d * g := fun r hr => by
    obtain ⟨hr_pr, hr_dvd⟩ := (mem_primeSupportFinset_iff hd1).mp hr
    have hr_le_d : r ≤ d := Nat.le_of_dvd (by lia) hr_dvd
    have hr_le_g : r ≤ g := hmax r hr_pr hr_dvd
    rw [sq]; exact Nat.mul_le_mul hr_le_d hr_le_g
  have hset : activeSquareDivisors (d * g) = primeSupportFinset d ∪ (if g ≤ d then {g} else ∅) := by
    ext p
    rw [mem_activeSquareDivisors_iff hdg1, Finset.mem_union]
    constructor
    · rintro ⟨hp_pr, hp_dvd, hp_sq⟩
      rcases hp_pr.dvd_mul.mp hp_dvd with hpd | hpg
      · left; exact (mem_primeSupportFinset_iff hd1).mpr ⟨hp_pr, hpd⟩
      · have hpeq : p = g := (Nat.prime_dvd_prime_iff_eq hp_pr hg).mp hpg
        rcases hpeq with rfl
        have hgd : p ≤ d := by
          have : p * p ≤ d * p := by simpa [sq] using hp_sq
          exact Nat.le_of_mul_le_mul_right this hg.pos
        right; simp [hgd]
    · intro h
      rcases h with hpd | hpg
      · obtain ⟨hp_pr, hp_dvd⟩ := (mem_primeSupportFinset_iff hd1).mp hpd
        exact ⟨hp_pr, dvd_mul_of_dvd_left hp_dvd g, hall_d p hpd⟩
      · by_cases hgd : g ≤ d
        · simp only [hgd, ↓reduceIte, Finset.mem_singleton] at hpg
          rcases hpg with rfl
          exact ⟨hg, dvd_mul_left p d, by rw [sq]; exact Nat.mul_le_mul_right p hgd⟩
        · simp [hgd] at hpg
  have hcard : (activeSquareDivisors (d * g)).card =
      (primeSupportFinset d).card + (if g ≤ d ∧ ¬ g ∣ d then 1 else 0) := by
    rw [hset]
    by_cases hgd : g ≤ d
    · simp only [hgd, ↓reduceIte, true_and]
      by_cases hgdvd : g ∣ d
      · have hmem : g ∈ primeSupportFinset d := (mem_primeSupportFinset_iff hd1).mpr ⟨hg, hgdvd⟩
        have hunion : primeSupportFinset d ∪ {g} = primeSupportFinset d :=
          Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hmem)
        simp [hgdvd, hunion]
      · have hnot : g ∉ primeSupportFinset d := fun hm =>
          hgdvd ((mem_primeSupportFinset_iff hd1).mp hm).2
        have hdisj : Disjoint (primeSupportFinset d) {g} :=
          Finset.disjoint_singleton_right.mpr hnot
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
        simp [hgdvd]
    · simp [hgd]
  exact ⟨hall_d, hset, hcard⟩

/-- Instantiates `gpf_peel_active_square_support_exact` directly on canonical `gpfOf b` and `gpfCofactor b`. -/
theorem composite_gpf_active_support_eq {b : ℕ} (hb : 2 ≤ b) (hcomp : ¬ b.Prime) :
    2 ≤ gpfCofactor b ∧
    activeSquareDivisors b =
      primeSupportFinset (gpfCofactor b) ∪ (if gpfOf b ≤ gpfCofactor b then {gpfOf b} else ∅) ∧
    (activeSquareDivisors b).card =
      (primeSupportFinset (gpfCofactor b)).card +
        (if gpfOf b ≤ gpfCofactor b ∧ ¬ gpfOf b ∣ gpfCofactor b then 1 else 0) := by
  obtain ⟨hg_pr, _, hmul, _⟩ := gpfOf_prime_and_dvd hb
  have hd_pos : 0 < gpfCofactor b := by
    by_contra h0; have : gpfCofactor b = 0 := by lia
    rw [this, Nat.mul_zero] at hmul; lia
  have hd2 : 2 ≤ gpfCofactor b := by
    by_contra hlt
    have hd1 : gpfCofactor b = 1 := by lia
    rw [hd1, Nat.mul_one] at hmul
    exact hcomp (hmul ▸ hg_pr)
  have hmax : ∀ r : ℕ, r.Prime → r ∣ gpfCofactor b → r ≤ gpfOf b := fun r hr hdvd =>
    mem_primeSupport_le_gpfOf ((mem_primeSupportFinset_iff (by lia)).mpr
      ⟨hr, hmul ▸ dvd_mul_of_dvd_right hdvd (gpfOf b)⟩)
  have hpeel := gpf_peel_active_square_support_exact hd2 hg_pr hmax
  have hcomm : gpfCofactor b * gpfOf b = b := by rw [mul_comm]; exact hmul
  rw [hcomm] at hpeel
  exact ⟨hd2, hpeel.2.1, hpeel.2.2⟩

/-- **Exact `R = 2` Cubic Rough Collapse & Automatic Cofactor Primality (Batch 4 + `v11`):**
    For any `z`-rough composite `b < (z + 1)^3`:
    1. `gpfCofactor b` is prime, `gpfCofactor b ≤ gpfOf b`, and `gpfCofactor b * gpfOf b = b`;
    2. `activeSquareDivisors b = {gpfCofactor b}` (exact multiplicity `1`, even at squares `p^2`!);
    3. Any prime `p ∣ b` with `p^2 ≤ b` equals `gpfCofactor b`, and `b / p` is automatically prime! -/
theorem cubic_rough_active_support_singleton_and_cofactor_prime {z b : ℕ}
    (hb : 2 ≤ b) (hcomp : ¬ b.Prime) (hcube : b < (z + 1) ^ 3)
    (hrough : ∀ q : ℕ, q.Prime → q ≤ z → ¬ q ∣ b) :
    ((gpfCofactor b).Prime ∧ gpfCofactor b ≤ gpfOf b ∧ gpfCofactor b * gpfOf b = b) ∧
    activeSquareDivisors b = {gpfCofactor b} ∧
    (∀ p : ℕ, p.Prime → p ∣ b → p ^ 2 ≤ b → p = gpfCofactor b ∧ (b / p).Prime ∧ p ≤ b / p) := by
  obtain ⟨hg_pr, hg_dvd, hmul, _⟩ := gpfOf_prime_and_dvd hb
  obtain ⟨hd2, hset, _⟩ := composite_gpf_active_support_eq hb hcomp
  set d := gpfCofactor b
  set g := gpfOf b
  have hcomm : d * g = b := by rw [mul_comm]; exact hmul
  have hg_gt_z : z + 1 ≤ g := by
    by_contra hlt; exact hrough g hg_pr (by lia) hg_dvd
  have hd_pr : d.Prime := by
    by_contra hd_comp
    set p₁ := d.minFac
    have hp1_pr : p₁.Prime := Nat.minFac_prime (by lia)
    have hp1_dvd_d : p₁ ∣ d := Nat.minFac_dvd d
    have hp1_sq : p₁ * p₁ ≤ d := by simpa [sq] using Nat.minFac_sq_le_self (by lia) hd_comp
    have hp1_gt_z : z + 1 ≤ p₁ := by
      by_contra hlt; exact hrough p₁ hp1_pr (by lia) (hcomm ▸ dvd_mul_of_dvd_left hp1_dvd_d g)
    have hpow : (z + 1) ^ 3 ≤ b := by
      calc (z + 1) ^ 3 = ((z + 1) * (z + 1)) * (z + 1) := by ring
        _ ≤ (p₁ * p₁) * g := Nat.mul_le_mul (Nat.mul_le_mul hp1_gt_z hp1_gt_z) hg_gt_z
        _ ≤ d * g := Nat.mul_le_mul_right g hp1_sq
        _ = b := hcomm
    lia
  have hd_le_g : d ≤ g :=
    mem_primeSupport_le_gpfOf ((mem_primeSupportFinset_iff (by lia)).mpr
      ⟨hd_pr, hcomm ▸ dvd_mul_right d g⟩)
  have hsupp_d : primeSupportFinset d = {d} := by
    ext r; rw [Finset.mem_singleton, mem_primeSupportFinset_iff hd_pr.pos]
    exact ⟨fun ⟨hr, hr_dvd⟩ => (Nat.prime_dvd_prime_iff_eq hr hd_pr).mp hr_dvd,
      by rintro rfl; exact ⟨hd_pr, dvd_refl d⟩⟩
  have hact : activeSquareDivisors b = {d} := by
    rw [hset, hsupp_d]
    by_cases hgd : g ≤ d
    · have heq : g = d := le_antisymm hgd hd_le_g
      simp [heq]
    · simp [hgd]
  refine ⟨⟨hd_pr, hd_le_g, hcomm⟩, hact, ?_⟩
  intro p hp_pr hp_dvd hp_sq
  have hp_mem : p ∈ activeSquareDivisors b :=
    (mem_activeSquareDivisors_iff (by lia)).mpr ⟨hp_pr, hp_dvd, hp_sq⟩
  rw [hact, Finset.mem_singleton] at hp_mem
  have hquot : b / p = g := by
    rw [hp_mem, ← hcomm, Nat.mul_div_right g hd_pr.pos]
  exact ⟨hp_mem, hquot ▸ hg_pr, by rw [hquot, hp_mem]; exact hd_le_g⟩

-- ============================================================================
-- Section 2: Exact `R = 2` Cubic Zero-Overlap (`W = |F| - U`, `P₂ = 0`) & Abel Transfer
-- ============================================================================

/-- **Exact `R = 2` Cubic Zero-Overlap Theorem (`B4-T3` / `ARITHMETIC_IDENTITIES_Batch4`):**
    On any lower-prime carrier `F` whose mirrors `E - a` are `z`-rough with `E < (z + 1)^3`,
    for any injective enumeration `p : ℕ → ℕ` on `range m` of all primes `q` with `z < q ∧ q^2 ≤ E`
    and guarded strike channels `S j = {a ∈ F | p j ∣ (E - a) ∧ (p j)^2 ≤ E - a}`:
    1. `(E - a).Prime ↔ strikeMult S m a = 0` and `¬ (E - a).Prime ↔ strikeMult S m a = 1`;
    2. `pairCrossingSum F S m = 0` (`P_2 = 0` identically, zero overlap!);
    3. `W + U = |F|` identically (`W = |F| - U`, `BS-2` floor `= 2W` exact, `C_dense = 0`). -/
theorem cubic_R2_exact_zero_overlap_and_witness_eq_sub
    (F : Finset ℕ) (p : ℕ → ℕ) {E z m : ℕ}
    (hcube : E < (z + 1) ^ 3)
    (hp_inj : ∀ i < m, ∀ j < m, p i = p j → i = j)
    (hp_pr : ∀ j < m, (p j).Prime ∧ z < p j)
    (hp_cov : ∀ q : ℕ, q.Prime → z < q → q ^ 2 ≤ E → ∃ j < m, p j = q)
    (hF : ∀ a ∈ F, a.Prime ∧ a ≤ E ∧ 2 ≤ E - a ∧
      (∀ q : ℕ, q.Prime → q ≤ z → ¬ q ∣ (E - a))) :
    let S : ℕ → Finset ℕ := fun j => F.filter (fun a => p j ∣ (E - a) ∧ (p j) ^ 2 ≤ E - a)
    (∀ a ∈ F, (E - a).Prime ↔ strikeMult S m a = 0) ∧
    (∀ a ∈ F, ¬ (E - a).Prime ↔ strikeMult S m a = 1) ∧
    pairCrossingSum F S m = 0 ∧
    (F.filter (fun a => (E - a).Prime)).card + (∑ j ∈ Finset.range m, (F ∩ S j).card) = F.card ∧
    (∀ a ∈ F, strikeMult S m a ≤ 2) := by
  intro S
  have hprime0 : ∀ a ∈ F, (E - a).Prime → strikeMult S m a = 0 := fun a ha hpr => by
    unfold strikeMult
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun j hj => ?_)
    obtain ⟨hj_r, haS⟩ := Finset.mem_filter.mp hj
    obtain ⟨_, hdvd, hsq⟩ := Finset.mem_filter.mp haS
    have hj_pr := (hp_pr j (Finset.mem_range.mp hj_r)).1
    have heq : p j = E - a := (Nat.prime_dvd_prime_iff_eq hj_pr hpr).mp hdvd
    rw [heq, sq] at hsq
    have h2 : 2 ≤ E - a := hpr.two_le
    nlinarith
  have hcomp1 : ∀ a ∈ F, ¬ (E - a).Prime → strikeMult S m a = 1 := fun a ha hcomp => by
    obtain ⟨_, ha_le, h2, hrough⟩ := hF a ha
    have hEa_cube : E - a < (z + 1) ^ 3 := by lia
    obtain ⟨⟨hd_pr, hd_le_g, hcomm⟩, hact, hauto⟩ :=
      cubic_rough_active_support_singleton_and_cofactor_prime h2 hcomp hEa_cube hrough
    set d := gpfCofactor (E - a)
    have hd_gt_z : z < d := by
      by_contra hle; exact hrough d hd_pr (Nat.le_of_not_gt hle) (hcomm ▸ dvd_mul_right d _)
    have hd_sq_Ea : d ^ 2 ≤ E - a := by rw [sq, ← hcomm]; exact Nat.mul_le_mul_left d hd_le_g
    have hd_sq_E : d ^ 2 ≤ E := le_trans hd_sq_Ea (by lia)
    obtain ⟨j₀, hj₀_lt, hj₀_eq⟩ := hp_cov d hd_pr hd_gt_z hd_sq_E
    have hfilt_eq : (Finset.range m).filter (fun j => a ∈ S j) = {j₀} := by
      ext j
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hj_lt, haS⟩
        obtain ⟨_, hdvd, hsq⟩ := Finset.mem_filter.mp haS
        have hpj_eq : p j = d := (hauto (p j) (hp_pr j hj_lt).1 hdvd hsq).1
        exact hp_inj j hj_lt j₀ hj₀_lt (hpj_eq.trans hj₀_eq.symm)
      · rintro rfl
        refine ⟨hj₀_lt, Finset.mem_filter.mpr ⟨ha, ?_, ?_⟩⟩
        · rw [hj₀_eq]; exact hcomm ▸ dvd_mul_right d _
        · rw [hj₀_eq]; exact hd_sq_Ea
    unfold strikeMult; rw [hfilt_eq, Finset.card_singleton]
  have hiff0 : ∀ a ∈ F, (E - a).Prime ↔ strikeMult S m a = 0 := fun a ha =>
    ⟨hprime0 a ha, fun h0 => by by_contra hnc; have := hcomp1 a ha hnc; lia⟩
  have hiff1 : ∀ a ∈ F, ¬ (E - a).Prime ↔ strikeMult S m a = 1 := fun a ha =>
    ⟨hcomp1 a ha, fun h1 hpr => by have := hprime0 a ha hpr; lia⟩
  have hle1 : ∀ a ∈ F, strikeMult S m a ≤ 1 := fun a ha => by
    by_cases hpr : (E - a).Prime
    · rw [hprime0 a ha hpr]; exact Nat.zero_le 1
    · rw [hcomp1 a ha hpr]
  have hP2 : pairCrossingSum F S m = 0 := by
    unfold pairCrossingSum
    refine Finset.sum_eq_zero fun a ha => ?_
    have h1 := hle1 a ha
    cases hk : strikeMult S m a with
    | zero => rfl
    | succ r =>
      have hr0 : r = 0 := by lia
      subst hr0; rfl
  have hU_eq : (∑ j ∈ Finset.range m, (F ∩ S j).card) =
      (F.filter (fun a => ¬ (E - a).Prime)).card := by
    rw [sum_raw_strikes_eq_sum_strikeMult]
    have hsum_ite : ∑ a ∈ F, strikeMult S m a = ∑ a ∈ F, (if ¬ (E - a).Prime then 1 else 0) :=
      Finset.sum_congr rfl fun a ha => by
        by_cases hpr : (E - a).Prime
        · simp [hpr, hprime0 a ha hpr]
        · simp [hpr, hcomp1 a ha hpr]
    rw [hsum_ite, Finset.sum_boole]; simp
  have hpart : (F.filter (fun a => (E - a).Prime)).card +
      (F.filter (fun a => ¬ (E - a).Prime)).card = F.card := by
    have hd : Disjoint (F.filter (fun a => (E - a).Prime)) (F.filter (fun a => ¬ (E - a).Prime)) :=
      Finset.disjoint_left.mpr fun a h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hu : F.filter (fun a => (E - a).Prime) ∪ F.filter (fun a => ¬ (E - a).Prime) = F := by
      ext a; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hd, hu]
  exact ⟨hiff0, hiff1, hP2, by rw [hU_eq]; exact hpart, fun a ha => le_trans (hle1 a ha) (by norm_num)⟩

private theorem hasGoldbachPair_of_witness_card_pos {F : Finset ℕ} {E : ℕ}
    (hF : ∀ a ∈ F, a.Prime ∧ a ≤ E) (hpos : 0 < (F.filter (fun a => (E - a).Prime)).card) :
    HasGoldbachPair E := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  obtain ⟨haF, hEa_pr⟩ := Finset.mem_filter.mp ha
  obtain ⟨ha_pr, ha_le⟩ := hF a haF
  rcases le_or_gt a (E - a) with hle | hgt
  · exact ⟨a, ha_pr.two_le, by lia, ha_pr, hEa_pr⟩
  · refine ⟨E - a, hEa_pr.two_le, by lia, hEa_pr, ?_⟩
    rw [show E - (E - a) = a by lia]; exact ha_pr

/-- **Batch 4 #1 Target — Pure-`ℚ` `(1 - η)` Cubic `R = 2` Witness & Goldbach Transfer:**
    Whenever `(U : ℚ) ≤ (1 - η) * |F|` with `η > 0` on a nonempty `R = 2` cubic donor carrier `F`,
    `η * |F| ≤ W` holds identically and certifies `HasGoldbachPair E` directly without any overlap budget! -/
theorem cubic_R2_goldbach_of_eta_margin
    (F : Finset ℕ) (p : ℕ → ℕ) {E z m : ℕ} {η : ℚ}
    (hcube : E < (z + 1) ^ 3)
    (hp_inj : ∀ i < m, ∀ j < m, p i = p j → i = j)
    (hp_pr : ∀ j < m, (p j).Prime ∧ z < p j)
    (hp_cov : ∀ q : ℕ, q.Prime → z < q → q ^ 2 ≤ E → ∃ j < m, p j = q)
    (hF : ∀ a ∈ F, a.Prime ∧ a ≤ E ∧ 2 ≤ E - a ∧
      (∀ q : ℕ, q.Prime → q ≤ z → ¬ q ∣ (E - a)))
    (hFne : F.Nonempty) (hη : 0 < η)
    (hU_margin : ((∑ j ∈ Finset.range m,
        (F ∩ F.filter (fun a => p j ∣ (E - a) ∧ (p j) ^ 2 ≤ E - a)).card : ℕ) : ℚ) ≤
      (1 - η) * (F.card : ℚ)) :
    η * (F.card : ℚ) ≤ ((F.filter (fun a => (E - a).Prime)).card : ℚ) ∧ HasGoldbachPair E := by
  have hR2 := cubic_R2_exact_zero_overlap_and_witness_eq_sub F p hcube hp_inj hp_pr hp_cov hF
  have hsumQ : ((F.filter (fun a => (E - a).Prime)).card : ℚ) +
      ((∑ j ∈ Finset.range m,
        (F ∩ F.filter (fun a => p j ∣ (E - a) ∧ (p j) ^ 2 ≤ E - a)).card : ℕ) : ℚ) =
      (F.card : ℚ) := by exact_mod_cast hR2.2.2.2.1
  have hW_ge : η * (F.card : ℚ) ≤ ((F.filter (fun a => (E - a).Prime)).card : ℚ) := by linarith
  have hFpos : (0 : ℚ) < (F.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hFne)
  have hWposQ : (0 : ℚ) < ((F.filter (fun a => (E - a).Prime)).card : ℚ) :=
    lt_of_lt_of_le (mul_pos hη hFpos) hW_ge
  have hWpos : 0 < (F.filter (fun a => (E - a).Prime)).card := Nat.cast_pos.mp hWposQ
  exact ⟨hW_ge, hasGoldbachPair_of_witness_card_pos (fun a ha => ⟨(hF a ha).1, (hF a ha).2.1⟩) hWpos⟩

/-- **Pure-`ℚ` Abel Conductor-Envelope Transfer for `R = 2` (`G2.36 × G2.37`):**
    Plugs `DiscreteAbelAndPincerCalculus.abel_sum_le_of_partialSum_upper_Q` directly into the
    exact `R = 2` cubic strike sum `U = ∑_{j < m} |F ∩ S_j|`: any nonincreasing weight `w` (`1 ≤ w m`)
    and cumulative envelope `U_env` whose Abel ceiling falls strictly below `|F|` forces `HasGoldbachPair E`! -/
theorem cubic_R2_goldbach_of_abel_upper_envelope
    (F : Finset ℕ) (p : ℕ → ℕ) {E z m : ℕ}
    (hcube : E < (z + 1) ^ 3)
    (hp_inj : ∀ i < m, ∀ j < m, p i = p j → i = j)
    (hp_pr : ∀ j < m, (p j).Prime ∧ z < p j)
    (hp_cov : ∀ q : ℕ, q.Prime → z < q → q ^ 2 ≤ E → ∃ j < m, p j = q)
    (hF : ∀ a ∈ F, a.Prime ∧ a ≤ E ∧ 2 ≤ E - a ∧
      (∀ q : ℕ, q.Prime → q ≤ z → ¬ q ∣ (E - a)))
    (w U_env : ℕ → ℚ)
    (hw_anti : ∀ k < m, w (k + 1) ≤ w k) (hw_end : 1 ≤ w m)
    (hU_ub : ∀ k ≤ m,
      partialSum (fun j => ((F ∩ F.filter (fun a => p j ∣ (E - a) ∧ (p j) ^ 2 ≤ E - a)).card : ℚ)) k ≤
        U_env k)
    (hAbel_lt : U_env m * w m - ∑ k ∈ Finset.range m, U_env (k + 1) * fwdDiff w k < (F.card : ℚ)) :
    HasGoldbachPair E := by
  set S : ℕ → Finset ℕ := fun j => F.filter (fun a => p j ∣ (E - a) ∧ (p j) ^ 2 ≤ E - a)
  have hR2 := cubic_R2_exact_zero_overlap_and_witness_eq_sub F p hcube hp_inj hp_pr hp_cov hF
  have hw_ge1 : ∀ j ≤ m, (1 : ℚ) ≤ w j := by
    intro j hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
    induction d generalizing j with
    | zero => rw [Nat.add_zero] at hd; rw [← hd]; exact hw_end
    | succ r ih => exact le_trans (ih (j + 1) (by lia) (by lia)) (hw_anti j (by lia))
  have hraw_le_w : (∑ j ∈ Finset.range m, ((F ∩ S j).card : ℚ)) ≤
      ∑ j ∈ Finset.range m, ((F ∩ S j).card : ℚ) * w j :=
    Finset.sum_le_sum fun j hj => by
      have hnn : (0 : ℚ) ≤ ((F ∩ S j).card : ℚ) := Nat.cast_nonneg _
      have := hw_ge1 j (Nat.le_of_lt (Finset.mem_range.mp hj)); nlinarith
  have habel := abel_sum_le_of_partialSum_upper_Q (fun j => ((F ∩ S j).card : ℚ)) w U_env m
    hw_anti (by linarith) hU_ub
  have hU_lt : ((∑ j ∈ Finset.range m, (F ∩ S j).card : ℕ) : ℚ) < (F.card : ℚ) := by
    have hcast : ((∑ j ∈ Finset.range m, (F ∩ S j).card : ℕ) : ℚ) =
        ∑ j ∈ Finset.range m, ((F ∩ S j).card : ℚ) := by push_cast; rfl
    rw [hcast]; linarith
  have hsumQ : ((F.filter (fun a => (E - a).Prime)).card : ℚ) +
      ((∑ j ∈ Finset.range m, (F ∩ S j).card : ℕ) : ℚ) = (F.card : ℚ) := by
    exact_mod_cast hR2.2.2.2.1
  have hWposQ : (0 : ℚ) < ((F.filter (fun a => (E - a).Prime)).card : ℚ) := by linarith
  have hWpos : 0 < (F.filter (fun a => (E - a).Prime)).card := Nat.cast_pos.mp hWposQ
  exact hasGoldbachPair_of_witness_card_pos (fun a ha => ⟨(hF a ha).1, (hF a ha).2.1⟩) hWpos

-- ============================================================================
-- Section 3: Multiplicity Defect (`GB-GUARD-08`) & Bin Saturation / Single-Hit Guard
-- ============================================================================

/-- **Exact Multiplicity-Defect Identity (`v5 §2`, `GB-GUARD-08`):**
    For any carrier `F` and strike multiplicity `m : ℕ → ℕ`, letting `U = ∑ m`, `C = ∑ (m - 1)`,
    `n₁ = |{a ∈ F | m a = 1}|`, and `J = ∑_{a ∈ F} (m a - 2)`:
    `U - 2 C = n₁ - J` identically in `ℤ`! -/
theorem multiplicity_defect_exact_Z (F : Finset ℕ) (m : ℕ → ℕ) :
    ((∑ a ∈ F, m a : ℕ) : ℤ) - 2 * ((∑ a ∈ F, (m a - 1) : ℕ) : ℤ) =
      ((F.filter (fun a => m a = 1)).card : ℤ) - ((∑ a ∈ F, (m a - 2) : ℕ) : ℤ) := by
  have hpt : ∀ k : ℕ, (k : ℤ) - 2 * ((k - 1 : ℕ) : ℤ) =
      (if k = 1 then (1 : ℤ) else 0) - ((k - 2 : ℕ) : ℤ) := fun k => by
    cases k with
    | zero => simp
    | succ r =>
      cases r with
      | zero => simp
      | succ s =>
        have hne : s + 1 + 1 ≠ 1 := by lia
        simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
        have hsub2 : s + 1 + 1 - 2 = s := by lia
        rw [hsub2]; push_cast; ring
  have hn1 : ((F.filter (fun a => m a = 1)).card : ℤ) =
      ∑ a ∈ F, (if m a = 1 then (1 : ℤ) else 0) := by
    rw [Finset.sum_boole]
  push_cast
  rw [hn1, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => hpt (m a)

/-- **Exact Half-Credit Obstruction Equivalence (`GB-GUARD-08`):**
    On fixed carrier `F`, `2 * (ΔU - ΔC) = ΔU + (Δn₁ - ΔJ)`, so half-credit (`ΔU ≤ 2 ΔC`)
    holds **if and only if** `Δn₁ ≤ ΔJ` (explaining all `16,294` `v5` failures!). -/
theorem half_credit_step_iff_singleton_le_excess (F : Finset ℕ) (m₀ m₁ : ℕ → ℕ) :
    let dU : ℤ := ((∑ a ∈ F, m₁ a : ℕ) : ℤ) - ((∑ a ∈ F, m₀ a : ℕ) : ℤ)
    let dC : ℤ := ((∑ a ∈ F, (m₁ a - 1) : ℕ) : ℤ) - ((∑ a ∈ F, (m₀ a - 1) : ℕ) : ℤ)
    let dn1 : ℤ := ((F.filter (fun a => m₁ a = 1)).card : ℤ) - ((F.filter (fun a => m₀ a = 1)).card : ℤ)
    let dJ : ℤ := ((∑ a ∈ F, (m₁ a - 2) : ℕ) : ℤ) - ((∑ a ∈ F, (m₀ a - 2) : ℕ) : ℤ)
    2 * (dU - dC) = dU + (dn1 - dJ) ∧ (dU ≤ 2 * dC ↔ dn1 ≤ dJ) := by
  intro dU dC dn1 dJ
  have h0 := multiplicity_defect_exact_Z F m₀
  have h1 := multiplicity_defect_exact_Z F m₁
  have hdiff : dU - 2 * dC = dn1 - dJ := by dsimp only [dU, dC, dn1, dJ]; linarith
  exact ⟨by linarith, ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- **Exact Pure-`ℚ` Bin-Saturation Identity (`v8 §3`):**
    For any nonempty bin set `Q` with initial capacities `h u > 0` and surviving counts `c u`,
    `|{u ∈ Q | 0 < c u}| = |Q| - D + G` identically in pure `ℚ`, where `D = ∑ (h u - c u)/h u`
    is normalized debit and `G = ∑_{c u > 0} (h u - c u)/h u` is surviving-bin partial recovery. -/
theorem rational_bin_saturation_identity {ι : Type*} [DecidableEq ι]
    (Q : Finset ι) (h c : ι → ℕ) (hh : ∀ u ∈ Q, 0 < h u) :
    ((Q.filter (fun u => 0 < c u)).card : ℚ) =
      (Q.card : ℚ) -
        (∑ u ∈ Q, ((h u : ℚ) - (c u : ℚ)) / (h u : ℚ)) +
        (∑ u ∈ Q.filter (fun u => 0 < c u), ((h u : ℚ) - (c u : ℚ)) / (h u : ℚ)) := by
  have hsplit : (∑ u ∈ Q, ((h u : ℚ) - (c u : ℚ)) / (h u : ℚ)) =
      (∑ u ∈ Q.filter (fun u => 0 < c u), ((h u : ℚ) - (c u : ℚ)) / (h u : ℚ)) +
      (∑ u ∈ Q.filter (fun u => ¬ 0 < c u), ((h u : ℚ) - (c u : ℚ)) / (h u : ℚ)) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hext : (∑ u ∈ Q.filter (fun u => ¬ 0 < c u), ((h u : ℚ) - (c u : ℚ)) / (h u : ℚ)) =
      ((Q.filter (fun u => ¬ 0 < c u)).card : ℚ) := by
    calc (∑ u ∈ Q.filter (fun u => ¬ 0 < c u), ((h u : ℚ) - (c u : ℚ)) / (h u : ℚ))
        = ∑ _u ∈ Q.filter (fun u => ¬ 0 < c u), (1 : ℚ) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          obtain ⟨huQ, hc0⟩ := Finset.mem_filter.mp hu
          have hcz : c u = 0 := by lia
          have hhne : (h u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hh u huQ))
          rw [hcz, Nat.cast_zero, sub_zero, div_self hhne]
      _ = ((Q.filter (fun u => ¬ 0 < c u)).card : ℚ) := by simp
  have hcard : ((Q.filter (fun u => 0 < c u)).card : ℚ) +
      ((Q.filter (fun u => ¬ 0 < c u)).card : ℚ) = (Q.card : ℚ) := by
    have hdisj : Disjoint (Q.filter (fun u => 0 < c u)) (Q.filter (fun u => ¬ 0 < c u)) :=
      Finset.disjoint_left.mpr fun u h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hu : Q.filter (fun u => 0 < c u) ∪ Q.filter (fun u => ¬ 0 < c u) = Q := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hN : (Q.filter (fun u => 0 < c u)).card + (Q.filter (fun u => ¬ 0 < c u)).card = Q.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hu]
    exact_mod_cast hN
  rw [hsplit, hext]; linarith

private theorem dvd_sub_of_dvd_target_sub {E p a₁ a₂ : ℕ}
    (hle : a₁ ≤ a₂) (ha₂ : a₂ ≤ E) (h1 : p ∣ E - a₁) (h2 : p ∣ E - a₂) : p ∣ a₂ - a₁ := by
  have heq : (E - a₁) - (E - a₂) = a₂ - a₁ := by lia
  exact heq ▸ Nat.dvd_sub h1 h2

/-- **Geometric Single-Hit `q`-Bin Extinction Guard (`v8 §2`):**
    1. General odd carriers (`2 p q > hi - lo`): distinct odd primes `p ≠ q` strike at most ONE
       donor per `q`-bin inside `[lo, hi]`;
    2. Single Mod-12 rail (`12 p q > hi - lo`, `p, q ≥ 5`): improves the threshold by `6×`! -/
theorem single_hit_qbin_extinction_guard {E lo hi p q a₁ a₂ : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (h1_lo : lo ≤ a₁) (h1_hi : a₁ ≤ hi) (h2_lo : lo ≤ a₂) (h2_hi : a₂ ≤ hi)
    (h1_odd : a₁ % 2 = 1) (h2_odd : a₂ % 2 = 1)
    (hq_mod : a₁ % q = a₂ % q) (h1E : a₁ ≤ E) (h2E : a₂ ≤ E)
    (hp1 : p ∣ E - a₁) (hp2d : p ∣ E - a₂) :
    (hi - lo < 2 * p * q → a₁ = a₂) ∧
    (5 ≤ p → 5 ≤ q → a₁ % 12 = a₂ % 12 → hi - lo < 12 * p * q → a₁ = a₂) := by
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hcop_2p : Nat.Coprime 2 p :=
    (Nat.coprime_primes Nat.prime_two hp).mpr (fun h => hp2 h.symm)
  have hcop_2q : Nat.Coprime 2 q :=
    (Nat.coprime_primes Nat.prime_two hq).mpr (fun h => hq2 h.symm)
  have hcop_2_pq : Nat.Coprime 2 (p * q) := hcop_2p.mul_right hcop_2q
  have hdvd_diff : ∀ x y : ℕ, x ≤ y → y ≤ E → x % 2 = y % 2 → x % q = y % q →
      p ∣ E - x → p ∣ E - y → 2 * p * q ∣ y - x := fun x y hxy hyE h2m hqm hpx hpy => by
    have h2d : 2 ∣ y - x := by
      have : (y - x) % 2 = 0 := by lia
      exact Nat.dvd_of_mod_eq_zero this
    have hqd : q ∣ y - x := (Nat.modEq_iff_dvd' hxy).mp hqm
    have hpd : p ∣ y - x := dvd_sub_of_dvd_target_sub hxy hyE hpx hpy
    have hpqd : p * q ∣ y - x := hcop_pq.mul_dvd_of_dvd_of_dvd hpd hqd
    simpa [mul_assoc] using hcop_2_pq.mul_dvd_of_dvd_of_dvd h2d hpqd
  constructor
  · intro hspan
    rcases le_total a₁ a₂ with hle | hle
    · have hd := hdvd_diff a₁ a₂ hle h2E (by lia) hq_mod hp1 hp2d
      by_contra hne_a
      have hpos : 0 < a₂ - a₁ := by lia
      have := Nat.le_of_dvd hpos hd; lia
    · have hd := hdvd_diff a₂ a₁ hle h1E (by lia) hq_mod.symm hp2d hp1
      by_contra hne_a
      have hpos : 0 < a₁ - a₂ := by lia
      have := Nat.le_of_dvd hpos hd; lia
  · intro hp5 hq5 h12m hspan
    have hcop_12p : Nat.Coprime 12 p := by
      have h3p : Nat.Coprime 3 p :=
        (Nat.coprime_primes Nat.prime_three hp).mpr (by lia)
      have h4p : Nat.Coprime 4 p := by
        simpa [show (4 : ℕ) = 2 * 2 by norm_num] using hcop_2p.mul_left hcop_2p
      simpa [show (12 : ℕ) = 4 * 3 by norm_num] using h4p.mul_left h3p
    have hcop_12q : Nat.Coprime 12 q := by
      have h3q : Nat.Coprime 3 q :=
        (Nat.coprime_primes Nat.prime_three hq).mpr (by lia)
      have h4q : Nat.Coprime 4 q := by
        simpa [show (4 : ℕ) = 2 * 2 by norm_num] using hcop_2q.mul_left hcop_2q
      simpa [show (12 : ℕ) = 4 * 3 by norm_num] using h4q.mul_left h3q
    have hcop_12_pq : Nat.Coprime 12 (p * q) := hcop_12p.mul_right hcop_12q
    have hdvd12 : ∀ x y : ℕ, x ≤ y → y ≤ E → x % 12 = y % 12 → x % q = y % q →
        p ∣ E - x → p ∣ E - y → 12 * p * q ∣ y - x := fun x y hxy hyE h12 hqm hpx hpy => by
      have h12d : 12 ∣ y - x := (Nat.modEq_iff_dvd' hxy).mp h12
      have hqd : q ∣ y - x := (Nat.modEq_iff_dvd' hxy).mp hqm
      have hpd : p ∣ y - x := dvd_sub_of_dvd_target_sub hxy hyE hpx hpy
      have hpqd : p * q ∣ y - x := hcop_pq.mul_dvd_of_dvd_of_dvd hpd hqd
      simpa [mul_assoc] using hcop_12_pq.mul_dvd_of_dvd_of_dvd h12d hpqd
    rcases le_total a₁ a₂ with hle | hle
    · have hd := hdvd12 a₁ a₂ hle h2E h12m hq_mod hp1 hp2d
      by_contra hne_a
      have hpos : 0 < a₂ - a₁ := by lia
      have := Nat.le_of_dvd hpos hd; lia
    · have hd := hdvd12 a₂ a₁ hle h1E h12m.symm hq_mod.symm hp2d hp1
      by_contra hne_a
      have hpos : 0 < a₁ - a₂ := by lia
      have := Nat.le_of_dvd hpos hd; lia

-- ============================================================================
-- Section 4: Gap-Free Factorial Rung Cover `(N!, (N+1)!]` Keeping `A = N!` Fixed (`v9`)
-- ============================================================================

/-- One `3/2`-ratio multiplier step inside `[N, N(N+1)]` (`v9 §2`). -/
def factorialRungStep (N m : ℕ) : ℕ :=
  min (N * (N + 1)) (3 * m / 2)

/-- Iterated multiplier sequence `m_0 = N`, `m_{k+1} = min(N(N+1), ⌊3 m_k / 2⌋)`. -/
def factorialRungMul (N : ℕ) : ℕ → ℕ
  | 0 => N
  | k + 1 => factorialRungStep N (factorialRungMul N k)

theorem factorial_rung_step_bounds {N m : ℕ} (hN : 5 ≤ N) (hm_lo : N ≤ m) (hm_lt : m < N * (N + 1)) :
    m < factorialRungStep N m ∧ factorialRungStep N m ≤ N * (N + 1) ∧
    2 * factorialRungStep N m ≤ 3 * m := by
  unfold factorialRungStep
  have hinc : m < 3 * m / 2 := by lia
  have h32 : 2 * (3 * m / 2) ≤ 3 * m := by lia
  refine ⟨lt_min hm_lt hinc, min_le_left _ _, ?_⟩
  exact le_trans (Nat.mul_le_mul_left 2 (min_le_right _ _)) h32

private theorem factorial_succ_lt_sq {N : ℕ} (hN : 4 ≤ N) :
    Nat.factorial (N + 1) < (Nat.factorial N) ^ 2 := by
  have hgt : N + 1 < Nat.factorial N := by
    induction N with
    | zero => lia
    | succ r ih =>
      by_cases hr4 : 4 ≤ r
      · have hr := ih hr4
        rw [Nat.factorial_succ]
        nlinarith
      · have hr3 : r = 3 := by lia
        subst hr3; norm_num [Nat.factorial]
  rw [Nat.factorial_succ, sq]
  exact Nat.mul_lt_mul_of_pos_right hgt (Nat.factorial_pos N)

private theorem two_dvd_factorial_of_two_le {n : ℕ} (hn : 2 ≤ n) : 2 ∣ Nat.factorial n := by
  induction n with
  | zero => lia
  | succ r ih =>
    by_cases hr2 : 2 ≤ r
    · rw [Nat.factorial_succ]; exact dvd_mul_of_dvd_right (ih hr2) _
    · have hr1 : r = 1 := by lia
      subst hr1; norm_num [Nat.factorial]

/-- **Gap-Free Factorial Rung Cover `(N!, (N+1)!]` With Fixed Coset Anchor `A = N!` (`v9 §2`):**
    For every `N ≥ 5`, setting `δ = (N - 1)!` and `H k = factorialRungMul N k * δ`:
    1. `H 0 = N!` and `H (N * N) = (N + 1)!`;
    2. Every rung endpoint `H k` is even and satisfies `H k ≤ H (k + 1)` and `2 * H (k + 1) ≤ 3 * H k`;
    3. **Zero holes:** every `E ∈ (N!, (N + 1)!]` lies in some rung `(H k, H (k + 1)]` (`k < N * N`)
       with `H k < H (k + 1)` and `2 * H (k + 1) ≤ 3 * H k`;
    4. **Fixed Coset Anchor:** `(N + 1)! < (N!)^2`, keeping `A = N!` strictly inside its exact Wave-0
       prime horizon across the entire bridge `(N!, (N + 1)!]`! -/
theorem factorial_rung_cover_fixed_anchor {N : ℕ} (hN : 5 ≤ N) :
    let δ := Nat.factorial (N - 1)
    let H : ℕ → ℕ := fun k => factorialRungMul N k * δ
    (H 0 = Nat.factorial N ∧ H (N * N) = Nat.factorial (N + 1)) ∧
    (∀ k : ℕ, 2 ∣ H k ∧ H k ≤ H (k + 1) ∧ 2 * H (k + 1) ≤ 3 * H k) ∧
    (∀ E : ℕ, Nat.factorial N < E → E ≤ Nat.factorial (N + 1) →
      ∃ k < N * N, H k < E ∧ E ≤ H (k + 1) ∧ 2 * H (k + 1) ≤ 3 * H k) ∧
    Nat.factorial (N + 1) < (Nat.factorial N) ^ 2 := by
  intro δ H
  have hNfac : N * δ = Nat.factorial N := Nat.mul_factorial_pred (by lia)
  have hN1fac : N * (N + 1) * δ = Nat.factorial (N + 1) := by
    rw [Nat.factorial_succ, ← hNfac]; ring
  have hmul_bounds : ∀ k : ℕ, N ≤ factorialRungMul N k ∧ factorialRungMul N k ≤ N * (N + 1) := by
    intro k
    induction k with
    | zero => exact ⟨le_refl N, by unfold factorialRungMul; nlinarith⟩
    | succ r ih =>
      change N ≤ factorialRungStep N (factorialRungMul N r) ∧
        factorialRungStep N (factorialRungMul N r) ≤ N * (N + 1)
      by_cases hlt : factorialRungMul N r < N * (N + 1)
      · have hs := factorial_rung_step_bounds hN ih.1 hlt
        exact ⟨le_of_lt (lt_of_le_of_lt ih.1 hs.1), hs.2.1⟩
      · have heq : factorialRungMul N r = N * (N + 1) := le_antisymm ih.2 (Nat.le_of_not_lt hlt)
        have hfix : factorialRungStep N (N * (N + 1)) = N * (N + 1) := by
          unfold factorialRungStep; exact min_eq_left (by lia)
        rw [heq, hfix]; exact ⟨by nlinarith, le_refl _⟩
  have hmul_step : ∀ k : ℕ,
      factorialRungMul N k ≤ factorialRungMul N (k + 1) ∧
      2 * factorialRungMul N (k + 1) ≤ 3 * factorialRungMul N k := fun k => by
    have hb := hmul_bounds k
    change factorialRungMul N k ≤ factorialRungStep N (factorialRungMul N k) ∧
      2 * factorialRungStep N (factorialRungMul N k) ≤ 3 * factorialRungMul N k
    by_cases hlt : factorialRungMul N k < N * (N + 1)
    · have hs := factorial_rung_step_bounds hN hb.1 hlt
      exact ⟨le_of_lt hs.1, hs.2.2⟩
    · have heq : factorialRungMul N k = N * (N + 1) := le_antisymm hb.2 (Nat.le_of_not_lt hlt)
      have hfix : factorialRungStep N (N * (N + 1)) = N * (N + 1) := by
        unfold factorialRungStep; exact min_eq_left (by lia)
      rw [heq, hfix]; exact ⟨le_refl _, by lia⟩
  have hmul_grow : ∀ k : ℕ, min (N * (N + 1)) (N + k) ≤ factorialRungMul N k := by
    intro k
    induction k with
    | zero => simp [factorialRungMul]
    | succ r ih =>
      change min (N * (N + 1)) (N + (r + 1)) ≤ factorialRungStep N (factorialRungMul N r)
      by_cases hlt : factorialRungMul N r < N * (N + 1)
      · have hinc := (factorial_rung_step_bounds hN (hmul_bounds r).1 hlt).1
        have hle_top : factorialRungMul N r < N * (N + 1) := hlt
        have hnr : N + r ≤ factorialRungMul N r := by
          rcases min_cases (N * (N + 1)) (N + r) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · rw [hmin] at ih; lia
          · rwa [hmin] at ih
        exact le_trans (min_le_right _ _) (by lia)
      · have heq : factorialRungMul N r = N * (N + 1) :=
          le_antisymm (hmul_bounds r).2 (Nat.le_of_not_lt hlt)
        have hfix : factorialRungStep N (N * (N + 1)) = N * (N + 1) := by
          unfold factorialRungStep; exact min_eq_left (by lia)
        rw [heq, hfix]; exact min_le_left _ _
  have htop : factorialRungMul N (N * N) = N * (N + 1) := by
    have hge := hmul_grow (N * N)
    have hmin_eq : min (N * (N + 1)) (N + N * N) = N * (N + 1) := by
      have : N + N * N = N * (N + 1) := by ring
      rw [this, min_self]
    rw [hmin_eq] at hge
    exact le_antisymm (hmul_bounds (N * N)).2 hge
  have hH0 : H 0 = Nat.factorial N := hNfac
  have hHtop : H (N * N) = Nat.factorial (N + 1) := by
    dsimp only [H]; rw [htop]; exact hN1fac
  have h2δ : 2 ∣ δ := two_dvd_factorial_of_two_le (by lia)
  have hHstep : ∀ k : ℕ, 2 ∣ H k ∧ H k ≤ H (k + 1) ∧ 2 * H (k + 1) ≤ 3 * H k := fun k => by
    have hs := hmul_step k
    refine ⟨dvd_mul_of_dvd_right h2δ _, Nat.mul_le_mul_right δ hs.1, ?_⟩
    dsimp only [H]
    calc 2 * (factorialRungMul N (k + 1) * δ) = (2 * factorialRungMul N (k + 1)) * δ := by ring
      _ ≤ (3 * factorialRungMul N k) * δ := Nat.mul_le_mul_right δ hs.2
      _ = 3 * (factorialRungMul N k * δ) := by ring
  have hcover : ∀ E : ℕ, Nat.factorial N < E → E ≤ Nat.factorial (N + 1) →
      ∃ k < N * N, H k < E ∧ E ≤ H (k + 1) ∧ 2 * H (k + 1) ≤ 3 * H k := by
    intro E hE_lo hE_hi
    have hex : ∀ n : ℕ, H 0 < E → E ≤ H n → ∃ k < n, H k < E ∧ E ≤ H (k + 1) := by
      intro n
      induction n with
      | zero => intro h1 h2; lia
      | succ r ih =>
        intro h0 hr1
        by_cases hEr : E ≤ H r
        · obtain ⟨k, hkr, hk1, hk2⟩ := ih h0 hEr
          exact ⟨k, Nat.lt_succ_of_lt hkr, hk1, hk2⟩
        · exact ⟨r, Nat.lt_succ_self r, Nat.lt_of_not_ge hEr, hr1⟩
    obtain ⟨k, hk_lt, hk1, hk2⟩ := hex (N * N) (hH0.symm ▸ hE_lo) (hHtop.symm ▸ hE_hi)
    exact ⟨k, hk_lt, hk1, hk2, (hHstep k).2.2⟩
  exact ⟨⟨hH0, hHtop⟩, hHstep, hcover, factorial_succ_lt_sq (by lia)⟩

-- ============================================================================
-- Section 5: Legendre `H1` Ambient Dense/Sparse Edge Split (`B4-T2` / `B5-T3`)
-- ============================================================================

/-- **Legendre `H1` Ambient Dense/Sparse Pair-Edge Split & Dense-Only Prime Floor:**
    Wires directly into `WideBandGuardedBipartiteGapCap.wide_band_guarded_fourthRoot_bipartite_exact_identity`
    and splits the bipartite crossing credit into ambient dense pairs (`p * q ≤ W_amb`) plus
    ambient sparse pairs (`W_amb < p * q`):
    1. Exact zero-slack identity: `|T| - S_{AB} + P_dense + P_sparse = |T ∩ ℙ|`;
    2. Unconditional prospective ambient dense-only floor: `|T| - S_{AB} + P_dense ≤ |T ∩ ℙ|`. -/
theorem wide_band_guarded_dense_sparse_edge_split {T : Finset ℕ} {z c B_max W_amb : ℕ}
    (hc1 : 1 ≤ c) (hz_le : z ≤ c) (hc_le_sq : c ≤ Nat.sqrt B_max)
    (hB_cube : B_max < (c + 1) ^ 3) (hz4 : B_max < (z + 1) ^ 4)
    (hT : ∀ n ∈ T, 2 ≤ n ∧ (c - 1) * c ^ 2 + 1 ≤ n ∧ n ≤ B_max ∧ isGuardedRough z n) :
    let A := primeBand z c
    let B := primeBand c (Nat.sqrt B_max)
    let S_AB : ℤ := ∑ p ∈ A ∪ B, ((guardedOwnerFiber T p).card : ℤ)
    let P_dense : ℤ := ∑ p ∈ A, ∑ q ∈ B.filter (fun q => p * q ≤ W_amb), ((guardedPairFiber T p q).card : ℤ)
    let P_sparse : ℤ := ∑ p ∈ A, ∑ q ∈ B.filter (fun q => ¬ p * q ≤ W_amb), ((guardedPairFiber T p q).card : ℤ)
    ((T.card : ℤ) - S_AB + P_dense + P_sparse = ((T.filter Nat.Prime).card : ℤ)) ∧
    ((T.card : ℤ) - S_AB + P_dense ≤ ((T.filter Nat.Prime).card : ℤ)) := by
  intro A B S_AB P_dense P_sparse
  have hexact : (T.card : ℤ) - S_AB +
      (∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T p q).card : ℤ)) =
      ((T.filter Nat.Prime).card : ℤ) :=
    wide_band_guarded_fourthRoot_bipartite_exact_identity hc1 hz_le hc_le_sq hB_cube hz4 hT
  have hsplit : (∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T p q).card : ℤ)) = P_dense + P_sparse := by
    dsimp only [P_dense, P_sparse]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact (Finset.sum_filter_add_sum_filter_not B (fun q => p * q ≤ W_amb)
      (fun q => ((guardedPairFiber T p q).card : ℤ))).symm
  have hsparse_nn : 0 ≤ P_sparse :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  rw [hsplit] at hexact
  exact ⟨by linarith, by linarith⟩

#print axioms mem_activeSquareDivisors_iff
#print axioms gpf_peel_active_square_support_exact
#print axioms composite_gpf_active_support_eq
#print axioms cubic_rough_active_support_singleton_and_cofactor_prime
#print axioms cubic_R2_exact_zero_overlap_and_witness_eq_sub
#print axioms cubic_R2_goldbach_of_eta_margin
#print axioms cubic_R2_goldbach_of_abel_upper_envelope
#print axioms multiplicity_defect_exact_Z
#print axioms half_credit_step_iff_singleton_le_excess
#print axioms rational_bin_saturation_identity
#print axioms single_hit_qbin_extinction_guard
#print axioms factorial_rung_step_bounds
#print axioms factorial_rung_cover_fixed_anchor
#print axioms wide_band_guarded_dense_sparse_edge_split

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CubicStrikeGPFPeelAndRungCover
