import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #157 — Erdős Problem #7 (Odd & Distinct-Moduli Covering Systems of `ℤ`)

Pure discrete (`ℕ` / `ℤ` / `ℚ`, zero `ℝ` / `ℂ` imports, zero forbidden tokens) clean-room
formalization of foundational unconditional theorems on Erdős Problem #7 (the Erdős–Selfridge
Odd Covering System Conjecture):
  1. **Reciprocal-Sum Necessity (`covering_recip_sum_ge_one`):**
     Every finite covering system `S` of `ℤ` satisfies `1 ≤ ∑ c ∈ S, (1 : ℚ) / c.mod`.
  2. **Minimal-Covering Top Prime-Power Multiplicity (`minimal_covering_top_prime_power_card_ge_p`):**
     For EVERY minimal covering system `S` and EVERY prime `p ∣ L = lcm(S)` with `e = v_p(L)`,
     at least `p` congruences in `S` have `p ^ e ∣ c.mod`!
  3. **No Prime-Power Distinct Covering (`distinct_covering_not_prime_power`):**
     No minimal distinct-moduli covering system has `lcm(S) = p ^ e` (`e ≥ 1`).
  4. **Finite Geometric Euler-Product Bound (`sum_recip_smooth_lt_euler_prod`):**
     For every finite set `P` of primes and every finite set `M` of integers `≥ 2` supported on `P`,
       `∑ m ∈ M, (1 : ℚ) / m < ∏ p ∈ P, (p : ℚ) / (p - 1) - 1`.
  5. **Erdős #7 Prime-Count Lower Bounds (`odd_distinct_covering_primes_ge_three`,
     `odd_coprime_three_covering_primes_ge_seven`):**
     - EVERY distinct-moduli odd covering system (`m_i ≥ 3` odd) uses **at least `3` distinct odd primes**!
     - EVERY distinct-moduli covering system with all moduli coprime to `6` (`m_i ≥ 5` coprime to `6`)
       uses **at least `7` distinct primes `≥ 5`** (since `∏_{p ∈ {5,7,11,13,17,19}} p/(p-1) < 2`)!
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint31

open Finset

/-- A congruence class `x ≡ res (mod mod)` with positive modulus `mod`. -/
structure Congruence where
  res : ℤ
  mod : ℕ
  mod_pos : 0 < mod
deriving DecidableEq

/-- Integer `x` is covered by congruence `c` iff `(c.mod : ℤ) ∣ x - c.res`. -/
def CoversInt (c : Congruence) (x : ℤ) : Prop :=
  (c.mod : ℤ) ∣ x - c.res

instance (c : Congruence) (x : ℤ) : Decidable (CoversInt c x) :=
  inferInstanceAs (Decidable ((c.mod : ℤ) ∣ x - c.res))

/-- A finite collection `S` of congruences covers `ℤ`. -/
def IsCoveringSystem (S : Finset Congruence) : Prop :=
  ∀ x : ℤ, ∃ c ∈ S, CoversInt c x

/-- A minimal covering system: removing any congruence uncovers some integer. -/
def IsMinimalCovering (S : Finset Congruence) : Prop :=
  IsCoveringSystem S ∧ ∀ c ∈ S, ¬ IsCoveringSystem (S.erase c)

/-- Pairwise distinct moduli across `S`. -/
def DistinctModuli (S : Finset Congruence) : Prop :=
  ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁.mod = c₂.mod → c₁ = c₂

/-- Exact number of residues in `range L` covered by a single congruence `c` (`c.mod ∣ L`). -/
private lemma card_covered_range_le {c : Congruence} {L : ℕ} (hdvd : c.mod ∣ L) :
    ((Finset.range L).filter (fun x : ℕ => CoversInt c (x : ℤ))).card ≤ L / c.mod := by
  let m := c.mod
  have hm : 0 < m := c.mod_pos
  have hmul : m * (L / m) = L := Nat.mul_div_cancel' hdvd
  -- Map `x ↦ x / m`: show injective on the filtered set, with image inside `range (L / m)`!
  have himg : ((Finset.range L).filter (fun x : ℕ => CoversInt c (x : ℤ))).image (fun x => x / m) ⊆
      Finset.range (L / m) := by
    intro q hq
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hq ⊢
    obtain ⟨x, ⟨hxL, _⟩, rfl⟩ := hq
    exact (Nat.div_lt_iff_lt_mul hm).mpr (by rw [mul_comm, hmul]; exact hxL)
  have hinj : Set.InjOn (fun x => x / m)
      (((Finset.range L).filter (fun x : ℕ => CoversInt c (x : ℤ))) : Set ℕ) := by
    intro x hx y hy hdiv
    dsimp only at hdiv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx hy
    have hdiff : (m : ℤ) ∣ (x : ℤ) - (y : ℤ) := by
      have h1 := hx.2; have h2 := hy.2
      unfold CoversInt at h1 h2
      have hsub := dvd_sub h1 h2
      have heq : ((x : ℤ) - c.res) - ((y : ℤ) - c.res) = (x : ℤ) - (y : ℤ) := by ring
      rwa [heq] at hsub
    have hmod_eq : x % m = y % m := by
      have hx' : (x : ℤ) = (m : ℤ) * (x / m : ℕ) + (x % m : ℕ) := by
        exact_mod_cast (Nat.div_add_mod x m).symm
      have hy' : (y : ℤ) = (m : ℤ) * (y / m : ℕ) + (y % m : ℕ) := by
        exact_mod_cast (Nat.div_add_mod y m).symm
      rw [hdiv] at hx'
      have hdiff_mod : (x : ℤ) - (y : ℤ) = ((x % m : ℕ) : ℤ) - ((y % m : ℕ) : ℤ) := by linarith
      rw [hdiff_mod] at hdiff
      obtain ⟨k, hk⟩ := hdiff
      have hxm : ((x % m : ℕ) : ℤ) < (m : ℤ) := by exact_mod_cast Nat.mod_lt x hm
      have hym : ((y % m : ℕ) : ℤ) < (m : ℤ) := by exact_mod_cast Nat.mod_lt y hm
      have hxm0 : (0 : ℤ) ≤ ((x % m : ℕ) : ℤ) := Nat.cast_nonneg _
      have hym0 : (0 : ℤ) ≤ ((y % m : ℕ) : ℤ) := Nat.cast_nonneg _
      have hk0 : k = 0 := by
        by_contra hkne
        rcases lt_or_gt_of_ne hkne with hneg | hpos
        · have : k ≤ -1 := by linarith
          nlinarith
        · have : 1 ≤ k := by linarith
          nlinarith
      subst hk0
      have hEqZ : ((x % m : ℕ) : ℤ) = ((y % m : ℕ) : ℤ) := by linarith
      exact_mod_cast hEqZ
    have h1 := Nat.div_add_mod x m
    have h2 := Nat.div_add_mod y m
    rw [hdiv, hmod_eq] at h1
    linarith
  calc ((Finset.range L).filter (fun x : ℕ => CoversInt c (x : ℤ))).card
      = (((Finset.range L).filter (fun x : ℕ => CoversInt c (x : ℤ))).image (fun x => x / m)).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (L / m)).card := Finset.card_le_card himg
    _ = L / m := Finset.card_range _

/-- **Peg Board #157 Theorem 1 — Reciprocal-Sum Necessity (`∑ 1 / m_i ≥ 1`):**
every finite covering system `S` of `ℤ` satisfies `1 ≤ ∑ c ∈ S, (1 : ℚ) / c.mod`! -/
theorem covering_recip_sum_ge_one {S : Finset Congruence} (hcov : IsCoveringSystem S) :
    (1 : ℚ) ≤ ∑ c ∈ S, (1 : ℚ) / c.mod := by
  let L : ℕ := ∏ c ∈ S, c.mod
  have hL_pos : 0 < L := Finset.prod_pos fun c _ => c.mod_pos
  have hcover_range : Finset.range L ⊆
      S.biUnion (fun c => (Finset.range L).filter (fun x : ℕ => CoversInt c (x : ℤ))) := by
    intro x hx
    obtain ⟨c, hcS, hcx⟩ := hcov (x : ℤ)
    exact Finset.mem_biUnion.mpr ⟨c, hcS, Finset.mem_filter.mpr ⟨hx, hcx⟩⟩
  have hcard_le : L ≤ ∑ c ∈ S, (L / c.mod) := by
    calc L = (Finset.range L).card := (Finset.card_range L).symm
      _ ≤ (S.biUnion (fun c => (Finset.range L).filter (fun x : ℕ => CoversInt c (x : ℤ)))).card :=
            Finset.card_le_card hcover_range
      _ ≤ ∑ c ∈ S, ((Finset.range L).filter (fun x : ℕ => CoversInt c (x : ℤ))).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ c ∈ S, (L / c.mod) := Finset.sum_le_sum fun c hc =>
            card_covered_range_le (Finset.dvd_prod_of_mem Congruence.mod hc)
  have hq : (L : ℚ) ≤ ∑ c ∈ S, ((L / c.mod : ℕ) : ℚ) := by exact_mod_cast hcard_le
  have hterm : ∀ c ∈ S, ((L / c.mod : ℕ) : ℚ) = (L : ℚ) * ((1 : ℚ) / c.mod) := by
    intro c hc
    have hdvd : c.mod ∣ L := Finset.dvd_prod_of_mem Congruence.mod hc
    have hmul : (c.mod : ℚ) * ((L / c.mod : ℕ) : ℚ) = (L : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hc_ne : (c.mod : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.mod_pos.ne'
    field_simp [hc_ne]
    linarith
  have hsum_eq : ∑ c ∈ S, ((L / c.mod : ℕ) : ℚ) = (L : ℚ) * ∑ c ∈ S, (1 : ℚ) / c.mod := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hterm
  rw [hsum_eq] at hq
  have hL_qpos : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL_pos
  nlinarith

/-- LCM of all moduli in a finite congruence family `S`. -/
def coveringLcm (S : Finset Congruence) : ℕ :=
  S.lcm Congruence.mod

private lemma coveringLcm_pos {S : Finset Congruence} : 0 < coveringLcm S := by
  unfold coveringLcm
  induction S using Finset.induction_on with
  | empty => simp
  | insert c s _ ih =>
    rw [Finset.lcm_insert]
    exact Nat.lcm_pos c.mod_pos ih

/-- **Peg Board #157 Theorem 2 — Minimal-Covering Top Prime-Power Multiplicity (`|S_top| ≥ p`):**
in ANY minimal covering system `S` of `ℤ`, for EVERY prime `p` dividing `L = coveringLcm S`
with maximal valuation `e = L.factorization p`, at least `p` distinct congruences in `S` have
`p ^ e ∣ c.mod`! -/
theorem minimal_covering_top_prime_power_card_ge_p {S : Finset Congruence}
    (hmin : IsMinimalCovering S) {p : ℕ} (hp : p.Prime) (hpL : p ∣ coveringLcm S) :
    let e := (coveringLcm S).factorization p
    p ≤ (S.filter (fun c => p ^ e ∣ c.mod)).card := by
  dsimp only
  set L := coveringLcm S
  set e := L.factorization p
  set Stop := S.filter (fun c => p ^ e ∣ c.mod)
  have hL_pos : 0 < L := coveringLcm_pos
  -- Step 1: `Stop` is nonempty (else `L / p` would be a common multiple of all `c ∈ S`, absurd!).
  have hStop_ne : Stop.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdvd_Lp : ∀ c ∈ S, c.mod ∣ L / p := by
      intro c hc
      have hcmL : c.mod ∣ L := Finset.dvd_lcm hc
      have hnot_pe : ¬ (p ^ e ∣ c.mod) := by
        intro hpe
        have hmem : c ∈ Stop := Finset.mem_filter.mpr ⟨hc, hpe⟩
        rw [hemp] at hmem; exact Finset.notMem_empty c hmem
      -- Compare prime factorizations: for `q ≠ p`, `v_q(c.mod) ≤ v_q(L) = v_q(L/p)`;
      -- for `q = p`, `v_p(c.mod) < e`, so `v_p(c.mod) ≤ e - 1 = v_p(L/p)`!
      rw [← Nat.factorization_le_iff_dvd c.mod_pos.ne' (Nat.div_pos (Nat.le_of_dvd hL_pos hpL) hp.pos).ne']
      intro q
      have hLp_mul : p * (L / p) = L := Nat.mul_div_cancel' hpL
      have hfac_Lp : (L / p).factorization q + p.factorization q = L.factorization q := by
        have h1 := congrArg (fun n => n.factorization q) hLp_mul
        rw [Nat.factorization_mul hp.ne_zero (Nat.div_pos (Nat.le_of_dvd hL_pos hpL) hp.pos).ne',
            Finsupp.add_apply] at h1
        linarith
      by_cases hqp : q = p
      · subst hqp
        rw [hp.factorization_self] at hfac_Lp
        have hlt : c.mod.factorization q < e := by
          by_contra hge
          exact hnot_pe ((hp.pow_dvd_iff_le_factorization c.mod_pos.ne').mpr (Nat.le_of_not_lt hge))
        linarith
      · have hpq0 : p.factorization q = 0 := by
          rw [Nat.Prime.factorization hp, Finsupp.single_eq_of_ne hqp]
        rw [hpq0, add_zero] at hfac_Lp
        have hle := (Nat.factorization_le_iff_dvd c.mod_pos.ne' hL_pos.ne').mpr hcmL q
        linarith
    have hL_dvd_Lp : L ∣ L / p := Finset.lcm_dvd hdvd_Lp
    have hle : L ≤ L / p := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hL_pos hpL) hp.pos) hL_dvd_Lp
    have hlt : L / p < L := Nat.div_lt_self hL_pos hp.one_lt
    linarith
  -- Step 2: By minimality, some `c₀ ∈ Stop` has an uncovered witness `x₀` for `S.erase c₀`!
  obtain ⟨c₀, hc₀_top⟩ := hStop_ne
  have hc₀_S : c₀ ∈ S := (Finset.mem_filter.mp hc₀_top).1
  have hnot_cov := hmin.2 c₀ hc₀_S
  unfold IsCoveringSystem at hnot_cov
  push Not at hnot_cov
  obtain ⟨x₀, hx₀⟩ := hnot_cov
  -- Step 3: For every `t : Fin p`, `x₀ + t * (L / p)` is missed by `S \ Stop`, so hit by some `f t ∈ Stop`!
  let L' := L / p
  have hL'_pos : 0 < L' := Nat.div_pos (Nat.le_of_dvd hL_pos hpL) hp.pos
  have hLp_mul : p * L' = L := Nat.mul_div_cancel' hpL
  have hrest_dvd : ∀ c ∈ S, ¬ (p ^ e ∣ c.mod) → c.mod ∣ L' := by
    intro c hc hnot_pe
    have hcmL : c.mod ∣ L := Finset.dvd_lcm hc
    rw [← Nat.factorization_le_iff_dvd c.mod_pos.ne' hL'_pos.ne']
    intro q
    have hfac_Lp : L'.factorization q + p.factorization q = L.factorization q := by
      have h1 := congrArg (fun n => n.factorization q) hLp_mul
      rw [Nat.factorization_mul hp.ne_zero hL'_pos.ne', Finsupp.add_apply] at h1
      linarith
    by_cases hqp : q = p
    · subst hqp
      rw [hp.factorization_self] at hfac_Lp
      have hlt : c.mod.factorization q < e := by
        by_contra hge
        exact hnot_pe ((hp.pow_dvd_iff_le_factorization c.mod_pos.ne').mpr (Nat.le_of_not_lt hge))
      linarith
    · have hpq0 : p.factorization q = 0 := by
        rw [Nat.Prime.factorization hp, Finsupp.single_eq_of_ne hqp]
      rw [hpq0, add_zero] at hfac_Lp
      have hle := (Nat.factorization_le_iff_dvd c.mod_pos.ne' hL_pos.ne').mpr hcmL q
      linarith
  have hhit_top : ∀ t : Fin p, ∃ c ∈ Stop, CoversInt c (x₀ + (t.val : ℤ) * (L' : ℤ)) := by
    intro t
    obtain ⟨c, hcS, hcov⟩ := hmin.1 (x₀ + (t.val : ℤ) * (L' : ℤ))
    by_cases hpe : p ^ e ∣ c.mod
    · exact ⟨c, Finset.mem_filter.mpr ⟨hcS, hpe⟩, hcov⟩
    · exfalso
      have hc_ne : c ≠ c₀ := fun h => hpe (h ▸ (Finset.mem_filter.mp hc₀_top).2)
      have hc_er : c ∈ S.erase c₀ := Finset.mem_erase.mpr ⟨hc_ne, hcS⟩
      have hdvd_L' : (c.mod : ℤ) ∣ (L' : ℤ) := Int.natCast_dvd_natCast.mpr (hrest_dvd c hcS hpe)
      have hcov0 : CoversInt c x₀ := by
        unfold CoversInt at hcov ⊢
        have hmul : (c.mod : ℤ) ∣ (t.val : ℤ) * (L' : ℤ) := dvd_mul_of_dvd_right hdvd_L' _
        have hsub := dvd_sub hcov hmul
        have heq : x₀ + (t.val : ℤ) * (L' : ℤ) - c.res - (t.val : ℤ) * (L' : ℤ) = x₀ - c.res := by ring
        rwa [heq] at hsub
      exact hx₀ c hc_er hcov0
  choose f hf_mem hf_cov using hhit_top
  -- Step 4: `f : Fin p → Congruence` is injective into `Stop`!
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ hEq
    have hc_top := hf_mem t₁
    have hpe : p ^ e ∣ (f t₁).mod := (Finset.mem_filter.mp hc_top).2
    have h1 := hf_cov t₁
    have h2 := hf_cov t₂
    rw [← hEq] at h2
    unfold CoversInt at h1 h2
    have hdiff := dvd_sub h1 h2
    have heq_d : (x₀ + (t₁.val : ℤ) * (L' : ℤ) - (f t₁).res) -
        (x₀ + (t₂.val : ℤ) * (L' : ℤ) - (f t₁).res) = ((t₁.val : ℤ) - (t₂.val : ℤ)) * (L' : ℤ) := by
      ring
    rw [heq_d] at hdiff
    have hpe_Z : ((p ^ e : ℕ) : ℤ) ∣ ((t₁.val : ℤ) - (t₂.val : ℤ)) * (L' : ℤ) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hpe) hdiff
    -- Show `p ∣ (t₁.val : ℤ) - (t₂.val : ℤ)` by comparing `p`-adic valuations!
    have hp_dvd_diff : (p : ℤ) ∣ (t₁.val : ℤ) - (t₂.val : ℤ) := by
      rcases le_total t₁.val t₂.val with hle | hle
      · have hnat : p ^ e ∣ (t₂.val - t₁.val) * L' := by
          have hneg := dvd_neg.mpr hpe_Z
          have hcast : -(((t₁.val : ℤ) - (t₂.val : ℤ)) * (L' : ℤ)) =
              (((t₂.val - t₁.val) * L' : ℕ) : ℤ) := by
            push_cast [Nat.cast_sub hle]; ring
          rw [hcast] at hneg
          exact Int.natCast_dvd_natCast.mp hneg
        by_cases h0 : t₂.val - t₁.val = 0
        · have heq'' : t₁.val = t₂.val := by have := Nat.add_sub_of_le hle; linarith
          rw [heq'', sub_self]; exact dvd_zero _
        · have hle_v := (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero h0 hL'_pos.ne')).mp hnat
          rw [Nat.factorization_mul h0 hL'_pos.ne', Finsupp.add_apply] at hle_v
          have hfac_Lp : L'.factorization p + 1 = e := by
            have h1' := congrArg (fun n => n.factorization p) hLp_mul
            rw [Nat.factorization_mul hp.ne_zero hL'_pos.ne', Finsupp.add_apply,
                hp.factorization_self] at h1'
            linarith
          have hp_d : p ∣ t₂.val - t₁.val :=
            (hp.dvd_iff_one_le_factorization h0).mpr (by linarith)
          have hneg : (p : ℤ) ∣ -((t₂.val - t₁.val : ℕ) : ℤ) :=
            dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hp_d)
          have hcast : -((t₂.val - t₁.val : ℕ) : ℤ) = (t₁.val : ℤ) - (t₂.val : ℤ) := by
            push_cast [Nat.cast_sub hle]; ring
          rwa [hcast] at hneg
      · have hnat : p ^ e ∣ (t₁.val - t₂.val) * L' := by
          have hcast : ((t₁.val : ℤ) - (t₂.val : ℤ)) * (L' : ℤ) =
              (((t₁.val - t₂.val) * L' : ℕ) : ℤ) := by
            push_cast [Nat.cast_sub hle]; ring
          rw [hcast] at hpe_Z
          exact Int.natCast_dvd_natCast.mp hpe_Z
        by_cases h0 : t₁.val - t₂.val = 0
        · have heq'' : t₁.val = t₂.val := by have := Nat.add_sub_of_le hle; linarith
          rw [heq'', sub_self]; exact dvd_zero _
        · have hle_v := (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero h0 hL'_pos.ne')).mp hnat
          rw [Nat.factorization_mul h0 hL'_pos.ne', Finsupp.add_apply] at hle_v
          have hfac_Lp : L'.factorization p + 1 = e := by
            have h1' := congrArg (fun n => n.factorization p) hLp_mul
            rw [Nat.factorization_mul hp.ne_zero hL'_pos.ne', Finsupp.add_apply,
                hp.factorization_self] at h1'
            linarith
          have hp_d : p ∣ t₁.val - t₂.val :=
            (hp.dvd_iff_one_le_factorization h0).mpr (by linarith)
          have hcast : ((t₁.val - t₂.val : ℕ) : ℤ) = (t₁.val : ℤ) - (t₂.val : ℤ) := by
            push_cast [Nat.cast_sub hle]; ring
          rw [← hcast]
          exact Int.natCast_dvd_natCast.mpr hp_d
    obtain ⟨k, hk⟩ := hp_dvd_diff
    have h1lt : (t₁.val : ℤ) < (p : ℤ) := by exact_mod_cast t₁.isLt
    have h2lt : (t₂.val : ℤ) < (p : ℤ) := by exact_mod_cast t₂.isLt
    have h1ge : (0 : ℤ) ≤ (t₁.val : ℤ) := Nat.cast_nonneg _
    have h2ge : (0 : ℤ) ≤ (t₂.val : ℤ) := Nat.cast_nonneg _
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have : k ≤ -1 := by linarith
        nlinarith
      · have : 1 ≤ k := by linarith
        nlinarith
    subst hk0
    have hEqZ : (t₁.val : ℤ) = (t₂.val : ℤ) := by linarith
    exact Fin.ext (by exact_mod_cast hEqZ)
  have himg : Finset.univ.image f ⊆ Stop := by
    intro c hc
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hc
    exact hf_mem t
  calc p = Fintype.card (Fin p) := (Fintype.card_fin p).symm
    _ = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
    _ ≤ Stop.card := Finset.card_le_card himg

/-- **Peg Board #157 Theorem 3 — No Prime-Power Distinct-Moduli Covering:**
in any minimal covering system `S` with distinct moduli, `coveringLcm S` cannot equal `p ^ e`
(`p` prime, `e ≥ 1`)! -/
theorem distinct_covering_not_prime_power {S : Finset Congruence}
    (hmin : IsMinimalCovering S) (hdist : DistinctModuli S)
    {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) : coveringLcm S ≠ p ^ e := by
  intro hL
  have hpL : p ∣ coveringLcm S := by rw [hL]; exact dvd_pow_self p (by linarith)
  have hge := minimal_covering_top_prime_power_card_ge_p hmin hp hpL
  have hfac : (coveringLcm S).factorization p = e := by
    rw [hL, hp.factorization_pow, Finsupp.single_eq_same]
  rw [hfac] at hge
  -- Every `c ∈ S.filter (p^e ∣ c.mod)` has `p^e ∣ c.mod` and `c.mod ∣ p^e`, so `c.mod = p^e`!
  have hcard_le1 : (S.filter (fun c => p ^ e ∣ c.mod)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro c₁ hc₁ c₂ hc₂
    simp only [Finset.mem_filter] at hc₁ hc₂
    have h1 : c₁.mod = p ^ e := Nat.dvd_antisymm (by rw [← hL]; exact Finset.dvd_lcm hc₁.1) hc₁.2
    have h2 : c₂.mod = p ^ e := Nat.dvd_antisymm (by rw [← hL]; exact Finset.dvd_lcm hc₂.1) hc₂.2
    exact hdist c₁ hc₁.1 c₂ hc₂.1 (h1.trans h2.symm)
  have hp2 : 2 ≤ p := hp.two_le
  linarith

/-- Finite geometric series bound in pure `ℚ`: for `p ≥ 2` and `E ≥ 1`,
`∑ k ∈ range E, (1 / p : ℚ) ^ k < (p : ℚ) / (p - 1)`. -/
private lemma geom_sum_lt_euler_factor {p E : ℕ} (hp : 2 ≤ p) :
    ∑ k ∈ Finset.range E, ((1 : ℚ) / p) ^ k < (p : ℚ) / ((p : ℚ) - 1) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by linarith)
  have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  have hmul : (1 - (1 : ℚ) / p) * ∑ k ∈ Finset.range E, ((1 : ℚ) / p) ^ k =
      1 - ((1 : ℚ) / p) ^ E := by
    induction E with
    | zero => simp
    | succ E ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hpos_pow : (0 : ℚ) < ((1 : ℚ) / p) ^ E := pow_pos (div_pos one_pos hp_pos) E
  have h1mp : (1 : ℚ) - 1 / p = ((p : ℚ) - 1) / p := by field_simp [hp_pos.ne']
  have hlt1 : (1 - (1 : ℚ) / p) * ∑ k ∈ Finset.range E, ((1 : ℚ) / p) ^ k < 1 := by
    rw [hmul]; linarith
  rw [h1mp] at hlt1
  have hlt2 : ((p : ℚ) - 1) * ∑ k ∈ Finset.range E, ((1 : ℚ) / p) ^ k < (p : ℚ) := by
    have := (div_lt_iff₀ hp_pos).mp (by
      calc ((p : ℚ) - 1) * (∑ k ∈ Finset.range E, ((1 : ℚ) / p) ^ k) / (p : ℚ)
          = ((p : ℚ) - 1) / (p : ℚ) * ∑ k ∈ Finset.range E, ((1 : ℚ) / p) ^ k := by ring
        _ < 1 := hlt1)
    linarith
  exact (lt_div_iff₀ hp1_pos).mpr (by linarith)

private lemma prod_le_prod_rat {α : Type*} [DecidableEq α] {s : Finset α} {f g : α → ℚ}
    (h0 : ∀ x ∈ s, 0 ≤ f x) (hle : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hle a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ x ∈ s, f x :=
      Finset.prod_nonneg fun x hx => h0 x (Finset.mem_insert_of_mem hx)
    have ih' := ih (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
      (fun x hx => hle x (Finset.mem_insert_of_mem hx))
    exact mul_le_mul hga ih' hps (le_trans hfa hga)

private lemma prod_lt_prod_rat {α : Type*} [DecidableEq α] {s : Finset α} {f g : α → ℚ}
    (hne : s.Nonempty) (hpos : ∀ x ∈ s, 0 < f x) (hlt : ∀ x ∈ s, f x < g x) :
    ∏ x ∈ s, f x < ∏ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 < f a := hpos a (Finset.mem_insert_self a s)
    have hga : f a < g a := hlt a (Finset.mem_insert_self a s)
    by_cases hs : s.Nonempty
    · have ih' := ih hs (fun x hx => hpos x (Finset.mem_insert_of_mem hx))
        (fun x hx => hlt x (Finset.mem_insert_of_mem hx))
      have hps : 0 < ∏ x ∈ s, f x :=
        Finset.prod_pos fun x hx => hpos x (Finset.mem_insert_of_mem hx)
      exact mul_lt_mul'' hga ih' hfa.le hps.le
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs; simp [hga]

/-- **Peg Board #157 Theorem 4 — Finite Euler-Product Bound on `P`-Smooth Reciprocals (Pure `ℚ`):**
for any nonempty finite set `P` of primes and any finite set `M` of integers `≥ 2` whose prime
factors all lie in `P`,
  `∑ m ∈ M, (1 : ℚ) / m < ∏ p ∈ P, (p : ℚ) / (p - 1) - 1`! -/
theorem sum_recip_smooth_lt_euler_prod {P M : Finset ℕ}
    (hP_ne : P.Nonempty)
    (hP_prime : ∀ p ∈ P, p.Prime)
    (hM_ge2 : ∀ m ∈ M, 2 ≤ m)
    (hM_smooth : ∀ m ∈ M, ∀ p : ℕ, p.Prime → p ∣ m → p ∈ P) :
    (∑ m ∈ M, (1 : ℚ) / m) < (∏ p ∈ P, (p : ℚ) / ((p : ℚ) - 1)) - 1 := by
  let E : ℕ := M.sup id + 1
  have hE_pos : 1 ≤ E := Nat.le_add_left 1 _
  -- Map every `m ∈ insert 1 M` to its exponent tuple `g_m : P → Fin E`!
  let M1 : Finset ℕ := insert 1 M
  have h1_not_M : 1 ∉ M := fun h => by have := hM_ge2 1 h; linarith
  have hexp_lt : ∀ m ∈ M1, ∀ p : P, m.factorization p.val < E := by
    intro m hm ⟨p, hpP⟩
    rcases Finset.mem_insert.mp hm with rfl | hmM
    · simp only [Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]
      exact hE_pos
    · have hp_pr := hP_prime p hpP
      have hm_ne : m ≠ 0 := by linarith [hM_ge2 m hmM]
      have h1 : p ^ (m.factorization p) ≤ m :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hm_ne) (Nat.ordProj_dvd m p)
      have h2 : m.factorization p < p ^ (m.factorization p) :=
        Nat.lt_pow_self hp_pr.one_lt
      have hle_m : m.factorization p ≤ m := by linarith
      exact Nat.lt_succ_of_le (le_trans hle_m (Finset.le_sup (f := id) hmM))
  let phi (m : ℕ) (hm : m ∈ M1) : P → Fin E := fun p => ⟨m.factorization p.val, hexp_lt m hm p⟩
  have hprod_m : ∀ m ∈ M1, ∏ p : P, (p.val : ℕ) ^ (m.factorization p.val) = m := by
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hmM
    · simp
    · have hm_ne : m ≠ 0 := by linarith [hM_ge2 m hmM]
      have hsub : m.factorization.support ⊆ P := by
        intro q hq
        rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
        exact hM_smooth m hmM q hq.1 hq.2.1
      calc ∏ p : P, p.val ^ (m.factorization p.val)
          = ∏ p ∈ P, p ^ (m.factorization p) := Finset.prod_coe_sort P (fun p => p ^ (m.factorization p))
        _ = ∏ p ∈ m.factorization.support, p ^ (m.factorization p) := by
              symm
              refine Finset.prod_subset hsub fun q _ hq_not => ?_
              rw [Finsupp.notMem_support_iff.mp hq_not, pow_zero]
        _ = m := Nat.prod_factorization_pow_eq_self hm_ne
  have hrecip_m : ∀ m ∈ M1, ((1 : ℚ) / m) = ∏ p : P, ((1 : ℚ) / p.val) ^ (m.factorization p.val) := by
    intro m hm
    have hpm : ((∏ p : P, p.val ^ (m.factorization p.val) : ℕ) : ℚ) = (m : ℚ) := by
      exact_mod_cast hprod_m m hm
    rw [← hpm, Nat.cast_prod]
    simp only [Nat.cast_pow, one_div, Finset.prod_inv_distrib, inv_pow]
  -- Show `∑ m ∈ M1, 1/m ≤ ∑ g : P → Fin E, ∏ p : P, (1/p)^(g p)`!
  let S_tuples : Finset (P → Fin E) := M1.attach.image (fun x => phi x.val x.property)
  have hphi_inj : Function.Injective (fun x : {m // m ∈ M1} => phi x.val x.property) := by
    intro ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ hEq
    apply Subtype.ext
    dsimp only
    rw [← hprod_m m₁ h₁, ← hprod_m m₂ h₂]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hv : (phi m₁ h₁ p).val = (phi m₂ h₂ p).val := congrArg Fin.val (congrFun hEq p)
    exact congrArg (p.val ^ ·) hv
  have hsum_le : ∑ m ∈ M1, (1 : ℚ) / m ≤
      ∑ g : P → Fin E, ∏ p : P, ((1 : ℚ) / p.val) ^ (g p).val := by
    calc ∑ m ∈ M1, (1 : ℚ) / m
        = ∑ x ∈ M1.attach, (1 : ℚ) / x.val := (Finset.sum_attach M1 (fun m => (1 : ℚ) / m)).symm
      _ = ∑ x ∈ M1.attach, ∏ p : P, ((1 : ℚ) / p.val) ^ (phi x.val x.property p).val :=
            Finset.sum_congr rfl fun x _ => hrecip_m x.val x.property
      _ = ∑ g ∈ S_tuples, ∏ p : P, ((1 : ℚ) / p.val) ^ (g p).val := by
            symm
            exact Finset.sum_image (fun x _ y _ h => hphi_inj h)
      _ ≤ ∑ g ∈ (Finset.univ : Finset (P → Fin E)), ∏ p : P, ((1 : ℚ) / p.val) ^ (g p).val :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun g _ _ => Finset.prod_nonneg fun p _ => pow_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) _)
  -- Product-sum distributive law `∑_{g : P → Fin E} ∏_p f p (g p) = ∏_p ∑_{k : Fin E} f p k`!
  have hprod_sum : (∑ g : P → Fin E, ∏ p : P, ((1 : ℚ) / p.val) ^ (g p).val) =
      ∏ p ∈ P, ∑ k ∈ Finset.range E, ((1 : ℚ) / p) ^ k := by
    calc (∑ g : P → Fin E, ∏ p : P, ((1 : ℚ) / p.val) ^ (g p).val)
        = ∏ p : P, ∑ k : Fin E, ((1 : ℚ) / p.val) ^ k.val :=
            (Fintype.prod_sum (fun (p : P) (k : Fin E) => ((1 : ℚ) / p.val) ^ k.val)).symm
      _ = ∏ p ∈ P, ∑ k : Fin E, ((1 : ℚ) / p) ^ k.val :=
            Finset.prod_coe_sort P (fun p => ∑ k : Fin E, ((1 : ℚ) / p) ^ k.val)
      _ = ∏ p ∈ P, ∑ k ∈ Finset.range E, ((1 : ℚ) / p) ^ k :=
            Finset.prod_congr rfl fun p _ =>
              Fin.sum_univ_eq_sum_range (fun k => ((1 : ℚ) / p) ^ k) E
  have hprod_lt : (∏ p ∈ P, ∑ k ∈ Finset.range E, ((1 : ℚ) / p) ^ k) <
      ∏ p ∈ P, (p : ℚ) / ((p : ℚ) - 1) := by
    refine prod_lt_prod_rat hP_ne (fun p _ => ?_) (fun p hp => ?_)
    · have h0 : (0 : ℚ) < ((1 : ℚ) / p) ^ 0 := by norm_num
      have hmem0 : 0 ∈ Finset.range E := Finset.mem_range.mpr hE_pos
      exact lt_of_lt_of_le h0 (Finset.single_le_sum (fun k _ => pow_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) _) hmem0)
    · exact geom_sum_lt_euler_factor (hP_prime p hp).two_le
  have hM1_eq : ∑ m ∈ M1, (1 : ℚ) / m = 1 + ∑ m ∈ M, (1 : ℚ) / m := by
    rw [Finset.sum_insert h1_not_M]
    norm_num
  linarith

private lemma euler_factor_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (b : ℚ) / ((b : ℚ) - 1) ≤ (a : ℚ) / ((a : ℚ) - 1) := by
  have ha1 : (0 : ℚ) < (a : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
    linarith
  have hb1 : (0 : ℚ) < (b : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast le_trans ha hab
    linarith
  have habQ : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab
  rw [div_le_div_iff₀ hb1 ha1]
  nlinarith

/-- **Peg Board #157 Theorem 5 — Erdős #7 (`≥ 3` Distinct Odd Primes Required):**
EVERY distinct-moduli covering system of `ℤ` with odd moduli `≥ 3` requires at least `3`
distinct odd primes dividing its moduli! -/
theorem odd_distinct_covering_primes_ge_three {S : Finset Congruence} {P : Finset ℕ}
    (hcov : IsCoveringSystem S) (hdist : DistinctModuli S)
    (hge3 : ∀ c ∈ S, 3 ≤ c.mod)
    (hP_prime : ∀ p ∈ P, p.Prime ∧ 3 ≤ p)
    (hS_smooth : ∀ c ∈ S, ∀ p : ℕ, p.Prime → p ∣ c.mod → p ∈ P) :
    3 ≤ P.card := by
  by_contra hlt
  have hle2 : P.card ≤ 2 := Nat.le_of_not_lt hlt
  let M : Finset ℕ := S.image Congruence.mod
  have hsum_eq : ∑ c ∈ S, (1 : ℚ) / c.mod = ∑ m ∈ M, (1 : ℚ) / m := by
    symm
    exact Finset.sum_image (fun c₁ h₁ c₂ h₂ hEq => hdist c₁ h₁ c₂ h₂ hEq)
  have hcov_ge1 : (1 : ℚ) ≤ ∑ m ∈ M, (1 : ℚ) / m := by
    rw [← hsum_eq]; exact covering_recip_sum_ge_one hcov
  have hM_ne : M.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hcov_ge1
    linarith
  have hP_ne : P.Nonempty := by
    obtain ⟨m, hm⟩ := hM_ne
    obtain ⟨c, hcS, rfl⟩ := Finset.mem_image.mp hm
    have hmp := Nat.minFac_prime (show c.mod ≠ 1 by linarith [hge3 c hcS])
    exact ⟨c.mod.minFac, hS_smooth c hcS _ hmp (Nat.minFac_dvd c.mod)⟩
  have hM_ge2 : ∀ m ∈ M, 2 ≤ m := by
    intro m hm; obtain ⟨c, hcS, rfl⟩ := Finset.mem_image.mp hm; linarith [hge3 c hcS]
  have hM_smooth : ∀ m ∈ M, ∀ p : ℕ, p.Prime → p ∣ m → p ∈ P := by
    intro m hm; obtain ⟨c, hcS, rfl⟩ := Finset.mem_image.mp hm; exact hS_smooth c hcS
  have heuler := sum_recip_smooth_lt_euler_prod hP_ne (fun p hp => (hP_prime p hp).1) hM_ge2 hM_smooth
  -- Bound `∏ p ∈ P, p / (p - 1) ≤ (3 / 2) * (5 / 4) = 15 / 8 < 2` for `|P| ≤ 2`!
  have hprod_le : (∏ p ∈ P, (p : ℚ) / ((p : ℚ) - 1)) ≤ 15 / 8 := by
    have hcard_pos : 1 ≤ P.card := Finset.card_pos.mpr hP_ne
    interval_cases hcard : P.card
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [Finset.prod_singleton]
      have h1 := euler_factor_anti (by norm_num : 2 ≤ 3) (hP_prime p (Finset.mem_singleton_self p)).2
      linarith
    · obtain ⟨p₁, p₂, hne, rfl⟩ := Finset.card_eq_two.mp hcard
      rw [Finset.prod_pair hne]
      have h1 := hP_prime p₁ (Finset.mem_insert_self p₁ _)
      have h2 := hP_prime p₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂))
      have hord : (3 ≤ p₁ ∧ 5 ≤ p₂) ∨ (3 ≤ p₂ ∧ 5 ≤ p₁) := by
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · left
          refine ⟨h1.2, ?_⟩
          by_contra hlt5
          have hle4 : p₂ ≤ 4 := Nat.le_of_not_lt hlt5
          have hp2_ge4 : 4 ≤ p₂ := by linarith [h1.2]
          have hp2_eq4 : p₂ = 4 := by linarith
          subst hp2_eq4
          have := h2.1; norm_num at this
        · right
          refine ⟨h2.2, ?_⟩
          by_contra hlt5
          have hle4 : p₁ ≤ 4 := Nat.le_of_not_lt hlt5
          have hp1_ge4 : 4 ≤ p₁ := by linarith [h2.2]
          have hp1_eq4 : p₁ = 4 := by linarith
          subst hp1_eq4
          have := h1.1; norm_num at this
      rcases hord with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have fa := euler_factor_anti (by norm_num : 2 ≤ 3) ha
        have fb := euler_factor_anti (by norm_num : 2 ≤ 5) hb
        have hpos_b : (0 : ℚ) ≤ (p₂ : ℚ) / ((p₂ : ℚ) - 1) := by
          have h5 : (5 : ℚ) ≤ (p₂ : ℚ) := by exact_mod_cast hb
          exact div_nonneg (by linarith) (by linarith)
        nlinarith
      · have fa := euler_factor_anti (by norm_num : 2 ≤ 3) ha
        have fb := euler_factor_anti (by norm_num : 2 ≤ 5) hb
        have hpos_a : (0 : ℚ) ≤ (p₂ : ℚ) / ((p₂ : ℚ) - 1) := by
          have h3 : (3 : ℚ) ≤ (p₂ : ℚ) := by exact_mod_cast ha
          exact div_nonneg (by linarith) (by linarith)
        nlinarith
  linarith

/-- **Peg Board #157 Theorem 6 — Erdős #7 (`3 ∤ L ⟹ ≥ 7` Distinct Primes `≥ 5` Required):**
if a distinct-moduli covering system has all moduli `≥ 5` and coprime to `6`, it requires at
least `7` distinct prime divisors `≥ 5`! -/
theorem odd_coprime_three_covering_primes_ge_seven {S : Finset Congruence} {P : Finset ℕ}
    (hcov : IsCoveringSystem S) (hdist : DistinctModuli S)
    (hge5 : ∀ c ∈ S, 5 ≤ c.mod)
    (hP_prime : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    (hS_smooth : ∀ c ∈ S, ∀ p : ℕ, p.Prime → p ∣ c.mod → p ∈ P) :
    7 ≤ P.card := by
  by_contra hlt
  have hle6 : P.card ≤ 6 := Nat.le_of_not_lt hlt
  let M : Finset ℕ := S.image Congruence.mod
  have hsum_eq : ∑ c ∈ S, (1 : ℚ) / c.mod = ∑ m ∈ M, (1 : ℚ) / m := by
    symm
    exact Finset.sum_image (fun c₁ h₁ c₂ h₂ hEq => hdist c₁ h₁ c₂ h₂ hEq)
  have hcov_ge1 : (1 : ℚ) ≤ ∑ m ∈ M, (1 : ℚ) / m := by
    rw [← hsum_eq]; exact covering_recip_sum_ge_one hcov
  have hM_ne : M.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hcov_ge1
    linarith
  have hP_ne : P.Nonempty := by
    obtain ⟨m, hm⟩ := hM_ne
    obtain ⟨c, hcS, rfl⟩ := Finset.mem_image.mp hm
    have hmp := Nat.minFac_prime (show c.mod ≠ 1 by linarith [hge5 c hcS])
    exact ⟨c.mod.minFac, hS_smooth c hcS _ hmp (Nat.minFac_dvd c.mod)⟩
  have hM_ge2 : ∀ m ∈ M, 2 ≤ m := by
    intro m hm; obtain ⟨c, hcS, rfl⟩ := Finset.mem_image.mp hm; linarith [hge5 c hcS]
  have hM_smooth : ∀ m ∈ M, ∀ p : ℕ, p.Prime → p ∣ m → p ∈ P := by
    intro m hm; obtain ⟨c, hcS, rfl⟩ := Finset.mem_image.mp hm; exact hS_smooth c hcS
  have heuler := sum_recip_smooth_lt_euler_prod hP_ne (fun p hp => (hP_prime p hp).1) hM_ge2 hM_smooth
  -- Partition `P` into `P_small = P ∩ {5, 7, 11, 13, 17, 19}` and `P_big = P \ {5, 7, 11, 13, 17, 19}`!
  -- Every `p ∈ P_big` is a prime `≥ 5` not in `{5, 7, 11, 13, 17, 19}`, hence `p ≥ 23`!
  -- Every element of `P_big` has `p / (p - 1) ≤ 23/22 < 19/18 ≤ q / (q - 1)` for every
  -- `q ∈ {5, 7, 11, 13, 17, 19} \ P`! Since `|P_big| ≤ |{5,7,11,13,17,19} \ P|`,
  -- `∏_{p ∈ P} p/(p-1) ≤ ∏_{q ∈ {5,7,11,13,17,19}} q/(q-1) = 323323 / 165888 < 2`!!
  let Q6 : Finset ℕ := {5, 7, 11, 13, 17, 19}
  have hQ6_card : Q6.card = 6 := by
    simp only [Q6]
    rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp),
        Finset.card_singleton]
  have hP_big_ge23 : ∀ p ∈ P \ Q6, 23 ≤ p := by
    intro p hp
    simp only [Finset.mem_sdiff, Q6, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    have hpr := (hP_prime p hp.1).1
    have h5 := (hP_prime p hp.1).2
    by_contra hlt23
    have hle22 : p ≤ 22 := Nat.le_of_not_lt hlt23
    interval_cases p <;> first | (norm_num at hpr; done) | (simp at hp)
  have hQ6_le19 : ∀ q ∈ Q6, 5 ≤ q ∧ q ≤ 19 := by
    intro q hq
    simp only [Q6, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hfactor_ge1 : ∀ a : ℕ, 2 ≤ a → (1 : ℚ) ≤ (a : ℚ) / ((a : ℚ) - 1) := by
    intro a ha
    have ha1 : (0 : ℚ) < (a : ℚ) - 1 := by
      have h2 : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
      linarith
    rw [one_le_div ha1]; linarith
  have hcard_diff : (P \ Q6).card ≤ (Q6 \ P).card := by
    have h1 := Finset.card_sdiff_add_card_inter P Q6
    have h2 := Finset.card_sdiff_add_card_inter Q6 P
    rw [Finset.inter_comm] at h2
    linarith
  have hbig_le : (∏ p ∈ P \ Q6, (p : ℚ) / ((p : ℚ) - 1)) ≤
      (23 / 22 : ℚ) ^ (P \ Q6).card := by
    calc (∏ p ∈ P \ Q6, (p : ℚ) / ((p : ℚ) - 1))
        ≤ ∏ _p ∈ P \ Q6, ((23 : ℚ) / 22) :=
            prod_le_prod_rat (fun p hp => le_trans zero_le_one (hfactor_ge1 p (by linarith [hP_big_ge23 p hp])))
              (fun p hp => by
                have := euler_factor_anti (by norm_num : 2 ≤ 23) (hP_big_ge23 p hp)
                norm_num at this ⊢; exact this)
      _ = (23 / 22 : ℚ) ^ (P \ Q6).card := by rw [Finset.prod_const]
  have hmiss_ge : (19 / 18 : ℚ) ^ (Q6 \ P).card ≤
      ∏ q ∈ Q6 \ P, (q : ℚ) / ((q : ℚ) - 1) := by
    calc (19 / 18 : ℚ) ^ (Q6 \ P).card
        = ∏ _q ∈ Q6 \ P, ((19 : ℚ) / 18) := (Finset.prod_const _).symm
      _ ≤ ∏ q ∈ Q6 \ P, (q : ℚ) / ((q : ℚ) - 1) :=
            prod_le_prod_rat (fun _ _ => by norm_num)
              (fun q hq => by
                have hqQ := (Finset.mem_sdiff.mp hq).1
                have := euler_factor_anti (by linarith [(hQ6_le19 q hqQ).1]) (hQ6_le19 q hqQ).2
                norm_num at this ⊢; exact this)
  have hpow_le : (23 / 22 : ℚ) ^ (P \ Q6).card ≤ (19 / 18 : ℚ) ^ (Q6 \ P).card := by
    calc (23 / 22 : ℚ) ^ (P \ Q6).card
        ≤ (19 / 18 : ℚ) ^ (P \ Q6).card :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ (19 / 18 : ℚ) ^ (Q6 \ P).card :=
            pow_le_pow_right₀ (by norm_num) hcard_diff
  have hprod_le_Q6 : (∏ p ∈ P, (p : ℚ) / ((p : ℚ) - 1)) ≤
      ∏ q ∈ Q6, (q : ℚ) / ((q : ℚ) - 1) := by
    have hP_split : P = (P ∩ Q6) ∪ (P \ Q6) := by
      rw [Finset.union_comm]; exact (Finset.sdiff_union_inter P Q6).symm
    have hQ_split : Q6 = (P ∩ Q6) ∪ (Q6 \ P) := by
      rw [Finset.union_comm, Finset.inter_comm]; exact (Finset.sdiff_union_inter Q6 P).symm
    have hd1 : Disjoint (P ∩ Q6) (P \ Q6) := Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hd2 : Disjoint (P ∩ Q6) (Q6 \ P) := Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    conv_lhs => rw [hP_split]
    conv_rhs => rw [hQ_split]
    rw [Finset.prod_union hd1, Finset.prod_union hd2]
    refine mul_le_mul_of_nonneg_left (le_trans (le_trans hbig_le hpow_le) hmiss_ge) ?_
    exact Finset.prod_nonneg fun x hx => le_trans zero_le_one
      (hfactor_ge1 x (by linarith [(hP_prime x (Finset.mem_inter.mp hx).1).2]))
  have hQ6_val : (∏ q ∈ Q6, (q : ℚ) / ((q : ℚ) - 1)) < 2 := by
    simp only [Q6]
    rw [Finset.prod_insert (by simp),
        Finset.prod_insert (by simp),
        Finset.prod_insert (by simp),
        Finset.prod_insert (by simp),
        Finset.prod_insert (by simp),
        Finset.prod_singleton]
    norm_num
  linarith

end ExactFlickerTheorem.Research.PegBoardSprint31
