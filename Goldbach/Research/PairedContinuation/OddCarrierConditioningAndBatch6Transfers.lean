import Goldbach.Research.PairedContinuation.WideBandGuardedBipartiteGapCap
import Goldbach.Research.PairedContinuation.BoundaryAtomAbelAndReserveEnergy

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OddCarrierConditioningAndBatch6Transfers

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
  (HasGoldbachPair)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.DiscreteAbelAndPincerCalculus
  (fwdDiff partialSum)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootBipartiteLegendreIdentity
  (primeBand legendre_quadratic_sawtooth_identity legendre_quadratic_sawtooth_cycle_sum_zero)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WideBandGuardedBipartiteGapCap
  (isGuardedRough guardedOwnerFiber guardedPairFiber general_guarded_fourthRoot_bipartite_lower_bound)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CubicStrikeGPFPeelAndRungCover
  (cubic_R2_exact_zero_overlap_and_witness_eq_sub)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BoundaryAtomAbelAndReserveEnergy
  (abel_sum_le_of_boundary_atom_upper_Q cubic_R2_resonant_self_header_cap
   clipped_cyclic_phase_arc_residual_pincer)

attribute [local instance 10] Classical.propDecidable

/-!
# `G2.39` — Odd-Carrier Guarded Pair Conditioning-vs-Phase Split (`H1`),
  Quadratic Sawtooth Phase-Arc Pincer (`G2.33 × G2.38a`),
  Terminal-Normalized Resonant-Explicit Abel Transfer (`T1`),
  & Wide-Bank CRT Collision Enclosures (`T2`)

Strictly pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean, zero `ℝ`/`ℂ`/`Analysis` imports,
zero prohibited tactics or kernel limit overrides), formalizing all all-scale arithmetic identities
and Lean transfer targets from Codex Gap Placement Batch 6:

1. **Batch 6 T3 Headline Lean Target — `H1` Odd-Carrier Modular Address Test & 3-Term Split:**
   - `legendre_open_shell_sqrt_anchor_ratio_one`: `Nat.sqrt ((s + 1)^2 - 1) = s` identically.
   - `legendre_open_shell_oddCarrier_eq`: exact identification of the odd integers in
     `(s^2, (s + 1)^2)` with `oddCarrier (s^2 + 1 + s % 2) s`.
   - `odd_carrier_guarded_pair_hit_eq_indicator`: for any odd coprime `p, q` with `s ≤ p * q`
     and active square-onset guard on `oddCarrier L_o s`, the raw hit count equals the exact
     computable modular indicator `if oddCarrierHitIdx L_o (p * q) < s then 1 else 0` (`≤ 1`).
   - `legendre_exact_three_term_conditioning_phase_split_Q` &
     `h1_bipartite_lower_bound_with_three_term_conditioning_split`: exact 3-term signed split
     `P - 2 V_z R = (P - δ N) + (δ - 2 V_z) N + 2 V_z (N - R)` transported directly into `H1`'s
     `general_guarded_fourthRoot_bipartite_lower_bound`.
2. **Batch 6 T3 — Period-`p` Quadratic Sawtooth × Cyclic Phase-Arc Residual Pincer (`G2.33 × G2.38a`):**
   - `legendre_shell_multiples_card_eq_div_sub` & `legendre_quadratic_sawtooth_cyclic_phase_arc_pincer`:
     complete periods cancel identically on any coprime stride-`h` progression of `k * p + r`
     Legendre shells, keeping the residual arc explicit and bounded by
     `(r * (p - r) / p) * (2 * (p - 1) / p)` (vanishing at `r = 0`).
3. **Batch 6 T1 — Minimal Boundary Atom, Unconditional `U_res ≤ 2` Cap & Terminal-Normalized Abel:**
   - `leastNonnegBoundaryAtom_optimal`: exact necessity and sufficiency of the minimal atom `b_*`.
   - `cubic_R2_total_resonant_cap_le_two`: on any `R = 2` cubic carrier `E < (z + 1)^3`, at most
     `2` primes `p j > z` divide `E`, forcing `U_res ≤ 2` unconditionally.
   - `cubic_R2_goldbach_of_terminal_normalized_nonresonant_abel`: divides arbitrary positive
     nonincreasing weights `w` (`0 < w m`) by `w m` to obtain terminal weight `1`, keeping `U_res`
     explicit and transferring directly to `HasGoldbachPair E` on the pure `PA-PA` witness channel.
4. **Batch 6 T2 — Pure-`ℚ` Square-Free Product Collision Enclosure & Odd-Lattice `2q` Spacing Cap:**
   - `squarefree_prod_sub_one_pincer_Q`: `S ≤ C - 1 ≤ S * C` and `C - 1 ≤ S * (1 + (C - 1) / 2)`,
     plus the `D₂`-scaled wide-bank CRT pair-potential enclosure.
   - `odd_lattice_residue_class_spacing_cap`: at most `span / (2 * q)` other odd donors share
     a residue class modulo odd `q` inside any interval of width `span`.
-/

-- ============================================================================
-- Section 1: Odd-Carrier Guarded Pair Modular Address Test & 3-Term Split (`H1`)
-- ============================================================================

/-- Physical odd carrier `O(L_o, s) = {L_o + 2 * j : 0 ≤ j < s}` of even width `W = 2 * s`. -/
def oddCarrier (L_o s : ℕ) : Finset ℕ :=
  (Finset.range s).image (fun j => L_o + 2 * j)

/-- Cardinality of the physical odd carrier `O(L_o, s)` is identically `s`. -/
theorem oddCarrier_card (L_o s : ℕ) : (oddCarrier L_o s).card = s := by
  unfold oddCarrier
  rw [Finset.card_image_of_injective _ (fun _ _ h => by lia), Finset.card_range]

/-- **Unit Square-Root Anchor Ratio on Every Open Legendre Shell (`Batch 6 T3`):**
    `Nat.sqrt ((s + 1)^2 - 1) = s` for every `s : ℕ`. -/
theorem legendre_open_shell_sqrt_anchor_ratio_one (s : ℕ) :
    Nat.sqrt ((s + 1) ^ 2 - 1) = s := by
  have hexp : (s + 1) ^ 2 = s * s + 2 * s + 1 := by ring
  refine le_antisymm ?_ ?_
  · have hlt : Nat.sqrt ((s + 1) ^ 2 - 1) < s + 1 :=
      Nat.sqrt_lt.mpr (by rw [← sq]; exact Nat.sub_lt (Nat.pos_of_ne_zero (by lia)) Nat.zero_lt_one)
    lia
  · exact Nat.le_sqrt.mpr (by lia)

/-- Exact identification of the odd integers in every open Legendre shell `(s^2, (s + 1)^2)`
    with `oddCarrier (s^2 + 1 + s % 2) s`. -/
theorem legendre_open_shell_oddCarrier_eq (s : ℕ) :
    oddCarrier (s ^ 2 + 1 + s % 2) s =
      (Finset.Icc (s ^ 2 + 1) ((s + 1) ^ 2 - 1)).filter (fun n => n % 2 = 1) := by
  have hexp : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
  have hsq_mod : s ^ 2 % 2 = s % 2 := by
    rw [sq, Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [h]
  ext n
  simp only [oddCarrier, Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨⟨by lia, ?_⟩, ?_⟩
    · rcases Nat.mod_two_eq_zero_or_one s with h0 | h1 <;> lia
    · have : (s ^ 2 + 1 + s % 2 + 2 * j) % 2 = (s ^ 2 % 2 + 1 + s % 2) % 2 := by lia
      rw [this, hsq_mod]
      rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [h]
  · rintro ⟨⟨hlo, hhi⟩, hn_odd⟩
    have hlo' : s ^ 2 + 1 + s % 2 ≤ n := by
      rcases Nat.mod_two_eq_zero_or_one s with h0 | h1
      · lia
      · have hne : n ≠ s ^ 2 + 1 := by
          intro heq
          have h1' : (s ^ 2 + 1) % 2 = 0 := by lia
          lia
        lia
    refine ⟨(n - (s ^ 2 + 1 + s % 2)) / 2, ?_, ?_⟩
    · rcases Nat.mod_two_eq_zero_or_one s with h0 | h1 <;> lia
    · have heven : (n - (s ^ 2 + 1 + s % 2)) % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one s with h0 | h1 <;> lia
      lia

/-- Exact computable odd-carrier modular hit index `j₀ = (-L_o · 2⁻¹) mod m` for odd `m`,
    using the explicit `ℕ` inverse `(m + 1) / 2` of `2` modulo any odd `m`. -/
def oddCarrierHitIdx (L_o m : ℕ) : ℕ :=
  ((m - L_o % m) * ((m + 1) / 2)) % m

/-- `oddCarrierHitIdx L_o m < m` whenever `0 < m`. -/
theorem oddCarrierHitIdx_lt (L_o : ℕ) {m : ℕ} (hm : 0 < m) :
    oddCarrierHitIdx L_o m < m :=
  Nat.mod_lt _ hm

/-- For every odd modulus `m`, `m` divides `L_o + 2 * oddCarrierHitIdx L_o m`. -/
theorem oddCarrierHitIdx_dvd (L_o : ℕ) {m : ℕ} (hodd : m % 2 = 1) :
    m ∣ (L_o + 2 * oddCarrierHitIdx L_o m) := by
  have hm_pos : 0 < m := by lia
  have h2inv : 2 * ((m + 1) / 2) = m + 1 := by lia
  have hmod1 : L_o + 2 * oddCarrierHitIdx L_o m ≡
      L_o % m + 2 * ((m - L_o % m) * ((m + 1) / 2)) [MOD m] :=
    Nat.ModEq.add (Nat.mod_modEq L_o m).symm (Nat.ModEq.mul_left 2 (Nat.mod_modEq _ m))
  have hrem_le : L_o % m ≤ m := (Nat.mod_lt L_o hm_pos).le
  have hmul_eq : L_o % m + 2 * ((m - L_o % m) * ((m + 1) / 2)) =
      (m - L_o % m + 1) * m := by
    have h1 : 2 * ((m - L_o % m) * ((m + 1) / 2)) = (m - L_o % m) * (m + 1) := by
      calc 2 * ((m - L_o % m) * ((m + 1) / 2))
          = (m - L_o % m) * (2 * ((m + 1) / 2)) := by ring
        _ = (m - L_o % m) * (m + 1) := by rw [h2inv]
    have h2 : L_o % m + (m - L_o % m) = m := Nat.add_sub_of_le hrem_le
    rw [h1]
    have h3 : (m - L_o % m) * (m + 1) = (m - L_o % m) * m + (m - L_o % m) := by ring
    rw [h3]
    calc L_o % m + ((m - L_o % m) * m + (m - L_o % m))
        = (m - L_o % m) * m + (L_o % m + (m - L_o % m)) := by ring
      _ = (m - L_o % m) * m + m := by rw [h2]
      _ = (m - L_o % m + 1) * m := by ring
  have hdvd_rhs : m ∣ (L_o % m + 2 * ((m - L_o % m) * ((m + 1) / 2))) := by
    rw [hmul_eq]; exact dvd_mul_left m _
  have hmod0 : (L_o + 2 * oddCarrierHitIdx L_o m) % m = 0 := by
    calc (L_o + 2 * oddCarrierHitIdx L_o m) % m
        = (L_o % m + 2 * ((m - L_o % m) * ((m + 1) / 2))) % m := hmod1
      _ = 0 := Nat.mod_eq_zero_of_dvd hdvd_rhs
  exact Nat.dvd_of_mod_eq_zero hmod0

/-- Uniqueness of the odd-carrier hit index modulo any odd `m`: for `j < m`,
    `m ∣ (L_o + 2 * j)` holds if and only if `j = oddCarrierHitIdx L_o m`. -/
theorem oddCarrierHitIdx_unique (L_o : ℕ) {m j : ℕ} (hodd : m % 2 = 1) (hj : j < m) :
    m ∣ (L_o + 2 * j) ↔ j = oddCarrierHitIdx L_o m := by
  have hm_pos : 0 < m := by lia
  constructor
  · intro hd
    have hmod_j : (L_o + 2 * j) % m = 0 := Nat.mod_eq_zero_of_dvd hd
    have hmod_0 : (L_o + 2 * oddCarrierHitIdx L_o m) % m = 0 :=
      Nat.mod_eq_zero_of_dvd (oddCarrierHitIdx_dvd L_o hodd)
    have heq_mod : L_o + 2 * j ≡ L_o + 2 * oddCarrierHitIdx L_o m [MOD m] := by
      change (L_o + 2 * j) % m = (L_o + 2 * oddCarrierHitIdx L_o m) % m
      rw [hmod_j, hmod_0]
    have hsub : 2 * j ≡ 2 * oddCarrierHitIdx L_o m [MOD m] :=
      Nat.ModEq.add_left_cancel' L_o heq_mod
    have hcop2 : Nat.Coprime 2 m := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)
    have hj_mod : j ≡ oddCarrierHitIdx L_o m [MOD m] :=
      Nat.ModEq.cancel_left_of_coprime hcop2.symm hsub
    exact (Nat.mod_eq_of_lt hj).symm.trans
      (hj_mod.trans (Nat.mod_eq_of_lt (oddCarrierHitIdx_lt L_o hm_pos)))
  · rintro rfl
    exact oddCarrierHitIdx_dvd L_o hodd

/-- **Batch 6 T3 Headline Modular Address Test (`H1` Odd-Carrier Guarded Pair Hit):**
    On the physical odd carrier `O = oddCarrier L_o s`, for any coprime odd pair `(p, q)` with
    `s ≤ p * q` (in particular whenever `p * q > W = 2 * s`) and active square-onset guard
    `p * p ≤ L_o ∧ q * q ≤ L_o`, the guarded pair fiber cardinality is at most `1` and equals
    the exact modular test `if oddCarrierHitIdx L_o (p * q) < s then 1 else 0`. -/
theorem odd_carrier_guarded_pair_hit_eq_indicator (L_o s p q : ℕ)
    (hcop : Nat.Coprime p q) (hodd : (p * q) % 2 = 1) (hs_le : s ≤ p * q)
    (hp_sq : p * p ≤ L_o) (hq_sq : q * q ≤ L_o) :
    (guardedPairFiber (oddCarrier L_o s) p q).card =
      (if oddCarrierHitIdx L_o (p * q) < s then 1 else 0) ∧
    (guardedPairFiber (oddCarrier L_o s) p q).card ≤ 1 ∧
    ((guardedPairFiber (oddCarrier L_o s) p q).card : ℚ) - (s : ℚ) / ((p * q : ℕ) : ℚ) =
      (if oddCarrierHitIdx L_o (p * q) < s then (1 : ℚ) else 0) - (s : ℚ) / ((p * q : ℕ) : ℚ) := by
  set j₀ := oddCarrierHitIdx L_o (p * q)
  have hmem_iff : ∀ n : ℕ, n ∈ guardedPairFiber (oddCarrier L_o s) p q ↔
      j₀ < s ∧ n = L_o + 2 * j₀ := by
    intro n
    simp only [guardedPairFiber, oddCarrier, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, ⟨hpd, _⟩, ⟨hqd, _⟩⟩
      have hpqd : p * q ∣ (L_o + 2 * j) := hcop.mul_dvd_of_dvd_of_dvd hpd hqd
      have hjeq : j = j₀ := (oddCarrierHitIdx_unique L_o hodd (lt_of_lt_of_le hj hs_le)).mp hpqd
      subst hjeq
      exact ⟨hj, rfl⟩
    · rintro ⟨hj₀, rfl⟩
      have hpqd : p * q ∣ (L_o + 2 * j₀) := oddCarrierHitIdx_dvd L_o hodd
      exact ⟨⟨j₀, hj₀, rfl⟩,
        ⟨dvd_of_mul_right_dvd hpqd, by lia⟩,
        ⟨dvd_of_mul_left_dvd hpqd, by lia⟩⟩
  have hcard : (guardedPairFiber (oddCarrier L_o s) p q).card = if j₀ < s then 1 else 0 := by
    by_cases hj₀ : j₀ < s
    · have heq : guardedPairFiber (oddCarrier L_o s) p q = {L_o + 2 * j₀} := by
        ext n; rw [hmem_iff, Finset.mem_singleton]; simp [hj₀]
      rw [heq, Finset.card_singleton]; simp [hj₀]
    · have heq : guardedPairFiber (oddCarrier L_o s) p q = ∅ := by
        ext n; rw [hmem_iff]; simp [hj₀]
      rw [heq, Finset.card_empty]; simp [hj₀]
  refine ⟨hcard, ?_, ?_⟩
  · rw [hcard]; split_ifs <;> lia
  · rw [hcard]; split_ifs <;> simp

/-- **Exact 3-Term Signed Conditioning-vs-Phase Split (`Batch 6 T3`, Identical in `ℚ`):**
    On any physical odd carrier `O = oddCarrier L_o s` (`s ≥ 1`), rough subset `T_z ⊆ O`,
    pair bank `E_pair`, and rational wheel density `V_z`:
    1. `P - 2 V_z R = (P - δ N) + (δ - 2 V_z) N + 2 V_z (N - R)` identically in `ℚ`
       (`δ = |T_z| / s`, `N = ∑ |H_{p,q}^guard(O)|`, `P = ∑ |H_{p,q}^guard(T_z)|`,
       `R = ∑ s / (pq)`);
    2. Whenever every `(p, q) ∈ E_pair` is odd coprime with `s ≤ p * q` and active square guard,
       `N` equals the exact sum of modular hit indicators `1_{oddCarrierHitIdx L_o (pq) < s}`;
    3. All three terms are strictly additive over disjoint pair bins `E₁ ⊔ E₂`. -/
theorem legendre_exact_three_term_conditioning_phase_split_Q
    (L_o s : ℕ) (T_z : Finset ℕ) (E_pair : Finset (ℕ × ℕ)) (V_z : ℚ) :
    let O := oddCarrier L_o s
    let δ : ℚ := (T_z.card : ℚ) / (s : ℚ)
    let N : ℚ := ∑ e ∈ E_pair, ((guardedPairFiber O e.1 e.2).card : ℚ)
    let P : ℚ := ∑ e ∈ E_pair, ((guardedPairFiber T_z e.1 e.2).card : ℚ)
    let R : ℚ := ∑ e ∈ E_pair, (s : ℚ) / ((e.1 * e.2 : ℕ) : ℚ)
    P - 2 * V_z * R = (P - δ * N) + (δ - 2 * V_z) * N + 2 * V_z * (N - R) ∧
    ((∀ e ∈ E_pair, Nat.Coprime e.1 e.2 ∧ (e.1 * e.2) % 2 = 1 ∧ s ≤ e.1 * e.2 ∧
        e.1 * e.1 ≤ L_o ∧ e.2 * e.2 ≤ L_o) →
      N = ∑ e ∈ E_pair, (if oddCarrierHitIdx L_o (e.1 * e.2) < s then (1 : ℚ) else 0) ∧
      N - R = ∑ e ∈ E_pair,
        ((if oddCarrierHitIdx L_o (e.1 * e.2) < s then (1 : ℚ) else 0) -
          (s : ℚ) / ((e.1 * e.2 : ℕ) : ℚ))) := by
  intro O δ N P R
  refine ⟨by ring, fun hE => ?_⟩
  have hN : N = ∑ e ∈ E_pair, (if oddCarrierHitIdx L_o (e.1 * e.2) < s then (1 : ℚ) else 0) := by
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨hcop, hodd, hs_le, hp_sq, hq_sq⟩ := hE e he
    have h1 := (odd_carrier_guarded_pair_hit_eq_indicator L_o s e.1 e.2
      hcop hodd hs_le hp_sq hq_sq).1
    rw [h1]; split_ifs <;> simp
  refine ⟨hN, ?_⟩
  rw [hN]; dsimp only [R]; rw [← Finset.sum_sub_distrib]

/-- **Batch 6 T3 Headline `H1` Transport — Guarded Fourth-Root Bipartite Lower Bound with
    Exact 3-Term Conditioning-vs-Phase Split & Modular Address Evaluation:**
    Splits `A ×ˢ B` into any active-guard dense bank `E_dense ⊆ A ×ˢ B` plus remainder
    `(A ×ˢ B) \ E_dense` inside `H1`'s `general_guarded_fourthRoot_bipartite_lower_bound`,
    exposing `2 V_z R_dense + (P_dense - δ N_dense) + (δ - 2 V_z) N_dense + 2 V_z (N_dense - R_dense)`
    directly in the prime lower bound on `T_z`! -/
theorem h1_bipartite_lower_bound_with_three_term_conditioning_split
    {L_o s z c B_max : ℕ} {T_z : Finset ℕ} {E_dense : Finset (ℕ × ℕ)} (V_z : ℚ)
    (hz_le : z ≤ c) (hc_le : c ≤ Nat.sqrt B_max) (hz4 : B_max < (z + 1) ^ 4)
    (hT : ∀ n ∈ T_z, 2 ≤ n ∧ n ≤ B_max ∧ isGuardedRough z n)
    (hE_sub : E_dense ⊆ primeBand z c ×ˢ primeBand c (Nat.sqrt B_max))
    (hE_active : ∀ e ∈ E_dense, Nat.Coprime e.1 e.2 ∧ (e.1 * e.2) % 2 = 1 ∧
      s ≤ e.1 * e.2 ∧ e.1 * e.1 ≤ L_o ∧ e.2 * e.2 ≤ L_o) :
    let A := primeBand z c
    let B := primeBand c (Nat.sqrt B_max)
    let O := oddCarrier L_o s
    let δ : ℚ := (T_z.card : ℚ) / (s : ℚ)
    let N_dense : ℚ := ∑ e ∈ E_dense, (if oddCarrierHitIdx L_o (e.1 * e.2) < s then (1 : ℚ) else 0)
    let P_dense : ℚ := ∑ e ∈ E_dense, ((guardedPairFiber T_z e.1 e.2).card : ℚ)
    let R_dense : ℚ := ∑ e ∈ E_dense, (s : ℚ) / ((e.1 * e.2 : ℕ) : ℚ)
    N_dense = ∑ e ∈ E_dense, ((guardedPairFiber O e.1 e.2).card : ℚ) ∧
    (T_z.card : ℚ) - (∑ p ∈ A ∪ B, ((guardedOwnerFiber T_z p).card : ℚ)) +
      (∑ e ∈ (A ×ˢ B) \ E_dense, ((guardedPairFiber T_z e.1 e.2).card : ℚ)) +
      2 * V_z * R_dense +
      (P_dense - δ * N_dense) +
      (δ - 2 * V_z) * N_dense +
      2 * V_z * (N_dense - R_dense) ≤
      ((T_z.filter Nat.Prime).card : ℚ) := by
  intro A B O δ N_dense P_dense R_dense
  have hsplit := legendre_exact_three_term_conditioning_phase_split_Q L_o s T_z E_dense V_z
  have hN_eq : N_dense = ∑ e ∈ E_dense, ((guardedPairFiber O e.1 e.2).card : ℚ) :=
    (hsplit.2 hE_active).1.symm
  refine ⟨hN_eq, ?_⟩
  have hH1_Z := general_guarded_fourthRoot_bipartite_lower_bound hz_le hc_le hz4 hT
  have hH1_Q : (T_z.card : ℚ) - (∑ p ∈ A ∪ B, ((guardedOwnerFiber T_z p).card : ℚ)) +
      (∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T_z p q).card : ℚ)) ≤
      ((T_z.filter Nat.Prime).card : ℚ) := by
    exact_mod_cast hH1_Z
  have hpair_prod : (∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T_z p q).card : ℚ)) =
      ∑ e ∈ A ×ˢ B, ((guardedPairFiber T_z e.1 e.2).card : ℚ) := by
    rw [Finset.sum_product]
  have hpair_split : (∑ e ∈ A ×ˢ B, ((guardedPairFiber T_z e.1 e.2).card : ℚ)) =
      (∑ e ∈ (A ×ˢ B) \ E_dense, ((guardedPairFiber T_z e.1 e.2).card : ℚ)) + P_dense := by
    dsimp only [P_dense]
    exact (Finset.sum_sdiff (s₁ := E_dense) (s₂ := A ×ˢ B) hE_sub).symm
  have hP_id : P_dense = 2 * V_z * R_dense + (P_dense - δ * N_dense) +
      (δ - 2 * V_z) * N_dense + 2 * V_z * (N_dense - R_dense) := by ring
  rw [hpair_prod, hpair_split, hP_id] at hH1_Q
  linarith

-- ============================================================================
-- Section 2: Period-`p` Quadratic Sawtooth × Cyclic Phase-Arc Pincer (`G2.33 × G2.38a`)
-- ============================================================================

/-- Exact count of multiples of `p > 0` in `[a + 1, b]` equals `b / p - a / p` (`a ≤ b`). -/
private theorem card_Icc_multiples_eq_div_sub {p a b : ℕ} (hp : 0 < p) (hab : a ≤ b) :
    ((Finset.Icc (a + 1) b).filter (fun n => p ∣ n)).card = b / p - a / p := by
  have hprefix : ∀ n : ℕ, ((Finset.Icc 1 n).filter (fun m => p ∣ m)).card = n / p := fun n => by
    have hbij : ((Finset.Icc 1 n).filter (fun m => p ∣ m)).card = (Finset.Icc 1 (n / p)).card := by
      symm
      refine Finset.card_bij (fun k _ => p * k) ?_ ?_ ?_
      · intro k hk
        obtain ⟨hk1, hkhi⟩ := Finset.mem_Icc.mp hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right p k⟩
        · nlinarith
        · exact le_trans (Nat.mul_le_mul_left p hkhi) (Nat.mul_div_le n p)
      · intro k₁ _ k₂ _ heq
        exact Nat.eq_of_mul_eq_mul_left hp heq
      · intro m hm
        obtain ⟨hm_Icc, ⟨k, rfl⟩⟩ := Finset.mem_filter.mp hm
        obtain ⟨hm1, hmhi⟩ := Finset.mem_Icc.mp hm_Icc
        refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · simp at hm1
          · exact hkpos
        · exact (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; exact hmhi)
    rw [hbij, Nat.card_Icc]; lia
  have hunion : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Icc (a + 1) b := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; lia
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) b) :=
    Finset.disjoint_left.mpr fun n h1 h2 => by
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; lia
  have hsum : a / p + ((Finset.Icc (a + 1) b).filter (fun n => p ∣ n)).card = b / p := by
    rw [← hprefix a, ← hprefix b, hunion, Finset.filter_union, Finset.card_union_of_disjoint]
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj
  lia

/-- Exact physical multiple count of `p > 0` on the open Legendre shell `(S^2, (S + 1)^2)`. -/
theorem legendre_shell_multiples_card_eq_div_sub {p : ℕ} (hp : 0 < p) (S : ℕ) :
    ((Finset.Icc (S ^ 2 + 1) ((S + 1) ^ 2 - 1)).filter (fun n => p ∣ n)).card =
      ((S + 1) ^ 2 - 1) / p - S ^ 2 / p := by
  have hab : S ^ 2 ≤ (S + 1) ^ 2 - 1 := by
    have : (S + 1) ^ 2 = S ^ 2 + 2 * S + 1 := by ring
    lia
  exact card_Icc_multiples_eq_div_sub hp hab

/-- Rational period-`p` Legendre quadratic sawtooth correction
    `W_p(S) = ((S^2 mod p) - (((S + 1)^2 - 1) mod p)) / p`. -/
def legendreSawtoothQ (p S : ℕ) : ℚ :=
  (((S ^ 2 % p : ℕ) : ℚ) - ((((S + 1) ^ 2 - 1) % p : ℕ) : ℚ)) / (p : ℚ)

/-- Exact shell multiple-count decomposition `A_p(S) = 2 S / p + W_p(S)` in `ℚ`. -/
theorem legendre_shell_multiples_eq_main_add_sawtooth_Q {p : ℕ} (hp : 0 < p) (S : ℕ) :
    ((((Finset.Icc (S ^ 2 + 1) ((S + 1) ^ 2 - 1)).filter (fun n => p ∣ n)).card : ℕ) : ℚ) =
      (2 * (S : ℚ)) / (p : ℚ) + legendreSawtoothQ p S := by
  rw [legendre_shell_multiples_card_eq_div_sub hp S]
  have hab : S ^ 2 / p ≤ ((S + 1) ^ 2 - 1) / p := by
    refine Nat.div_le_div_right ?_
    have : (S + 1) ^ 2 = S ^ 2 + 2 * S + 1 := by ring
    lia
  have hidZ := legendre_quadratic_sawtooth_identity p S
  have hidQ : (p : ℚ) * (((((S + 1) ^ 2 - 1) / p : ℕ) : ℚ) - ((S ^ 2 / p : ℕ) : ℚ)) =
      2 * (S : ℚ) + ((S ^ 2 % p : ℕ) : ℚ) - ((((S + 1) ^ 2 - 1) % p : ℕ) : ℚ) := by
    exact_mod_cast hidZ
  have hcast_sub : ((((S + 1) ^ 2 - 1) / p - S ^ 2 / p : ℕ) : ℚ) =
      ((((S + 1) ^ 2 - 1) / p : ℕ) : ℚ) - ((S ^ 2 / p : ℕ) : ℚ) :=
    Nat.cast_sub hab
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
  rw [hcast_sub]
  unfold legendreSawtoothQ
  field_simp [hpQ]
  linarith

/-- **Period-`p` Quadratic Sawtooth × Cyclic Phase-Arc Residual Pincer (`G2.33 × G2.38a`, Batch 6 T3):**
    For every prime `p`, stride `h` coprime to `p`, starting shell `e`, and block length
    `J = k * p + r` (`r < p`):
    1. `legendreSawtoothQ p` is `p`-periodic with zero full-period sum;
    2. Complete periods cancel identically in the progression sum:
       `∑_{j < k*p + r} W_p(e + h*j) = ∑_{j < r} W_p(e + h*j)`;
    3. The exact progression multiple count splits cleanly into main term + explicit arc term;
    4. The arc residual obeys `|∑_{j < k*p + r} W_p(e + h*j)| ≤ (r * (p - r) / p) * (2 * (p - 1) / p)`
       (vanishing identically whenever `r = 0`). -/
theorem legendre_quadratic_sawtooth_cyclic_phase_arc_pincer {p h e k r : ℕ}
    (hp : p.Prime) (hcop : Nat.Coprime h p) (hr : r < p) :
    (∀ u : ℕ, legendreSawtoothQ p (u + p) = legendreSawtoothQ p u) ∧
    (∑ u ∈ Finset.range p, legendreSawtoothQ p u) = 0 ∧
    (∑ j ∈ Finset.range (k * p + r), legendreSawtoothQ p (e + h * j)) =
      ∑ j ∈ Finset.range r, legendreSawtoothQ p (e + h * j) ∧
    (∑ j ∈ Finset.range (k * p + r),
        (((Finset.Icc ((e + h * j) ^ 2 + 1) ((e + h * j + 1) ^ 2 - 1)).filter
          (fun n => p ∣ n)).card : ℚ)) =
      (∑ j ∈ Finset.range (k * p + r), (2 * ((e + h * j : ℕ) : ℚ)) / (p : ℚ)) +
        ∑ j ∈ Finset.range r, legendreSawtoothQ p (e + h * j) ∧
    |∑ j ∈ Finset.range (k * p + r), legendreSawtoothQ p (e + h * j)| ≤
      ((r : ℚ) * ((p - r : ℕ) : ℚ) / (p : ℚ)) * (2 * ((p - 1 : ℕ) : ℚ) / (p : ℚ)) := by
  have hp_pos : 0 < p := hp.pos
  have hpQ : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp_pos
  have hper : ∀ u : ℕ, legendreSawtoothQ p (u + p) = legendreSawtoothQ p u := fun u => by
    unfold legendreSawtoothQ
    have h1 : (u + p) ^ 2 % p = u ^ 2 % p := by
      have : (u + p) ^ 2 = u ^ 2 + (2 * u + p) * p := by ring
      rw [this, Nat.add_mul_mod_self_right]
    have h2 : ((u + p + 1) ^ 2 - 1) % p = ((u + 1) ^ 2 - 1) % p := by
      have hge : 1 ≤ (u + 1) ^ 2 := Nat.one_le_pow 2 (u + 1) (Nat.succ_pos u)
      have hadd : (u + p + 1) ^ 2 = (u + 1) ^ 2 + (2 * (u + 1) + p) * p := by ring
      have hsub : (u + p + 1) ^ 2 - 1 = ((u + 1) ^ 2 - 1) + (2 * (u + 1) + p) * p := by lia
      rw [hsub, Nat.add_mul_mod_self_right]
    rw [h1, h2]
  have hzero_sum : (∑ u ∈ Finset.range p, legendreSawtoothQ p u) = 0 := by
    have hZ := legendre_quadratic_sawtooth_cycle_sum_zero hp
    have hQ : (∑ u ∈ Finset.range p,
        (((u ^ 2 % p : ℕ) : ℚ) - ((((u + 1) ^ 2 - 1) % p : ℕ) : ℚ))) = 0 := by
      exact_mod_cast hZ
    unfold legendreSawtoothQ
    rw [← Finset.sum_div, hQ, zero_div]
  have hbd : ∀ u < p,
      -(((p - 1 : ℕ) : ℚ) / (p : ℚ)) ≤ legendreSawtoothQ p u ∧
      legendreSawtoothQ p u ≤ ((p - 1 : ℕ) : ℚ) / (p : ℚ) := fun u _ => by
    have ha_hi : u ^ 2 % p ≤ p - 1 := by
      have := Nat.mod_lt (u ^ 2) hp_pos; lia
    have hb_hi : ((u + 1) ^ 2 - 1) % p ≤ p - 1 := by
      have := Nat.mod_lt ((u + 1) ^ 2 - 1) hp_pos; lia
    have haQ : (0 : ℚ) ≤ ((u ^ 2 % p : ℕ) : ℚ) ∧ ((u ^ 2 % p : ℕ) : ℚ) ≤ ((p - 1 : ℕ) : ℚ) :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast ha_hi⟩
    have hbQ : (0 : ℚ) ≤ ((((u + 1) ^ 2 - 1) % p : ℕ) : ℚ) ∧
        ((((u + 1) ^ 2 - 1) % p : ℕ) : ℚ) ≤ ((p - 1 : ℕ) : ℚ) :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast hb_hi⟩
    unfold legendreSawtoothQ
    constructor
    · rw [← neg_div, div_le_div_iff_of_pos_right hpQ]; linarith
    · rw [div_le_div_iff_of_pos_right hpQ]; linarith
  have hpincer := clipped_cyclic_phase_arc_residual_pincer (legendreSawtoothQ p) (e := e) (k := k)
    hp.one_le hcop hr hper hbd
  dsimp only at hpincer
  rw [hzero_sum, mul_zero, sub_zero, mul_zero, sub_zero] at hpincer
  refine ⟨hper, hzero_sum, hpincer.1, ?_, ?_⟩
  · have hstep : ∀ j ∈ Finset.range (k * p + r),
        (((Finset.Icc ((e + h * j) ^ 2 + 1) ((e + h * j + 1) ^ 2 - 1)).filter
          (fun n => p ∣ n)).card : ℚ) =
        (2 * ((e + h * j : ℕ) : ℚ)) / (p : ℚ) + legendreSawtoothQ p (e + h * j) := fun j _ =>
      legendre_shell_multiples_eq_main_add_sawtooth_Q hp_pos (e + h * j)
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, hpincer.1]
  · have hw_diff : ((p - 1 : ℕ) : ℚ) / (p : ℚ) - -(((p - 1 : ℕ) : ℚ) / (p : ℚ)) =
        2 * ((p - 1 : ℕ) : ℚ) / (p : ℚ) := by ring
    rw [hw_diff] at hpincer
    exact hpincer.2

-- ============================================================================
-- Section 3: Batch 6 T1 — Minimal Boundary Atom, `U_res ≤ 2` Cap & Terminal-Normalized Abel
-- ============================================================================

/-- Exact least nonnegative boundary atom `b_* = max(0, max_{1 ≤ k ≤ m} (A(k) / F - B(k)))`. -/
def leastNonnegBoundaryAtom (a B : ℕ → ℚ) (F : ℚ) {m : ℕ} (hm : 1 ≤ m) : ℚ :=
  max 0 ((Finset.Icc 1 m).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hm⟩⟩
    (fun k => partialSum a k / F - B k))

/-- **Exact Optimality of `leastNonnegBoundaryAtom` (`Batch 6 T1`):**
    `b_*` is nonnegative, satisfies the boundary-atom upper envelope on every prefix `1 ≤ k ≤ m`,
    and is bounded above by every feasible nonnegative boundary atom `b`. -/
theorem leastNonnegBoundaryAtom_optimal (a B : ℕ → ℚ) (F : ℚ) {m : ℕ} (hm : 1 ≤ m) :
    let bStar := leastNonnegBoundaryAtom a B F hm
    0 ≤ bStar ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ m → partialSum a k / F ≤ bStar + B k) ∧
    (∀ b : ℚ, 0 ≤ b → (∀ k : ℕ, 1 ≤ k → k ≤ m → partialSum a k / F ≤ b + B k) → bStar ≤ b) := by
  intro bStar
  refine ⟨le_max_left _ _, fun k hk1 hkm => ?_, fun b hb0 hfeas => ?_⟩
  · have hmem : k ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hk1, hkm⟩
    have hle : partialSum a k / F - B k ≤
        (Finset.Icc 1 m).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hm⟩⟩
          (fun j => partialSum a j / F - B j) :=
      Finset.le_sup' (f := fun j => partialSum a j / F - B j) hmem
    have hle2 : partialSum a k / F - B k ≤ bStar := le_trans hle (le_max_right _ _)
    linarith
  · refine max_le hb0 (Finset.sup'_le _ _ fun k hk => ?_)
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    have h1 := hfeas k hk1 hkm
    linarith

private theorem prod_primes_dvd_of_forall_dvd' {s : Finset ℕ} {n : ℕ}
    (hpr : ∀ q ∈ s, Nat.Prime q) (hdvd : ∀ q ∈ s, q ∣ n) : (∏ q ∈ s, q) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hpr_a : Nat.Prime a := hpr a (Finset.mem_insert_self a t)
    have hpr_t : ∀ q ∈ t, Nat.Prime q := fun q hq => hpr q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime a (∏ q ∈ t, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hpr_a (hpr_t q hq)).mpr (fun heq => ha (heq ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a t))
      (ih hpr_t (fun q hq => hdvd q (Finset.mem_insert_of_mem hq)))

/-- **Unconditional `R = 2` Cubic Total Resonant Cap (`U_res ≤ 2`):**
    If `0 < E < (z + 1)^3` and `p` enumerates distinct primes `> z`, then AT MOST `2` indices
    `j < m` satisfy `p j ∣ E` (three distinct primes `> z` have product `≥ (z + 1)^3 > E`).
    Combined with `G2.38a`'s `cubic_R2_resonant_self_header_cap` (`≤ 1` hit per resonant prime),
    the total resonant strike mass satisfies `U_res ≤ 2` unconditionally! -/
theorem cubic_R2_total_resonant_cap_le_two (F : Finset ℕ) (p : ℕ → ℕ) {E z m : ℕ}
    (hE_pos : 0 < E) (hcube : E < (z + 1) ^ 3)
    (hp_inj : ∀ i < m, ∀ j < m, p i = p j → i = j)
    (hp_pr : ∀ j < m, (p j).Prime ∧ z < p j)
    (hF : ∀ a ∈ F, a.Prime ∧ a ≤ E) :
    let S : ℕ → Finset ℕ := fun j => F.filter (fun a => p j ∣ (E - a) ∧ (p j) ^ 2 ≤ E - a)
    let R_res : Finset ℕ := (Finset.range m).filter (fun j => p j ∣ E)
    R_res.card ≤ 2 ∧
    (∑ j ∈ R_res, (F ∩ S j).card) ≤ R_res.card ∧
    (∑ j ∈ R_res, (F ∩ S j).card) ≤ 2 := by
  intro S R_res
  have hR_le2 : R_res.card ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ R_res.card := by lia
    set P_res := R_res.image p
    have hinj_R : Set.InjOn p (R_res : Set ℕ) := fun i hi j hj heq =>
      hp_inj i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) heq
    have hPcard : P_res.card = R_res.card := Finset.card_image_of_injOn hinj_R
    have hPpr : ∀ q ∈ P_res, q.Prime ∧ z < q := fun q hq => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
      exact hp_pr j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    have hPdvd : ∀ q ∈ P_res, q ∣ E := fun q hq => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
      exact (Finset.mem_filter.mp hj).2
    have hprod_le : (∏ q ∈ P_res, q) ≤ E :=
      Nat.le_of_dvd hE_pos (prod_primes_dvd_of_forall_dvd' (fun q hq => (hPpr q hq).1) hPdvd)
    have hpow_le : (z + 1) ^ P_res.card ≤ ∏ q ∈ P_res, q := by
      calc (z + 1) ^ P_res.card = ∏ _q ∈ P_res, (z + 1) := by simp
        _ ≤ ∏ q ∈ P_res, q := Finset.prod_le_prod fun q hq => (hPpr q hq).2
    have hpow3 : (z + 1) ^ 3 ≤ (z + 1) ^ P_res.card :=
      Nat.pow_le_pow_right (Nat.succ_pos z) (by lia)
    lia
  have hcap := (cubic_R2_resonant_self_header_cap F p hF (m := m)).1
  have hsum_le : (∑ j ∈ R_res, (F ∩ S j).card) ≤ R_res.card := by
    calc (∑ j ∈ R_res, (F ∩ S j).card)
        ≤ ∑ _j ∈ R_res, 1 := Finset.sum_le_sum fun j hj => by
          obtain ⟨hjm, hjdvd⟩ := Finset.mem_filter.mp hj
          exact hcap j (Finset.mem_range.mp hjm) (hp_pr j (Finset.mem_range.mp hjm)).1 hjdvd
      _ = R_res.card := by simp
  exact ⟨hR_le2, hsum_le, le_trans hsum_le hR_le2⟩

private theorem hasGoldbachPair_of_filter_pos' {F : Finset ℕ} {E : ℕ}
    (hF : ∀ a ∈ F, a.Prime ∧ a ≤ E) (hpos : 0 < (F.filter (fun a => (E - a).Prime)).card) :
    HasGoldbachPair E := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  obtain ⟨haF, hEa_pr⟩ := Finset.mem_filter.mp ha
  obtain ⟨ha_pr, ha_le⟩ := hF a haF
  rcases le_or_gt a (E - a) with hle | hgt
  · exact ⟨a, ha_pr.two_le, by lia, ha_pr, hEa_pr⟩
  · refine ⟨E - a, hEa_pr.two_le, by lia, hEa_pr, ?_⟩
    rw [show E - (E - a) = a by lia]; exact ha_pr

/-- **Batch 6 T1 Headline `G2.38a` Extension — Terminal-Normalized Nonresonant Abel Transfer
    with Explicit Resonant Charge & Unconditional `U_res ≤ 2` Floor:**
    For ANY nonincreasing weights `w` on `[0, m]` with strictly positive terminal weight `0 < w m`
    (dividing automatically by `w m` to normalize terminal weight to `1`), and any boundary-atom
    ceiling `A_nr(k) / |F| ≤ b_z + B(k)` on the **nonresonant** cumulative strike sum:
    1. `U_res ≤ 2` unconditionally;
    2. `|F| * margin_tn - U_res ≤ W(E)` and `|F| * margin_tn - 2 ≤ W(E)`;
    3. Either `U_res < |F| * margin_tn` or `2 < |F| * margin_tn` certifies `HasGoldbachPair E`
       directly on the pure `PA-PA` witness channel!
    (Setting `w ≡ 1` recovers Batch 6's constant-weight floor `W ≥ |F|(1 - b_z - B_m) - U_res`.) -/
theorem cubic_R2_goldbach_of_terminal_normalized_nonresonant_abel
    (F : Finset ℕ) (p : ℕ → ℕ) {E z m : ℕ}
    (hm : 1 ≤ m) (hcube : E < (z + 1) ^ 3)
    (hp_inj : ∀ i < m, ∀ j < m, p i = p j → i = j)
    (hp_pr : ∀ j < m, (p j).Prime ∧ z < p j)
    (hp_cov : ∀ q : ℕ, q.Prime → z < q → q ^ 2 ≤ E → ∃ j < m, p j = q)
    (hF : ∀ a ∈ F, a.Prime ∧ a ≤ E ∧ 2 ≤ E - a ∧
      (∀ q : ℕ, q.Prime → q ≤ z → ¬ q ∣ (E - a)))
    (hFne : F.Nonempty) (w B : ℕ → ℚ) (b_z : ℚ)
    (hw_anti : ∀ k < m, w (k + 1) ≤ w k) (hw_pos : 0 < w m)
    (hnorm_ub : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      partialSum (fun j => if p j ∣ E then (0 : ℚ) else
        ((F ∩ F.filter (fun a => p j ∣ (E - a) ∧ (p j) ^ 2 ≤ E - a)).card : ℚ)) k /
        (F.card : ℚ) ≤ b_z + B k) :
    let S : ℕ → Finset ℕ := fun j => F.filter (fun a => p j ∣ (E - a) ∧ (p j) ^ 2 ≤ E - a)
    let U_res : ℕ := ∑ j ∈ (Finset.range m).filter (fun j => p j ∣ E), (F ∩ S j).card
    let margin_tn : ℚ :=
      1 - b_z * (w 0 / w m) - B m + ∑ k ∈ Finset.range m, B (k + 1) * (fwdDiff w k / w m)
    U_res ≤ 2 ∧
    (F.card : ℚ) * margin_tn - (U_res : ℚ) ≤ ((F.filter (fun a => (E - a).Prime)).card : ℚ) ∧
    (F.card : ℚ) * margin_tn - 2 ≤ ((F.filter (fun a => (E - a).Prime)).card : ℚ) ∧
    ((U_res : ℚ) < (F.card : ℚ) * margin_tn → HasGoldbachPair E) ∧
    ((2 : ℚ) < (F.card : ℚ) * margin_tn → HasGoldbachPair E) := by
  intro S U_res margin_tn
  obtain ⟨a₀, ha₀⟩ := hFne
  have hE_pos : 0 < E := by
    have h1 := (hF a₀ ha₀).1.pos; have h2 := (hF a₀ ha₀).2.1; lia
  have hFpos : (0 : ℚ) < (F.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a₀, ha₀⟩)
  have hF_basic : ∀ a ∈ F, a.Prime ∧ a ≤ E := fun a ha => ⟨(hF a ha).1, (hF a ha).2.1⟩
  have hUres_le2 : U_res ≤ 2 :=
    (cubic_R2_total_resonant_cap_le_two F p hE_pos hcube hp_inj hp_pr hF_basic).2.2
  have hR2 := cubic_R2_exact_zero_overlap_and_witness_eq_sub F p hcube hp_inj hp_pr hp_cov hF
  have hsplit := (cubic_R2_resonant_self_header_cap F p hF_basic (m := m)).2
  set n_nr : ℕ → ℚ := fun j => if p j ∣ E then (0 : ℚ) else ((F ∩ S j).card : ℚ)
  set w_norm : ℕ → ℚ := fun k => w k / w m
  have hwn_anti : ∀ k < m, w_norm (k + 1) ≤ w_norm k := fun k hk =>
    div_le_div_of_nonneg_right (hw_anti k hk) hw_pos.le
  have hwn_m : w_norm m = 1 := div_self hw_pos.ne'
  have hwn_ge1 : ∀ j ≤ m, (1 : ℚ) ≤ w_norm j := by
    intro j hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
    induction d generalizing j with
    | zero => rw [Nat.add_zero] at hd; rw [← hd, hwn_m]
    | succ r ih => exact le_trans (ih (j + 1) (by lia) (by lia)) (hwn_anti j (by lia))
  have hscaled_ub : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      partialSum n_nr k ≤ (F.card : ℚ) * b_z + (F.card : ℚ) * B k := by
    intro k hk1 hkm
    have hk := (div_le_iff₀ hFpos).mp (hnorm_ub k hk1 hkm)
    linarith
  have habel := abel_sum_le_of_boundary_atom_upper_Q
    n_nr w_norm (fun k => (F.card : ℚ) * B k) ((F.card : ℚ) * b_z)
    m hm hwn_anti (by rw [hwn_m]; norm_num) hscaled_ub
  have hraw_le_w : (∑ j ∈ Finset.range m, n_nr j) ≤
      ∑ j ∈ Finset.range m, n_nr j * w_norm j :=
    Finset.sum_le_sum fun j hj => by
      have hnn : (0 : ℚ) ≤ n_nr j := by
        dsimp only [n_nr]; split_ifs
        · exact le_refl 0
        · exact Nat.cast_nonneg _
      have := hwn_ge1 j (Nat.le_of_lt (Finset.mem_range.mp hj)); nlinarith
  have hfwd_div : ∀ k : ℕ, fwdDiff w_norm k = fwdDiff w k / w m := fun k => by
    unfold fwdDiff; dsimp only [w_norm]; rw [sub_div]
  have hsum_pull : (∑ k ∈ Finset.range m, ((F.card : ℚ) * B (k + 1)) * fwdDiff w_norm k) =
      (F.card : ℚ) * ∑ k ∈ Finset.range m, B (k + 1) * (fwdDiff w k / w m) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hfwd_div k]; ring
  have hUnr_eq : (∑ j ∈ Finset.range m, n_nr j) =
      ∑ j ∈ (Finset.range m).filter (fun j => ¬ p j ∣ E), ((F ∩ S j).card : ℚ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [n_nr]; by_cases h : p j ∣ E <;> simp [h]
  have hUnr_le : (∑ j ∈ Finset.range m, n_nr j) ≤
      (F.card : ℚ) * (b_z * (w 0 / w m) + B m -
        ∑ k ∈ Finset.range m, B (k + 1) * (fwdDiff w k / w m)) := by
    have h1 := le_trans hraw_le_w habel
    rw [hwn_m, hsum_pull] at h1
    dsimp only [w_norm] at h1
    linarith
  have htot_Q : ((F.filter (fun a => (E - a).Prime)).card : ℚ) +
      (U_res : ℚ) + (∑ j ∈ Finset.range m, n_nr j) = (F.card : ℚ) := by
    rw [hUnr_eq]
    have hnat : (F.filter (fun a => (E - a).Prime)).card +
        (U_res + ∑ j ∈ (Finset.range m).filter (fun j => ¬ p j ∣ E), (F ∩ S j).card) = F.card := by
      have h1 := hR2.2.2.2.1
      rw [hsplit] at h1
      exact h1
    have hQ : (((F.filter (fun a => (E - a).Prime)).card +
        (U_res + ∑ j ∈ (Finset.range m).filter (fun j => ¬ p j ∣ E), (F ∩ S j).card) : ℕ) : ℚ) =
        (F.card : ℚ) := by exact_mod_cast hnat
    push_cast at hQ
    linarith
  have hW_ge_res : (F.card : ℚ) * margin_tn - (U_res : ℚ) ≤
      ((F.filter (fun a => (E - a).Prime)).card : ℚ) := by
    dsimp only [margin_tn]; linarith
  have hUresQ : (U_res : ℚ) ≤ 2 := by exact_mod_cast hUres_le2
  have hW_ge_2 : (F.card : ℚ) * margin_tn - 2 ≤
      ((F.filter (fun a => (E - a).Prime)).card : ℚ) := by linarith
  refine ⟨hUres_le2, hW_ge_res, hW_ge_2, fun hgt => ?_, fun hgt => ?_⟩
  · have hposQ : (0 : ℚ) < ((F.filter (fun a => (E - a).Prime)).card : ℚ) := by linarith
    exact hasGoldbachPair_of_filter_pos' hF_basic (Nat.cast_pos.mp hposQ)
  · have hposQ : (0 : ℚ) < ((F.filter (fun a => (E - a).Prime)).card : ℚ) := by linarith
    exact hasGoldbachPair_of_filter_pos' hF_basic (Nat.cast_pos.mp hposQ)

-- ============================================================================
-- Section 4: Batch 6 T2 — Pure-`ℚ` CRT Collision Enclosure & Odd-Lattice Spacing Cap
-- ============================================================================

/-- **Batch 6 T2 Pure-`ℚ` Square-Free Product Collision Enclosure (`GB-GUARD-12` Wide-Bank CRT):**
    For any finite index set `s` and nonnegative rational terms `a i ≥ 0`, with
    `C = ∏ i ∈ s, (1 + a i)` and `S = ∑ i ∈ s, a i`:
    1. `S ≤ C - 1`;
    2. `C - 1 ≤ S * C`;
    3. `C - 1 ≤ S * (1 + (C - 1) / 2)`;
    4. For any `D₂ ≥ 0` and upper cap `C ≤ C_cap`, the scaled pair potential satisfies
       `D₂ * (1 + S) ≤ D₂ * C ≤ D₂ * (1 + S * (1 + (C_cap - 1) / 2))`. -/
theorem squarefree_prod_sub_one_pincer_Q {ι : Type*} (s : Finset ι) (a : ι → ℚ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    let C : ℚ := ∏ i ∈ s, (1 + a i)
    let S : ℚ := ∑ i ∈ s, a i
    S ≤ C - 1 ∧
    C - 1 ≤ S * C ∧
    C - 1 ≤ S * (1 + (C - 1) / 2) ∧
    (∀ D₂ C_cap : ℚ, 0 ≤ D₂ → C ≤ C_cap →
      D₂ * (1 + S) ≤ D₂ * C ∧ D₂ * C ≤ D₂ * (1 + S * (1 + (C_cap - 1) / 2))) := by
  have hcore : ∀ t : Finset ι, (∀ i ∈ t, 0 ≤ a i) →
      (∑ i ∈ t, a i) ≤ (∏ i ∈ t, (1 + a i)) - 1 ∧
      (∏ i ∈ t, (1 + a i)) - 1 ≤ (∑ i ∈ t, a i) * (∏ i ∈ t, (1 + a i)) ∧
      (∏ i ∈ t, (1 + a i)) - 1 ≤
        (∑ i ∈ t, a i) * (1 + ((∏ i ∈ t, (1 + a i)) - 1) / 2) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; norm_num
    | insert i u hi ih =>
      intro hiu
      have hx : 0 ≤ a i := hiu i (Finset.mem_insert_self i u)
      have hu : ∀ j ∈ u, 0 ≤ a j := fun j hj => hiu j (Finset.mem_insert_of_mem hj)
      obtain ⟨h1, h2, h3⟩ := ih hu
      set C := ∏ j ∈ u, (1 + a j)
      set S := ∑ j ∈ u, a j
      have hS_nn : 0 ≤ S := Finset.sum_nonneg hu
      have hC_ge1 : 1 ≤ C := by linarith
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      refine ⟨by nlinarith, ?_, ?_⟩
      · have haux : 0 ≤ a i * (a i + S) * C :=
          mul_nonneg (mul_nonneg hx (by linarith)) (by linarith)
        nlinarith
      · have hmul2 : a i * (C - 1) ≤ a i * (S * C) := mul_le_mul_of_nonneg_left h2 hx
        have hsq : 0 ≤ a i ^ 2 * C := mul_nonneg (sq_nonneg _) (by linarith)
        nlinarith
  obtain ⟨h1, h2, h3⟩ := hcore s ha
  have hS_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha
  refine ⟨h1, h2, h3, fun D₂ C_cap hD₂ hcap => ?_⟩
  have hmid : (∏ i ∈ s, (1 + a i)) ≤
      1 + (∑ i ∈ s, a i) * (1 + (C_cap - 1) / 2) := by nlinarith
  exact ⟨by nlinarith, mul_le_mul_of_nonneg_left hmid hD₂⟩

/-- **Batch 6 T2 Odd-Lattice `2q` Residue-Class Spacing Cap:**
    For any odd modulus `q` (`q % 2 = 1`), odd anchor `a₀ ∈ [L, L + span]`, and finite set `D`
    of odd integers in `[L, L + span]`, distinct elements of `D` sharing a residue class modulo `q`
    are spaced by multiples of `2 * q`, so at most `span / (2 * q)` other addresses in `D`
    collide with `a₀` modulo `q`. -/
theorem odd_lattice_residue_class_spacing_cap (D : Finset ℕ) {q L span a₀ : ℕ}
    (hq_odd : q % 2 = 1)
    (ha₀ : L ≤ a₀ ∧ a₀ ≤ L + span ∧ a₀ % 2 = 1)
    (hD : ∀ b ∈ D, L ≤ b ∧ b ≤ L + span ∧ b % 2 = 1) :
    ((D.erase a₀).filter (fun b => b % q = a₀ % q)).card ≤ span / (2 * q) := by
  set hits := (D.erase a₀).filter (fun b => b % q = a₀ % q)
  set C := insert a₀ hits
  have ha₀_not : a₀ ∉ hits := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have hC_props : ∀ x ∈ C, L ≤ x ∧ x ≤ L + span ∧ x % 2 = 1 ∧ x % q = a₀ % q := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_hit
    · exact ⟨ha₀.1, ha₀.2.1, ha₀.2.2, rfl⟩
    · obtain ⟨hx_er, hx_mod⟩ := Finset.mem_filter.mp hx_hit
      have hx_D := hD x (Finset.mem_erase.mp hx_er).2
      exact ⟨hx_D.1, hx_D.2.1, hx_D.2.2, hx_mod⟩
  have hcop2q : Nat.Coprime 2 q := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hq_odd)
  have h2q_pos : 0 < 2 * q := by lia
  have hstep_dvd : ∀ x y : ℕ, x ≤ y → x % 2 = y % 2 → x % q = y % q → (2 * q) ∣ (y - x) := by
    intro x y hxy h2 hq
    have hd2 : 2 ∣ (y - x) := by
      have : (y - x) % 2 = 0 := by lia
      exact Nat.dvd_of_mod_eq_zero this
    have hdq : q ∣ (y - x) := by
      have hmeq : x ≡ y [MOD q] := hq
      have h1 : x + (y - x) ≡ x + 0 [MOD q] := by rw [Nat.add_sub_of_le hxy, add_zero]; exact hmeq.symm
      exact Nat.dvd_of_mod_eq_zero (Nat.ModEq.add_left_cancel' x h1)
    exact hcop2q.mul_dvd_of_dvd_of_dvd hd2 hdq
  have hinj : Set.InjOn (fun x => (x - L) / (2 * q)) (C : Set ℕ) := by
    intro x hx y hy heq
    have hxp := hC_props x hx
    have hyp := hC_props y hy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdvd : (2 * q) ∣ (y - x) :=
        hstep_dvd x y hlt.le (hxp.2.2.1.trans hyp.2.2.1.symm) (hxp.2.2.2.trans hyp.2.2.2.symm)
      have hge : 2 * q ≤ y - x := Nat.le_of_dvd (by lia) hdvd
      have hdiff : (x - L) + 2 * q ≤ y - L := by lia
      have hdiv_lt : (x - L) / (2 * q) + 1 ≤ (y - L) / (2 * q) := by
        calc (x - L) / (2 * q) + 1
            = ((x - L) + 2 * q) / (2 * q) := (Nat.add_div_right (x - L) h2q_pos).symm
          _ ≤ (y - L) / (2 * q) := Nat.div_le_div_right hdiff
      lia
    · have hdvd : (2 * q) ∣ (x - y) :=
        hstep_dvd y x hgt.le (hyp.2.2.1.trans hxp.2.2.1.symm) (hyp.2.2.2.trans hxp.2.2.2.symm)
      have hge : 2 * q ≤ x - y := Nat.le_of_dvd (by lia) hdvd
      have hdiff : (y - L) + 2 * q ≤ x - L := by lia
      have hdiv_lt : (y - L) / (2 * q) + 1 ≤ (x - L) / (2 * q) := by
        calc (y - L) / (2 * q) + 1
            = ((y - L) + 2 * q) / (2 * q) := (Nat.add_div_right (y - L) h2q_pos).symm
          _ ≤ (x - L) / (2 * q) := Nat.div_le_div_right hdiff
      lia
  have hmaps : C.image (fun x => (x - L) / (2 * q)) ⊆ Finset.range (span / (2 * q) + 1) := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    have hxp := hC_props x hx
    have hle : (x - L) / (2 * q) ≤ span / (2 * q) := Nat.div_le_div_right (by lia)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  have hcard_le : C.card ≤ span / (2 * q) + 1 := by
    calc C.card = (C.image (fun x => (x - L) / (2 * q))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (span / (2 * q) + 1)).card := Finset.card_le_card hmaps
      _ = span / (2 * q) + 1 := Finset.card_range _
  have hC_card : C.card = hits.card + 1 := Finset.card_insert_of_notMem ha₀_not
  lia

-- ============================================================================

#print axioms oddCarrier_card
#print axioms legendre_open_shell_sqrt_anchor_ratio_one
#print axioms legendre_open_shell_oddCarrier_eq
#print axioms oddCarrierHitIdx_lt
#print axioms oddCarrierHitIdx_dvd
#print axioms oddCarrierHitIdx_unique
#print axioms odd_carrier_guarded_pair_hit_eq_indicator
#print axioms legendre_exact_three_term_conditioning_phase_split_Q
#print axioms h1_bipartite_lower_bound_with_three_term_conditioning_split
#print axioms legendre_shell_multiples_card_eq_div_sub
#print axioms legendre_shell_multiples_eq_main_add_sawtooth_Q
#print axioms legendre_quadratic_sawtooth_cyclic_phase_arc_pincer
#print axioms leastNonnegBoundaryAtom_optimal
#print axioms cubic_R2_total_resonant_cap_le_two
#print axioms cubic_R2_goldbach_of_terminal_normalized_nonresonant_abel
#print axioms squarefree_prod_sub_one_pincer_Q
#print axioms odd_lattice_residue_class_spacing_cap

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OddCarrierConditioningAndBatch6Transfers
