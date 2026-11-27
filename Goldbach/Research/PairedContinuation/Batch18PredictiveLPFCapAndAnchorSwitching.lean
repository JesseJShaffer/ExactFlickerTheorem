module

public import Goldbach.Research.PairedContinuation.Batch17LegendreMomentPincerAndGoldbachCRTLadder

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch18PredictiveLPFCapAndAnchorSwitching

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch17LegendreMomentPincerAndGoldbachCRTLadder

@[expose] public section

/-!
# `G2.56` — Predictive LPF-Ownership Retention Cap, Reduced `F37` Congruence & Frozen-Partition Anchor Switching

Pure discrete `ℕ`/`ℤ` (`LAW-4` zero `ℝ`/`ℂ` imports, `< 900`L `LAW-5`-clean) formalizing Batch 18 `T4` & `T1`:
1. **`goldbach_predictive_firstOwner_lpf_cap_and_retention_gate`:** Disjoint small/tail LPF partition of blocked
   old winners `B_set`, predictive union cap `B_set.card ≤ B_head.card + ∑ p ∈ P_tail, U p`, and zero-oracle
   retention gate `B_head.card + ∑ U p < (W0 ∩ C).card → 0 < (W0 ∩ C).card - B_set.card ≤ W1.card`
   wired to `G2.55`'s exact balance `W1.card + K + B = W0.card + J + R`;
2. **`goldbach_reduced_f37_shift_congruence_exact`:** Exact reduced `F37` congruence
   `(A / g) * Δ ≡ s / g [MOD v / g] ↔ (A * Δ) ≡ s [MOD v]` (`g = gcd A v`), plus `k`-step lifting
   avoiding large modular inverses;
3. **`legendre_frozenPartition_anchor_switching_and_60060_tie`:** Exact frozen-partition anchor switching law
   `V_A - V_B = ∑ w_e (G(D_A e) - G(D_B e)) - s_A`, two-sided bracket, and all-scale `60,060 ∣ S` 5-anchor tie
   (`210, 420, 2310, 4620, 60060`).
-/

-- ============================================================================
-- SECTION 1: PREDICTIVE FIRST-OWNER LPF CAP & MOVING-CARRIER RETENTION GATE
-- ============================================================================

/-- **Predictive First-Owner LPF Retention Gate (`G2.56.1`):**
    Without reading destination primality labels, if small-LPF head blocks `B_head` are separated
    from tail blocks `B_tail` owned disjointly by primes `p ∈ P_tail` with per-prime predictive cap
    `(B_tail.filter (fun a => lpf a = p)).card ≤ U p`, then `B_set.card ≤ B_head.card + ∑ U p`;
    whenever this predictive ceiling stays strictly below `H = (W0 ∩ C).card`, positive old-donor
    survival `0 < H - B_set.card ≤ W1.card` holds unconditionally alongside `W1 + K + B = W0 + J + R`. -/
theorem goldbach_predictive_firstOwner_lpf_cap_and_retention_gate
    (W0 W1 C P_tail : Finset ℕ) (lpf U : ℕ → ℕ) (y : ℕ)
    (h_tail_map : ∀ a ∈ ((W0 ∩ C) \ (W1 ∩ C)).filter (fun a => y < lpf a), lpf a ∈ P_tail)
    (h_tail_cap : ∀ p ∈ P_tail,
      ((((W0 ∩ C) \ (W1 ∩ C)).filter (fun a => y < lpf a)).filter (fun a => lpf a = p)).card ≤ U p) :
    let H : ℕ := (W0 ∩ C).card
    let B_set : Finset ℕ := (W0 ∩ C) \ (W1 ∩ C)
    let B_head : Finset ℕ := B_set.filter (fun a => lpf a ≤ y)
    let B_tail : Finset ℕ := B_set.filter (fun a => y < lpf a)
    B_set.card = B_head.card + B_tail.card ∧
    B_tail.card ≤ ∑ p ∈ P_tail, U p ∧
    B_set.card ≤ B_head.card + ∑ p ∈ P_tail, U p ∧
    (B_head.card + ∑ p ∈ P_tail, U p < H →
      0 < H - B_set.card ∧ H - B_set.card ≤ W1.card) ∧
    W1.card + (W0 \ C).card + B_set.card =
      W0.card + (W1 \ C).card + ((W1 ∩ C) \ (W0 ∩ C)).card := by
  intro H B_set B_head B_tail
  have hpart : B_head.card + B_tail.card = B_set.card := by
    have hunion : B_head ∪ B_tail = B_set := by
      ext a; simp only [B_head, B_tail, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (h | h) <;> exact h.1
      · intro ha
        by_cases hle : lpf a ≤ y
        · exact Or.inl ⟨ha, hle⟩
        · exact Or.inr ⟨ha, Nat.lt_of_not_le hle⟩
    have hdisj : Disjoint B_head B_tail := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [B_head, B_tail, Finset.mem_filter] at ha1 ha2
      lia
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hfib : B_tail.card = ∑ p ∈ P_tail, (B_tail.filter (fun a => lpf a = p)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro ha
        exact ⟨lpf a, h_tail_map a ha, ha, rfl⟩
      · rintro ⟨p, _, ha, _⟩
        exact ha
    · intro p _ q _ hpq
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a hap haq
      simp only [Finset.mem_filter] at hap haq
      exact hpq (hap.2.symm.trans haq.2)
  have htail_le : B_tail.card ≤ ∑ p ∈ P_tail, U p := by
    rw [hfib]
    exact Finset.sum_le_sum h_tail_cap
  have hB_le : B_set.card ≤ B_head.card + ∑ p ∈ P_tail, U p := by lia
  have hret : B_head.card + ∑ p ∈ P_tail, U p < H → 0 < H - B_set.card ∧ H - B_set.card ≤ W1.card := by
    intro hlt
    have hsub : (W0 ∩ C) \ B_set = (W0 ∩ C) ∩ (W1 ∩ C) := by
      ext a; simp only [B_set, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hcard_inter : ((W0 ∩ C) ∩ (W1 ∩ C)).card = (W0 ∩ C).card - B_set.card := by
      have h1 := Finset.card_sdiff_add_card_inter (W0 ∩ C) B_set
      have h2 : (W0 ∩ C) ∩ B_set = B_set := Finset.inter_eq_right.mpr Finset.sdiff_subset
      rw [hsub, h2] at h1
      lia
    have hle_W1 : (W0 ∩ C).card - B_set.card ≤ W1.card := by
      rw [← hcard_inter]
      exact Finset.card_le_card (Finset.inter_subset_right.trans Finset.inter_subset_left)
    exact ⟨by dsimp only [H]; lia, by dsimp only [H]; exact hle_W1⟩
  have hbal := goldbach_factorial_shift_divisor_block_extinction_and_balance.1 W0 W1 C
  exact ⟨hpart.symm, htail_le, hB_le, hret, hbal⟩

-- ============================================================================
-- SECTION 2: REDUCED `F37` SHIFT CONGRUENCE WITHOUT LARGE MODULAR INVERSE
-- ============================================================================

/-- **Exact Reduced `F37` Shift Congruence (`G2.56.2`):**
    For `g = Nat.gcd A v` with `g ∣ s` (`0 < v`), solving `(A / g) * Δ ≡ s / g [MOD v / g]`
    is equivalent to `(A * Δ) ≡ s [MOD v]`; and any witness `k` with `(A / g) ∣ s / g + k * (v / g)`
    gives `Δ = (s / g + k * (v / g)) / (A / g)` solving `A * Δ ≡ s [MOD v]` directly. -/
theorem goldbach_reduced_f37_shift_congruence_exact
    (A s v Δ : ℕ) (hv : 0 < v) (hgs : Nat.gcd A v ∣ s) :
    let g := Nat.gcd A v
    let A' := A / g
    let s' := s / g
    let T := v / g
    (0 < g ∧ g * A' = A ∧ g * s' = s ∧ g * T = v ∧ Nat.Coprime A' T) ∧
    ((A' * Δ) % T = s' % T ↔ (A * Δ) % v = s % v) ∧
    (∀ k : ℕ, A' ∣ s' + k * T →
      (A * ((s' + k * T) / A')) % v = s % v) := by
  intro g A' s' T
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right A hv
  have hgA : g * A' = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A v)
  have hgs_eq : g * s' = s := Nat.mul_div_cancel' hgs
  have hgv : g * T = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right A v)
  have hcop : Nat.Coprime A' T := by
    have hcop_sym := Nat.coprime_div_gcd_div_gcd hg_pos
    exact hcop_sym
  have hequiv_all : ∀ x : ℕ, (A' * x) % T = s' % T ↔ (A * x) % v = s % v := fun x => by
    have hmodL : (A * x) % v = g * ((A' * x) % T) := by
      rw [← hgA, ← hgv, mul_assoc, Nat.mul_mod_mul_left]
    have hmodR : s % v = g * (s' % T) := by
      rw [← hgs_eq, ← hgv, Nat.mul_mod_mul_left]
    rw [hmodL, hmodR]
    exact ⟨fun h => by rw [h], fun h => Nat.eq_of_mul_eq_mul_left hg_pos h⟩
  have hstep : ∀ k : ℕ, A' ∣ s' + k * T →
      (A * ((s' + k * T) / A')) % v = s % v := by
    intro k hk
    have hm : (A' * ((s' + k * T) / A')) % T = s' % T := by
      rw [Nat.mul_div_cancel' hk, Nat.add_mul_mod_self_right]
    exact (hequiv_all _).mp hm
  exact ⟨⟨hg_pos, hgA, hgs_eq, hgv, hcop⟩, hequiv_all Δ, hstep⟩

-- ============================================================================
-- SECTION 3: FROZEN-PARTITION ANCHOR SWITCHING LAW & `60,060 ∣ S` 5-ANCHOR TIE
-- ============================================================================

/-- **Whole-Shell Frozen-Partition Anchor Switching Law & `60,060 ∣ S` Tie (`G2.56.3`):**
    1. For ANY optimal partition `piB` of a reference anchor `B` (`V_B = C_B(piB)`), with anchor `A`'s
       frozen cost `C_A(piB)` and reoptimization saving `s_A = C_A(piB) - V_A ≥ 0`,
       `V_A - V_B = (∑ e ∈ piB, w e * (G (D_A e) - G (D_B e))) - s_A`;
    2. Symmetrically, freezing `piA` gives a two-sided bracket around `V_A - V_B`;
    3. All-scale `60,060 ∣ S` 5-anchor tie: for every `A ∈ {210, 420, 2310, 4620, 60060}`,
       `(S^2 + 1) % A = 1`, giving identical odd-address offsets and full anchor ties. -/
theorem legendre_frozenPartition_anchor_switching_and_60060_tie :
    (∀ {ι : Type*} (piB : Finset ι) (w : ι → ℤ) (G : ℕ → ℤ) (D_A D_B : ι → ℕ)
      (V_A V_B s_A : ℤ),
      V_B = ∑ e ∈ piB, w e * G (D_B e) →
      V_A + s_A = ∑ e ∈ piB, w e * G (D_A e) →
      V_A - V_B = (∑ e ∈ piB, w e * (G (D_A e) - G (D_B e))) - s_A) ∧
    (∀ (C_A_piB C_B_piA V_A V_B s_A s_B : ℤ),
      V_A + s_A = C_A_piB → V_B + s_B = C_B_piA → 0 ≤ s_A → 0 ≤ s_B →
      (V_A - C_B_piA ≤ V_A - V_B ∧ V_A - V_B ≤ C_A_piB - V_B) ∧
      ((C_A_piB - V_B) - (V_A - C_B_piA) = s_A + s_B)) ∧
    (∀ S A : ℕ, 60060 ∣ S → A ∈ ({210, 420, 2310, 4620, 60060} : Finset ℕ) →
      1 < A ∧ (S ^ 2 + 1) % A = 1) := by
  refine ⟨fun {ι} piB w G D_A D_B V_A V_B s_A hVB hVA => ?_,
    fun C_A_piB C_B_piA V_A V_B s_A s_B h1 h2 hsA hsB => ?_,
    fun S A hS hA => ?_⟩
  · have hsum : ∑ e ∈ piB, w e * (G (D_A e) - G (D_B e)) =
        (∑ e ∈ piB, w e * G (D_A e)) - (∑ e ∈ piB, w e * G (D_B e)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    linarith
  · refine ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · have hA_props : 1 < A ∧ A ∣ 60060 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, ⟨286, by norm_num⟩⟩
      · exact ⟨by norm_num, ⟨143, by norm_num⟩⟩
      · exact ⟨by norm_num, ⟨26, by norm_num⟩⟩
      · exact ⟨by norm_num, ⟨13, by norm_num⟩⟩
      · exact ⟨by norm_num, ⟨1, by norm_num⟩⟩
    have hAS : A ∣ S := dvd_trans hA_props.2 hS
    have hAS2 : A ∣ S ^ 2 := dvd_trans hAS (dvd_pow_self S (by norm_num))
    rcases hAS2 with ⟨q, hq⟩
    rw [hq, Nat.mul_add_mod]
    exact ⟨hA_props.1, Nat.mod_eq_of_lt hA_props.1⟩

end

#print axioms goldbach_predictive_firstOwner_lpf_cap_and_retention_gate
#print axioms goldbach_reduced_f37_shift_congruence_exact
#print axioms legendre_frozenPartition_anchor_switching_and_60060_tie

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch18PredictiveLPFCapAndAnchorSwitching
