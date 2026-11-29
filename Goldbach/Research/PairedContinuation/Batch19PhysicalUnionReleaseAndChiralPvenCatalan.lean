module

public import Goldbach.Research.PairedContinuation.Batch18PredictiveLPFCapAndAnchorSwitching
public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch19PhysicalUnionReleaseAndChiralPvenCatalan

open scoped BigOperators
open ExactFlickerTheorem.Topologies.CoordinateGridTopology
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch17LegendreMomentPincerAndGoldbachCRTLadder
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch18PredictiveLPFCapAndAnchorSwitching

@[expose] public section

/-!
# `G2.57` — Physical-Union Bucket Cap, Head-Rough Pven Filtering & Chiral-Split `W^±` Catalan Shell Meter

Pure discrete `ℕ`/`ℤ`/`ℚ` (`LAW-4` zero `ℝ`/`ℂ`/`Analysis` imports, `< 900`L `LAW-5`-clean):
1. **`goldbach_physicalUnion_bucketCap_and_headRough_pven_release`:**
   - Physical-address deduplicated union & bucket occupancy cap
     `B_tail.card ≤ ∑ b ∈ Buckets, min (headCount b) (tailOffer b) ≤ ∑ p ∈ P_tail, U p`,
     plus uniform `(eps, delta)` relative reserve `delta * eps * H ≤ H_rem - B_tail.card`;
   - General head-rough Pven cofactor filtering: for `n ≥ 2` and `y < n.minFac`, factoring `n = p * q`
     (`p = n.minFac`) yields `q = 1 ∨ p ≤ q`, `¬ n.Prime → p ≤ q`, and `∀ r ≤ y, r.Prime → ¬ r ∣ q`;
   - Exact overflow-free `18!` reduced `F37` quotient/remainder transport
     `k * (T / m) + (b + k * (T % m)) / m = (b + k * T) / m`.
2. **`legendre_guarded_indicator_exact_support_pincer_and_leg_guard05`:**
   - Guarded `(1 - A)(1 - B)` indicator & `π_shell = T - |supp A| - |supp B| + |supp (A B)|`;
   - `#150`-style rational support pincer `s_- ≤ |supp| ≤ s_+` on `b_max`-bounded fibers with exact
     collapse `2 * supp = 3 * Q - L` when `b_max ≤ 2`;
   - Whole-shell singleton-rank Burau DP monotonicity & formal `LEG-GUARD-05`.
3. **`chiralSplit_pven_catalan_shellMeter_squareImmunity_and_dualTelescope`:**
   - Pure-`ℚ` chiral-split Catalan weights `W^+_τ` (`n % 4 = 1`) & `W^-_τ` (`n % 4 = 3`) obeying
     `W^+ + W^- = A`, `W^+ - W^- = W`, plus `100%` square-immunity in `W^-` (`(T^2) % 4 ≠ 3`);
   - Exact zero-cancellation `2 × 2` chiral Pven convolution (`q % 4 = 1` preserves lane, `q % 4 = 3` swaps);
   - Per-lane existence & strict `ℚ` sandwiches `(a/b)^2 * piHat ≤ pi_r ≤ (b/a)^2 * piHat`, plus
     exact dual `(2k + 1)` quadratic-shell chiral telescopes recovering `π_odd` and `Δ_4` on `(a, b]`
     and Goldbach mod-4 chiral arm alignment (`E % 4 = 0 ⇒ W^+ ↔ W^-`, `E % 4 = 2 ⇒ W^± ↔ W^±`).
-/

-- ============================================================================
-- SECTION 1: PHYSICAL-UNION BUCKET CAP, HEAD-ROUGH PVEN & 18! F37 TRANSPORT
-- ============================================================================

private lemma card_fibers_le_sum {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset α) (B : Finset β)
    (key : α → β) (cap : β → ℕ)
    (h_mem : ∀ x ∈ S, key x ∈ B)
    (h_cap : ∀ b ∈ B, (S.filter (fun x => key x = b)).card ≤ cap b) :
    S.card ≤ ∑ b ∈ B, cap b := by
  have hfib : S.card = ∑ b ∈ B, (S.filter (fun x => key x = b)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hx => ⟨key x, h_mem x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
    · intro b _ c _ hbc
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hxb hxc
      simp only [Finset.mem_filter] at hxb hxc
      exact hbc (hxb.2.symm.trans hxc.2)
  rw [hfib]
  exact Finset.sum_le_sum h_cap

/-- **Physical-Address Deduplicated Bucket Cap, General Head-Rough Pven Cofactor Filtering
    & Overflow-Free `18!` Reduced `F37` Transport (`G2.57.1`):** -/
theorem goldbach_physicalUnion_bucketCap_and_headRough_pven_release :
    (∀ {β : Type*} [DecidableEq β] (B_tail H_set : Finset ℕ) (Buckets P_tail : Finset β)
      (bucketOf : ℕ → β) (headCount tailOffer : β → ℕ) (offerByPrime : β → β → ℕ)
      (U_p : β → ℕ),
      B_tail ⊆ H_set →
      (∀ a ∈ B_tail, bucketOf a ∈ Buckets) →
      (∀ b ∈ Buckets, (H_set.filter (fun a => bucketOf a = b)).card ≤ headCount b) →
      (∀ b ∈ Buckets, (B_tail.filter (fun a => bucketOf a = b)).card ≤ tailOffer b) →
      (∀ b ∈ Buckets, tailOffer b ≤ ∑ p ∈ P_tail, offerByPrime b p) →
      (∀ p ∈ P_tail, ∑ b ∈ Buckets, offerByPrime b p ≤ U_p p) →
      B_tail.card ≤ ∑ b ∈ Buckets, min (headCount b) (tailOffer b) ∧
      ∑ b ∈ Buckets, min (headCount b) (tailOffer b) ≤ ∑ p ∈ P_tail, U_p p) ∧
    (∀ (H H_rem B_tail U_star : ℕ) (eps delta : ℚ),
      0 ≤ eps → 0 ≤ delta →
      B_tail ≤ U_star → U_star ≤ H_rem →
      eps * (H : ℚ) ≤ (H_rem : ℚ) →
      (U_star : ℚ) ≤ (1 - delta) * (H_rem : ℚ) →
      delta * eps * (H : ℚ) ≤ ((H_rem - B_tail : ℕ) : ℚ)) ∧
    (∀ (n y : ℕ), 2 ≤ n → y < n.minFac →
      let p := n.minFac
      let q := n / p
      n = p * q ∧ (q = 1 ∨ p ≤ q) ∧ (¬ n.Prime → p ≤ q) ∧
      (∀ r : ℕ, r.Prime → r ≤ y → ¬ r ∣ q)) ∧
    (∀ (k T b m : ℕ), 0 < m → k * (T / m) + (b + k * (T % m)) / m = (b + k * T) / m) := by
  refine ⟨fun {β} _ B_tail H_set Buckets P_tail bucketOf headCount tailOffer offerByPrime U_p
      hsub hmem hhead hoffer hsum hUp => ?_,
    fun H H_rem B_tail U_star eps delta heps hdel hBU hUH h1 h2 => ?_,
    fun n y hn2 hy => ?_,
    fun k T b m hm => ?_⟩
  · have hmin : B_tail.card ≤ ∑ b ∈ Buckets, min (headCount b) (tailOffer b) := by
      refine card_fibers_le_sum B_tail Buckets bucketOf (fun b => min (headCount b) (tailOffer b)) hmem ?_
      intro b hb
      refine le_min ?_ (hoffer b hb)
      exact (Finset.card_le_card fun a ha => by
        simp only [Finset.mem_filter] at ha ⊢
        exact ⟨hsub ha.1, ha.2⟩).trans (hhead b hb)
    have hupper : ∑ b ∈ Buckets, min (headCount b) (tailOffer b) ≤ ∑ p ∈ P_tail, U_p p := by
      calc ∑ b ∈ Buckets, min (headCount b) (tailOffer b)
          ≤ ∑ b ∈ Buckets, tailOffer b := Finset.sum_le_sum fun b _ => min_le_right _ _
        _ ≤ ∑ b ∈ Buckets, ∑ p ∈ P_tail, offerByPrime b p := Finset.sum_le_sum hsum
        _ = ∑ p ∈ P_tail, ∑ b ∈ Buckets, offerByPrime b p := Finset.sum_comm
        _ ≤ ∑ p ∈ P_tail, U_p p := Finset.sum_le_sum hUp
    exact ⟨hmin, hupper⟩
  · have hcast : ((H_rem - B_tail : ℕ) : ℚ) = (H_rem : ℚ) - (B_tail : ℚ) := by
      exact_mod_cast Nat.cast_sub (le_trans hBU hUH)
    have hBQ : (B_tail : ℚ) ≤ (U_star : ℚ) := by exact_mod_cast hBU
    rw [hcast]
    have hstep1 : delta * (H_rem : ℚ) ≤ (H_rem : ℚ) - (U_star : ℚ) := by linarith
    have hstep2 : delta * (eps * (H : ℚ)) ≤ delta * (H_rem : ℚ) :=
      mul_le_mul_of_nonneg_left h1 hdel
    linarith [show delta * eps * (H : ℚ) = delta * (eps * (H : ℚ)) by ring]
  · intro p q
    have hpdvd : p ∣ n := Nat.minFac_dvd n
    have hpq : n = p * q := (Nat.mul_div_cancel' hpdvd).symm
    have hp_pr : p.Prime := Nat.minFac_prime (by lia)
    have hcomp_le : ¬ n.Prime → p ≤ q := fun hnp => by
      have hsq : p * p ≤ n := by
        rw [← sq]
        dsimp only [p]
        exact Nat.minFac_sq_le_self (by lia) hnp
      exact (Nat.le_div_iff_mul_le hp_pr.pos).mpr hsq
    have hq_dich : q = 1 ∨ p ≤ q := by
      by_cases hpr : n.Prime
      · left
        have hpn : p = n := by dsimp only [p]; exact hpr.minFac_eq
        dsimp only [q]; rw [hpn, Nat.div_self (by lia)]
      · right; exact hcomp_le hpr
    have hno_small : ∀ r : ℕ, r.Prime → r ≤ y → ¬ r ∣ q := fun r hr hry hrq => by
      have hrn : r ∣ n := dvd_trans hrq ⟨p, by rw [hpq, mul_comm]⟩
      have hpr_le : p ≤ r := Nat.minFac_le_of_dvd hr.two_le hrn
      lia
    exact ⟨hpq, hq_dich, hcomp_le, hno_small⟩
  · have hT : T = m * (T / m) + T % m := (Nat.div_add_mod T m).symm
    conv_rhs => rw [hT, mul_add, ← add_assoc, add_comm b (k * (m * (T / m))),
      show k * (m * (T / m)) = m * (k * (T / m)) by ring, add_assoc]
    rw [Nat.mul_add_div hm]

-- ============================================================================
-- SECTION 2: LEGENDRE GUARDED `(1 - A)(1 - B)` PINCER & BURAU DP (`G2.57.2`)
-- ============================================================================

private lemma pincer_weighted_sum_sq_ge {α : Type*} (S : Finset α) (w : α → ℕ)
    (hw1 : ∀ x ∈ S, 1 ≤ w x) :
    (∑ x ∈ S, w x) ^ 2 ≤ S.card * ∑ x ∈ S, (w x) ^ 2 ∧
    ∀ (b : ℕ), (∀ x ∈ S, w x ≤ b) →
      (∑ x ∈ S, (w x) ^ 2) - (∑ x ∈ S, w x) ≤ b * ((∑ x ∈ S, w x) - S.card) ∧
      2 * ((∑ x ∈ S, w x) - S.card) ≤ (∑ x ∈ S, (w x) ^ 2) - (∑ x ∈ S, w x) ∧
      (b ≤ 2 → 2 * ((∑ x ∈ S, w x) - S.card) = (∑ x ∈ S, (w x) ^ 2) - (∑ x ∈ S, w x)) := by
  have hcs : (∑ x ∈ S, w x) ^ 2 ≤ S.card * ∑ x ∈ S, (w x) ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ x ∈ S, ∑ y ∈ S, ((w x : ℤ) - (w y : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∀ x ∈ S, ∑ y ∈ S, ((w x : ℤ) - (w y : ℤ)) ^ 2 =
        (S.card : ℤ) * (w x : ℤ) ^ 2 + (∑ y ∈ S, (w y : ℤ) ^ 2) - 2 * (w x : ℤ) * ∑ y ∈ S, (w y : ℤ) := fun x _ => by
      have hsq : ∀ y ∈ S, ((w x : ℤ) - (w y : ℤ)) ^ 2 = (w x : ℤ) ^ 2 + (w y : ℤ) ^ 2 - 2 * (w x : ℤ) * (w y : ℤ) :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    have htot : ∑ x ∈ S, ∑ y ∈ S, ((w x : ℤ) - (w y : ℤ)) ^ 2 =
        2 * (S.card : ℤ) * (∑ x ∈ S, (w x : ℤ) ^ 2) - 2 * (∑ x ∈ S, (w x : ℤ)) ^ 2 := by
      rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hmul2 : ∑ x ∈ S, 2 * (w x : ℤ) * ∑ y ∈ S, (w y : ℤ) =
          (2 * ∑ y ∈ S, (w y : ℤ)) * ∑ x ∈ S, (w x : ℤ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hmul2]; ring
    have hleZ : (∑ x ∈ S, (w x : ℤ)) ^ 2 ≤ (S.card : ℤ) * ∑ x ∈ S, (w x : ℤ) ^ 2 := by linarith
    exact_mod_cast hleZ
  refine ⟨hcs, fun b hwb => ?_⟩
  have hsum_le : S.card ≤ ∑ x ∈ S, w x := by
    simpa [Finset.sum_const, nsmul_eq_mul, mul_one] using Finset.sum_le_sum hw1
  have hsq_ge : ∑ x ∈ S, w x ≤ ∑ x ∈ S, (w x) ^ 2 :=
    Finset.sum_le_sum fun x hx => by
      have h1 := hw1 x hx
      nlinarith
  have hterm_ub : ∀ x ∈ S, (w x) ^ 2 - w x ≤ b * (w x - 1) := fun x hx => by
    have h1 := hw1 x hx; have hb := hwb x hx
    zify [h1, hb, show w x ≤ (w x) ^ 2 by nlinarith]
    nlinarith
  have hterm_lb : ∀ x ∈ S, 2 * (w x - 1) ≤ (w x) ^ 2 - w x := fun x hx => by
    have h1 := hw1 x hx
    zify [h1, show w x ≤ (w x) ^ 2 by nlinarith]
    nlinarith [(show ((w x : ℤ) - 1) * ((w x : ℤ) - 2) ≥ 0 by
      rcases eq_or_lt_of_le h1 with h | h
      · rw [← h]; norm_num
      · exact mul_nonneg (by lia) (by lia))]
  have hsum_sub_eq : ∑ x ∈ S, ((w x) ^ 2 - w x) = (∑ x ∈ S, (w x) ^ 2) - (∑ x ∈ S, w x) := by
    have hle : ∀ x ∈ S, w x ≤ (w x) ^ 2 := fun x hx => by have := hw1 x hx; nlinarith
    zify [Finset.sum_le_sum hle]
    have h1 : ∀ x ∈ S, (((w x) ^ 2 - w x : ℕ) : ℤ) = (w x : ℤ) ^ 2 - (w x : ℤ) := fun x hx => by
      exact_mod_cast Nat.cast_sub (hle x hx)
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
  have hsum_w1_eq : ∑ x ∈ S, (w x - 1) = (∑ x ∈ S, w x) - S.card := by
    zify [hsum_le]
    have hrew : ∀ x ∈ S, ((w x - 1 : ℕ) : ℤ) = (w x : ℤ) - 1 := fun x hx => by
      exact_mod_cast Nat.cast_sub (hw1 x hx)
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hub : (∑ x ∈ S, (w x) ^ 2) - (∑ x ∈ S, w x) ≤ b * ((∑ x ∈ S, w x) - S.card) := by
    rw [← hsum_sub_eq, ← hsum_w1_eq, Finset.mul_sum]
    exact Finset.sum_le_sum hterm_ub
  have hlb : 2 * ((∑ x ∈ S, w x) - S.card) ≤ (∑ x ∈ S, (w x) ^ 2) - (∑ x ∈ S, w x) := by
    rw [← hsum_sub_eq, ← hsum_w1_eq, Finset.mul_sum]
    exact Finset.sum_le_sum hterm_lb
  have hcoll : b ≤ 2 → 2 * ((∑ x ∈ S, w x) - S.card) = (∑ x ∈ S, (w x) ^ 2) - (∑ x ∈ S, w x) := fun hb2 => by
    have hle2 : (∑ x ∈ S, ((w x) ^ 2 - w x)) ≤ ∑ x ∈ S, b * (w x - 1) := Finset.sum_le_sum hterm_ub
    rw [hsum_sub_eq, ← Finset.mul_sum, hsum_w1_eq] at hle2
    have hub2 : (∑ x ∈ S, (w x) ^ 2) - (∑ x ∈ S, w x) ≤ 2 * ((∑ x ∈ S, w x) - S.card) :=
      hle2.trans (Nat.mul_le_mul_right _ hb2)
    lia
  exact ⟨hub, hlb, hcoll⟩

/-- **Legendre Guarded `(1 - A)(1 - B)` Indicator, `#150` Rational Support Pincer,
    Burau DP Monotonicity & Formal `LEG-GUARD-05` (`G2.57.2`):** -/
theorem legendre_guarded_indicator_exact_support_pincer_and_leg_guard05 :
    (∀ (T_set : Finset ℕ) (A B : ℕ → ℕ) (isPrime : ℕ → Prop) [DecidablePred isPrime],
      (∀ n ∈ T_set, A n ≤ 1 ∧ B n ≤ 1) →
      (∀ n ∈ T_set, isPrime n ↔ A n = 0 ∧ B n = 0) →
      (∀ n ∈ T_set, (1 - (A n : ℤ)) * (1 - (B n : ℤ)) = if isPrime n then 1 else 0) ∧
      ((T_set.filter isPrime).card : ℤ) =
        (T_set.card : ℤ) - ((T_set.filter (fun n => A n ≠ 0)).card : ℤ) -
          ((T_set.filter (fun n => B n ≠ 0)).card : ℤ) +
          ((T_set.filter (fun n => A n ≠ 0 ∧ B n ≠ 0)).card : ℤ)) ∧
    (∀ (U : Finset ℕ) (w : ℕ → ℕ) (b_max : ℕ),
      (∀ n ∈ U, w n ≤ b_max) →
      let S := U.filter (fun n => 0 < w n)
      let Q := ∑ n ∈ U, w n
      let L := ∑ n ∈ U, (w n) ^ 2
      let supp := S.card
      Q ≤ b_max * supp ∧ Q ^ 2 ≤ supp * L ∧
      L - Q ≤ b_max * (Q - supp) ∧ 2 * (Q - supp) ≤ L - Q ∧
      (b_max ≤ 2 → 2 * supp = 3 * Q - L)) ∧
    (∀ (r₁ r₂ Gcap : ℕ → ℕ) (m k : ℕ),
      (∀ i, r₁ i ≤ r₂ i) → wholeShellDP r₁ Gcap m k ≤ wholeShellDP r₂ Gcap m k) ∧
    (∃ (T Q_A L_A Q_B L_B Q_AB L_AB : ℕ),
      2 * Q_A - (L_A - Q_A) ≤ 2 * Q_A ∧
      (T : ℤ) - (Q_A : ℤ) - (Q_B : ℤ) + (Q_AB : ℤ) = 0 ∧
      L_A = Q_A ∧ L_B = Q_B ∧ L_AB = Q_AB ∧ 0 < T) := by
  refine ⟨fun T_set A B isPrime _ h01 hiff => ?_,
    fun U w b_max hwb => ?_,
    fun r₁ r₂ Gcap m k hle => ?_,
    ⟨4, 2, 2, 2, 2, 0, 0, by norm_num, by norm_num, rfl, rfl, rfl, by norm_num⟩⟩
  · have hpt : ∀ n ∈ T_set, (1 - (A n : ℤ)) * (1 - (B n : ℤ)) = if isPrime n then 1 else 0 := fun n hn => by
      obtain ⟨hA, hB⟩ := h01 n hn
      have hp := hiff n hn
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hA with hA0 | hA1 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hB with hB0 | hB1
      · have : isPrime n := hp.mpr ⟨hA0, hB0⟩
        simp [hA0, hB0, this]
      · have : ¬ isPrime n := fun h => by have := (hp.mp h).2; lia
        simp [hA0, hB1, this]
      · have : ¬ isPrime n := fun h => by have := (hp.mp h).1; lia
        simp [hA1, hB0, this]
      · have : ¬ isPrime n := fun h => by have := (hp.mp h).1; lia
        simp [hA1, hB1, this]
    refine ⟨hpt, ?_⟩
    have hsum_pt : (∑ n ∈ T_set, ((1 - (A n : ℤ)) * (1 - (B n : ℤ)))) =
        ((T_set.filter isPrime).card : ℤ) := by
      rw [Finset.sum_congr rfl hpt, Finset.sum_boole]
    have hA_ind : ∀ n ∈ T_set, (A n : ℤ) = if A n ≠ 0 then 1 else 0 := fun n hn => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (h01 n hn).1 with h | h <;> simp [h]
    have hB_ind : ∀ n ∈ T_set, (B n : ℤ) = if B n ≠ 0 then 1 else 0 := fun n hn => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (h01 n hn).2 with h | h <;> simp [h]
    have hAB_ind : ∀ n ∈ T_set, (A n : ℤ) * (B n : ℤ) = if (A n ≠ 0 ∧ B n ≠ 0) then 1 else 0 := fun n hn => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (h01 n hn).1 with hA | hA <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (h01 n hn).2 with hB | hB <;>
        simp [hA, hB]
    rw [← hsum_pt]
    have hexp : ∀ n ∈ T_set, (1 - (A n : ℤ)) * (1 - (B n : ℤ)) =
        1 - (A n : ℤ) - (B n : ℤ) + (A n : ℤ) * (B n : ℤ) := fun _ _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.sum_congr rfl hA_ind, Finset.sum_congr rfl hB_ind, Finset.sum_congr rfl hAB_ind,
      Finset.sum_boole, Finset.sum_boole, Finset.sum_boole]
  · dsimp only
    let S := U.filter (fun n => 0 < w n)
    let Q := ∑ n ∈ U, w n
    let L := ∑ n ∈ U, (w n) ^ 2
    let supp := S.card
    have hw1 : ∀ n ∈ S, 1 ≤ w n := fun n hn => (Finset.mem_filter.mp hn).2
    have hQ_eq : Q = ∑ n ∈ S, w n := by
      dsimp only [Q, S]
      symm
      exact Finset.sum_filter_of_ne (p := fun n => 0 < w n) fun n _ hnz => Nat.pos_of_ne_zero hnz
    have hL_eq : L = ∑ n ∈ S, (w n) ^ 2 := by
      dsimp only [L, S]
      symm
      exact Finset.sum_filter_of_ne (p := fun n => 0 < w n) fun n _ hnz =>
        Nat.pos_of_ne_zero fun hw0 => hnz (by rw [hw0]; norm_num)
    have hQ_ub : Q ≤ b_max * supp := by
      rw [hQ_eq, mul_comm b_max supp]
      change ∑ n ∈ S, w n ≤ S.card • b_max
      rw [← Finset.sum_const]
      exact Finset.sum_le_sum fun n hn => hwb n (Finset.mem_filter.mp hn).1
    obtain ⟨hcs, hb⟩ := pincer_weighted_sum_sq_ge S w hw1
    obtain ⟨hub, hlb, hcoll⟩ := hb b_max (fun n hn => hwb n (Finset.mem_filter.mp hn).1)
    rw [← hQ_eq, ← hL_eq] at hcs hub hlb hcoll
    refine ⟨hQ_ub, hcs, hub, hlb, fun hb2 => ?_⟩
    have heq := hcoll hb2
    have hS_le_Q : supp ≤ Q := by
      rw [hQ_eq]; simpa [Finset.sum_const, nsmul_eq_mul, mul_one] using Finset.sum_le_sum hw1
    have hQ_le_L : Q ≤ L := by
      rw [hQ_eq, hL_eq]; exact Finset.sum_le_sum fun n hn => by have := hw1 n hn; nlinarith
    lia
  · induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | k'
      · simp [wholeShellDP]
      · simp only [wholeShellDP]
        apply Finset.le_min'
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
        exact (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)).trans
          (add_le_add (ih p.1 (Finset.mem_range.mp p.2))
            (by dsimp only [dpStepCost]
                exact Nat.mul_le_mul_right _ (min_le_min_left m (Finset.sum_le_sum fun _ _ => hle _))))

-- ============================================================================
-- SECTION 3: CHIRAL-SPLIT `W^±` PVEN CATALAN SHELL METER & `(2k+1)` TELESCOPE
-- ============================================================================

/-- Chiral-split Catalan sum over elements of `S` congruent to `r (mod 4)`. -/
def chiralCatSum (r : ℕ) (S : Finset ℕ) (f : ℕ → ℚ) : ℚ :=
  ∑ n ∈ S.filter (fun n => n % 4 = r), f n / ((n : ℚ) ^ 2)

/-- Exact chiral pairing sign `χ_4(n) ∈ {-1, 0, +1}`. -/
def chiralSign4Q (n : ℕ) : ℚ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

private lemma sum_filter_add_filter_eq {α : Type*} [DecidableEq α] (S : Finset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (f : α → ℚ)
    (hdisj : ∀ x ∈ S, ¬ (p x ∧ q x)) (hcov : ∀ x ∈ S, p x ∨ q x) :
    (∑ x ∈ S.filter p, f x) + (∑ x ∈ S.filter q, f x) = ∑ x ∈ S, f x := by
  rw [← Finset.sum_union (Finset.disjoint_filter.mpr (fun x hx hp hq => hdisj x hx ⟨hp, hq⟩))]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
  exact ⟨fun h => h.elim (fun h1 => h1.1) (fun h2 => h2.1), fun hx => (hcov x hx).elim (fun hp => Or.inl ⟨hx, hp⟩) (fun hq => Or.inr ⟨hx, hq⟩)⟩

/-- **Chiral-Split `W^±` Pven Catalan Local Shell Meter, `W^-` Square-Immunity,
    Exact `2 × 2` Chiral Pven Convolution & Dual `(2k + 1)` Quadratic-Shell Telescopes (`G2.57.3`):** -/
theorem chiralSplit_pven_catalan_shellMeter_squareImmunity_and_dualTelescope :
    (∀ (S : Finset ℕ) (f : ℕ → ℚ), (∀ n ∈ S, n % 2 = 1) →
      chiralCatSum 1 S f + chiralCatSum 3 S f = ∑ n ∈ S, f n / ((n : ℚ) ^ 2) ∧
      chiralCatSum 1 S f - chiralCatSum 3 S f = ∑ n ∈ S, chiralSign4Q n * f n / ((n : ℚ) ^ 2)) ∧
    (∀ T : ℕ, (T ^ 2) % 4 ≠ 3) ∧
    (∀ (a b : ℕ) (f : ℕ → ℚ),
      let comps := (Finset.Ioc a b).filter (fun n => n % 2 = 1 ∧ 1 < n ∧ ¬ Nat.Prime n)
      let pvens := (Finset.Icc 3 (Nat.sqrt b)).filter Nat.Prime
      (∀ q ∈ pvens, ∀ k, f (q * k) = f q * f k) →
      chiralCatSum 1 comps f =
        ∑ q ∈ pvens, if q % 4 = 1 then
          (f q / ((q : ℚ) ^ 2)) * chiralCatSum 1 ((Finset.Ioc (max (q - 1) (a / q)) (b / q)).filter (fun k => k.minFac ≥ q ∨ k = 1)) f
        else
          (f q / ((q : ℚ) ^ 2)) * chiralCatSum 3 ((Finset.Ioc (max (q - 1) (a / q)) (b / q)).filter (fun k => k.minFac ≥ q ∨ k = 1)) f) ∧
    (∀ (a b : ℕ) (I_r : Finset ℕ), 0 < a → a ≤ b →
      (∀ n ∈ I_r, a < n ∧ n ≤ b) →
      let W_all := ∑ n ∈ I_r, (1 : ℚ) / ((n : ℚ) ^ 2)
      let W_comp := ∑ n ∈ I_r.filter (fun n => ¬ Nat.Prime n), (1 : ℚ) / ((n : ℚ) ^ 2)
      let W_prime := ∑ n ∈ I_r.filter Nat.Prime, (1 : ℚ) / ((n : ℚ) ^ 2)
      W_all = W_comp + W_prime ∧
      (0 < (I_r.filter Nat.Prime).card ↔ W_comp < W_all) ∧
      ((a : ℚ) ^ 2 * W_prime ≤ ((I_r.filter Nat.Prime).card : ℚ) ∧
        ((I_r.filter Nat.Prime).card : ℚ) ≤ (b : ℚ) ^ 2 * W_prime) ∧
      (0 < W_all →
        let piHat := (I_r.card : ℚ) * (1 - W_comp / W_all)
        ((a : ℚ) / (b : ℚ)) ^ 2 * piHat ≤ ((I_r.filter Nat.Prime).card : ℚ) ∧
        ((I_r.filter Nat.Prime).card : ℚ) ≤ ((b : ℚ) / (a : ℚ)) ^ 2 * piHat)) ∧
    (∀ (a b : ℕ) (g : ℕ → ℚ), a < b →
      let W := fun k : ℕ => ∑ n ∈ Finset.Ioc a k, g n / ((n : ℚ) ^ 2)
      ((b : ℚ) ^ 2) * W b - ∑ k ∈ Finset.Ico (a + 1) b, (((2 * k + 1 : ℕ) : ℚ) * W k) =
        ∑ n ∈ Finset.Ioc a b, g n) ∧
    (∀ (E a : ℕ), a % 2 = 1 → a < E →
      (E % 4 = 0 → (a % 4 = 1 ↔ (E - a) % 4 = 3)) ∧
      (E % 4 = 2 → (a % 4 = 1 ↔ (E - a) % 4 = 1))) := by
  refine ⟨fun S f hodd => ?_,
    fun T => ?_,
    fun a b f hmul => ?_,
    fun a b I_r ha0 hab hI => ?_,
    fun a b g hab => ?_,
    fun E a ha haE => ?_⟩
  · have hcov : ∀ n ∈ S, n % 4 = 1 ∨ n % 4 = 3 := fun n hn => by have := hodd n hn; lia
    have hdisj : ∀ n ∈ S, ¬ (n % 4 = 1 ∧ n % 4 = 3) := fun n _ ⟨h1, h3⟩ => by lia
    have hsum := sum_filter_add_filter_eq S (fun n => n % 4 = 1) (fun n => n % 4 = 3)
      (fun n => f n / ((n : ℚ) ^ 2)) hdisj hcov
    refine ⟨hsum, ?_⟩
    have h1 : ∀ n ∈ S.filter (fun n => n % 4 = 1), chiralSign4Q n * f n / ((n : ℚ) ^ 2) = f n / ((n : ℚ) ^ 2) := fun n hn => by
      simp only [chiralSign4Q, (Finset.mem_filter.mp hn).2, ↓reduceIte, one_mul]
    have h3 : ∀ n ∈ S.filter (fun n => n % 4 = 3), chiralSign4Q n * f n / ((n : ℚ) ^ 2) = -(f n / ((n : ℚ) ^ 2)) := fun n hn => by
      have hn3 := (Finset.mem_filter.mp hn).2
      simp only [chiralSign4Q, hn3, show (3 : ℕ) ≠ 1 by norm_num, ↓reduceIte]; ring
    have htot := sum_filter_add_filter_eq S (fun n => n % 4 = 1) (fun n => n % 4 = 3)
      (fun n => chiralSign4Q n * f n / ((n : ℚ) ^ 2)) hdisj hcov
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h3, Finset.sum_neg_distrib] at htot
    dsimp only [chiralCatSum]
    linarith
  · have hmod := Nat.mod_lt T (by norm_num : 0 < 4)
    have : T ^ 2 % 4 = (T % 4) ^ 2 % 4 := by
      conv_lhs => rw [sq, Nat.mul_mod, ← sq]
    rw [this]
    rcases (by lia : T % 4 = 0 ∨ T % 4 = 1 ∨ T % 4 = 2 ∨ T % 4 = 3) with h | h | h | h <;> simp [h]
  · let comps := (Finset.Ioc a b).filter (fun n => n % 2 = 1 ∧ 1 < n ∧ ¬ Nat.Prime n)
    let pvens := (Finset.Icc 3 (Nat.sqrt b)).filter Nat.Prime
    have hcomp_eq : chiralCatSum 1 comps f = ∑ q ∈ pvens, chiralCatSum 1 (comps.filter (fun n => n.minFac = q)) f := by
      dsimp only [chiralCatSum]
      have hbi : comps.filter (fun n => n % 4 = 1) =
          pvens.biUnion (fun q => (comps.filter (fun n => n.minFac = q)).filter (fun n => n % 4 = 1)) := by
        ext n; simp only [Finset.mem_biUnion, Finset.mem_filter, pvens, comps, Finset.mem_Ioc, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨han, hnb⟩, hodd, hn1, hnp⟩, hn4⟩
          have hq_pr := Nat.minFac_prime (by lia : n ≠ 1)
          have hq_odd : n.minFac ≠ 2 := fun h2 => by
            have := Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n)
            rw [h2] at this; lia
          have hq_ge3 : 3 ≤ n.minFac := by have := hq_pr.two_le; lia
          have hq_sq : n.minFac * n.minFac ≤ n := by
            rw [← sq]; exact Nat.minFac_sq_le_self (by lia) hnp
          have hq_le : n.minFac ≤ Nat.sqrt b := Nat.le_sqrt.mpr (le_trans hq_sq hnb)
          exact ⟨n.minFac, ⟨⟨hq_ge3, hq_le⟩, hq_pr⟩, ⟨⟨⟨⟨han, hnb⟩, hodd, hn1, hnp⟩, rfl⟩, hn4⟩⟩
        · rintro ⟨q, _, ⟨⟨hnc, _⟩, hn4⟩⟩
          exact ⟨hnc, hn4⟩
      rw [hbi, Finset.sum_biUnion]
      intro q _ r _ hqr
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n hnq hnr
      simp only [Finset.mem_filter] at hnq hnr
      exact hqr (hnq.1.2.symm.trans hnr.1.2)
    rw [hcomp_eq]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2
    have hq_ge3 : 3 ≤ q := ((Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1)
    have hq_odd : q % 2 = 1 := (hq_pr.eq_two_or_odd).resolve_left (by lia)
    have hq_mod4 : q % 4 = 1 ∨ q % 4 = 3 := by lia
    let targetK := (Finset.Ioc (max (q - 1) (a / q)) (b / q)).filter (fun k => k.minFac ≥ q ∨ k = 1)
    have hbij : ∀ (rk : ℕ), rk ∈ ({1, 3} : Finset ℕ) → (q % 4 = 1 → rk = 1) → (q % 4 = 3 → rk = 3) →
        chiralCatSum 1 (comps.filter (fun n => n.minFac = q)) f = (f q / ((q : ℚ) ^ 2)) * chiralCatSum rk targetK f := by
      intro rk hrk hr1 hr3
      dsimp only [chiralCatSum]
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n / q) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_filter, comps, Finset.mem_Ioc] at hn
        have hnd : q ∣ n := hn.1.2 ▸ Nat.minFac_dvd n
        have hnq : n = q * (n / q) := (Nat.mul_div_cancel' hnd).symm
        have hk_ge_q : q ≤ n / q := by
          have hsq : q * q ≤ n := by
            rw [← sq, ← hn.1.2]; exact Nat.minFac_sq_le_self (by lia) hn.1.1.2.2.2
          exact (Nat.le_div_iff_mul_le hq_pr.pos).mpr hsq
        have hk_gt_aq : a / q < n / q := by
          by_contra hle; push Not at hle
          have hm1 : q * (n / q) ≤ q * (a / q) := Nat.mul_le_mul_left q hle
          have hm2 : q * (a / q) ≤ a := Nat.mul_div_le a q
          lia
        have hk_le_bq : n / q ≤ b / q := Nat.div_le_div_right hn.1.1.1.2
        have hk_min : (n / q).minFac ≥ q ∨ n / q = 1 := by
          left
          have hmf : (n / q).minFac ∣ n := dvd_trans (Nat.minFac_dvd _) ⟨q, by rw [mul_comm, ← hnq]⟩
          have hnq1 : n / q ≠ 1 := by lia
          have hle_mf : n.minFac ≤ (n / q).minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hnq1).two_le hmf
          rwa [hn.1.2] at hle_mf
        have hk_mod4 : (n / q) % 4 = rk := by
          have hq13 : n % 4 = (q % 4 * ((n / q) % 4)) % 4 := by
            conv_lhs => rw [hnq, Nat.mul_mod]
          have hodd_k : (n / q) % 2 = 1 := by
            have := congrArg (· % 2) hnq
            rw [Nat.mul_mod] at this
            lia
          rcases hq_mod4 with hq1 | hq3
          · have hrk1 := hr1 hq1; subst hrk1
            rw [hq1, one_mul, Nat.mod_mod_of_dvd _ (by norm_num : 4 ∣ 4)] at hq13
            lia
          · have hrk3 := hr3 hq3; subst hrk3
            rw [hq3] at hq13
            have := hn.2
            lia
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨max_lt (by lia) hk_gt_aq, hk_le_bq⟩, hk_min⟩, hk_mod4⟩
      · intro n hn m hm hdiv
        simp only [Finset.mem_filter, comps] at hn hm
        have h1 : q * (n / q) = n := Nat.mul_div_cancel' (hn.1.2 ▸ Nat.minFac_dvd n)
        have h2 : q * (m / q) = m := Nat.mul_div_cancel' (hm.1.2 ▸ Nat.minFac_dvd m)
        rw [← h1, ← h2, hdiv]
      · intro k hk
        simp only [Finset.mem_filter, targetK, Finset.mem_Ioc] at hk
        have hk_ge_q : q ≤ k := by have := (lt_of_le_of_lt (le_max_left _ _) hk.1.1.1); lia
        have hk_ne1 : k ≠ 1 := by lia
        have hk_min : q ≤ k.minFac := hk.1.2.elim (fun h => h) (fun h => absurd h hk_ne1)
        have hqk_gt_a : a < q * k := by
          have hlt := lt_of_le_of_lt (le_max_right _ _) hk.1.1.1
          have hlt' : a < q * (a / q + 1) := Nat.lt_mul_div_succ a hq_pr.pos
          have hle' : a / q + 1 ≤ k := hlt
          exact lt_of_lt_of_le hlt' (Nat.mul_le_mul_left q hle')
        have hqk_le_b : q * k ≤ b := (Nat.mul_le_mul_left q hk.1.1.2).trans (Nat.mul_div_le b q)
        have hqk_mf : (q * k).minFac = q := by
          apply le_antisymm
          · exact Nat.minFac_le_of_dvd hq_pr.two_le (dvd_mul_right q k)
          · have hmp := Nat.minFac_prime (by nlinarith : q * k ≠ 1)
            rcases hmp.dvd_mul.mp (Nat.minFac_dvd (q * k)) with hdvq | hdvk
            · exact le_of_eq ((hq_pr.eq_one_or_self_of_dvd _ hdvq).resolve_left hmp.ne_one).symm
            · exact le_trans hk_min (Nat.minFac_le_of_dvd hmp.two_le hdvk)
        have hqk_np : ¬ (q * k).Prime := fun hp => by
          rcases hp.eq_one_or_self_of_dvd q (dvd_mul_right q k) with h1 | hself
          · lia
          · nlinarith
        have hk_rk : k % 4 = 1 ∨ k % 4 = 3 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hrk
          rcases hrk with rfl | rfl <;> simp [hk.2]
        have hqk_odd : (q * k) % 2 = 1 := by
          rw [Nat.mul_mod, hq_odd]; rcases hk_rk with h | h <;> simp [show k % 2 = 1 by lia]
        have hqk_mod4 : (q * k) % 4 = 1 := by
          rw [Nat.mul_mod]
          rcases hq_mod4 with hq1 | hq3
          · have hrk1 := hr1 hq1; rw [hq1, hk.2, hrk1]
          · have hrk3 := hr3 hq3; rw [hq3, hk.2, hrk3]
        refine ⟨q * k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hqk_gt_a, hqk_le_b⟩, hqk_odd, by nlinarith, hqk_np⟩, hqk_mf⟩, hqk_mod4⟩, ?_⟩
        exact Nat.mul_div_cancel_left k hq_pr.pos
      · intro n hn
        simp only [Finset.mem_filter, comps] at hn
        have hnd : q ∣ n := hn.1.2 ▸ Nat.minFac_dvd n
        have hnq : n = q * (n / q) := (Nat.mul_div_cancel' hnd).symm
        have hmul_val : f (q * (n / q)) = f q * f (n / q) := hmul q hq (n / q)
        conv_lhs => rw [hnq, hmul_val, Nat.cast_mul, mul_pow]
        ring
    rcases hq_mod4 with hq1 | hq3
    · simp only [hq1, ↓reduceIte]
      exact hbij 1 (by simp) (fun _ => rfl) (fun h => by lia)
    · simp only [show ¬ (q % 4 = 1) by lia, ↓reduceIte]
      exact hbij 3 (by simp) (fun h => by lia) (fun _ => rfl)
  · intro W_all W_comp W_prime
    have hsum : W_all = W_comp + W_prime := by
      have hdisj : ∀ n ∈ I_r, ¬ (¬ Nat.Prime n ∧ Nat.Prime n) := fun _ _ ⟨h1, h2⟩ => h1 h2
      have hcov : ∀ n ∈ I_r, ¬ Nat.Prime n ∨ Nat.Prime n := fun n _ => em' (Nat.Prime n)
      exact (sum_filter_add_filter_eq I_r (fun n => ¬ Nat.Prime n) Nat.Prime (fun n => (1 : ℚ) / ((n : ℚ) ^ 2)) hdisj hcov).symm
    have hex : 0 < (I_r.filter Nat.Prime).card ↔ W_comp < W_all := by
      have hW_iff : W_comp < W_all ↔ 0 < W_prime := by rw [hsum]; constructor <;> intro h <;> linarith
      rw [hW_iff]
      constructor
      · intro hc
        obtain ⟨p, hp⟩ := Finset.card_pos.mp hc
        have hp_pos : (0 : ℚ) < (1 : ℚ) / ((p : ℚ) ^ 2) := by
          have hp_gt : 0 < p := lt_trans ha0 (hI p (Finset.mem_filter.mp hp).1).1
          positivity
        have hle := Finset.single_le_sum (f := fun n : ℕ => (1 : ℚ) / ((n : ℚ) ^ 2))
          (fun _ _ => by positivity) hp
        dsimp only [W_prime]
        linarith
      · intro hpos
        by_contra h0
        have heq0 : (I_r.filter Nat.Prime).card = 0 := by lia
        dsimp only [W_prime] at hpos
        rw [Finset.card_eq_zero.mp heq0, Finset.sum_empty] at hpos
        exact lt_irrefl 0 hpos
    have hbounds : (a : ℚ) ^ 2 * W_prime ≤ ((I_r.filter Nat.Prime).card : ℚ) ∧
        ((I_r.filter Nat.Prime).card : ℚ) ≤ (b : ℚ) ^ 2 * W_prime := by
      have hterm : ∀ n ∈ I_r.filter Nat.Prime,
          (1 : ℚ) / ((b : ℚ) ^ 2) ≤ (1 : ℚ) / ((n : ℚ) ^ 2) ∧
          (1 : ℚ) / ((n : ℚ) ^ 2) ≤ (1 : ℚ) / ((a : ℚ) ^ 2) := fun n hn => by
        have hnI := hI n (Finset.mem_filter.mp hn).1
        have haQ : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha0
        have hnQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast lt_trans ha0 hnI.1
        have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast lt_of_lt_of_le ha0 hab
        have hsq1 : (n : ℚ) ^ 2 ≤ (b : ℚ) ^ 2 := sq_le_sq' (by linarith) (by exact_mod_cast hnI.2)
        have hsq2 : (a : ℚ) ^ 2 ≤ (n : ℚ) ^ 2 := sq_le_sq' (by linarith) (by exact_mod_cast hnI.1.le)
        exact ⟨one_div_le_one_div_of_le (sq_pos_of_pos hnQ) hsq1, one_div_le_one_div_of_le (sq_pos_of_pos haQ) hsq2⟩
      have hsum_lo : ((I_r.filter Nat.Prime).card : ℚ) / ((b : ℚ) ^ 2) ≤ W_prime := by
        have h := Finset.sum_le_sum (s := I_r.filter Nat.Prime) fun n hn => (hterm n hn).1
        dsimp only [W_prime]
        simpa [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv] using h
      have hsum_hi : W_prime ≤ ((I_r.filter Nat.Prime).card : ℚ) / ((a : ℚ) ^ 2) := by
        have h := Finset.sum_le_sum (s := I_r.filter Nat.Prime) fun n hn => (hterm n hn).2
        dsimp only [W_prime]
        simpa [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv] using h
      have ha2 : (0 : ℚ) < (a : ℚ) ^ 2 := by positivity
      have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast lt_of_lt_of_le ha0 hab
      have hb2 : (0 : ℚ) < (b : ℚ) ^ 2 := by positivity
      refine ⟨?_, ?_⟩
      · rw [mul_comm]; exact (le_div_iff₀ ha2).mp hsum_hi
      · rw [mul_comm]; exact (div_le_iff₀ hb2).mp hsum_lo
    refine ⟨hsum, hex, hbounds, fun hWall => ?_⟩
    intro piHat
    have haQ : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha0
    have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast lt_of_lt_of_le ha0 hab
    have hWall_bounds : (I_r.card : ℚ) / ((b : ℚ) ^ 2) ≤ W_all ∧ W_all ≤ (I_r.card : ℚ) / ((a : ℚ) ^ 2) := by
      have hterm : ∀ n ∈ I_r, (1 : ℚ) / ((b : ℚ) ^ 2) ≤ (1 : ℚ) / ((n : ℚ) ^ 2) ∧
          (1 : ℚ) / ((n : ℚ) ^ 2) ≤ (1 : ℚ) / ((a : ℚ) ^ 2) := fun n hn => by
        have hnI := hI n hn
        have hnQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast lt_trans ha0 hnI.1
        have hsq1 : (n : ℚ) ^ 2 ≤ (b : ℚ) ^ 2 := sq_le_sq' (by linarith) (by exact_mod_cast hnI.2)
        have hsq2 : (a : ℚ) ^ 2 ≤ (n : ℚ) ^ 2 := sq_le_sq' (by linarith) (by exact_mod_cast hnI.1.le)
        exact ⟨one_div_le_one_div_of_le (sq_pos_of_pos hnQ) hsq1, one_div_le_one_div_of_le (sq_pos_of_pos haQ) hsq2⟩
      have h1 := Finset.sum_le_sum fun n hn => (hterm n hn).1
      have h2 := Finset.sum_le_sum fun n hn => (hterm n hn).2
      dsimp only [W_all]
      simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, one_mul] at h1 h2
      exact ⟨by simpa [div_eq_mul_inv] using h1, by simpa [div_eq_mul_inv] using h2⟩
    have hpi_eq : piHat = (I_r.card : ℚ) * (W_prime / W_all) := by
      dsimp only [piHat]
      have hcw : W_comp + W_prime ≠ 0 := by rw [← hsum]; exact hWall.ne'
      rw [hsum]; field_simp [hcw]; ring
    have hWp_nn : 0 ≤ W_prime := Finset.sum_nonneg fun _ _ => by positivity
    have hratio1 : (I_r.card : ℚ) / ((b : ℚ) ^ 2 * W_all) ≤ 1 := by
      rw [div_le_one (by positivity), mul_comm ((b : ℚ) ^ 2) W_all]
      exact (div_le_iff₀ (by positivity : (0 : ℚ) < (b : ℚ) ^ 2)).mp hWall_bounds.1
    have hratio2 : 1 ≤ (I_r.card : ℚ) / ((a : ℚ) ^ 2 * W_all) := by
      rw [one_le_div (by positivity), mul_comm ((a : ℚ) ^ 2) W_all]
      exact (le_div_iff₀ (by positivity : (0 : ℚ) < (a : ℚ) ^ 2)).mp hWall_bounds.2
    have hlo_sand : ((a : ℚ) / (b : ℚ)) ^ 2 * piHat ≤ ((I_r.filter Nat.Prime).card : ℚ) := by
      calc ((a : ℚ) / (b : ℚ)) ^ 2 * piHat
          = ((a : ℚ) ^ 2 * W_prime) * ((I_r.card : ℚ) / ((b : ℚ) ^ 2 * W_all)) := by rw [hpi_eq]; field_simp [hbQ.ne', hWall.ne']
        _ ≤ ((a : ℚ) ^ 2 * W_prime) * 1 := mul_le_mul_of_nonneg_left hratio1 (by positivity)
        _ = (a : ℚ) ^ 2 * W_prime := mul_one _
        _ ≤ ((I_r.filter Nat.Prime).card : ℚ) := hbounds.1
    have hhi_sand : ((I_r.filter Nat.Prime).card : ℚ) ≤ ((b : ℚ) / (a : ℚ)) ^ 2 * piHat := by
      calc ((I_r.filter Nat.Prime).card : ℚ)
          ≤ (b : ℚ) ^ 2 * W_prime := hbounds.2
        _ = ((b : ℚ) ^ 2 * W_prime) * 1 := (mul_one _).symm
        _ ≤ ((b : ℚ) ^ 2 * W_prime) * ((I_r.card : ℚ) / ((a : ℚ) ^ 2 * W_all)) :=
            mul_le_mul_of_nonneg_left hratio2 (by positivity)
        _ = ((b : ℚ) / (a : ℚ)) ^ 2 * piHat := by rw [hpi_eq]; field_simp [haQ.ne', hWall.ne']
    exact ⟨hlo_sand, hhi_sand⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
    induction d with
    | zero =>
      intro W
      simp only [add_zero, Finset.Ico_self, Finset.sum_empty, sub_zero, Nat.Ioc_succ_singleton, Finset.sum_singleton]
      dsimp only [W]
      simp only [Nat.Ioc_succ_singleton, Finset.sum_singleton]
      have ha1 : ((a + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp [ha1]
    | succ d ih =>
      intro W
      simp only [Nat.succ_eq_add_one] at ih ⊢
      have ih' := ih (by lia)
      have hIco : Finset.Ico (a + 1) (a + 1 + (d + 1)) = insert (a + 1 + d) (Finset.Ico (a + 1) (a + 1 + d)) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; lia
      have hW_step : W (a + 1 + (d + 1)) = W (a + 1 + d) + g (a + 1 + (d + 1)) / (((a + 1 + (d + 1) : ℕ) : ℚ) ^ 2) := by
        dsimp only [W]
        have hIoc : Finset.Ioc a (a + 1 + (d + 1)) = insert (a + 1 + (d + 1)) (Finset.Ioc a (a + 1 + d)) := by
          ext x; simp only [Finset.mem_insert, Finset.mem_Ioc]; lia
        rw [hIoc, Finset.sum_insert (by simp only [Finset.mem_Ioc]; lia), add_comm]
      have hR_step : ∑ n ∈ Finset.Ioc a (a + 1 + (d + 1)), g n =
          (∑ n ∈ Finset.Ioc a (a + 1 + d), g n) + g (a + 1 + (d + 1)) := by
        have hIoc : Finset.Ioc a (a + 1 + (d + 1)) = insert (a + 1 + (d + 1)) (Finset.Ioc a (a + 1 + d)) := by
          ext x; simp only [Finset.mem_insert, Finset.mem_Ioc]; lia
        rw [hIoc, Finset.sum_insert (by simp only [Finset.mem_Ioc]; lia), add_comm]
      rw [hIco, Finset.sum_insert (by simp only [Finset.mem_Ico]; lia), hW_step, hR_step]
      have hb1 : ((a + 1 + (d + 1) : ℕ) : ℚ) ≠ 0 := by positivity
      have hcancel : (((a + 1 + (d + 1) : ℕ) : ℚ) ^ 2) * (g (a + 1 + (d + 1)) / (((a + 1 + (d + 1) : ℕ) : ℚ) ^ 2)) =
          g (a + 1 + (d + 1)) := by field_simp [hb1]
      have hsq : (((a + 1 + (d + 1) : ℕ) : ℚ) ^ 2) - ((2 * (a + 1 + d) + 1 : ℕ) : ℚ) =
          (((a + 1 + d : ℕ) : ℚ) ^ 2) := by push_cast; ring
      calc (((a + 1 + (d + 1) : ℕ) : ℚ) ^ 2) * (W (a + 1 + d) + g (a + 1 + (d + 1)) / (((a + 1 + (d + 1) : ℕ) : ℚ) ^ 2)) -
            (((2 * (a + 1 + d) + 1 : ℕ) : ℚ) * W (a + 1 + d) + ∑ k ∈ Finset.Ico (a + 1) (a + 1 + d), ((2 * k + 1 : ℕ) : ℚ) * W k)
          = ((((a + 1 + (d + 1) : ℕ) : ℚ) ^ 2) - ((2 * (a + 1 + d) + 1 : ℕ) : ℚ)) * W (a + 1 + d) -
              ∑ k ∈ Finset.Ico (a + 1) (a + 1 + d), ((2 * k + 1 : ℕ) : ℚ) * W k +
              (((a + 1 + (d + 1) : ℕ) : ℚ) ^ 2) * (g (a + 1 + (d + 1)) / (((a + 1 + (d + 1) : ℕ) : ℚ) ^ 2)) := by ring
        _ = ((((a + 1 + d : ℕ) : ℚ) ^ 2) * W (a + 1 + d) -
              ∑ k ∈ Finset.Ico (a + 1) (a + 1 + d), ((2 * k + 1 : ℕ) : ℚ) * W k) + g (a + 1 + (d + 1)) := by rw [hsq, hcancel]
        _ = (∑ n ∈ Finset.Ioc a (a + 1 + d), g n) + g (a + 1 + (d + 1)) := by rw [ih']
  · constructor <;> intro hE <;> constructor <;> intro h <;> lia

-- ============================================================================
-- SECTION 4: ANCHORED BISECTION CHIRAL CATALAN WAVE SEGMENTS & SQUARE CUTOFF
-- ============================================================================

private lemma ico_split_waveSegment (A T : ℕ) (hA : 1 ≤ A) :
    Finset.Ico 1 ((T + 1) * A) =
      prefixGridFinset A ∪ (Finset.Ico 1 (T + 1)).biUnion (waveGridFinset A) ∧
    Disjoint (prefixGridFinset A) ((Finset.Ico 1 (T + 1)).biUnion (waveGridFinset A)) ∧
    ∀ t₁ ∈ Finset.Ico 1 (T + 1), ∀ t₂ ∈ Finset.Ico 1 (T + 1), t₁ ≠ t₂ →
      Disjoint (waveGridFinset A t₁) (waveGridFinset A t₂) := by
  refine ⟨?_, ?_, ?_⟩
  · ext n
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_biUnion, prefixGridFinset, waveGridFinset]
    constructor
    · rintro ⟨hn1, hn_lt⟩
      by_cases hnA : n < A
      · exact Or.inl ⟨hn1, hnA⟩
      · right
        have hge : A ≤ n := le_of_not_gt hnA
        refine ⟨n / A, ⟨Nat.div_pos hge hA, (Nat.div_lt_iff_lt_mul hA).mpr hn_lt⟩,
          Nat.div_mul_le_self n A, ?_⟩
        rw [Nat.add_one_mul]
        exact Nat.lt_div_mul_add hA
    · rintro (⟨h1, hlt⟩ | ⟨t, ⟨ht1, htT⟩, hlo, hhi⟩)
      · exact ⟨h1, lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left A (Nat.succ_pos T))⟩
      · have htA : 0 < t * A := Nat.mul_pos ht1 hA
        refine ⟨lt_of_lt_of_le htA hlo, lt_of_lt_of_le hhi ?_⟩
        exact Nat.mul_le_mul_right A htT
  · rw [Finset.disjoint_left]
    intro n hnP hnW
    simp only [prefixGridFinset, waveGridFinset, Finset.mem_Ico, Finset.mem_biUnion] at hnP hnW
    rcases hnW with ⟨t, ⟨ht1, _⟩, hlo, _⟩
    have : A ≤ t * A := Nat.le_mul_of_pos_left A ht1
    lia
  · intro t₁ _ t₂ _ hne
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [waveGridFinset, Finset.mem_Ico] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (t₁ + 1) * A ≤ t₂ * A := Nat.mul_le_mul_right A hlt
      lia
    · have : (t₂ + 1) * A ≤ t₁ * A := Nat.mul_le_mul_right A hgt
      lia

/-- **Anchored Prefix/Wave-Tail Bisection of Chiral-Split `W^±` Catalan Sums,
    Full `#013` `WaveShearQuotientWitness` Carrier & Square Cutoff Completeness (`G2.57.4`):** -/
theorem anchoredBisection_chiralCatalan_waveSegments_and_squareCutoff_guard :
    (∀ (A T r : ℕ) (f : ℕ → ℚ), 1 ≤ A →
      chiralCatSum r (Finset.Ico 1 ((T + 1) * A)) f =
        chiralCatSum r (prefixGridFinset A) f +
          ∑ t ∈ Finset.Ico 1 (T + 1), chiralCatSum r (waveGridFinset A t) f) ∧
    (∀ (A d n : ℕ), 1 ≤ A → 1 ≤ d →
      ∃ W : WaveShearQuotientWitness,
        W.A = A ∧ W.d = d ∧ W.cardinal = n ∧ (W.isZeroFiberHit ↔ d ∣ n)) ∧
    (∀ (U n : ℕ), 2 ≤ n → n ≤ U → ¬ Nat.Prime n → n.minFac ≤ Nat.sqrt U) := by
  refine ⟨fun A T r f hA => ?_, fun A d n hA hd => ?_, fun U n hn2 hnU hnp => ?_⟩
  · dsimp only [chiralCatSum]
    obtain ⟨hun, hdisjP, hdisjW⟩ := ico_split_waveSegment A T hA
    have hfilter_eq :
        (Finset.Ico 1 ((T + 1) * A)).filter (fun n => n % 4 = r) =
          (prefixGridFinset A).filter (fun n => n % 4 = r) ∪
            (Finset.Ico 1 (T + 1)).biUnion (fun t => (waveGridFinset A t).filter (fun n => n % 4 = r)) := by
      ext n
      simp only [hun, Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion]
      tauto
    have hdisj_f : Disjoint ((prefixGridFinset A).filter (fun n => n % 4 = r))
        ((Finset.Ico 1 (T + 1)).biUnion (fun t => (waveGridFinset A t).filter (fun n => n % 4 = r))) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Finset.mem_filter, Finset.mem_biUnion] at h1 h2
      rcases h2 with ⟨t, ht, hnt, _⟩
      exact Finset.disjoint_left.mp hdisjP h1.1 (Finset.mem_biUnion.mpr ⟨t, ht, hnt⟩)
    have hdisj_w : ∀ t₁ ∈ Finset.Ico 1 (T + 1), ∀ t₂ ∈ Finset.Ico 1 (T + 1), t₁ ≠ t₂ →
        Disjoint ((waveGridFinset A t₁).filter (fun n => n % 4 = r))
          ((waveGridFinset A t₂).filter (fun n => n % 4 = r)) := fun t₁ ht₁ t₂ ht₂ hne => by
      rw [Finset.disjoint_left]
      intro n h1 h2
      exact Finset.disjoint_left.mp (hdisjW t₁ ht₁ t₂ ht₂ hne)
        (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
    rw [hfilter_eq, Finset.sum_union hdisj_f, Finset.sum_biUnion hdisj_w]
  · obtain ⟨W, hWA, hWd, hWc, _⟩ := mkWaveShearQuotientWitness A hA d hd n
    refine ⟨W, hWA, hWd, hWc, ?_⟩
    rw [zeroFiberHit_iff_dvd, hWd, hWc]
  · exact Nat.le_sqrt.mpr (le_trans (by rw [← sq]; exact Nat.minFac_sq_le_self (by lia) hnp) hnU)

end

#print axioms goldbach_physicalUnion_bucketCap_and_headRough_pven_release
#print axioms legendre_guarded_indicator_exact_support_pincer_and_leg_guard05
#print axioms chiralSplit_pven_catalan_shellMeter_squareImmunity_and_dualTelescope
#print axioms anchoredBisection_chiralCatalan_waveSegments_and_squareCutoff_guard

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch19PhysicalUnionReleaseAndChiralPvenCatalan
