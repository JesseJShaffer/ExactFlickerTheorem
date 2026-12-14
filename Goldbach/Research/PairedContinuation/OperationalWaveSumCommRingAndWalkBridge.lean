module

public import PrimePulseGenerator.SquareOnsetWaveSumBridge
public import FlickerWaveform.EuclideanAnchorBridge
public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.PrimePulseGenerator.SquareOnsetWaveSumBridge
  (intervalSum endpointSumFromTo diff_sq_eq_two_mul_endpointSumFromTo_sub)
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge
  (nativePrimeAt nativePrimeAt_strictMono)
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
  (WaveShearQuotientWitness)

/-!
# Operational Wave-Sum `#131`, All-`k` Corner-Swap, Generic `CommRing` `sHat`/`tHat` & Method 2 Walk

Pure discrete `ℕ`/`ℤ` + generic `[CommRing R]` bridge (`LAW-4`, constructive, zero debt):
`#1–#3` operational `ℕ`-underflow-free `#131` triad, `#4–#6` semiprime–square & upper gap bridge
with `#151` `nativePrimeAt`, `#7` shared-prime pivot, `#8` 4-prime corner-hop, `#9` all-`k` power
wave sum & same-parity product, `#10–#12` all-`k` anchor-power gaps/peeling/pivot/corner-swap,
`#13–#15` `[CommRing R]` `tHat`/`sHat` non-destructive bridge, 3-ch RSC telescoping, Method 2 walk,
and `#013` `WaveShearQuotientWitness` bridge.
-/

-- Section 1: `#1–#3` Operational `ℕ`-Underflow-Free `#131` Triad
private theorem add_le_two_mul_intervalSum (a g : ℕ) : a + (a + g) ≤ 2 * intervalSum a g := by
  induction g with
  | zero => simp [intervalSum]; linarith
  | succ g ih => unfold intervalSum; linarith

theorem add_le_two_mul_endpointSumFromTo {a b : ℕ} (h : a ≤ b) :
    a + b ≤ 2 * endpointSumFromTo a b := by
  unfold endpointSumFromTo
  have h1 := add_le_two_mul_intervalSum a (b - a)
  rwa [Nat.add_sub_cancel' h] at h1

theorem le_two_mul_endpointSumFromTo_zero (X : ℕ) : X ≤ 2 * endpointSumFromTo 0 X := by
  simpa using add_le_two_mul_endpointSumFromTo (Nat.zero_le X)

/-- `#1` Operational `ℕ`-underflow-free square formula (`X^2 = 2 * S(0, X) - X`). -/
theorem sq_eq_two_mul_endpointSumFromTo_zero_sub (X : ℕ) :
    X * X = 2 * endpointSumFromTo 0 X - X := by
  simpa using diff_sq_eq_two_mul_endpointSumFromTo_sub 0 X (Nat.zero_le X)

theorem two_mul_endpointSumFromTo_zero (X : ℕ) :
    2 * endpointSumFromTo 0 X = X * X + X := by
  have h := sq_eq_two_mul_endpointSumFromTo_zero_sub X
  linarith [Nat.sub_add_cancel (le_two_mul_endpointSumFromTo_zero X)]

/-- `#2` Operational `ℕ`-underflow-free difference of squares (`a ≤ b`). -/
theorem diff_sq_eq_two_mul_endpointSumFromTo_sub_safe {a b : ℕ} (h : a ≤ b) :
    b * b - a * a = 2 * endpointSumFromTo a b - (a + b) ∧
    a + b ≤ 2 * endpointSumFromTo a b ∧ a * a ≤ b * b :=
  ⟨diff_sq_eq_two_mul_endpointSumFromTo_sub a b h,
   add_le_two_mul_endpointSumFromTo h, Nat.mul_le_mul h h⟩

theorem two_mul_endpointSumFromTo_eq_mul {a b : ℕ} (h : a ≤ b) :
    2 * endpointSumFromTo a b = (b - a + 1) * (a + b) := by
  have h1 := diff_sq_eq_two_mul_endpointSumFromTo_sub a b h
  have hsub1 := Nat.sub_add_cancel (add_le_two_mul_endpointSumFromTo h)
  have hsub2 := Nat.sub_add_cancel (Nat.mul_le_mul h h)
  have hmul : (b - a + 1) * (a + b) = (b * b - a * a) + (a + b) := by
    zify [h, Nat.mul_le_mul h h]; ring
  linarith

/-- `#3` Operational left-associated sum of squares (`a ≤ b`) with explicit zero `ℕ`-underflow. -/
theorem sum_sq_eq_four_mul_endpointSumFromTo_sub {a b : ℕ} (h : a ≤ b) :
    a * a + b * b = 4 * endpointSumFromTo 0 b - 2 * endpointSumFromTo a b + a - b ∧
    2 * endpointSumFromTo a b ≤ 4 * endpointSumFromTo 0 b ∧
    b ≤ 4 * endpointSumFromTo 0 b - 2 * endpointSumFromTo a b + a := by
  have h0b := two_mul_endpointSumFromTo_zero b
  have hdiff : 2 * endpointSumFromTo a b = (b * b - a * a) + (a + b) := by
    have := diff_sq_eq_two_mul_endpointSumFromTo_sub a b h
    linarith [Nat.sub_add_cancel (add_le_two_mul_endpointSumFromTo h)]
  have hsq : a * a ≤ b * b := Nat.mul_le_mul h h
  have hle1 : 2 * endpointSumFromTo a b ≤ 4 * endpointSumFromTo 0 b := by
    have hbb : b ≤ b * b := Nat.le_mul_self b
    have : b * b - a * a ≤ b * b := Nat.sub_le (b * b) (a * a)
    linarith
  have hmain_z : ((4 * endpointSumFromTo 0 b - 2 * endpointSumFromTo a b + a : ℕ) : ℤ) =
      (a * a + b * b + b : ℕ) := by
    rw [Nat.cast_add, Int.ofNat_sub hle1]
    zify [hsq] at h0b hdiff ⊢
    linarith
  have hmain_nat : 4 * endpointSumFromTo 0 b - 2 * endpointSumFromTo a b + a = a * a + b * b + b :=
    Int.ofNat.inj hmain_z
  exact ⟨by rw [hmain_nat, Nat.add_sub_cancel], hle1, by rw [hmain_nat]; exact Nat.le_add_left b _⟩

-- Section 2: `#4–#6` Semiprime–Square Steps, Sum-Expanded Upper Gap & `#151`
theorem nativePrimeAt_mono {i j : ℕ} (hij : i ≤ j) : nativePrimeAt i ≤ nativePrimeAt j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (nativePrimeAt_strictMono hlt).le

/-- `#4` Lower semiprime–square step (`a ≤ b`). -/
theorem mul_sub_sq_left {a b : ℕ} (h : a ≤ b) :
    a * b - a * a = a * (b - a) ∧ a * a ≤ a * b ∧
    a * b = (2 * endpointSumFromTo 0 a - a) + a * (b - a) := by
  have hle : a * a ≤ a * b := Nat.mul_le_mul_left a h
  have hsub : a * b - a * a = a * (b - a) := (Nat.mul_sub_left_distrib a b a).symm
  refine ⟨hsub, hle, ?_⟩
  rw [← sq_eq_two_mul_endpointSumFromTo_zero_sub a, ← hsub, Nat.add_sub_cancel' hle]

/-- `#5` Upper semiprime–square step & two-step wave-sum split (`a ≤ b`). -/
theorem sq_right_sub_mul {a b : ℕ} (h : a ≤ b) :
    b * b - a * b = b * (b - a) ∧ a * b ≤ b * b ∧
    (a * b - a * a) + (b * b - a * b) = 2 * endpointSumFromTo a b - (a + b) ∧
    2 * endpointSumFromTo a b = (a * b - a * a) + (b * b - a * b) + (a + b) := by
  have hle : a * b ≤ b * b := Nat.mul_le_mul_right b h
  have hsub : b * b - a * b = b * (b - a) := by rw [mul_comm a b, ← Nat.mul_sub_left_distrib]
  have h2 := diff_sq_eq_two_mul_endpointSumFromTo_sub a b h
  have hadd : (a * b - a * a) + (b * b - a * b) = b * b - a * a := by
    zify [(mul_sub_sq_left h).2.1, hle, Nat.mul_le_mul h h]; ring
  exact ⟨hsub, hle, hadd.trans h2, by rw [hadd, h2, Nat.sub_add_cancel (add_le_two_mul_endpointSumFromTo h)]⟩

/-- `#6` Sum-expanded `ℕ`-safe upper gap bridge (`a ≤ b`, zero `ℕ`-underflow). -/
theorem upper_gap_sum_expanded_bridge {a b : ℕ} (h : a ≤ b) :
    b * b - a * b = 2 * endpointSumFromTo a b - (a + b) - a * (b - a) ∧
    b * b - a * b = 2 * endpointSumFromTo a b - (a + b + a * (b - a)) ∧
    a + b + a * (b - a) ≤ 2 * endpointSumFromTo a b ∧
    a * b = 2 * endpointSumFromTo 0 b - b - b * (b - a) ∧
    b + b * (b - a) ≤ 2 * endpointSumFromTo 0 b := by
  have ⟨hup, hle_ab, hsplit, hsum⟩ := sq_right_sub_mul h
  have hlow := (mul_sub_sq_left h).1
  have hsub1 : b * b - a * b = 2 * endpointSumFromTo a b - (a + b) - a * (b - a) := by
    rw [← hsplit, hlow]; exact (Nat.add_sub_cancel_left (a * (b - a)) (b * b - a * b)).symm
  have hmul : a * b = 2 * endpointSumFromTo 0 b - b - b * (b - a) := by
    rw [← sq_eq_two_mul_endpointSumFromTo_zero_sub b, ← hup, Nat.sub_sub_self hle_ab]
  exact ⟨hsub1, by rw [hsub1, Nat.sub_sub], by rw [hsum, hlow, hup]; linarith,
         hmul, by rw [two_mul_endpointSumFromTo_zero b, ← hup]; linarith [Nat.sub_add_cancel hle_ab]⟩

/-- `#4–#6` Specialization to `#151` `nativePrimeAt` (`n ≤ m`). -/
theorem nativePrimeAt_semiprime_square_steps {n m : ℕ} (h : n ≤ m) :
    let P_n := nativePrimeAt n; let P_m := nativePrimeAt m
    P_n * P_m - P_n * P_n = P_n * (P_m - P_n) ∧
    P_m * P_m - P_n * P_m = P_m * (P_m - P_n) ∧
    P_m * P_m - P_n * P_m = 2 * endpointSumFromTo P_n P_m - (P_n + P_m + P_n * (P_m - P_n)) := by
  have hp := nativePrimeAt_mono h
  exact ⟨(mul_sub_sq_left hp).1, (sq_right_sub_mul hp).1, (upper_gap_sum_expanded_bridge hp).2.1⟩

-- Section 3: `#7` Shared-Prime Semiprime Pivot & `#8` 4-Prime Corner-Hop
/-- `#7` Shared-prime semiprime pivot (`a ≤ x ≤ b`): two-segment pivot & telescoped `(b - a) * x`. -/
theorem shared_prime_semiprime_pivot {a x b : ℕ} (hax : a ≤ x) (hxb : x ≤ b) :
    (x * x - a * x) + (b * x - x * x) = b * x - a * x ∧ b * x - a * x = (b - a) * x ∧
    (x * x - a * x) + (b * x - x * x) = (b - a) * x ∧
    x * x - a * x = 2 * endpointSumFromTo a x - (a + x) - a * (x - a) ∧
    b * x - x * x = 2 * endpointSumFromTo x b - (x + b) - (b - x) * b := by
  have h1 : a * x ≤ x * x := Nat.mul_le_mul_right x hax
  have h2 : x * x ≤ b * x := Nat.mul_le_mul_right x hxb
  have hcomb : (x * x - a * x) + (b * x - x * x) = b * x - a * x := by
    zify [h1, h2, le_trans h1 h2]; ring
  have htel : b * x - a * x = (b - a) * x := (Nat.mul_sub_right_distrib b a x).symm
  have hx_up : b * x - x * x = 2 * endpointSumFromTo x b - (x + b) - (b - x) * b := by
    have hgap_b : (b - x) * b = b * b - b * x := by
      rw [mul_comm b b, mul_comm b x, ← Nat.mul_sub_right_distrib]
    rw [← diff_sq_eq_two_mul_endpointSumFromTo_sub x b hxb, hgap_b, Nat.sub_right_comm,
        Nat.sub_sub_self (Nat.mul_le_mul_left b hxb), mul_comm b x]
  exact ⟨hcomb, htel, hcomb.trans htel,
         by simpa [mul_comm a x] using (upper_gap_sum_expanded_bridge hax).1, hx_up⟩

/-- `#7` `#151` `nativePrimeAt` specialization: `P_n ≤ P_{n+x} ≤ P_{n+x+y}`. -/
theorem nativePrimeAt_shared_pivot (n x y : ℕ) :
    let P_n := nativePrimeAt n; let P_x := nativePrimeAt (n + x); let P_y := nativePrimeAt (n + x + y)
    (P_x * P_x - P_n * P_x) + (P_x * P_y - P_x * P_x) = P_x * P_y - P_n * P_x ∧
    P_x * P_y - P_n * P_x = (P_y - P_n) * P_x ∧
    ((P_x * P_y : ℤ) - P_x * P_x) - ((P_n * P_x : ℤ) - P_x * P_x) = ((P_y : ℤ) - P_n) * P_x := by
  have h := shared_prime_semiprime_pivot
    (nativePrimeAt_mono (Nat.le_add_right n x)) (nativePrimeAt_mono (Nat.le_add_right (n + x) y))
  exact ⟨by simpa [mul_comm] using h.1, by simpa [mul_comm] using h.2.1, by ring⟩

/-- `#8` General 4-prime corner-hop (`ℕ`-safe `a ≤ c ∧ b ≤ d` & unconditional `[CommRing R]` / `ℤ`). -/
theorem four_factor_corner_hop_nat {a b c d : ℕ} (hac : a ≤ c) (hbd : b ≤ d) :
    c * d - a * b = (d - b) * c + (c - a) * b ∧ a * b ≤ c * d :=
  ⟨by zify [hac, hbd, Nat.mul_le_mul hac hbd]; ring, Nat.mul_le_mul hac hbd⟩

theorem four_factor_corner_hop_ring {R : Type*} [CommRing R] (p_a p_b p_c p_d : R) :
    p_c * p_d - p_a * p_b = (p_d - p_b) * p_c + (p_c - p_a) * p_b := by ring

theorem nativePrimeAt_four_prime_corner_hop (a b c d : ℕ) :
    (a ≤ c → b ≤ d →
      nativePrimeAt c * nativePrimeAt d - nativePrimeAt a * nativePrimeAt b =
        (nativePrimeAt d - nativePrimeAt b) * nativePrimeAt c +
          (nativePrimeAt c - nativePrimeAt a) * nativePrimeAt b) ∧
    ((nativePrimeAt c : ℤ) * nativePrimeAt d - (nativePrimeAt a : ℤ) * nativePrimeAt b =
      ((nativePrimeAt d : ℤ) - nativePrimeAt b) * nativePrimeAt c +
        ((nativePrimeAt c : ℤ) - nativePrimeAt a) * nativePrimeAt b) :=
  ⟨fun hac hbd => (four_factor_corner_hop_nat (nativePrimeAt_mono hac) (nativePrimeAt_mono hbd)).1,
   four_factor_corner_hop_ring _ _ _ _⟩

-- Section 4: `#9` Unified All-`k` Power Wave Sum & Same-Parity Product
private theorem two_dvd_sub_and_add_of_mod_eq {A B : ℕ} (hAB : A ≤ B) (hpar : A % 2 = B % 2) :
    2 ∣ B - A ∧ 2 ∣ B + A := by
  have hsum_mod : (A % 2 + (B - A) % 2) % 2 = B % 2 := by
    rw [← Nat.add_mod, Nat.add_sub_cancel' hAB]
  have hA2 : A % 2 < 2 := Nat.mod_lt A (Nat.succ_pos 1)
  have hD2 : (B - A) % 2 < 2 := Nat.mod_lt (B - A) (Nat.succ_pos 1)
  have hsub0 : (B - A) % 2 = 0 := by
    match ha : A % 2, hd : (B - A) % 2 with
    | 0, 0 | 1, 0 => rfl
    | 0, 1 => rw [← hpar, ha, hd] at hsum_mod; cases hsum_mod
    | 1, 1 => rw [← hpar, ha, hd] at hsum_mod; cases hsum_mod
    | _ + 2, _ => exact False.elim (by rw [ha] at hA2; linarith)
    | _, _ + 2 => exact False.elim (by rw [hd] at hD2; linarith)
  have hadd0 : (B + A) % 2 = 0 := by
    rw [Nat.add_mod, ← hpar, ← Nat.two_mul]; exact Nat.mul_mod_right 2 (A % 2)
  exact ⟨Nat.dvd_of_mod_eq_zero hsub0, Nat.dvd_of_mod_eq_zero hadd0⟩

/-- `#9` Same-parity product wave sum (`A ≤ B` and `A % 2 = B % 2`). -/
theorem same_parity_mul_eq_waveSum {A B : ℕ} (hAB : A ≤ B) (hpar : A % 2 = B % 2) :
    A * B = 2 * endpointSumFromTo ((B - A) / 2) ((B + A) / 2) - B ∧
    B ≤ 2 * endpointSumFromTo ((B - A) / 2) ((B + A) / 2) := by
  obtain ⟨hdvd_sub, hdvd_add⟩ := two_dvd_sub_and_add_of_mod_eq hAB hpar
  set a := (B - A) / 2; set b := (B + A) / 2
  have ha2 : 2 * a = B - A := Nat.mul_div_cancel' hdvd_sub
  have hb2 : 2 * b = B + A := Nat.mul_div_cancel' hdvd_add
  have hab : a ≤ b := Nat.div_le_div_right (le_trans (Nat.sub_le B A) (Nat.le_add_right B A))
  have hba := Nat.sub_add_cancel hAB
  have hsum : a + b = B := by linarith
  have hdiff : b - a = A := by
    have hsub_le : B - A ≤ B + A := le_trans (Nat.sub_le B A) (Nat.le_add_right B A)
    have h2ba : 2 * (b - a) = 2 * A := by
      rw [Nat.mul_sub_left_distrib, hb2, ha2]
      linarith [Nat.sub_add_cancel hsub_le]
    linarith
  have hsq := diff_sq_eq_two_mul_endpointSumFromTo_sub a b hab
  have hle := add_le_two_mul_endpointSumFromTo hab
  rw [hsum] at hsq hle
  have hmul : b * b - a * a = A * B := by
    zify [hab, hAB, Nat.mul_le_mul hab hab] at hdiff hsum ⊢; nlinarith
  rw [hmul] at hsq; exact ⟨hsq, hle⟩

private theorem pow_pred_same_parity (X : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    X % 2 = (X ^ (k - 1)) % 2 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.le_sub_of_add_le (b := 1) hk)
  rw [hm, pow_succ, Nat.mul_mod]
  have hX2 : X % 2 < 2 := Nat.mod_lt X (Nat.succ_pos 1)
  match hr : X % 2 with
  | 0 => simp
  | 1 => rw [Nat.pow_mod, hr, one_pow]; simp
  | _ + 2 => exact False.elim (by rw [hr] at hX2; linarith)

/-- `#9` Unified all-`k` (`∀ k ≥ 2`, `∀ X : ℕ`) power wave sum (`0` extra hypotheses). -/
theorem pow_eq_waveSum (X : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    X ^ k = 2 * endpointSumFromTo ((X ^ (k - 1) - X) / 2) ((X ^ (k - 1) + X) / 2) - X ^ (k - 1) ∧
    X ^ (k - 1) ≤ 2 * endpointSumFromTo ((X ^ (k - 1) - X) / 2) ((X ^ (k - 1) + X) / 2) := by
  have hk1 : 1 ≤ k - 1 := Nat.le_sub_of_add_le (b := 1) hk
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel (le_trans (Nat.le_succ 1) hk)).symm
  have hle : X ≤ X ^ (k - 1) := by
    cases X with
    | zero => exact Nat.zero_le _
    | succ x => exact (pow_one (Nat.succ x)).symm.le.trans (Nat.pow_le_pow_right (Nat.succ_pos x) hk1)
  have hmul := same_parity_mul_eq_waveSum hle (pow_pred_same_parity X hk)
  have hpow : X ^ k = X * X ^ (k - 1) := by conv_lhs => rw [hk_eq, pow_succ']
  rwa [← hpow] at hmul

-- Section 5: `#10–#12` All-`k` Multilinear Corner-Swap, Anchor-Power Gaps & Pivot
/-- `#12` General `k`-factor multilinear corner-swap in `[CommRing R]` (unconditional `ℤ`). -/
theorem multilinear_corner_swap_ring {R : Type*} [CommRing R] (k : ℕ) (a b : ℕ → R) :
    (∏ i ∈ Finset.range k, b i) - (∏ i ∈ Finset.range k, a i) =
      ∑ j ∈ Finset.range k,
        (b j - a j) * (∏ i ∈ Finset.range j, b i) * (∏ i ∈ Finset.Ico (j + 1) k, a i) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
      have htel : (∏ i ∈ Finset.range k, b i) * b k - (∏ i ∈ Finset.range k, a i) * a k =
          ((∏ i ∈ Finset.range k, b i) - (∏ i ∈ Finset.range k, a i)) * a k +
            (b k - a k) * (∏ i ∈ Finset.range k, b i) := by ring
      rw [htel, ih, Finset.sum_mul]
      have hsplit : ∀ j ∈ Finset.range k,
          (b j - a j) * (∏ i ∈ Finset.range j, b i) * (∏ i ∈ Finset.Ico (j + 1) k, a i) * a k =
          (b j - a j) * (∏ i ∈ Finset.range j, b i) * (∏ i ∈ Finset.Ico (j + 1) (k + 1), a i) :=
        fun j hj => by rw [Finset.prod_Ico_succ_top (Finset.mem_range.mp hj)]; ring
      rw [Finset.sum_congr rfl hsplit, Finset.Ico_self, Finset.prod_empty, mul_one]

/-- `#12` General `k`-factor multilinear corner-swap (`ℕ`-safe under `∀ i < k, a i ≤ b i`). -/
theorem multilinear_corner_swap_nat (k : ℕ) (a b : ℕ → ℕ) (hle : ∀ i < k, a i ≤ b i) :
    (∏ i ∈ Finset.range k, b i) - (∏ i ∈ Finset.range k, a i) =
      ∑ j ∈ Finset.range k,
        (b j - a j) * (∏ i ∈ Finset.range j, b i) * (∏ i ∈ Finset.Ico (j + 1) k, a i) := by
  have hprod : ∏ i ∈ Finset.range k, a i ≤ ∏ i ∈ Finset.range k, b i := by
    have hle_s : ∀ s : Finset ℕ, (∀ i ∈ s, a i ≤ b i) → ∏ i ∈ s, a i ≤ ∏ i ∈ s, b i := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.prod_insert hi]
          exact Nat.mul_le_mul (hs i (Finset.mem_insert_self i s))
            (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
    exact hle_s _ fun i hi => hle i (Finset.mem_range.mp hi)
  apply Int.ofNat.inj
  have hring := multilinear_corner_swap_ring k (fun i => (a i : ℤ)) (fun i => (b i : ℤ))
  have hcast :
      (∑ j ∈ Finset.range k, (((b j : ℤ) - a j) * (∏ i ∈ Finset.range j, (b i : ℤ)) *
        (∏ i ∈ Finset.Ico (j + 1) k, (a i : ℤ)))) =
      ∑ j ∈ Finset.range k, (((b j - a j : ℕ) : ℤ) * (∏ i ∈ Finset.range j, (b i : ℤ)) *
        (∏ i ∈ Finset.Ico (j + 1) k, (a i : ℤ))) :=
    Finset.sum_congr rfl fun j hj => by rw [Int.ofNat_sub (hle j (Finset.mem_range.mp hj))]
  change ((∏ i ∈ Finset.range k, b i - ∏ i ∈ Finset.range k, a i : ℕ) : ℤ) =
    ((∑ j ∈ Finset.range k, (b j - a j) * (∏ i ∈ Finset.range j, b i) *
      (∏ i ∈ Finset.Ico (j + 1) k, a i) : ℕ) : ℤ)
  rw [Int.ofNat_sub hprod]
  push_cast
  exact hring.trans hcast

/-- `#10` All-`k` lower & upper anchor-power gaps (`[CommRing R]` & `ℕ`-safe). -/
theorem anchor_power_gaps_ring {R : Type*} [CommRing R] (k : ℕ) (lo hi : R) (p : ℕ → R) :
    ((∏ i ∈ Finset.range k, p i) - lo ^ k =
      ∑ j ∈ Finset.range k, (p j - lo) * (∏ i ∈ Finset.range j, p i) * lo ^ (k - 1 - j)) ∧
    (hi ^ k - (∏ i ∈ Finset.range k, p i) =
      ∑ j ∈ Finset.range k, (hi - p j) * hi ^ j * (∏ i ∈ Finset.Ico (j + 1) k, p i)) := by
  constructor
  · have h := multilinear_corner_swap_ring k (fun _ => lo) p
    simp only [Finset.prod_const, Finset.card_range] at h
    rw [h]; exact Finset.sum_congr rfl fun j _ => by rw [Nat.card_Ico, Nat.sub_add_eq, Nat.sub_right_comm]
  · simpa only [Finset.prod_const, Finset.card_range] using multilinear_corner_swap_ring k p (fun _ => hi)

theorem anchor_power_gaps_nat (k : ℕ) (lo hi : ℕ) (p : ℕ → ℕ)
    (hlo : ∀ i < k, lo ≤ p i) (hhi : ∀ i < k, p i ≤ hi) :
    ((∏ i ∈ Finset.range k, p i) - lo ^ k =
      ∑ j ∈ Finset.range k, (p j - lo) * (∏ i ∈ Finset.range j, p i) * lo ^ (k - 1 - j)) ∧
    (hi ^ k - (∏ i ∈ Finset.range k, p i) =
      ∑ j ∈ Finset.range k, (hi - p j) * hi ^ j * (∏ i ∈ Finset.Ico (j + 1) k, p i)) := by
  constructor
  · have h := multilinear_corner_swap_nat k (fun _ => lo) p hlo
    simp only [Finset.prod_const, Finset.card_range] at h
    rw [h]; exact Finset.sum_congr rfl fun j _ => by rw [Nat.card_Ico, Nat.sub_add_eq, Nat.sub_right_comm]
  · simpa only [Finset.prod_const, Finset.card_range] using multilinear_corner_swap_nat k p (fun _ => hi) hhi

/-- `#10` Recursive peeling for `P_{k+1}` lower and upper anchor-power gaps (`ℕ`-safe). -/
theorem anchor_power_recursive_peeling_nat (k : ℕ) (p : ℕ → ℕ) :
    ((∏ i ∈ Finset.range (k + 1), p i) - p 0 ^ (k + 1) =
      p 0 * ((∏ i ∈ Finset.range k, p (i + 1)) - p 0 ^ k)) ∧
    (p k ^ (k + 1) - (∏ i ∈ Finset.range (k + 1), p i) =
      p k * (p k ^ k - (∏ i ∈ Finset.range k, p i))) :=
  ⟨by rw [Finset.prod_range_succ', mul_comm (∏ i ∈ Finset.range k, p (i + 1)) (p 0), pow_succ',
          ← Nat.mul_sub_left_distrib],
   by rw [Finset.prod_range_succ, mul_comm (∏ i ∈ Finset.range k, p i) (p k), pow_succ',
          ← Nat.mul_sub_left_distrib]⟩

theorem nativePrimeAt_anchor_power_gaps (k n : ℕ) :
    let p := fun j => nativePrimeAt (n + j)
    let lo := nativePrimeAt n; let hi := nativePrimeAt (n + (k - 1))
    ((∏ i ∈ Finset.range k, p i) - lo ^ k =
      ∑ j ∈ Finset.range k, (p j - lo) * (∏ i ∈ Finset.range j, p i) * lo ^ (k - 1 - j)) ∧
    (hi ^ k - (∏ i ∈ Finset.range k, p i) =
      ∑ j ∈ Finset.range k, (hi - p j) * hi ^ j * (∏ i ∈ Finset.Ico (j + 1) k, p i)) :=
  anchor_power_gaps_nat k (nativePrimeAt n) (nativePrimeAt (n + (k - 1)))
    (fun j => nativePrimeAt (n + j)) (fun i _ => nativePrimeAt_mono (Nat.le_add_right n i))
    fun _ hi => nativePrimeAt_mono (Nat.add_le_add_left (Nat.le_pred_of_lt hi) n)

/-- `#11` Shared `(k - 1)`-core pivot (`ℕ`-safe + unconditional `[CommRing R]`). -/
theorem shared_core_pivot_nat {k : ℕ} (c : ℕ → ℕ) {a x b : ℕ} (hax : a ≤ x) (hxb : x ≤ b) :
    let core := ∏ i ∈ Finset.range (k - 1), c i
    (x * core - a * core) + (b * core - x * core) = b * core - a * core ∧
    b * core - a * core = (b - a) * core := by
  intro core
  have h1 : a * core ≤ x * core := Nat.mul_le_mul_right core hax
  have h2 : x * core ≤ b * core := Nat.mul_le_mul_right core hxb
  exact ⟨by zify [h1, h2, le_trans h1 h2]; ring, (Nat.mul_sub_right_distrib b a core).symm⟩

theorem shared_core_pivot_ring {R : Type*} [CommRing R] (k : ℕ) (c : ℕ → R) (a x b : R) :
    let core := ∏ i ∈ Finset.range (k - 1), c i
    (b * core - x * core) - (a * core - x * core) = (b - a) * core ∧
    b * core - a * core = (b - a) * core := ⟨by ring, by ring⟩

-- Section 6: `#13–#14` Generic `[CommRing R]` `tHat`/`sHat` & 3-Ch RSC Telescope
/-- `#14` Denominator-free generic triangular & interval-sum operators `tHat`, `sHat`. -/
def tHat {R : Type*} [CommRing R] (z : R) : R := z * (z + 1)
def sHat {R : Type*} [CommRing R] (a b : R) : R := (b - a + 1) * (a + b)

theorem tHat_sub_self {R : Type*} [CommRing R] (z : R) : tHat z - z = z * z := by unfold tHat; ring
theorem sHat_sub_add {R : Type*} [CommRing R] (a b : R) : sHat a b - (a + b) = b * b - a * a := by
  unfold sHat; ring
theorem two_mul_tHat_sub_sHat {R : Type*} [CommRing R] (a b : R) :
    2 * tHat b - sHat a b + a - b = a * a + b * b := by unfold tHat sHat; ring
theorem sHat_zero_left {R : Type*} [CommRing R] (z : R) : sHat 0 z = tHat z := by
  unfold sHat tHat; ring

/-- `#14` Non-destructive operational bridge (`2 * S(a, b) = sHat a b`, preserving `endpointSumFromTo`). -/
theorem two_mul_endpointSumFromTo_cast_eq_sHat {a b : ℕ} (h : a ≤ b) :
    ((2 * endpointSumFromTo a b : ℕ) : ℤ) = sHat (a : ℤ) (b : ℤ) := by
  have h1 := two_mul_endpointSumFromTo_eq_mul h
  zify [h] at h1 ⊢; unfold sHat; linarith

theorem two_mul_endpointSumFromTo_zero_cast_eq_tHat (X : ℕ) :
    ((2 * endpointSumFromTo 0 X : ℕ) : ℤ) = tHat (X : ℤ) := by
  simpa [sHat_zero_left] using two_mul_endpointSumFromTo_cast_eq_sHat (Nat.zero_le X)

/-- `#14` Parity-free denominator-free product & all-`k` power lifts. -/
theorem four_mul_eq_sHat_sub {R : Type*} [CommRing R] (U V : R) :
    4 * U * V = sHat (V - U) (V + U) - 2 * V := by unfold sHat; ring

theorem four_mul_pow_eq_sHat_sub {R : Type*} [CommRing R] (X : R) {k : ℕ} (hk : 1 ≤ k) :
    4 * X ^ k = sHat (X ^ (k - 1) - X) (X ^ (k - 1) + X) - 2 * X ^ (k - 1) := by
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  calc 4 * X ^ k = 4 * X * X ^ (k - 1) := by
        conv_lhs => rw [hk_eq, pow_succ']
        ring
    _ = sHat (X ^ (k - 1) - X) (X ^ (k - 1) + X) - 2 * X ^ (k - 1) := four_mul_eq_sHat_sub _ _

/-- `#13` Generic `[CommRing R]` 3-channel cross-species RSC telescoping (`N_B - N_A = tR + tS + tC`). -/
theorem rsc_three_channel_telescope_ring {R : Type*} [CommRing R] (R_A S_A C_A R_B S_B C_B : R) :
    let tR := (R_B - R_A) * S_A ^ 2 * C_A ^ 3
    let tS := (sHat S_A S_B - (S_A + S_B)) * R_B * C_A ^ 3
    let tC := (C_B - C_A) * (2 * tHat C_B - sHat C_A C_B + C_A - C_B + C_A * C_B) * R_B * S_B ^ 2
    R_B * S_B ^ 2 * C_B ^ 3 - R_A * S_A ^ 2 * C_A ^ 3 = tR + tS + tC := by
  unfold sHat tHat; ring

/-- `#13` Operational `endpointSumFromTo` 3-channel RSC telescoping (`ℤ` over `ℕ` inputs). -/
def diffSqOp (a b : ℕ) : ℤ :=
  if a ≤ b then ((2 * endpointSumFromTo a b - (a + b) : ℕ) : ℤ)
  else -((2 * endpointSumFromTo b a - (b + a) : ℕ) : ℤ)

def sumSqOp (a b : ℕ) : ℤ :=
  if a ≤ b then ((4 * endpointSumFromTo 0 b - 2 * endpointSumFromTo a b + a - b : ℕ) : ℤ)
  else ((4 * endpointSumFromTo 0 a - 2 * endpointSumFromTo b a + b - a : ℕ) : ℤ)

theorem diffSqOp_eq {a b : ℕ} : diffSqOp a b = (b : ℤ) * b - (a : ℤ) * a := by
  unfold diffSqOp
  split_ifs with h
  · have ⟨h1, _, h3⟩ := diff_sq_eq_two_mul_endpointSumFromTo_sub_safe h
    rw [← h1, Int.ofNat_sub h3]; push_cast; ring
  · have ⟨h1, _, h3⟩ := diff_sq_eq_two_mul_endpointSumFromTo_sub_safe (Nat.le_of_not_ge h)
    rw [← h1, Int.ofNat_sub h3]; push_cast; ring

theorem sumSqOp_eq {a b : ℕ} : sumSqOp a b = (a : ℤ) * a + (b : ℤ) * b := by
  unfold sumSqOp
  split_ifs with h
  · rw [← (sum_sq_eq_four_mul_endpointSumFromTo_sub h).1, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  · rw [← (sum_sq_eq_four_mul_endpointSumFromTo_sub (Nat.le_of_not_ge h)).1,
        Nat.cast_add, Nat.cast_mul, Nat.cast_mul]; ring

theorem rsc_three_channel_operational_telescope (R_A S_A C_A R_B S_B C_B : ℕ) :
    let tR : ℤ := ((R_B : ℤ) - R_A) * (S_A : ℤ) ^ 2 * (C_A : ℤ) ^ 3
    let tS : ℤ := diffSqOp S_A S_B * (R_B : ℤ) * (C_A : ℤ) ^ 3
    let tC : ℤ := ((C_B : ℤ) - C_A) * (sumSqOp C_A C_B + (C_A : ℤ) * C_B) * (R_B : ℤ) * (S_B : ℤ) ^ 2
    (R_B : ℤ) * (S_B : ℤ) ^ 2 * (C_B : ℤ) ^ 3 - (R_A : ℤ) * (S_A : ℤ) ^ 2 * (C_A : ℤ) ^ 3 =
      tR + tS + tC := by dsimp only; rw [diffSqOp_eq, sumSqOp_eq]; ring

theorem rsc_three_channel_goldbach_reflection (p R_B S_B C_B : ℕ) :
    let tR : ℤ := (R_B : ℤ) - p
    let tS : ℤ := diffSqOp 1 S_B * (R_B : ℤ)
    let tC : ℤ := ((C_B : ℤ) - 1) * (sumSqOp 1 C_B + C_B) * (R_B : ℤ) * (S_B : ℤ) ^ 2
    (R_B : ℤ) * (S_B : ℤ) ^ 2 * (C_B : ℤ) ^ 3 - p = tR + tS + tC := by
  simpa using rsc_three_channel_operational_telescope p 1 1 R_B S_B C_B

-- Section 7: `#15` Method 2 Signed Walk `W(X)`/`I(a,b)` & `#013` Witness Bridge
/-- `#15` Method 2 inclusive signed literal walk `W(X)` and interval walk `I(a, b)`. -/
def walkSumZ (X : ℤ) : ℤ := ∑ j ∈ Finset.range (X.natAbs + 1), (min 0 X + (j : ℤ))
def intervalWalkZ (a b : ℤ) : ℤ := ∑ j ∈ Finset.range ((b - a).toNat + 1), (a + (j : ℤ))

private theorem two_mul_sum_range_add (a : ℤ) (n : ℕ) :
    2 * (∑ j ∈ Finset.range (n + 1), (a + (j : ℤ))) = ((n : ℤ) + 1) * (2 * a + (n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem two_mul_walkSumZ (X : ℤ) : 2 * walkSumZ X = X * ((X.natAbs : ℤ) + 1) := by
  unfold walkSumZ; rw [two_mul_sum_range_add]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg X
  · rw [min_eq_left (Int.natCast_nonneg n), Int.natAbs_natCast]; ring
  · rw [min_eq_right (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg n)), Int.natAbs_neg,
        Int.natAbs_natCast]; ring

theorem sq_eq_two_mul_abs_walkSumZ_sub (X : ℤ) : X * X = 2 * |walkSumZ X| - |X| := by
  have hw := two_mul_walkSumZ X
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg X
  · have hnn : 0 ≤ walkSumZ (n : ℤ) := by
      have : 0 ≤ 2 * walkSumZ (n : ℤ) := by rw [hw, Int.natAbs_natCast]; positivity
      linarith
    rw [abs_of_nonneg hnn, abs_of_nonneg (Int.natCast_nonneg n), hw, Int.natAbs_natCast]; ring
  · have hnp : walkSumZ (-(n : ℤ)) ≤ 0 := by
      have : 2 * walkSumZ (-(n : ℤ)) ≤ 0 := by
        rw [hw, Int.natAbs_neg, Int.natAbs_natCast]
        have : 0 ≤ (n : ℤ) * ((n : ℤ) + 1) := by positivity
        linarith
      linarith
    rw [abs_of_nonpos hnp, abs_neg, abs_of_nonneg (Int.natCast_nonneg n)]
    have hw2 : 2 * (-walkSumZ (-(n : ℤ))) = (n : ℤ) * ((n : ℤ) + 1) := by
      rw [mul_neg, hw, Int.natAbs_neg, Int.natAbs_natCast]; ring
    linarith

theorem sq_eq_sign_mul_walkSumZ (X : ℤ) : X * X = Int.sign X * (2 * walkSumZ X - X) := by
  have hw := two_mul_walkSumZ X
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg X
  · cases n with
    | zero => simp [walkSumZ]
    | succ m =>
        rw [Int.sign_eq_one_of_pos (Int.natCast_pos.mpr (Nat.succ_pos m)), one_mul, hw,
            Int.natAbs_natCast]; ring
  · cases n with
    | zero => simp [walkSumZ]
    | succ m =>
        have hneg : (-((m + 1 : ℕ) : ℤ)) < 0 := by
          have : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) := Int.natCast_pos.mpr (Nat.succ_pos m)
          linarith
        rw [Int.sign_eq_neg_one_of_neg hneg, hw, Int.natAbs_neg, Int.natAbs_natCast]; ring

theorem two_mul_intervalWalkZ_eq_sHat {a b : ℤ} (h : a ≤ b) : 2 * intervalWalkZ a b = sHat a b := by
  unfold intervalWalkZ sHat
  rw [two_mul_sum_range_add, Int.ofNat_toNat, max_eq_left (sub_nonneg.mpr h)]; ring

theorem diff_sq_eq_two_mul_intervalWalkZ_sub {a b : ℤ} (h : a ≤ b) :
    b * b - a * a = 2 * intervalWalkZ a b - (a + b) := by
  rw [two_mul_intervalWalkZ_eq_sHat h, sHat_sub_add]

theorem sum_sq_eq_four_mul_abs_walkSumZ_sub {a b : ℤ} (h : a ≤ b) :
    a * a + b * b = 4 * |walkSumZ b| - 2 * intervalWalkZ a b + a + b - 2 * |b| := by
  linarith [sq_eq_two_mul_abs_walkSumZ_sub b, diff_sq_eq_two_mul_intervalWalkZ_sub h]

/-- `#013` `WaveShearQuotientWitness` operational wave-sum & `sHat` bridges (`GUARD-44`). -/
theorem waveShear_bridges (W : WaveShearQuotientWitness) :
    (W.isZeroFiberHit → W.d ≤ W.u_cof → W.d % 2 = W.u_cof % 2 →
      W.cardinal =
        2 * endpointSumFromTo ((W.u_cof - W.d) / 2) ((W.u_cof + W.d) / 2) - W.u_cof) ∧
    (4 * ((W.cardinal : ℤ) - (W.rem : ℤ)) =
      sHat ((W.u_cof : ℤ) - W.d) ((W.u_cof : ℤ) + W.d) - 2 * W.u_cof) ∧
    (W.isZeroFiberHit →
      4 * (W.cardinal : ℤ) = sHat ((W.u_cof : ℤ) - W.d) ((W.u_cof : ℤ) + W.d) - 2 * W.u_cof) ∧
    (W.cardinal * W.cardinal - W.rem * W.rem =
      2 * endpointSumFromTo W.rem (W.d * W.u_cof + W.rem) - (W.rem + (W.d * W.u_cof + W.rem))) := by
  have hgrid : (W.cardinal : ℤ) = (W.d : ℤ) * W.u_cof + W.rem := by
    unfold WaveShearQuotientWitness.cardinal; exact_mod_cast W.h_grid_eq
  have h4 := four_mul_eq_sHat_sub (W.d : ℤ) (W.u_cof : ℤ)
  refine ⟨fun ⟨_, hcard⟩ hdu hpar => by rw [hcard]; exact (same_parity_mul_eq_waveSum hdu hpar).1,
    by linarith,
    fun ⟨_, hcard⟩ => by
      have hc : (W.cardinal : ℤ) = (W.d : ℤ) * W.u_cof := by exact_mod_cast hcard
      rw [hc, ← mul_assoc]; exact h4,
    ?_⟩
  unfold WaveShearQuotientWitness.cardinal
  rw [W.h_grid_eq]
  exact diff_sq_eq_two_mul_endpointSumFromTo_sub W.rem (W.d * W.u_cof + W.rem) (Nat.le_add_left _ _)

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge
