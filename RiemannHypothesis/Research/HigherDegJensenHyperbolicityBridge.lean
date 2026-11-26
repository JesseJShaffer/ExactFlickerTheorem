module

public import RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
public import RiemannHypothesis.Research.FixedPoint36SimpsonEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge

open Complex Polynomial
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint36SimpsonEngine

@[expose] public section

-- ============================================================================
-- SECTION 1 (`GRH12a.1`): UNIVERSAL ALL-DEGREE SIGN-ALTERNATION HYPERBOLICITY
-- ============================================================================

/-- Exact evaluation formula for `jensenPoly γ d n` on `ℝ`. -/
theorem jensenPoly_eval_eq (γ : ℕ → ℝ) (d n : ℕ) (x : ℝ) :
    Polynomial.eval x (jensenPoly γ d n) =
      ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) * γ (n + k) * x ^ k := by
  unfold jensenPoly
  have hev : ∀ p : Polynomial ℝ, Polynomial.evalRingHom x p = Polynomial.eval x p := fun _ => rfl
  rw [← hev, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hev, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- Exact `natDegree` and non-vanishing of `jensenPoly γ d n` whenever `γ (n + d) ≠ 0`. -/
theorem jensenPoly_ne_zero_and_natDegree {γ : ℕ → ℝ} {d n : ℕ} (hlead : γ (n + d) ≠ 0) :
    jensenPoly γ d n ≠ 0 ∧ (jensenPoly γ d n).natDegree = d := by
  have hcoeff : ∀ m : ℕ, (jensenPoly γ d n).coeff m =
      if m ≤ d then (Nat.choose d m : ℝ) * γ (n + m) else 0 := fun m => by
    unfold jensenPoly
    change Polynomial.lcoeff ℝ m (∑ j ∈ Finset.range (d + 1),
      Polynomial.C ((Nat.choose d j : ℝ) * γ (n + j)) * (Polynomial.X : Polynomial ℝ) ^ j) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hmd : m ≤ d
    · rw [ite_eq_left_iff.mpr fun h => absurd hmd h, Finset.sum_eq_single m]
      · simp
      · intro b _ hbm; simp [Ne.symm hbm]
      · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmd)) hm
    · rw [ite_eq_right_iff.mpr fun h => absurd h hmd]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hbd : b ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      simp [show m ≠ b from fun heq => hmd (heq ▸ hbd)]
  have hcd : (jensenPoly γ d n).coeff d ≠ 0 := by
    rw [hcoeff d, ite_eq_left_iff.mpr fun h => absurd le_rfl h, Nat.choose_self, Nat.cast_one, one_mul]; exact hlead
  have hne : jensenPoly γ d n ≠ 0 := fun h0 => by rw [h0, Polynomial.coeff_zero] at hcd; exact hcd rfl
  refine ⟨hne, le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hcd)⟩
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  rw [hcoeff m, ite_eq_right_iff.mpr fun hle => absurd hle (not_le_of_gt hm)]

/-- Elementary inductive root factoring over `ℂ`: any `Q : Polynomial ℂ` vanishing at `k`
    strictly increasing real points `r 0 < r 1 < ... < r (k - 1)` is divisible by
    `∏ j ∈ Finset.range k, (X - C (r j : ℂ))`. -/
private theorem prod_linear_dvd_of_strict_roots {Q : Polynomial ℂ} {r : ℕ → ℝ} :
    ∀ k : ℕ,
      (∀ i j : ℕ, i < j → j < k → r i < r j) →
      (∀ i : ℕ, i < k → Q.eval (r i : ℂ) = 0) →
      (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (r j : ℂ))) ∣ Q
  | 0, _, _ => by simp
  | k + 1, hmono, hroots => by
      have ih := prod_linear_dvd_of_strict_roots k
        (fun i j hij hjk => hmono i j hij (Nat.lt_succ_of_lt hjk))
        (fun i hik => hroots i (Nat.lt_succ_of_lt hik))
      obtain ⟨R, hQR⟩ := ih
      have hroot_k : Q.eval (r k : ℂ) = 0 := hroots k (Nat.lt_succ_self k)
      rw [hQR, Polynomial.eval_mul] at hroot_k
      have hev_prod : Polynomial.eval (r k : ℂ) (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (r j : ℂ))) =
          ∏ j ∈ Finset.range k, Polynomial.eval (r k : ℂ) (Polynomial.X - Polynomial.C (r j : ℂ)) :=
        map_prod (Polynomial.evalRingHom (r k : ℂ)) (fun j => Polynomial.X - Polynomial.C (r j : ℂ)) (Finset.range k)
      rw [hev_prod] at hroot_k
      have hprod_ne : (∏ j ∈ Finset.range k,
          Polynomial.eval (r k : ℂ) (Polynomial.X - Polynomial.C (r j : ℂ))) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        have hlt : r j < r k := hmono j k hjk (Nat.lt_succ_self k)
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        intro heq
        have hre : r k = r j := Complex.ofReal_injective (sub_eq_zero.mp heq)
        linarith
      have hRk : R.eval (r k : ℂ) = 0 := (mul_eq_zero.mp hroot_k).resolve_left hprod_ne
      have hdvdR : (Polynomial.X - Polynomial.C (r k : ℂ)) ∣ R :=
        Polynomial.dvd_iff_isRoot.mpr hRk
      obtain ⟨S, hRS⟩ := hdvdR
      refine ⟨S, ?_⟩
      rw [Finset.prod_range_succ, mul_assoc, ← hRS, hQR]

/-- Monicity and exact `natDegree` of `∏ j ∈ Finset.range k, (X - C (r j : ℂ))`. -/
private theorem prod_linear_monic_and_natDegree (r : ℕ → ℝ) (k : ℕ) :
    (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (r j : ℂ))).Monic ∧
    (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (r j : ℂ))).natDegree = k := by
  have hmon : ∀ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (r j : ℂ)).Monic :=
    fun j _ => Polynomial.monic_X_sub_C _
  refine ⟨Polynomial.monic_prod_of_monic _ _ hmon, ?_⟩
  rw [Polynomial.natDegree_prod_of_monic _ _ hmon]
  simp

/-- **`GRH12a.1` (Universal All-Degree Sign-Alternation Hyperbolicity Theorem):**
    For ANY degree `d ≥ 1` and ANY real polynomial `P : Polynomial ℝ` of exact `natDegree = d`,
    if `x 0 < x 1 < ... < x d` are `d + 1` real sample points where `P.eval (x j)` strictly
    alternates sign (`(-1)^{d - j} * P(x_j) > 0`), then `P` has `d` distinct real roots and
    hence ALL complex roots of `P` are real (`IsHyperbolicRealPoly P`). -/
theorem isHyperbolicRealPoly_of_strict_sign_alternation {P : Polynomial ℝ} {d : ℕ}
    (hP_ne : P ≠ 0) (hP_deg : P.natDegree = d)
    (x : ℕ → ℝ) (hx : ∀ i : ℕ, i < d → x i < x (i + 1))
    (hsign : ∀ j : ℕ, j ≤ d →
      ((d - j) % 2 = 0 → 0 < P.eval (x j)) ∧
      ((d - j) % 2 ≠ 0 → P.eval (x j) < 0)) :
    IsHyperbolicRealPoly P := by
  have hcont : Continuous (fun t : ℝ => P.eval t) := P.continuous
  have hx_mono : ∀ i j : ℕ, i ≤ j → j ≤ d → x i ≤ x j := by
    intro i j hij hjd
    induction hij with
    | refl => exact le_rfl
    | @step m hm ih =>
        exact (ih (Nat.le_of_succ_le hjd)).trans (hx m (Nat.lt_of_succ_le hjd)).le
  -- Extract a strict interior real root `r i ∈ (x i, x (i + 1))` for every `i < d` via IVT
  have hex_root : ∀ i : ℕ, i < d → ∃ r : ℝ, x i < r ∧ r < x (i + 1) ∧ P.eval r = 0 := fun i hi => by
    have hlt := hx i hi
    have hpar : (d - (i + 1)) + 1 = d - i := by
      have h1 : i + 1 ≤ d := Nat.succ_le_of_lt hi
      have h2 := Nat.sub_add_cancel h1
      have h3 := Nat.sub_add_cancel hi.le
      linarith
    rcases Nat.mod_two_eq_zero_or_one (d - i) with heven | hodd
    · have hp_lo : 0 < P.eval (x i) := (hsign i hi.le).1 heven
      have hodd' : (d - (i + 1)) % 2 ≠ 0 := by
        intro hz
        have h1 : (d - i) % 2 = 1 := by rw [← hpar, Nat.add_mod, hz]
        linarith
      have hp_hi : P.eval (x (i + 1)) < 0 := (hsign (i + 1) (Nat.succ_le_of_lt hi)).2 hodd'
      obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc' hlt.le hcont.continuousOn ⟨hp_hi.le, hp_lo.le⟩
      have hr_gt : x i < r := lt_of_le_of_ne hr_mem.1 fun heq => by rw [← heq] at hr0; linarith
      have hr_lt : r < x (i + 1) := lt_of_le_of_ne hr_mem.2 fun heq => by rw [heq] at hr0; linarith
      exact ⟨r, hr_gt, hr_lt, hr0⟩
    · have hp_lo : P.eval (x i) < 0 := (hsign i hi.le).2 (by linarith)
      have heven' : (d - (i + 1)) % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one (d - (i + 1)) with h0 | h1
        · exact h0
        · exfalso
          have h2 : (d - i) % 2 = 0 := by rw [← hpar, Nat.add_mod, h1]
          linarith
      have hp_hi : 0 < P.eval (x (i + 1)) := (hsign (i + 1) (Nat.succ_le_of_lt hi)).1 heven'
      obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc hlt.le hcont.continuousOn ⟨hp_lo.le, hp_hi.le⟩
      have hr_gt : x i < r := lt_of_le_of_ne hr_mem.1 fun heq => by rw [← heq] at hr0; linarith
      have hr_lt : r < x (i + 1) := lt_of_le_of_ne hr_mem.2 fun heq => by rw [heq] at hr0; linarith
      exact ⟨r, hr_gt, hr_lt, hr0⟩
  let r : ℕ → ℝ := fun i => if h : i < d then Classical.choose (hex_root i h) else 0
  have hr_spec : ∀ i : ℕ, i < d → x i < r i ∧ r i < x (i + 1) ∧ P.eval (r i) = 0 := fun i hi => by
    dsimp only [r]; rw [dite_eq_left hi]; exact Classical.choose_spec (hex_root i hi)
  have hr_mono : ∀ i j : ℕ, i < j → j < d → r i < r j := fun i j hij hjd => by
    have hi := hr_spec i (lt_trans hij hjd)
    have hj := hr_spec j hjd
    have hxm := hx_mono (i + 1) j (Nat.succ_le_of_lt hij) hjd.le
    linarith
  -- Lift `P` to `Q = P.map (algebraMap ℝ ℂ)` and factor completely over `ℝ`
  set Q : Polynomial ℂ := P.map (algebraMap ℝ ℂ)
  have hQ_ne : Q ≠ 0 := by
    intro h0; exact hP_ne ((Polynomial.map_eq_zero_iff Complex.ofReal_injective).mp h0)
  have hQ_deg : Q.natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, hP_deg]
  have hQ_roots : ∀ i : ℕ, i < d → Q.eval (r i : ℂ) = 0 := fun i hi => by
    dsimp only [Q]
    rw [Polynomial.eval_map]
    change Polynomial.eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ (r i)) P = 0
    rw [Polynomial.eval₂_at_apply, (hr_spec i hi).2.2, map_zero]
  obtain ⟨R, hQR⟩ := prod_linear_dvd_of_strict_roots d hr_mono hQ_roots
  have hR_ne : R ≠ 0 := fun h0 => hQ_ne (by rw [hQR, h0, mul_zero])
  have hpm := prod_linear_monic_and_natDegree r d
  have hdeg_add : Q.natDegree = d + R.natDegree := by
    rw [hQR, hpm.1.natDegree_mul' hR_ne, hpm.2]
  have hR_deg0 : R.natDegree = 0 := by linarith
  have hR_eq : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hR_deg0
  have hc_ne : R.coeff 0 ≠ 0 := fun h0 => hR_ne (by rw [hR_eq, h0, Polynomial.C_0])
  intro z hz
  have hQz : Q.eval z = 0 := by
    dsimp only [Q]; rwa [Polynomial.eval_map, ← Polynomial.aeval_def]
  rw [hQR, hR_eq, Polynomial.eval_mul, Polynomial.eval_C] at hQz
  have hev_prod : Polynomial.eval z (∏ j ∈ Finset.range d, (Polynomial.X - Polynomial.C (r j : ℂ))) =
      ∏ j ∈ Finset.range d, Polynomial.eval z (Polynomial.X - Polynomial.C (r j : ℂ)) :=
    map_prod (Polynomial.evalRingHom z) (fun j => Polynomial.X - Polynomial.C (r j : ℂ)) (Finset.range d)
  rw [hev_prod] at hQz
  have hprod0 : (∏ j ∈ Finset.range d, Polynomial.eval z (Polynomial.X - Polynomial.C (r j : ℂ))) = 0 :=
    (mul_eq_zero.mp hQz).resolve_right hc_ne
  obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hprod0
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hj0
  rw [sub_eq_zero.mp hj0, Complex.ofReal_im]

/-- **`GRH12a.2` (Degree-1 Linear Jensen Hyperbolicity Companion):**
    Any degree-1 Jensen polynomial `γ_n + γ_{n+1} X` with `γ_{n+1} ≠ 0` is hyperbolic. -/
theorem jensenPoly_deg1_hyperbolic {γ : ℕ → ℝ} {n : ℕ} (hlead : γ (n + 1) ≠ 0) :
    IsHyperbolicRealPoly (jensenPoly γ 1 n) := by
  intro z hz
  have hev : Polynomial.aeval z (jensenPoly γ 1 n) = (γ n : ℂ) + (γ (n + 1) : ℂ) * z := by
    unfold jensenPoly
    rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.add_zero]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, pow_zero, pow_one,
      map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_one]
    rfl
  rw [hev] at hz
  have him := congrArg Complex.im hz
  simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
    zero_mul, add_zero, Complex.zero_im] at him
  exact (mul_eq_zero.mp him).resolve_left hlead

-- ============================================================================
-- SECTION 2 (`GRH12a.3`): PURE-`ℕ` CLEARED-DENOMINATOR `P36` SIGN-ALT CERTIFIER
-- ============================================================================

/-- Exact cleared-denominator integer weight for term `k` of `J^{d,0}(-p/q)`:
    `C(d, k) * k! * ((2d)! / (2k)!) * p^k * q^{d - k}`. -/
def jensenTermScale (d k p q : ℕ) : ℕ :=
  Nat.choose d k * Nat.factorial k * (Nat.factorial (2 * d) / Nat.factorial (2 * k)) * p ^ k * q ^ (d - k)

/-- Structural accumulator for `(evenLo, evenHi, oddLo, oddHi)` across `k = 0..m-1`. -/
def jensenSignedSumsAux (d p q : ℕ) (moms : List (ℕ × ℕ)) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 0, 0, 0)
  | m + 1 =>
      let prev := jensenSignedSumsAux d p q moms m
      let sc := jensenTermScale d m p q
      let b := moms.getD m (0, 0)
      if m % 2 == 0 then
        (prev.1 + sc * b.1, prev.2.1 + sc * b.2, prev.2.2.1, prev.2.2.2)
      else
        (prev.1, prev.2.1, prev.2.2.1 + sc * b.1, prev.2.2.2 + sc * b.2)

/-- Pure-`ℕ` strict sign test for `J^{d,0}(-p/q)` at sample index `j`. -/
def checkJensenNode36 (d j : ℕ) (moms : List (ℕ × ℕ)) (node : ℕ × ℕ) : Bool :=
  let s := jensenSignedSumsAux d node.1 node.2 moms (d + 1)
  Nat.blt 0 node.2 &&
    if (d - j) % 2 == 0 then Nat.blt s.2.2.2 s.1 else Nat.blt s.2.1 s.2.2.1

/-- Check strictly decreasing non-negative rationals `p_0/q_0 > p_1/q_1 > ... > p_d/q_d`
    (equivalently `-p_0/q_0 < -p_1/q_1 < ... < -p_d/q_d` strictly increasing). -/
def checkNodesStrictDec : List (ℕ × ℕ) → Bool
  | [] => true
  | [(_, q)] => Nat.blt 0 q
  | (p0, q0) :: (p1, q1) :: rest =>
      Nat.blt 0 q0 && Nat.blt (p1 * q0) (p0 * q1) && checkNodesStrictDec ((p1, q1) :: rest)

/-- Check `checkJensenNode36` on every node in `rNodes` starting at index `j`. -/
def checkAllNodes36 (d : ℕ) (moms : List (ℕ × ℕ)) : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | nd :: rest, j => checkJensenNode36 d j moms nd && checkAllNodes36 d moms rest (j + 1)

/-- One-shot pure-`ℕ` Row-0 Degree-`d` Jensen hyperbolicity certifier at scale `P36 = 10^{36}`. -/
def checkJensenSignAlt36 (d : ℕ) (moms : List (ℕ × ℕ)) (rNodes : List (ℕ × ℕ)) : Bool :=
  Nat.ble 1 d && (moms.length == d + 1) && (rNodes.length == d + 1) &&
    Nat.blt 0 (moms.getD d (0, 0)).1 &&
    checkNodesStrictDec rNodes &&
    checkAllNodes36 d moms rNodes 0

private theorem bool_and_split_h {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  Bool.and_eq_true_iff.mp h

private theorem checkNodesStrictDec_sound :
    ∀ (xs : List (ℕ × ℕ)), checkNodesStrictDec xs = true →
      (∀ j : ℕ, j < xs.length → 0 < (xs.getD j (0, 0)).2) ∧
      (∀ j : ℕ, j + 1 < xs.length →
        (xs.getD (j + 1) (0, 0)).1 * (xs.getD j (0, 0)).2 <
          (xs.getD j (0, 0)).1 * (xs.getD (j + 1) (0, 0)).2)
  | [], _ => ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | [(p0, q0)], h => by
      unfold checkNodesStrictDec at h
      refine ⟨fun j hj => ?_, fun j hj => by simp at hj⟩
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0; simpa using Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h)
  | (p0, q0) :: (p1, q1) :: rest, h => by
      unfold checkNodesStrictDec at h
      obtain ⟨hleft, hrec⟩ := bool_and_split_h h
      obtain ⟨hq0_b, hlt_b⟩ := bool_and_split_h hleft
      have ih := checkNodesStrictDec_sound ((p1, q1) :: rest) hrec
      constructor
      · intro j hj
        cases j with
        | zero => simpa using Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hq0_b)
        | succ j' => simpa using ih.1 j' (Nat.lt_of_succ_lt_succ hj)
      · intro j hj
        cases j with
        | zero => simpa using Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hlt_b)
        | succ j' => simpa using ih.2 j' (Nat.lt_of_succ_lt_succ hj)

private theorem checkAllNodes36_sound (d : ℕ) (moms : List (ℕ × ℕ)) :
    ∀ (xs : List (ℕ × ℕ)) (j0 : ℕ), checkAllNodes36 d moms xs j0 = true →
      ∀ i : ℕ, i < xs.length → checkJensenNode36 d (j0 + i) moms (xs.getD i (0, 0)) = true
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | nd :: rest, j0, h, i, hi => by
      unfold checkAllNodes36 at h
      obtain ⟨h0, hrec⟩ := bool_and_split_h h
      cases i with
      | zero => simpa only [Nat.add_zero, List.getD_cons_zero] using h0
      | succ i' =>
          have ih := checkAllNodes36_sound d moms rest (j0 + 1) hrec i' (Nat.lt_of_succ_lt_succ hi)
          simpa only [List.getD_cons_succ, show j0 + 1 + i' = j0 + (i' + 1) by ring] using ih

private theorem jensenSignedSumsAux_sound {γ M : ℕ → ℝ} {d p q : ℕ} {moms : List (ℕ × ℕ)}
    (hq : 0 < q)
    (hγ : ∀ k : ℕ, k ≤ d → γ k = ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) * M k)
    (hmoms : ∀ k : ℕ, k ≤ d →
      (((moms.getD k (0, 0)).1 : ℕ) : ℝ) / (P36 : ℝ) ≤ M k ∧
      M k ≤ (((moms.getD k (0, 0)).2 : ℕ) : ℝ) / (P36 : ℝ)) :
    ∀ m : ℕ, m ≤ d + 1 →
      let s := jensenSignedSumsAux d p q moms m
      let scale : ℝ := (P36 : ℝ) * (Nat.factorial (2 * d) : ℝ) * (q : ℝ) ^ d
      ((s.1 : ℝ) - (s.2.2.2 : ℝ)) ≤
        scale * ∑ k ∈ Finset.range m, (Nat.choose d k : ℝ) * γ k * (-((p : ℝ) / (q : ℝ))) ^ k ∧
      scale * ∑ k ∈ Finset.range m, (Nat.choose d k : ℝ) * γ k * (-((p : ℝ) / (q : ℝ))) ^ k ≤
        ((s.2.1 : ℝ) - (s.2.2.1 : ℝ))
  | 0, _ => by simp [jensenSignedSumsAux]
  | m + 1, hm => by
      have ih := jensenSignedSumsAux_sound (p := p) hq hγ hmoms m (Nat.le_of_succ_le hm)
      have hmd : m ≤ d := Nat.lt_succ_iff.mp hm
      dsimp only at ih ⊢
      unfold jensenSignedSumsAux; dsimp only
      rw [Finset.sum_range_succ, mul_add]
      -- Simplify `scale * (choose d m * γ m * (-(p/q))^m) = (-1)^m * (jensenTermScale d m p q : ℝ) * (P36 * M m)`
      have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
      have hfac_dvd : Nat.factorial (2 * m) ∣ Nat.factorial (2 * d) :=
        Nat.factorial_dvd_factorial (by linarith)
      have hfac_mul : ((Nat.factorial (2 * d) / Nat.factorial (2 * m) : ℕ) : ℝ) * (Nat.factorial (2 * m) : ℝ) =
          (Nat.factorial (2 * d) : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hfac_dvd
      have hq_split : (q : ℝ) ^ d = (q : ℝ) ^ m * (q : ℝ) ^ (d - m) := by
        rw [← pow_add, Nat.add_sub_of_le hmd]
      have hterm_eq :
          (P36 : ℝ) * (Nat.factorial (2 * d) : ℝ) * (q : ℝ) ^ d *
            ((Nat.choose d m : ℝ) * γ m * (-((p : ℝ) / (q : ℝ))) ^ m) =
          ((-1 : ℝ) ^ m) * ((jensenTermScale d m p q : ℕ) : ℝ) * ((P36 : ℝ) * M m) := by
        rw [hγ m hmd, neg_eq_neg_one_mul, mul_pow, div_pow, ← hfac_mul, hq_split]
        unfold jensenTermScale
        have hfm_ne : (Nat.factorial (2 * m) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
        have hqm_ne : (q : ℝ) ^ m ≠ 0 := (pow_pos hqR m).ne'
        push_cast
        field_simp [hfm_ne, hqm_ne]
      have hb := hmoms m hmd
      have hPM_lo : ((moms.getD m (0, 0)).1 : ℝ) ≤ (P36 : ℝ) * M m := by
        have h1 := (div_le_iff₀ P36_posR).mp hb.1; linarith
      have hPM_hi : (P36 : ℝ) * M m ≤ ((moms.getD m (0, 0)).2 : ℝ) := by
        have h1 := (le_div_iff₀ P36_posR).mp hb.2; linarith
      have hsc_nn : (0 : ℝ) ≤ ((jensenTermScale d m p q : ℕ) : ℝ) := Nat.cast_nonneg _
      rcases Nat.mod_two_eq_zero_or_one m with heven | hodd
      · simp only [heven, beq_self_eq_true, ↓reduceIte]
        have hneg1 : (-1 : ℝ) ^ m = 1 := by
          obtain ⟨t, ht⟩ : ∃ t, m = 2 * t := ⟨m / 2, by linarith [Nat.div_add_mod m 2]⟩
          rw [ht, pow_mul]; norm_num
        rw [hterm_eq, hneg1, one_mul]
        have hlo := mul_le_mul_of_nonneg_left hPM_lo hsc_nn
        have hhi := mul_le_mul_of_nonneg_left hPM_hi hsc_nn
        push_cast; constructor <;> linarith [ih.1, ih.2]
      · have hne : (m % 2 == 0) = false := by rw [hodd]; rfl
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hneg1 : (-1 : ℝ) ^ m = -1 := by
          obtain ⟨t, ht⟩ : ∃ t, m = 2 * t + 1 := ⟨m / 2, by linarith [Nat.div_add_mod m 2]⟩
          rw [ht, pow_succ, pow_mul]; norm_num
        rw [hterm_eq, hneg1]
        have hlo := mul_le_mul_of_nonneg_left hPM_lo hsc_nn
        have hhi := mul_le_mul_of_nonneg_left hPM_hi hsc_nn
        push_cast; constructor <;> linarith [ih.1, ih.2]

/-- **`GRH12a.3` (Master Pure-`ℕ` Row-0 Degree-`d` Jensen Hyperbolicity Certifier at Scale `P36`):**
    Certifies `IsHyperbolicRealPoly (jensenPoly γ d 0)` for ANY degree `d ≥ 1` from `P36` moment
    brackets `moms` and non-positive rational nodes `rNodes` via a single `rfl` check on
    `checkJensenSignAlt36 d moms rNodes = true`! -/
theorem jensenPoly_row0_hyperbolic_of_signAlt36 {γ M : ℕ → ℝ} {d : ℕ}
    {moms rNodes : List (ℕ × ℕ)}
    (hγ : ∀ k : ℕ, k ≤ d → γ k = ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) * M k)
    (hmoms : ∀ k : ℕ, k ≤ d →
      (((moms.getD k (0, 0)).1 : ℕ) : ℝ) / (P36 : ℝ) ≤ M k ∧
      M k ≤ (((moms.getD k (0, 0)).2 : ℕ) : ℝ) / (P36 : ℝ))
    (hchk : checkJensenSignAlt36 d moms rNodes = true) :
    IsHyperbolicRealPoly (jensenPoly γ d 0) := by
  unfold checkJensenSignAlt36 at hchk
  obtain ⟨hchk, hall_b⟩ := bool_and_split_h hchk
  obtain ⟨hchk, hdec_b⟩ := bool_and_split_h hchk
  obtain ⟨hchk, hlead_b⟩ := bool_and_split_h hchk
  obtain ⟨hchk, hrlen_b⟩ := bool_and_split_h hchk
  obtain ⟨hd1_b, hmlen_b⟩ := bool_and_split_h hchk
  have _hd1 : 1 ≤ d := Nat.le_of_ble_eq_true hd1_b
  have hrlen : rNodes.length = d + 1 := eq_of_beq hrlen_b
  have hlead_nat : 0 < (moms.getD d (0, 0)).1 := Nat.le_of_ble_eq_true hlead_b
  have hMd_pos : 0 < M d := lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hlead_nat) P36_posR) (hmoms d le_rfl).1
  have hγd_ne : γ (0 + d) ≠ 0 := by
    rw [Nat.zero_add, hγ d le_rfl]
    exact (mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))) hMd_pos).ne'
  have hdeg := jensenPoly_ne_zero_and_natDegree (γ := γ) (d := d) (n := 0) hγd_ne
  have hdec := checkNodesStrictDec_sound rNodes hdec_b
  have hall := checkAllNodes36_sound d moms rNodes 0 hall_b
  let x : ℕ → ℝ := fun j => -(((rNodes.getD j (0, 0)).1 : ℝ) / ((rNodes.getD j (0, 0)).2 : ℝ))
  have hx_strict : ∀ i : ℕ, i < d → x i < x (i + 1) := fun i hi => by
    dsimp only [x]
    have hqi : (0 : ℝ) < ((rNodes.getD i (0, 0)).2 : ℝ) :=
      Nat.cast_pos.mpr (hdec.1 i (by rw [hrlen]; linarith))
    have hqi1 : (0 : ℝ) < ((rNodes.getD (i + 1) (0, 0)).2 : ℝ) :=
      Nat.cast_pos.mpr (hdec.1 (i + 1) (by rw [hrlen]; linarith))
    have hltN : ((rNodes.getD (i + 1) (0, 0)).1 : ℝ) * ((rNodes.getD i (0, 0)).2 : ℝ) <
        ((rNodes.getD i (0, 0)).1 : ℝ) * ((rNodes.getD (i + 1) (0, 0)).2 : ℝ) := by
      exact_mod_cast hdec.2 i (by rw [hrlen]; linarith)
    have hdiv : ((rNodes.getD (i + 1) (0, 0)).1 : ℝ) / ((rNodes.getD (i + 1) (0, 0)).2 : ℝ) <
        ((rNodes.getD i (0, 0)).1 : ℝ) / ((rNodes.getD i (0, 0)).2 : ℝ) := by
      rw [div_lt_div_iff₀ hqi1 hqi]; linarith
    linarith
  have hsign : ∀ j : ℕ, j ≤ d →
      ((d - j) % 2 = 0 → 0 < Polynomial.eval (x j) (jensenPoly γ d 0)) ∧
      ((d - j) % 2 ≠ 0 → Polynomial.eval (x j) (jensenPoly γ d 0) < 0) := fun j hj => by
    have hnd := hall j (by rw [hrlen]; exact Nat.lt_succ_of_le hj)
    rw [Nat.zero_add] at hnd
    unfold checkJensenNode36 at hnd
    obtain ⟨hqj_b, hcmp_b⟩ := bool_and_split_h hnd
    have hqj : 0 < (rNodes.getD j (0, 0)).2 := Nat.le_of_ble_eq_true hqj_b
    have hsum := jensenSignedSumsAux_sound (γ := γ) (M := M) (d := d)
      (p := (rNodes.getD j (0, 0)).1) (q := (rNodes.getD j (0, 0)).2)
      hqj hγ hmoms (d + 1) le_rfl
    dsimp only at hsum
    have hev_eq : Polynomial.eval (x j) (jensenPoly γ d 0) =
        ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) * γ k * (-(((rNodes.getD j (0, 0)).1 : ℝ) / ((rNodes.getD j (0, 0)).2 : ℝ))) ^ k := by
      rw [jensenPoly_eval_eq]; refine Finset.sum_congr rfl fun k _ => by rw [Nat.zero_add]
    have hsc_pos : (0 : ℝ) < (P36 : ℝ) * (Nat.factorial (2 * d) : ℝ) * ((rNodes.getD j (0, 0)).2 : ℝ) ^ d := by
      have h1 : (0 : ℝ) < (Nat.factorial (2 * d) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have h2 : (0 : ℝ) < ((rNodes.getD j (0, 0)).2 : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hqj) d
      exact mul_pos (mul_pos P36_posR h1) h2
    rw [← hev_eq] at hsum
    constructor
    · intro heven
      simp only [heven, beq_self_eq_true, ↓reduceIte] at hcmp_b
      have hlt : ((jensenSignedSumsAux d (rNodes.getD j (0, 0)).1 (rNodes.getD j (0, 0)).2 moms (d + 1)).2.2.2 : ℝ) <
          ((jensenSignedSumsAux d (rNodes.getD j (0, 0)).1 (rNodes.getD j (0, 0)).2 moms (d + 1)).1 : ℝ) := by
        exact_mod_cast Nat.le_of_ble_eq_true hcmp_b
      nlinarith [hsum.1]
    · intro hodd
      have hne : ((d - j) % 2 == 0) = false := beq_false_of_ne hodd
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hcmp_b
      have hlt : ((jensenSignedSumsAux d (rNodes.getD j (0, 0)).1 (rNodes.getD j (0, 0)).2 moms (d + 1)).2.1 : ℝ) <
          ((jensenSignedSumsAux d (rNodes.getD j (0, 0)).1 (rNodes.getD j (0, 0)).2 moms (d + 1)).2.2.1 : ℝ) := by
        exact_mod_cast Nat.le_of_ble_eq_true hcmp_b
      nlinarith [hsum.2]
  exact isHyperbolicRealPoly_of_strict_sign_alternation hdeg.1 hdeg.2 x hx_strict hsign

end

#print axioms jensenPoly_ne_zero_and_natDegree
#print axioms isHyperbolicRealPoly_of_strict_sign_alternation
#print axioms jensenPoly_deg1_hyperbolic
#print axioms jensenPoly_row0_hyperbolic_of_signAlt36

end ExactFlickerTheorem.RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge
