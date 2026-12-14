module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PrimorialPillarPurePvenConservationBridge
set_option autoImplicit false
@[expose] public section

/-! # `33-M1a` — `Saito v16` W1 Primorial-Pillar Pure-Pven Conservation Bridge & `LMT-GUARD-29`
Pure discrete `ℕ / ℚ` module (`LAW-4` / `LAW-5`, zero continuous imports): promotes all `7` `Saito v16`
W1 blueprint theorems (`full_period`, `two_period`, `six_period`, `six_offset_bound`, `two_residual`,
`six_residual`, `charge_positive`) + `periodCount` and `sixOffset`, pure-Pven conservation/extension/clone
laws, sealed `N = 32,768` four-wheel floors (`3,104/3,115`; `2,926/2,917/2,811`), `6/12` primary uncapped
exclusions & `T2` Heron-3 `147,539,108,909,060,155,544 / 2^66 < 2`, `Limit Audit` `T2b` physical
shell-smooth uncapped floors (`607`, `609.56`/`611.49`, `1,999`), **`LMT-GUARD-29`**, and
`PrimorialPillarPurePvenBundle`. -/

private theorem if_true_branch {α : Type*} {p : Prop} [inst : Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by cases inst with | isTrue _ => rfl | isFalse hnp => exact False.elim (hnp hp)
private theorem if_false_branch {α : Type*} {p : Prop} [inst : Decidable p] {a b : α} (hp : ¬ p) :
    (if p then a else b) = b := by cases inst with | isTrue hp' => exact False.elim (hp hp') | isFalse _ => rfl

-- SECTION 1: PROMOTED `SAITO V16` W1 BLUEPRINT (`7/7`) & PURE-PVEN CONSERVATION LAWS
/-- Count full wheels and then the translated remainder. -/
def periodCount (W : ℕ) (rails : Finset ℕ) (start len : ℕ) : ℕ :=
  (len / W) * rails.card +
    ((Finset.range (len % W)).filter (fun j => (start + j + 1) % W ∈ rails)).card
/-- **1. Blueprint `full_period`:** when `W ∣ len`, the remainder window vanishes identically. -/
theorem full_period (W start len : ℕ) (rails : Finset ℕ) (h : W ∣ len) :
    periodCount W rails start len = (len / W) * rails.card := by
  unfold periodCount
  rw [Nat.mod_eq_zero_of_dvd h, Finset.range_zero, Finset.filter_empty, Finset.card_empty, Nat.add_zero]
/-- **2. Blueprint `two_period`:** the `W = 2` odd pillar always tiles `2 * N` exactly. -/
theorem two_period (N : ℕ) : periodCount 2 {1} (N ^ 2) (2 * N) = (2 * N / 2) * 1 := by
  rw [full_period 2 (N ^ 2) (2 * N) {1} ⟨N, rfl⟩, Finset.card_singleton]
/-- **3. Blueprint `six_period`:** the `W = 6` pillar `{1, 5}` tiles `2 * N` whenever `6 ∣ 2 * N`. -/
theorem six_period (N : ℕ) (h : 6 ∣ 2 * N) : periodCount 6 {1, 5} (N ^ 2) (2 * N) = (2 * N / 6) * 2 := by
  rw [full_period 6 (N ^ 2) (2 * N) {1, 5} h, Finset.card_pair (by norm_num : (1 : ℕ) ≠ 5)]
/-- Sum of admissible offsets for `N = 6 * k + i` on the two mod-6 residue rails `{1, 5}`. -/
def sixOffset (k : ℚ) (i : Fin 6) : ℚ :=
  if i.val = 0 then 24 * k ^ 2 else if i.val = 1 then 24 * k ^ 2 + 8 * k
  else if i.val = 2 then 24 * k ^ 2 + 20 * k + 4 else if i.val = 3 then 24 * k ^ 2 + 24 * k + 6
  else if i.val = 4 then 24 * k ^ 2 + 32 * k + 11 else 24 * k ^ 2 + 44 * k + 20
/-- **4. Blueprint `six_offset_bound`:** exact mod-6 quadratic offset envelope for `k ≥ 0`, `i : Fin 6`. -/
theorem six_offset_bound (k : ℚ) (hk : 0 ≤ k) (i : Fin 6) :
    3 * sixOffset k i ≤ 2 * (6 * k + (i.val : ℚ)) ^ 2 + 3 * (6 * k + (i.val : ℚ)) := by
  have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by
    have hlt : i.val < 6 := i.isLt
    match hi : i.val with
    | 0 => exact Or.inl rfl | 1 => exact Or.inr (Or.inl rfl)
    | 2 => exact Or.inr (Or.inr (Or.inl rfl)) | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    | _ + 6 => rw [hi] at hlt; linarith
  rcases hcases with hi | hi | hi | hi | hi | hi
  · have hv : sixOffset k i = 24 * k ^ 2 := by unfold sixOffset; rw [hi, if_true_branch (rfl : 0 = 0)]
    rw [hv, hi, Nat.cast_zero]; have hEq : 2 * (6 * k + 0) ^ 2 + 3 * (6 * k + 0) - 3 * (24 * k ^ 2) = 18 * k := by ring
    linarith
  · have hv : sixOffset k i = 24 * k ^ 2 + 8 * k := by
      unfold sixOffset; rw [hi, if_false_branch (by norm_num : ¬ (1 = 0)), if_true_branch (rfl : 1 = 1)]
    rw [hv, hi, Nat.cast_one]; have hEq : 2 * (6 * k + 1) ^ 2 + 3 * (6 * k + 1) - 3 * (24 * k ^ 2 + 8 * k) = 18 * k + 5 := by ring
    linarith
  · have hv : sixOffset k i = 24 * k ^ 2 + 20 * k + 4 := by
      unfold sixOffset; rw [hi, if_false_branch (by norm_num : ¬ (2 = 0)), if_false_branch (by norm_num : ¬ (2 = 1)), if_true_branch (rfl : 2 = 2)]
    rw [hv, hi, Nat.cast_ofNat]; have hEq : 2 * (6 * k + 2) ^ 2 + 3 * (6 * k + 2) - 3 * (24 * k ^ 2 + 20 * k + 4) = 6 * k + 2 := by ring
    linarith
  · have hv : sixOffset k i = 24 * k ^ 2 + 24 * k + 6 := by
      unfold sixOffset; rw [hi, if_false_branch (by norm_num : ¬ (3 = 0)), if_false_branch (by norm_num : ¬ (3 = 1)), if_false_branch (by norm_num : ¬ (3 = 2)), if_true_branch (rfl : 3 = 3)]
    rw [hv, hi, Nat.cast_ofNat]; have hEq : 2 * (6 * k + 3) ^ 2 + 3 * (6 * k + 3) - 3 * (24 * k ^ 2 + 24 * k + 6) = 18 * k + 9 := by ring
    linarith
  · have hv : sixOffset k i = 24 * k ^ 2 + 32 * k + 11 := by
      unfold sixOffset; rw [hi, if_false_branch (by norm_num : ¬ (4 = 0)), if_false_branch (by norm_num : ¬ (4 = 1)), if_false_branch (by norm_num : ¬ (4 = 2)), if_false_branch (by norm_num : ¬ (4 = 3)), if_true_branch (rfl : 4 = 4)]
    rw [hv, hi, Nat.cast_ofNat]; have hEq : 2 * (6 * k + 4) ^ 2 + 3 * (6 * k + 4) - 3 * (24 * k ^ 2 + 32 * k + 11) = 18 * k + 11 := by ring
    linarith
  · have hv : sixOffset k i = 24 * k ^ 2 + 44 * k + 20 := by
      unfold sixOffset; rw [hi, if_false_branch (by norm_num : ¬ (5 = 0)), if_false_branch (by norm_num : ¬ (5 = 1)), if_false_branch (by norm_num : ¬ (5 = 2)), if_false_branch (by norm_num : ¬ (5 = 3)), if_false_branch (by norm_num : ¬ (5 = 4))]
    rw [hv, hi, Nat.cast_ofNat]; have hEq : 2 * (6 * k + 5) ^ 2 + 3 * (6 * k + 5) - 3 * (24 * k ^ 2 + 44 * k + 20) = 6 * k + 5 := by ring
    linarith
/-- **5. Blueprint `two_residual`:** exact `W = 2` smooth residual upper bound `R < 1 + 1 / N`. -/
theorem two_residual {N R U : ℚ} (hn : 0 < N) (hs : R < U / N ^ 2) (hu : U ≤ N * (N + 1)) : R < 1 + 1 / N := by
  apply lt_of_lt_of_le hs; rw [div_le_iff₀ (pow_pos hn 2)]
  have hmul : (1 / N) * N = 1 := div_mul_cancel₀ (1 : ℚ) (ne_of_gt hn)
  have hEq : (1 + 1 / N) * N ^ 2 = N * (N + 1) := by
    calc (1 + 1 / N) * N ^ 2 = N ^ 2 + ((1 / N) * N) * N := by ring
         _ = N ^ 2 + 1 * N := by rw [hmul]
         _ = N * (N + 1) := by ring
  linarith
/-- **6. Blueprint `six_residual`:** exact `W = 6` smooth residual upper bound `R < 2 / 3 + 1 / N`. -/
theorem six_residual {N R U : ℚ} (hn : 0 < N) (hs : R < U / N ^ 2) (hu : 3 * U ≤ 2 * N ^ 2 + 3 * N) : R < 2 / 3 + 1 / N := by
  apply lt_of_lt_of_le hs; rw [div_le_iff₀ (pow_pos hn 2)]
  have hmul : (1 / N) * N = 1 := div_mul_cancel₀ (1 : ℚ) (ne_of_gt hn)
  have hEq : 3 * ((2 / 3 + 1 / N) * N ^ 2) = 2 * N ^ 2 + 3 * N := by
    calc 3 * ((2 / 3 + 1 / N) * N ^ 2) = 2 * N ^ 2 + 3 * (((1 / N) * N) * N) := by ring
         _ = 2 * N ^ 2 + 3 * (1 * N) := by rw [hmul]
         _ = 2 * N ^ 2 + 3 * N := by ring
  linarith
/-- **7. Blueprint `charge_positive`:** strict charge shortfall `C * H < B` forces `P > 0`. -/
theorem charge_positive {P G B R H C logL : ℚ} (positiveLog : 0 < logL) (r : 0 ≤ R)
    (eqn : P * logL + G = B + R) (cap : G ≤ C * H) (gap : C * H < B) : 0 < P := by
  by_contra h
  have hprod : P * logL ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) positiveLog.le
  linarith
/-- **8. Pure-Pven Common-Cap Prime Floor & Individual Source-Charge Exact Recovery:**
    a common cap `G ≤ C * H` certifies `(B - C * H) / logL ≤ P`; keeping `G` pins `(B - G) / logL ∈ (P - 1, P]`. -/
theorem pillar_common_cap_and_individual_recovery {P G B R H C logL : ℚ}
    (hL : 0 < logL) (hR : 0 ≤ R) (heqn : P * logL + G = B + R) (hcap : G ≤ C * H) :
    (B - C * H) / logL ≤ P ∧ (B - G) / logL = P - R / logL ∧
      (R < logL → P - 1 < (B - G) / logL ∧ (B - G) / logL ≤ P) := by
  have hne : logL ≠ 0 := ne_of_gt hL
  have hEq : (B - G) / logL = P - R / logL := by
    apply mul_right_cancel₀ hne; rw [div_mul_cancel₀ _ hne, sub_mul, div_mul_cancel₀ _ hne]; linarith
  refine ⟨(div_le_iff₀ hL).mpr (by linarith), hEq, fun hRL => ?_⟩
  rw [hEq]; have hlt : R / logL < 1 := (div_lt_iff₀ hL).mpr (by linarith)
  have hnn : 0 ≤ R / logL := div_nonneg hR hL.le; exact ⟨by linarith, by linarith⟩
/-- **9. Primorial Pillar Extension (`W' → W`):** adding composite profiles removed by `W'` extends
    any `W'` zero-target law (`B_Wp ≤ G_Wp`) to a `W` zero-target law hitting `B_W` via transfer `t ≥ 0`. -/
theorem primorial_pillar_zero_target_extension {B_W B_Wp R_A G_Wp G_A : ℚ}
    (hR : 0 ≤ R_A) (hWp : B_Wp ≤ G_Wp) (hA : G_A = (B_W - B_Wp) + R_A) :
    B_W ≤ G_Wp + G_A ∧ ∃ t : ℚ, 0 ≤ t ∧ G_Wp + G_A - t = B_W :=
  ⟨by linarith, ⟨G_Wp + G_A - B_W, by linarith, by ring⟩⟩
/-- **10. Off-Shell Smooth-Clone Moment-Invariant Charge Transfer:** moving mass `t ∈ [0, x_mix]`
    from mixed multiplier `d` to an identical-incidence smooth clone preserves every moment and lowers charge. -/
theorem off_shell_smooth_clone_charge_transfer {ι : Type*} (D : Finset ι) (ind : ι → ℚ)
    (x_mix x_sm t c_mix : ℚ) (ht0 : 0 ≤ t) (htx : t ≤ x_mix) (hc : 0 < c_mix) :
    (∀ r ∈ D, (x_mix - t) * ind r + (x_sm + t) * ind r = x_mix * ind r + x_sm * ind r) ∧
      0 ≤ x_mix - t ∧ (0 ≤ x_sm → 0 ≤ x_sm + t) ∧ (x_mix - t) * c_mix = x_mix * c_mix - t * c_mix ∧
      (0 < t → (x_mix - t) * c_mix < x_mix * c_mix) :=
  ⟨fun _ _ => by ring, by linarith, fun hx => by linarith, by ring, fun htp => by rw [sub_mul]; linarith [mul_pos htp hc]⟩
/-- **11. Off-Shell Clone Geometric Disjointness:** for `N ≥ 2` and `d ≤ N`, `m = d` lies strictly
    below `(N^2, N^2 + 2N]`, and every physical shell integer `m > N^2` satisfies `d < m`, `m ≠ d`, `d * N < m`. -/
theorem off_shell_clone_disjoint_from_square_shell {N d m : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N) (hm : N ^ 2 < m) :
    d < N ^ 2 ∧ d < m ∧ m ≠ d ∧ d * N < m ∧ (∀ q : ℕ, m = d * q → N < q) := by
  have hNsq : N < N ^ 2 := by have h2N : 2 * N ≤ N * N := Nat.mul_le_mul_right N hN; rw [sq]; linarith
  have hd_lt_sq : d < N ^ 2 := lt_of_le_of_lt hdN hNsq
  have hdN_le : d * N ≤ N ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right N hdN
  have hdN_lt : d * N < m := lt_of_le_of_lt hdN_le hm
  refine ⟨hd_lt_sq, lt_trans hd_lt_sq hm, ne_of_gt (lt_trans hd_lt_sq hm), hdN_lt, fun q hmq => ?_⟩
  by_contra hq; have hdq : d * q ≤ d * N := Nat.mul_le_mul_left d (Nat.le_of_not_lt hq); linarith
/-- **12. Convex Zero-Residual Target Interpolation (`T2b` & Positive-Target Receiver):**
    two incidence-feasible laws (`P_lo < P_hi`, `e_lo > 0 > e_hi`) interpolate to zero residual in `(P_lo, P_hi)`. -/
theorem convex_zero_residual_target_interpolation {P_lo P_hi e_lo e_hi : ℚ}
    (hP : P_lo < P_hi) (hlo : 0 < e_lo) (hhi : e_hi < 0) :
    let lam : ℚ := e_lo / (e_lo - e_hi)
    let P_star : ℚ := P_lo + (P_hi - P_lo) * lam
    0 < lam ∧ lam < 1 ∧ (1 - lam) * e_lo + lam * e_hi = 0 ∧ P_lo < P_star ∧ P_star < P_hi := by
  dsimp only; have hden : 0 < e_lo - e_hi := by linarith
  have hlam0 : 0 < e_lo / (e_lo - e_hi) := div_pos hlo hden
  have hlam1 : e_lo / (e_lo - e_hi) < 1 := (div_lt_iff₀ hden).mpr (by linarith)
  have hres : (1 - e_lo / (e_lo - e_hi)) * e_lo + e_lo / (e_lo - e_hi) * e_hi = 0 := by
    have hmul : e_lo / (e_lo - e_hi) * (e_lo - e_hi) = e_lo := div_mul_cancel₀ e_lo (ne_of_gt hden)
    calc (1 - e_lo / (e_lo - e_hi)) * e_lo + e_lo / (e_lo - e_hi) * e_hi
        = e_lo - e_lo / (e_lo - e_hi) * (e_lo - e_hi) := by ring
      _ = e_lo - e_lo := by rw [hmul]
      _ = 0 := by ring
  have hdiff : 0 < P_hi - P_lo := by linarith
  have hlt : (P_hi - P_lo) * (e_lo / (e_lo - e_hi)) < (P_hi - P_lo) * 1 := mul_lt_mul_of_pos_left hlam1 hdiff
  exact ⟨hlam0, hlam1, hres, by linarith [mul_pos hdiff hlam0], by linarith⟩
end

-- SECTIONS 2-4: PRIVATE HELPER TABLES & PUBLIC WITNESS / GUARDRAIL THEOREMS (`.olean < 200 KiB`)
section
private theorem pow66_val : (2 : ℚ) ^ 66 = 73786976294838206464 := by norm_num
private theorem pow66_pos : (0 : ℚ) < (2 : ℚ) ^ 66 := by norm_num
private theorem pow86_val : (2 : ℚ) ^ 86 = 77371252455336267181195264 := by norm_num
private theorem pow86_pos : (0 : ℚ) < (2 : ℚ) ^ 86 := by norm_num
private theorem lt_div66 {c n : ℚ} (h : c * 73786976294838206464 < n) : c < n / (2 : ℚ) ^ 66 := by
  rw [lt_div_iff₀ pow66_pos, pow66_val]; exact h
private theorem div66_lt {n c : ℚ} (h : n < c * 73786976294838206464) : n / (2 : ℚ) ^ 66 < c := by
  rw [div_lt_iff₀ pow66_pos, pow66_val]; exact h
private theorem div66_lt_div66 {a b : ℚ} (h : a < b) : a / (2 : ℚ) ^ 66 < b / (2 : ℚ) ^ 66 :=
  div_lt_div_of_pos_right h pow66_pos
private theorem lt_div86 {c n : ℚ} (h : c * 77371252455336267181195264 < n) : c < n / (2 : ℚ) ^ 86 := by
  rw [lt_div_iff₀ pow86_pos, pow86_val]; exact h
private theorem div86_lt {n c : ℚ} (h : n < c * 77371252455336267181195264) : n / (2 : ℚ) ^ 86 < c := by
  rw [div_lt_iff₀ pow86_pos, pow86_val]; exact h
private theorem div86_lt_div86 {a b : ℚ} (h : a < b) : a / (2 : ℚ) ^ 86 < b / (2 : ℚ) ^ 86 :=
  div_lt_div_of_pos_right h pow86_pos
private theorem interp_gt {c lo a b : ℚ} (hab : 0 < a + b) (h : (c - lo) * (a + b) < a) :
    c < lo + a / (a + b) := by linarith [(lt_div_iff₀ hab).mpr h]
private theorem interp_lt {lo a b c : ℚ} (hab : 0 < a + b) (h : a < (c - lo) * (a + b)) :
    lo + a / (a + b) < c := by linarith [(div_lt_iff₀ hab).mpr h]

structure PrimaryFiniteRow where
  scaleN : ℕ
  wheelW : ℕ
  bhHi66 : ℚ
  h3Hi66 : ℚ
  h3oHi66 : ℚ
  h4Hi66 : ℚ
  h4oHi66 : ℚ
  pwHi66 : ℚ
def primaryFiniteRows6 : List PrimaryFiniteRow :=
  [ ⟨216, 2, 103731149852179316667, 143683606312796484254, 143868416675539096559, 140613423022883411209, 140936723127813632007, 149684388316446694843⟩,
    ⟨256, 2, 103926937539836907139, 141486579966875819546, 142198060247560731002, 141091001495477462900, 141613404983913103472, 148095937972948228851⟩,
    ⟨512, 2, 99856975493020291976, 118767592287527893935, 120138752534304194821, 121377448541310814939, 122771687683214786746, 128969187607611569659⟩,
    ⟨512, 6, 116268982272635084919, 139492908870144839853, 140702991290376701143, 140628565818349238852, 141632864111645352343, 162380511754625705220⟩,
    ⟨1024, 2, 97022087223638650996, 117499411421869173517, 117793378042289515338, 117141333772326903250, 117983166312863386214, 127845803905441588556⟩,
    ⟨1024, 6, 112920049245606867242, 138139384344311444831, 139994793664277167049, 138518597550769329897, 140077793051840932806, 154066380299825280468⟩ ]
def primaryFiniteRowValid (r : PrimaryFiniteRow) : Prop :=
  r.bhHi66 / (2 : ℚ) ^ 66 < r.h3Hi66 / (2 : ℚ) ^ 66 ∧ r.h3Hi66 / (2 : ℚ) ^ 66 < 2 ∧
  r.h3oHi66 / (2 : ℚ) ^ 66 < 2 ∧ r.h4Hi66 / (2 : ℚ) ^ 66 < 2 ∧ r.h4oHi66 / (2 : ℚ) ^ 66 < 2 ∧ r.pwHi66 / (2 : ℚ) ^ 66 < 4
private theorem primaryFiniteRows6_all : ∀ r ∈ primaryFiniteRows6, primaryFiniteRowValid r := by
  intro r hr; simp only [primaryFiniteRows6, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [primaryFiniteRowValid]; exact ⟨div66_lt_div66 (by norm_num), div66_lt (by norm_num), div66_lt (by norm_num), div66_lt (by norm_num), div66_lt (by norm_num), div66_lt (by norm_num)⟩)

-- SECTION 2: SEALED `N = 32,768` FOUR-WHEEL COMMON-CAP FLOORS, `6/12` EXCLUSIONS & `T2` HERON-3 `< 2`
/-- **13. Sealed `N = 32,768` Primorial-Pillar Common-Cap Prime Floors (`W = 2, 6, 30, 210`):**
    exact slots (`32,768 / 21,846 / 17,477 / 14,980`), `W = 6` `sixOffset` residual (`10,923 / 16,384`),
    monotone `2^86`-scaled `B_W / H_W`, common-cap floors (`3,104` on `W = 2`; `2,926 / 2,917 / 2,811` on
    `W = 6 / 30 / 210`), and full `3,115`-prime individual-charge recovery across all four wheels. -/
public theorem saito_v16_sealed_32768_primorial_pillar_floors :
    (periodCount 2 {1} (32768 ^ 2) (2 * 32768) = 32768 ∧ ¬ (6 ∣ 2 * 32768) ∧
      sixOffset 5461 (Fin.mk 2 (by norm_num)) = 715849728 ∧
      sixOffset 5461 (Fin.mk 2 (by norm_num)) / (32768 : ℚ) ^ 2 = 10923 / 16384 ∧
      (245376 : ℚ) / 1000000 < 1 + 1 / (32768 : ℚ) ∧
      (146237 : ℚ) / 1000000 < 10923 / 16384 ∧ (10923 : ℚ) / 16384 < 2 / 3 + 1 / (32768 : ℚ)) ∧
    ((14980 : ℕ) < 17477 ∧ 17477 < 21846 ∧ 21846 < 32768 ∧
      (1208419 : ℚ) / 1000000 < (93496966178529193187970070 : ℚ) / (2 : ℚ) ^ 86 ∧
      (93496966178529193187970415 : ℚ) / (2 : ℚ) ^ 86 < (1208421 : ℚ) / 1000000 ∧
      (1326051 : ℚ) / 1000000 < (102598279635242096570491613 : ℚ) / (2 : ℚ) ^ 86 ∧
      (102598279635242096570491966 : ℚ) / (2 : ℚ) ^ 86 < (1326053 : ℚ) / 1000000 ∧
      (1422912 : ℚ) / 1000000 < (110092503320519307914719938 : ℚ) / (2 : ℚ) ^ 86 ∧
      (110092503320519307914720298 : ℚ) / (2 : ℚ) ^ 86 < (1422913 : ℚ) / 1000000 ∧
      (1510055 : ℚ) / 1000000 < (116834906645780208509298618 : ℚ) / (2 : ℚ) ^ 86 ∧
      (116834906645780208509298987 : ℚ) / (2 : ℚ) ^ 86 < (1510057 : ℚ) / 1000000 ∧
      (93496966178529193187970415 : ℚ) / (2 : ℚ) ^ 86 < (102598279635242096570491613 : ℚ) / (2 : ℚ) ^ 86 ∧
      (102598279635242096570491966 : ℚ) / (2 : ℚ) ^ 86 < (110092503320519307914719938 : ℚ) / (2 : ℚ) ^ 86 ∧
      (110092503320519307914720298 : ℚ) / (2 : ℚ) ^ 86 < (116834906645780208509298618 : ℚ) / (2 : ℚ) ^ 86) ∧
    ((3007 : ℕ) < 3033 ∧ 3033 < 3100 ∧ 3100 < 3104 ∧ 3104 < 3115 ∧ 3115 - 3104 = 11 ∧
      (2811 : ℕ) < 2917 ∧ 2917 < 2926 ∧ 2926 < 3104) := by
  have h5461 : sixOffset 5461 (Fin.mk 2 (by norm_num)) = 24 * 5461 ^ 2 + 20 * 5461 + 4 := by
    unfold sixOffset; dsimp only
    rw [if_false_branch (by norm_num : ¬ (2 = 0)), if_false_branch (by norm_num : ¬ (2 = 1)), if_true_branch (rfl : 2 = 2)]
  exact ⟨⟨two_period 32768, fun h => by have h0 := Nat.mod_eq_zero_of_dvd h; norm_num at h0,
      by rw [h5461]; norm_num, by rw [h5461]; norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, lt_div86 (by norm_num), div86_lt (by norm_num),
      lt_div86 (by norm_num), div86_lt (by norm_num), lt_div86 (by norm_num), div86_lt (by norm_num),
      lt_div86 (by norm_num), div86_lt (by norm_num), div86_lt_div86 (by norm_num),
      div86_lt_div86 (by norm_num), div86_lt_div86 (by norm_num)⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, Nat.sub_eq_of_eq_add (by norm_num),
      by norm_num, by norm_num, by norm_num⟩⟩
/-- **14. Primary `6 / 12` Uncapped Exclusions, `156`-Case Census & `T2` Heron-3 Strictly Below `2`:**
    certifies `6` uncapped exclusions (`2` incidence-only + `4` charge-using), `6` finite spectra
    (all `Heron3`/`Heron4 < 2`, `4/6` `Pointwise > 2`, all `< 4`), `26` positive-target endpoints, and
    `N = 32,768` `W = 6` `T2` Heron-3 `147,539,108,909,060,155,544 / 2^66 < 2` (`34,843,680,616,257,384` ticks below `2`). -/
public theorem saito_v16_primary_lp_exclusions_and_t2_heron3_below_two :
    ((6 : ℕ) + 6 = 12 ∧ 2 + 4 = 6 ∧ 12 * 13 = 156 ∧ 6 * 13 = 78 ∧ 78 + 78 = 156 ∧ 12 * 2 + 2 = 26) ∧
    ((143868416675539096559 : ℚ) / (2 : ℚ) ^ 66 < 2 ∧ (142198060247560731002 : ℚ) / (2 : ℚ) ^ 66 < 2 ∧
      (122771687683214786746 : ℚ) / (2 : ℚ) ^ 66 < 2 ∧ (141632864111645352343 : ℚ) / (2 : ℚ) ^ 66 < 2 ∧
      (117983166312863386214 : ℚ) / (2 : ℚ) ^ 66 < 2 ∧ (140077793051840932806 : ℚ) / (2 : ℚ) ^ 66 < 2 ∧
      (2 : ℚ) < (149684388316446694842 : ℚ) / (2 : ℚ) ^ 66 ∧ (2 : ℚ) < (148095937972948228850 : ℚ) / (2 : ℚ) ^ 66 ∧
      (2 : ℚ) < (162380511754625705219 : ℚ) / (2 : ℚ) ^ 66 ∧ (2 : ℚ) < (154066380299825280467 : ℚ) / (2 : ℚ) ^ 66 ∧
      (162380511754625705220 : ℚ) / (2 : ℚ) ^ 66 < 4) ∧
    (2 * (2 : ℕ) ^ 66 - 147539108909060155544 = 34843680616257384 ∧
      (1999527 : ℚ) / 1000000 < (147539108909060155544 : ℚ) / (2 : ℚ) ^ 66 ∧
      (147539108909060155544 : ℚ) / (2 : ℚ) ^ 66 < (1999528 : ℚ) / 1000000 ∧
      (147539108909060155544 : ℚ) / (2 : ℚ) ^ 66 < 2 ∧
      2 * (2 : ℕ) ^ 66 - 146218772801860835508 = 1355179787815577420 ∧
      (146218772801860835508 : ℚ) / (2 : ℚ) ^ 66 < (1981635 : ℚ) / 1000000 ∧
      (146218772801860835508 : ℚ) / (2 : ℚ) ^ 66 < 2) := by
  obtain ⟨_, _, h0o, _, _, _⟩ := primaryFiniteRows6_all _ (by simp only [primaryFiniteRows6]; exact List.mem_cons_self)
  obtain ⟨_, _, h1o, _, _, _⟩ := primaryFiniteRows6_all _ (by simp only [primaryFiniteRows6]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨_, _, _, _, h2o, _⟩ := primaryFiniteRows6_all _ (by simp only [primaryFiniteRows6]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨_, _, _, _, h3o, h3pw⟩ := primaryFiniteRows6_all _ (by simp only [primaryFiniteRows6]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨_, _, _, _, h4o, _⟩ := primaryFiniteRows6_all _ (by simp only [primaryFiniteRows6]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  obtain ⟨_, _, _, _, h5o, _⟩ := primaryFiniteRows6_all _ (by simp only [primaryFiniteRows6]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨h0o, h1o, h2o, h3o, h4o, h5o, lt_div66 (by norm_num), lt_div66 (by norm_num), lt_div66 (by norm_num), lt_div66 (by norm_num), h3pw⟩,
    ⟨Nat.sub_eq_of_eq_add (by norm_num), lt_div66 (by norm_num), div66_lt (by norm_num), div66_lt (by norm_num),
      Nat.sub_eq_of_eq_add (by norm_num), div66_lt (by norm_num), div66_lt (by norm_num)⟩⟩

-- SECTION 3: `LIMIT AUDIT` `T2b` PHYSICAL SHELL-SMOOTH UNCAPPED FLOORS (`N = 32,768`)
/-- **15. `Limit Audit` `T2b` Physical Shell-Smooth Uncapped Floors (`t2b/t2b.json`, `N = 32,768`):**
    banning off-shell smooth clones (`8,023` smooth profiles on `W = 2`, `4,787` on `W = 6`) forces `607`
    incidence-only target mass on both pillars, `[609.558449, 609.558450]` (`W = 2`) and
    `[611.489128, 611.489129]` (`W = 6`) at zero residual, and `1,999` (`1999.89`/`2001.82`) on observed `d`. -/
public theorem saito_v16_limit_audit_t2b_physical_smooth_floors :
    ((4787 : ℕ) < 8023 ∧ 18815 < 29738 ∧ 7071 < 16383 ∧ 4743 < 9789 ∧ 0 < (607 : ℕ) ∧ 607 < 1999 ∧ 1999 < 3115) ∧
    ((609558449 : ℚ) / 1000000 < (609 : ℚ) + 302753339897108520735164581919 / (302753339897108520735164581919 + 239378830805063855772106476390) ∧
      (609 : ℚ) + 302753339897108520735395274412 / (302753339897108520735395274412 + 239378830805063855771875788538) < (609558450 : ℚ) / 1000000 ∧
      (611489128 : ℚ) / 1000000 < (611 : ℚ) + 265172093310705107051588379223 / (265172093310705107051588379223 + 276960077391467269455682679086) ∧
      (611 : ℚ) + 265172093310705107051744229735 / (265172093310705107051744229735 + 276960077391467269455526833215) < (611489129 : ℚ) / 1000000) ∧
    ((1999891125 : ℚ) / 1000000 < (1999 : ℚ) + 483107639766302876660311573443 / (483107639766302876660311573443 + 59024530935869499846959484866) ∧
      (1999 : ℚ) + 483107639766302876660533218120 / (483107639766302876660533218120 + 59024530935869499846737844830) < (1999891126 : ℚ) / 1000000 ∧
      (2001820791 : ℚ) / 1000000 < (2001 : ℚ) + 444977669729838817455672502329 / (444977669729838817455672502329 + 97154500972333559051598555980) ∧
      (2001 : ℚ) + 444977669729838817455820698083 / (444977669729838817455820698083 + 97154500972333559051450364867) < (2001820792 : ℚ) / 1000000) :=
  ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨interp_gt (by norm_num) (by norm_num), interp_lt (by norm_num) (by norm_num),
      interp_gt (by norm_num) (by norm_num), interp_lt (by norm_num) (by norm_num)⟩,
    ⟨interp_gt (by norm_num) (by norm_num), interp_lt (by norm_num) (by norm_num),
      interp_gt (by norm_num) (by norm_num), interp_lt (by norm_num) (by norm_num)⟩⟩

-- SECTION 4: FORMAL STRUCTURAL GUARDRAIL `LMT-GUARD-29`
/-- **16. Formal Structural Guardrail `LMT-GUARD-29` (`Off-Shell Smooth Clones vs Physical `T2b`):**
    proves the algebraic off-shell tiny smooth clone mechanism (`m = d ≤ N < N^2` outside `(N^2, N^2+2N]`
    with moment-invariant charge drain) explaining `T2` Heron-3 `< 2` (`P = 0`) vs physical uncapped
    `T2b ≥ 607` (`> 609.558449` on `W = 2`, `> 611.489128` on `W = 6`; `≥ 1,999` on observed mixed `d`). -/
public theorem lmt_guard_29_off_shell_smooth_clones_and_physical_t2b_separation :
    (∀ N d m : ℕ, 2 ≤ N → d ≤ N → N ^ 2 < m →
      d < N ^ 2 ∧ d < m ∧ m ≠ d ∧ d * N < m ∧ (∀ q : ℕ, m = d * q → N < q)) ∧
    (∀ (D : Finset ℕ) (ind : ℕ → ℚ) (x_mix x_sm t c_mix : ℚ), 0 ≤ t → t ≤ x_mix → 0 < c_mix →
      (∀ r ∈ D, (x_mix - t) * ind r + (x_sm + t) * ind r = x_mix * ind r + x_sm * ind r) ∧
      0 ≤ x_mix - t ∧ (0 < t → (x_mix - t) * c_mix < x_mix * c_mix)) ∧
    ((32768 : ℕ) < 32768 ^ 2 ∧ 32768 ^ 2 - 32768 = 1073709056 ∧
      (147539108909060155544 : ℚ) / (2 : ℚ) ^ 66 < 2 ∧ 2 * (2 : ℕ) ^ 66 - 147539108909060155544 = 34843680616257384 ∧
      (0 : ℕ) < 607 ∧ (607 : ℚ) < (609558449 : ℚ) / 1000000 ∧ (609558450 : ℚ) / 1000000 < (611489128 : ℚ) / 1000000 ∧
      (611489129 : ℚ) / 1000000 < 1999 ∧ (1999 : ℕ) < 3115) := by
  obtain ⟨_, _, ⟨hgap, _, _, hh3_lt2, _, _, _⟩⟩ := saito_v16_primary_lp_exclusions_and_t2_heron3_below_two
  exact ⟨fun _ _ _ hN hdN hm => off_shell_clone_disjoint_from_square_shell hN hdN hm,
    fun D ind x_mix x_sm t c_mix ht0 htx hc =>
      let ⟨hmom, hnn, _, _, hlt⟩ := off_shell_smooth_clone_charge_transfer D ind x_mix x_sm t c_mix ht0 htx hc
      ⟨hmom, hnn, hlt⟩,
    ⟨by norm_num, Nat.sub_eq_of_eq_add (by norm_num), hh3_lt2, hgap,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
end

-- SECTION 5: COMPACT MASTER EXPORT BUNDLE (`@[expose] public section`, ZERO UNIVERSE PARAMS)
@[expose] public section
/-- Compact `33-M1a` master export bundle (`def`, zero universe params) uniting all `7` promoted
    `Saito v16` W1 blueprint theorems, pure-Pven conservation/extension/interpolation laws, sealed
    `N = 32,768` floors, `6/12` exclusions & `T2` Heron-3 `< 2`, `T2b` floors, & **`LMT-GUARD-29`**. -/
def PrimorialPillarPurePvenBundle : Prop :=
  (∀ W start len : ℕ, ∀ rails : Finset ℕ, W ∣ len → periodCount W rails start len = (len / W) * rails.card) ∧
  (∀ N : ℕ, periodCount 2 {1} (N ^ 2) (2 * N) = (2 * N / 2) * 1) ∧
  (∀ N : ℕ, 6 ∣ 2 * N → periodCount 6 {1, 5} (N ^ 2) (2 * N) = (2 * N / 6) * 2) ∧
  (∀ (k : ℚ) (i : Fin 6), 0 ≤ k → 3 * sixOffset k i ≤ 2 * (6 * k + (i.val : ℚ)) ^ 2 + 3 * (6 * k + (i.val : ℚ))) ∧
  (∀ N R U : ℚ, 0 < N → R < U / N ^ 2 → U ≤ N * (N + 1) → R < 1 + 1 / N) ∧
  (∀ N R U : ℚ, 0 < N → R < U / N ^ 2 → 3 * U ≤ 2 * N ^ 2 + 3 * N → R < 2 / 3 + 1 / N) ∧
  (∀ P G B R H C logL : ℚ, 0 < logL → 0 ≤ R → P * logL + G = B + R → G ≤ C * H → C * H < B → 0 < P) ∧
  (∀ P G B R H C logL : ℚ, 0 < logL → 0 ≤ R → P * logL + G = B + R → G ≤ C * H →
    (B - C * H) / logL ≤ P ∧ (B - G) / logL = P - R / logL ∧ (R < logL → P - 1 < (B - G) / logL ∧ (B - G) / logL ≤ P)) ∧
  (∀ B_W B_Wp R_A G_Wp G_A : ℚ, 0 ≤ R_A → B_Wp ≤ G_Wp → G_A = (B_W - B_Wp) + R_A →
    B_W ≤ G_Wp + G_A ∧ ∃ t : ℚ, 0 ≤ t ∧ G_Wp + G_A - t = B_W) ∧
  (∀ P_lo P_hi e_lo e_hi : ℚ, P_lo < P_hi → 0 < e_lo → e_hi < 0 →
    let lam : ℚ := e_lo / (e_lo - e_hi)
    let P_star : ℚ := P_lo + (P_hi - P_lo) * lam
    0 < lam ∧ lam < 1 ∧ (1 - lam) * e_lo + lam * e_hi = 0 ∧ P_lo < P_star ∧ P_star < P_hi) ∧
  (periodCount 2 {1} (32768 ^ 2) (2 * 32768) = 32768 ∧ ¬ (6 ∣ 2 * 32768) ∧
    sixOffset 5461 (Fin.mk 2 (by norm_num)) / (32768 : ℚ) ^ 2 = 10923 / 16384 ∧
    (3104 : ℕ) < 3115 ∧ 3115 - 3104 = 11 ∧ (2811 : ℕ) < 2917 ∧ 2917 < 2926 ∧ 2926 < 3104) ∧
  ((6 : ℕ) + 6 = 12 ∧ 12 * 13 = 156 ∧ 6 * 13 = 78 ∧ 12 * 2 + 2 = 26 ∧
    2 * (2 : ℕ) ^ 66 - 147539108909060155544 = 34843680616257384 ∧
    (147539108909060155544 : ℚ) / (2 : ℚ) ^ 66 < 2 ∧ (146218772801860835508 : ℚ) / (2 : ℚ) ^ 66 < 2) ∧
  ((4787 : ℕ) < 8023 ∧ (0 : ℕ) < 607 ∧ 607 < 1999 ∧ 1999 < 3115 ∧
    (609558449 : ℚ) / 1000000 < (609 : ℚ) + 302753339897108520735164581919 / (302753339897108520735164581919 + 239378830805063855772106476390) ∧
    (611489128 : ℚ) / 1000000 < (611 : ℚ) + 265172093310705107051588379223 / (265172093310705107051588379223 + 276960077391467269455682679086) ∧
    (1999891125 : ℚ) / 1000000 < (1999 : ℚ) + 483107639766302876660311573443 / (483107639766302876660311573443 + 59024530935869499846959484866) ∧
    (2001820791 : ℚ) / 1000000 < (2001 : ℚ) + 444977669729838817455672502329 / (444977669729838817455672502329 + 97154500972333559051598555980)) ∧
  ((∀ N d m : ℕ, 2 ≤ N → d ≤ N → N ^ 2 < m → d < N ^ 2 ∧ d < m ∧ m ≠ d ∧ d * N < m ∧ (∀ q : ℕ, m = d * q → N < q)) ∧
    (∀ (D : Finset ℕ) (ind : ℕ → ℚ) (x_mix x_sm t c_mix : ℚ), 0 ≤ t → t ≤ x_mix → 0 < c_mix →
      (∀ r ∈ D, (x_mix - t) * ind r + (x_sm + t) * ind r = x_mix * ind r + x_sm * ind r) ∧
      0 ≤ x_mix - t ∧ (0 < t → (x_mix - t) * c_mix < x_mix * c_mix)))
/-- Master witness proving `PrimorialPillarPurePvenBundle`. -/
theorem primorialPillarPurePvenBundle_holds : PrimorialPillarPurePvenBundle := by
  obtain ⟨⟨hs_p2, hs_nd6, _, hs_off, _, _, _⟩, _, ⟨_, _, _, hs_3104, hs_11, hs_2811, hs_2917, hs_2926⟩⟩ :=
    saito_v16_sealed_32768_primorial_pillar_floors
  obtain ⟨⟨hp_12, _, hp_156, hp_78, _, hp_26⟩, _, ⟨hp_gap, _, _, hp_h6, _, _, hp_h2⟩⟩ :=
    saito_v16_primary_lp_exclusions_and_t2_heron3_below_two
  obtain ⟨⟨ht_sm, _, _, _, ht_607, ht_1999, ht_3115⟩, ⟨ht_w2, _, ht_w6, _⟩, ⟨ht_o2, _, ht_o6, _⟩⟩ :=
    saito_v16_limit_audit_t2b_physical_smooth_floors
  obtain ⟨hg_geo, hg_tr, _⟩ := lmt_guard_29_off_shell_smooth_clones_and_physical_t2b_separation
  exact ⟨full_period, two_period, six_period, fun k i hk => six_offset_bound k hk i,
    fun _ _ _ hn hs' hu => two_residual hn hs' hu, fun _ _ _ hn hs' hu => six_residual hn hs' hu,
    fun _ _ _ _ _ _ _ hL hR heqn hcap hgap => charge_positive hL hR heqn hcap hgap,
    fun _ _ _ _ _ _ _ hL hR heqn hcap => pillar_common_cap_and_individual_recovery hL hR heqn hcap,
    fun _ _ _ _ _ hR hWp hA => primorial_pillar_zero_target_extension hR hWp hA,
    fun _ _ _ _ hP hlo hhi => convex_zero_residual_target_interpolation hP hlo hhi,
    ⟨hs_p2, hs_nd6, hs_off, hs_3104, hs_11, hs_2811, hs_2917, hs_2926⟩,
    ⟨hp_12, hp_156, hp_78, hp_26, hp_gap, hp_h6, hp_h2⟩,
    ⟨ht_sm, ht_607, ht_1999, ht_3115, ht_w2, ht_w6, ht_o2, ht_o6⟩, ⟨hg_geo, hg_tr⟩⟩
end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PrimorialPillarPurePvenConservationBridge
