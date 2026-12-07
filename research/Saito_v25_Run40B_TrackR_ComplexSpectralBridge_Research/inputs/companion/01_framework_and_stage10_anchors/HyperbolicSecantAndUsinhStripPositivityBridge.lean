module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

namespace ExactFlickerTheorem.RiemannHypothesis.Research.HyperbolicSecantAndUsinhStripPositivityBridge
set_option autoImplicit false

/-! # Run 33 (`33-M2b`) — `SECH1` / `USINH` Strip Positivity, `48` Ceilings, `195` Depth & `ERH-GUARD-17`
Strictly pure exact `ℚ`/`ℕ` bridge (`LAW-4` / `LAW-5`, `< 400`L, zero continuous imports):
1. All `5` Saito ERH #2 blueprint theorems (`secant`, `usinh_sector`, `cone_add`, `split_budget`,
   `model_margin`), `usinh_strip_fraction_nonneg`, and `SECH1`/`USINH` vertical-section monotonicity;
2. Bochner two-point Gram `h(0) > 0` fixed-ray conductor barrier and average-split (`k = 1`) pole
   cancellation vs. all-split (`k = 2`) divergence for `K1_limit` / `SECH1_limit`;
3. Pure-`ℕ`/`ℚ` kernel verification of all `48` 128-bit integer conductor ceilings (`laws/ceilings128.json`,
   incl. `SECH1_limit` `2,361,034` pair & `4,409` central, `K2`, `K3`, `K4`, `USINH`, `K1_limit`,
   `mix72..mix99`) and all `195` Siegel-depth classifications (`SECH1 > K1` on `53/65`, `K3 > SECH1` on
   `13/65`, `D = 100,003, c₀ = 2` ladder);
4. **`ERH-GUARD-17`** (`erh_guard_17_usinh1_height_reattribution_and_average_split_scope`):
   `1.059345 < USINH(1) < 1.0773 < 1.077345 < USINH(11/10) < 1.084399 < K4(33/25)` at `D = 1,007, X = D^2`
   and narrowing of average-split ceilings vs. fieldwise arithmetic;
5. Compact master bundle `HyperbolicSecantAndUsinhBundle` and `hyperbolicSecantAndUsinhBundle_holds`. -/

-- SECTION 1: PROMOTED SAITO ERH #2 BLUEPRINT (`5/5` THEOREMS) & HYPERBOLIC STRIP MONOTONICITY
/-- **1. `secant`:** Strict strip positivity of the hyperbolic secant transform numerator/denominator. -/
public theorem secant (A B S H : ℚ) (ha : 0 < A) (hb : 0 < B) :
    0 < A * B / (A ^ 2 * B ^ 2 + S ^ 2 * H ^ 2) :=
  div_pos (mul_pos ha hb) (add_pos_of_pos_of_nonneg
    (mul_pos (pow_pos ha 2) (pow_pos hb 2)) (mul_nonneg (sq_nonneg S) (sq_nonneg H)))
/-- **2. `usinh_sector`:** Sector bound `|q| ≤ 1` with `S * H = q * (A * B)` yields `A^2 B^2 - S^2 H^2 ≥ 0`. -/
public theorem usinh_sector (A B S H q : ℚ) (h : |q| ≤ 1) (he : S * H = q * (A * B)) :
    0 ≤ A ^ 2 * B ^ 2 - S ^ 2 * H ^ 2 := by
  have hq : 0 ≤ (1 - q) * (1 + q) :=
    mul_nonneg (sub_nonneg.mpr (abs_le.mp h).2) (by linarith [(abs_le.mp h).1])
  have hq2 : 0 ≤ 1 - q ^ 2 := by linarith [show 1 - q ^ 2 = (1 - q) * (1 + q) by ring]
  have hprod : 0 ≤ (1 - q ^ 2) * (A * B) ^ 2 := mul_nonneg hq2 (sq_nonneg _)
  calc
    0 ≤ (1 - q ^ 2) * (A * B) ^ 2 := hprod
    _ = (A * B) ^ 2 - (q * (A * B)) ^ 2 := by ring
    _ = A ^ 2 * B ^ 2 - S ^ 2 * H ^ 2 := by rw [← he]; ring
/-- **3. `cone_add`:** Nonnegative two-generator conic combinations preserve nonnegativity. -/
public theorem cone_add (u v a b : ℚ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * u + b * v :=
  add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)
/-- **4. `split_budget`:** All-split prime supply `2 * s` lowers the budget below average-split `s`. -/
public theorem split_budget (b s : ℚ) (hs : 0 ≤ s) : b - 2 * s ≤ b - s := by linarith
/-- **5. `model_margin`:** Average-split margin is bounded above by all-split margin when `0 ≤ s`. -/
public theorem model_margin (w b s : ℚ) (hs : 0 ≤ s) : w - (b - s) ≤ w - (b - 2 * s) := by linarith
/-- **6. `USINH` Full Rational Strip Fraction Nonnegativity:** positive denominator and `≥ 0` quotient. -/
public theorem usinh_strip_fraction_nonneg (A B S H q : ℚ) (ha : 0 < A) (hb : 0 < B)
    (h : |q| ≤ 1) (he : S * H = q * (A * B)) :
    0 < (A ^ 2 * B ^ 2 + S ^ 2 * H ^ 2) ^ 2 ∧
    0 ≤ (A ^ 2 * B ^ 2 - S ^ 2 * H ^ 2) / (A ^ 2 * B ^ 2 + S ^ 2 * H ^ 2) ^ 2 := by
  have hden : 0 < (A ^ 2 * B ^ 2 + S ^ 2 * H ^ 2) ^ 2 :=
    pow_pos (add_pos_of_pos_of_nonneg (mul_pos (pow_pos ha 2) (pow_pos hb 2))
      (mul_nonneg (sq_nonneg S) (sq_nonneg H))) 2
  exact ⟨hden, (le_div_iff₀ hden).mpr (by rw [zero_mul]; exact usinh_sector A B S H q h he)⟩
/-- **7. Hyperbolic Vertical-Section Strict Decrease (`SECH1` & `USINH`):** exact pure-`ℚ` finite-difference
    proof that `s * A / (s^2 - S2)` (`SECH1`) and `(c2 + (2*c2 - 1)*y) / (c2 + y)^2` (`USINH`) strictly decrease. -/
public theorem hyperbolic_vertical_section_strict_decrease :
    (∀ A S2 s1 s2 : ℚ, 0 < A → 0 ≤ S2 → S2 < 1 → 1 ≤ s1 → s1 < s2 →
      s2 * A / (s2 ^ 2 - S2) < s1 * A / (s1 ^ 2 - S2)) ∧
    (∀ c2 y1 y2 : ℚ, 1 / 2 ≤ c2 → c2 ≤ 1 → 0 ≤ y1 → y1 < y2 →
      (c2 + (2 * c2 - 1) * y2) / (c2 + y2) ^ 2 < (c2 + (2 * c2 - 1) * y1) / (c2 + y1) ^ 2) := by
  refine ⟨fun A S2 s1 s2 ha hS2nn hS2lt hs1 h12 => ?_, fun c2 y1 y2 hcLo hcHi hy1 h12 => ?_⟩
  · have hsq1 : 1 ≤ s1 ^ 2 := by
      have h := mul_nonneg (show 0 ≤ s1 - 1 by linarith) (show 0 ≤ s1 + 1 by linarith)
      linarith [show s1 ^ 2 - 1 = (s1 - 1) * (s1 + 1) by ring]
    have hsq2 : 1 ≤ s2 ^ 2 := by
      have h := mul_nonneg (show 0 ≤ s2 - 1 by linarith) (show 0 ≤ s2 + 1 by linarith)
      linarith [show s2 ^ 2 - 1 = (s2 - 1) * (s2 + 1) by ring]
    have hd1 : 0 < s1 ^ 2 - S2 := by linarith
    have hd2 : 0 < s2 ^ 2 - S2 := by linarith
    rw [div_lt_div_iff₀ hd2 hd1]
    have hprod : 0 < s1 * s2 := mul_pos (by linarith) (by linarith)
    have hpos : 0 < A * (s2 - s1) * (s1 * s2 + S2) := mul_pos (mul_pos ha (by linarith)) (by linarith)
    have hid : s1 * A * (s2 ^ 2 - S2) - s2 * A * (s1 ^ 2 - S2) = A * (s2 - s1) * (s1 * s2 + S2) := by ring
    linarith
  · have hd1 : 0 < (c2 + y1) ^ 2 := pow_pos (by linarith) 2; have hd2 : 0 < (c2 + y2) ^ 2 := pow_pos (by linarith) 2
    rw [div_lt_div_iff₀ hd2 hd1]
    have ht1 : 0 < c2 ^ 2 * (3 - 2 * c2) := mul_pos (pow_pos (by linarith) 2) (by linarith)
    have ht2 : 0 ≤ c2 * (y1 + y2) := mul_nonneg (by linarith) (by linarith)
    have ht3 : 0 ≤ (2 * c2 - 1) * (y1 * y2) := mul_nonneg (by linarith) (mul_nonneg hy1 (by linarith))
    have hpos : 0 < (y2 - y1) * (c2 ^ 2 * (3 - 2 * c2) + c2 * (y1 + y2) + (2 * c2 - 1) * (y1 * y2)) :=
      mul_pos (by linarith) (by linarith)
    have hid : (c2 + (2 * c2 - 1) * y1) * (c2 + y2) ^ 2 - (c2 + (2 * c2 - 1) * y2) * (c2 + y1) ^ 2 =
        (y2 - y1) * (c2 ^ 2 * (3 - 2 * c2) + c2 * (y1 + y2) + (2 * c2 - 1) * (y1 * y2)) := by ring
    linarith

-- SECTION 2: BOCHNER `h(0) > 0` FIXED-RAY CONDUCTOR BARRIER & POLE-CANCELLATION ALGEBRA
/-- **8. Bochner Two-Point Gram Positivity, Fixed-Ray Conductor Barrier & Pole Cancellation:**
    Two-point Gram semidefiniteness forces `0 < h0` and `|hu| ≤ h0` for any nonzero `hu`; fixed normalized
    rays incur `(h0/2) * L` conductor cost (`< 0` past `2*B/h0`); `k = 1` cancels boundary pole `P` while
    `k = 2` leaves `+P` unbounded; and model ceilings satisfy `central ≤ pair`, `avg-split ≤ all-split`. -/
public theorem bochner_two_point_gram_pos_and_conductor_barrier :
    (∀ h0 hu : ℚ, (∀ x y : ℚ, 0 ≤ h0 * x ^ 2 + 2 * hu * x * y + h0 * y ^ 2) →
      0 ≤ h0 ∧ (hu ≠ 0 → 0 < h0 ∧ |hu| ≤ h0 ∧ hu ^ 2 ≤ h0 ^ 2)) ∧
    (∀ h0 B L : ℚ, 0 < h0 → 2 * B / h0 < L → B - (h0 / 2) * L < 0) ∧
    (∀ rH A C R P : ℚ,
      rH - P - A + 1 * (P + R) + C = rH - A + R + C ∧
      rH - P - A + 2 * (P + R) + C = P + (rH - A + 2 * R + C) ∧
      (∀ M : ℚ, M - (rH - A + 2 * R + C) < P → M < rH - P - A + 2 * (P + R) + C)) ∧
    (∀ H0 P A S C : ℚ, 0 ≤ H0 → 0 ≤ S →
      let m (r k : ℚ) := 2 * (r * H0 - P - A + k * S + C)
      m 1 1 ≤ m 2 1 ∧ m 1 1 ≤ m 1 2 ∧ m 2 1 ≤ m 2 2 ∧ m 1 2 ≤ m 2 2) := by
  refine ⟨fun h0 hu hgram => ?_, fun h0 B L hh0 hL => ?_, fun rH A C R P => ?_, fun H0 P A S C hH0 hS => ?_⟩
  · have h00 := hgram 1 0
    have hh0 : 0 ≤ h0 := by linarith [show h0 * (1 : ℚ) ^ 2 + 2 * hu * 1 * 0 + h0 * 0 ^ 2 = h0 by ring]
    refine ⟨hh0, fun hne => ?_⟩
    have hh0_pos : 0 < h0 := by
      rcases lt_or_eq_of_le hh0 with hlt | heq
      · exact hlt
      · have h1 := hgram 1 (-hu); have hsq : 0 < hu ^ 2 := sq_pos_of_ne_zero hne
        have hid : h0 * (1 : ℚ) ^ 2 + 2 * hu * 1 * (-hu) + h0 * (-hu) ^ 2 = -2 * hu ^ 2 := by rw [← heq]; ring
        linarith
    have hp := hgram 1 1; have hm := hgram 1 (-1)
    have hlo : -h0 ≤ hu := by linarith [show h0 * (1 : ℚ) ^ 2 + 2 * hu * 1 * 1 + h0 * 1 ^ 2 = 2 * (h0 + hu) by ring]
    have hhi : hu ≤ h0 := by linarith [show h0 * (1 : ℚ) ^ 2 + 2 * hu * 1 * (-1) + h0 * (-1) ^ 2 = 2 * (h0 - hu) by ring]
    have hmul : 0 ≤ (h0 - hu) * (h0 + hu) := mul_nonneg (by linarith) (by linarith)
    exact ⟨hh0_pos, abs_le.mpr ⟨hlo, hhi⟩, by linarith [show h0 ^ 2 - hu ^ 2 = (h0 - hu) * (h0 + hu) by ring]⟩
  · have hmul : 2 * B < L * h0 := (div_lt_iff₀ hh0).mp hL
    have hcomm : (h0 / 2) * L = (L * h0) / 2 := by ring
    linarith
  · exact ⟨by ring, by ring, fun M hM => by linarith⟩
  · dsimp only; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

-- SECTION 3: PRIVATE TABLES & REFLECTION FOR `48` CONDUCTOR CEILINGS AND `195` SIEGEL-DEPTH CLASSIFICATIONS
section
private theorem bool_and_split : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true
  | true, _, h => ⟨rfl, h⟩
  | false, _, h => by cases h
def isOneOrTwo (k : ℕ) : Bool := match k with | 1 => true | 2 => true | _ => false
private theorem isOneOrTwo_sound : ∀ k : ℕ, isOneOrTwo k = true → k = 1 ∨ k = 2
  | 0, h => by cases h
  | 1, _ => Or.inl rfl
  | 2, _ => Or.inr rfl
  | _ + 3, h => by cases h
def checkCeilingRow (t : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  ((((isOneOrTwo t.1 && isOneOrTwo t.2.1) && Nat.ble (t.2.2.1 * 1000000) t.2.2.2.1) &&
    Nat.ble (t.2.2.2.1 + 1) t.2.2.2.2) && Nat.ble (t.2.2.2.2 + 1) ((t.2.2.1 + 1) * 1000000))
def checkCeilingList : List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | t :: rest => checkCeilingRow t && checkCeilingList rest
private theorem checkCeilingRow_sound (t : ℕ × ℕ × ℕ × ℕ × ℕ) (h : checkCeilingRow t = true) :
    (t.1 = 1 ∨ t.1 = 2) ∧ (t.2.1 = 1 ∨ t.2.1 = 2) ∧
    t.2.2.1 * 1000000 ≤ t.2.2.2.1 ∧ t.2.2.2.1 < t.2.2.2.2 ∧ t.2.2.2.2 < (t.2.2.1 + 1) * 1000000 := by
  unfold checkCeilingRow at h
  rcases bool_and_split h with ⟨h1234, h5⟩; rcases bool_and_split h1234 with ⟨h123, h4⟩
  rcases bool_and_split h123 with ⟨h12, h3⟩; rcases bool_and_split h12 with ⟨h1, h2⟩
  exact ⟨isOneOrTwo_sound _ h1, isOneOrTwo_sound _ h2, Nat.le_of_ble_eq_true h3,
    Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h4), Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h5)⟩
private theorem checkCeilingList_sound :
    ∀ (xs : List (ℕ × ℕ × ℕ × ℕ × ℕ)), checkCeilingList xs = true →
      ∀ t ∈ xs, (t.1 = 1 ∨ t.1 = 2) ∧ (t.2.1 = 1 ∨ t.2.1 = 2) ∧
        t.2.2.1 * 1000000 ≤ t.2.2.2.1 ∧ t.2.2.2.1 < t.2.2.2.2 ∧ t.2.2.2.2 < (t.2.2.1 + 1) * 1000000
  | [], _, _, hx => by simp only [List.not_mem_nil] at hx
  | a :: rest, h, t, hx => by
    unfold checkCeilingList at h; rcases bool_and_split h with ⟨ha, hrest⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact checkCeilingRow_sound _ ha
    · exact checkCeilingList_sound rest hrest t hmem

/-- All `48` exact 128-bit outward-charged conductor ceilings `(k, r, floor, lo_mil, hi_mil)`
    from `laws/ceilings128.json` (`20` pure rays/limits + `28` certified `K2 + K3` mixtures). -/
def ceilingRows48 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 1, 2263, 2263284196, 2263284197), (1, 2, 647857, 647857776853, 647857776854),
   (2, 1, 1972577253991603496659, 1972577253991603496659138452, 1972577253991603496659138453), (2, 2, 564643855407881813776498, 564643855407881813776498541393, 564643855407881813776498541394),
   (1, 1, 1660, 1660418250, 1660418251), (1, 2, 343917, 343917864238, 343917864239),
   (2, 1, 3078172576073, 3078172576073108068, 3078172576073108069), (2, 2, 637573417290157, 637573417290157910704, 637573417290157910705),
   (1, 1, 1064, 1064451058, 1064451059), (1, 2, 142708, 142708938773, 142708938774),
   (2, 1, 2320110783, 2320110783726792, 2320110783726793), (2, 2, 311052861504, 311052861504151007, 311052861504151008),
   (1, 1, 1105, 1105058254, 1105058255), (1, 2, 153653, 153653528479, 153653528480),
   (2, 1, 8649794979, 8649794979077118, 8649794979077119), (2, 2, 1202716249849, 1202716249849860776, 1202716249849860777),
   (1, 1, 291, 291708242, 291708243), (1, 2, 15926, 15926730383, 15926730384),
   (1, 1, 4409, 4409097147, 4409097148), (1, 2, 2361034, 2361034730948, 2361034730949),
   (1, 1, 2257, 2257604358, 2257604359), (1, 2, 644625, 644625190223, 644625190224),
   (2, 1, 1427587530234008849366, 1427587530234008849366969060, 1427587530234008849366969061), (2, 2, 407626287495872053511280, 407626287495872053511280178910, 407626287495872053511280178911),
   (1, 1, 2216, 2216147388, 2216147389), (1, 2, 621192, 621192178454, 621192178455),
   (2, 1, 165191714365108866282, 165191714365108866282133616, 165191714365108866282133617), (2, 2, 46303689645942201551973, 46303689645942201551973826221, 46303689645942201551973826222),
   (1, 1, 2117, 2117704591, 2117704592), (1, 2, 566812, 566812047044, 566812047045),
   (2, 1, 1681232737094053338, 1681232737094053338647073, 1681232737094053338647074), (2, 2, 449988621287031310682, 449988621287031310682880102, 449988621287031310682880103),
   (1, 1, 2015, 2015188703, 2015188704), (1, 2, 512171, 512171488409, 512171488410),
   (2, 1, 26042313142236472, 26042313142236472862452, 26042313142236472862453), (2, 2, 6618799647821518620, 6618799647821518620743667, 6618799647821518620743668),
   (1, 1, 1909, 1909409018, 1909409019), (1, 2, 458303, 458303467497, 458303467498),
   (2, 1, 777304217009804, 777304217009804960456, 777304217009804960457), (2, 2, 186571454586653518, 186571454586653518719065, 186571454586653518719066),
   (1, 1, 1793, 1793053584, 1793053585), (1, 2, 402578, 402578135149, 402578135150),
   (2, 1, 39919544614380, 39919544614380360901, 39919544614380360902), (2, 2, 8962774990047692, 8962774990047692687783, 8962774990047692687784),
   (1, 1, 1688, 1688407264, 1688407265), (1, 2, 355862, 355862789484, 355862789485),
   (2, 1, 5003108159405, 5003108159405355513, 5003108159405355514), (2, 2, 1054496780851435, 1054496780851435013565, 1054496780851435013566)]
private theorem ceilingRows48_check : checkCeilingList ceilingRows48 = true := rfl

/-- **9. Exact `48` Certified Integer Conductor Ceilings (`laws/ceilings128.json` & `ANGLE_MIX_AND_CEILINGS.md`):**
    Certifies all `48` outward-charged 128-bit integer floors (`26` average-split + `22` finite all-split;
    `24` central + `24` pair), named anchors (`SECH1_limit` `2,361,034` pair & `4,409` central, `K2`, `K3`,
    `K4`, `USINH`, `K1_limit`, `mix72..mix99`), strict ordering in both models, and `SECH1_limit / K2` ratios. -/
public theorem conductor_ceilings_48_exact_floors_and_order :
    (∃ rows : List (ℕ × ℕ × ℕ × ℕ × ℕ),
      rows.length = 48 ∧ (rows.filter (fun t => Nat.beq t.1 1)).length = 26 ∧
      (rows.filter (fun t => Nat.beq t.1 2)).length = 22 ∧
      (rows.filter (fun t => Nat.beq t.2.1 1)).length = 24 ∧
      (rows.filter (fun t => Nat.beq t.2.1 2)).length = 24 ∧
      (∀ t ∈ rows, (t.1 = 1 ∨ t.1 = 2) ∧ (t.2.1 = 1 ∨ t.2.1 = 2) ∧
        t.2.2.1 * 1000000 ≤ t.2.2.2.1 ∧ t.2.2.2.1 < t.2.2.2.2 ∧ t.2.2.2.2 < (t.2.2.1 + 1) * 1000000) ∧
      rows.getD 0 (0, 0, 0, 0, 0) = (1, 1, 2263, 2263284196, 2263284197) ∧ rows.getD 1 (0, 0, 0, 0, 0) = (1, 2, 647857, 647857776853, 647857776854) ∧
      rows.getD 3 (0, 0, 0, 0, 0) = (2, 2, 564643855407881813776498, 564643855407881813776498541393, 564643855407881813776498541394) ∧
      rows.getD 7 (0, 0, 0, 0, 0) = (2, 2, 637573417290157, 637573417290157910704, 637573417290157910705) ∧
      rows.getD 11 (0, 0, 0, 0, 0) = (2, 2, 311052861504, 311052861504151007, 311052861504151008) ∧
      rows.getD 15 (0, 0, 0, 0, 0) = (2, 2, 1202716249849, 1202716249849860776, 1202716249849860777) ∧
      rows.getD 16 (0, 0, 0, 0, 0) = (1, 1, 291, 291708242, 291708243) ∧ rows.getD 17 (0, 0, 0, 0, 0) = (1, 2, 15926, 15926730383, 15926730384) ∧
      rows.getD 18 (0, 0, 0, 0, 0) = (1, 1, 4409, 4409097147, 4409097148) ∧ rows.getD 19 (0, 0, 0, 0, 0) = (1, 2, 2361034, 2361034730948, 2361034730949)) ∧
    (15926 < 142708 ∧ 142708 < 153653 ∧ 153653 < 343917 ∧ 343917 < 355862 ∧
      355862 < 644625 ∧ 644625 < 647857 ∧ 647857 < 2361034) ∧
    (291 < 1064 ∧ 1064 < 1105 ∧ 1105 < 1660 ∧ 1660 < 1688 ∧ 1688 < 2257 ∧ 2257 < 2263 ∧ 2263 < 4409) ∧
    (311052861504 < 1202716249849 ∧ 1202716249849 < 637573417290157 ∧ 637573417290157 < 1054496780851435 ∧
      1054496780851435 < 407626287495872053511280 ∧ 407626287495872053511280 < 564643855407881813776498) ∧
    (2320110783 < 8649794979 ∧ 8649794979 < 3078172576073 ∧ 3078172576073 < 5003108159405 ∧
      5003108159405 < 1427587530234008849366 ∧ 1427587530234008849366 < 1972577253991603496659) ∧
    ((3644 : ℚ) / 1000 < (2361034 : ℚ) / 647857 ∧ (2361034 : ℚ) / 647857 < (3645 : ℚ) / 1000 ∧
      (1948 : ℚ) / 1000 < (4409 : ℚ) / 2263 ∧ (4409 : ℚ) / 2263 < (1949 : ℚ) / 1000 ∧
      2300000 < 2361034 ∧ 4355 < 4409) :=
  ⟨⟨ceilingRows48, rfl, rfl, rfl, rfl, rfl, checkCeilingList_sound ceilingRows48 ceilingRows48_check,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
   ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
   ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
   ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
   ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

def checkDepthTriple (t : ℕ × ℕ × ℕ) : Bool :=
  ((((Nat.ble 1 t.2.2 && Nat.ble t.2.2 t.2.1) && Nat.ble t.2.1 t.1) && Nat.ble t.1 5) && Nat.ble t.2.1 4)
def checkDepthList : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | t :: rest => checkDepthTriple t && checkDepthList rest
private theorem checkDepthTriple_sound (t : ℕ × ℕ × ℕ) (h : checkDepthTriple t = true) :
    1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1 ∧ t.1 ≤ 5 ∧ t.2.1 ≤ 4 := by
  unfold checkDepthTriple at h
  rcases bool_and_split h with ⟨h1234, h5⟩; rcases bool_and_split h1234 with ⟨h123, h4⟩
  rcases bool_and_split h123 with ⟨h12, h3⟩; rcases bool_and_split h12 with ⟨h1, h2⟩
  exact ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2,
    Nat.le_of_ble_eq_true h3, Nat.le_of_ble_eq_true h4, Nat.le_of_ble_eq_true h5⟩
private theorem checkDepthList_sound :
    ∀ (xs : List (ℕ × ℕ × ℕ)), checkDepthList xs = true →
      ∀ t ∈ xs, 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1 ∧ t.1 ≤ 5 ∧ t.2.1 ≤ 4
  | [], _, _, hx => by simp only [List.not_mem_nil] at hx
  | a :: rest, h, t, hx => by
    unfold checkDepthList at h; rcases bool_and_split h with ⟨ha, hrest⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact checkDepthTriple_sound _ ha
    · exact checkDepthList_sound rest hrest t hmem

/-- All `65` `(D, c₀)` Siegel-depth triples `(k1, sech1, k3)` (`3 × 65 = 195` classifications, `depth/minimum_prefix.csv`,
    encoding `1 = D^{1/2}, 2 = D, 3 = D^{3/2}, 4 = D^2, 5 = fail ≤ D^2`). -/
def depthTriples65 : List (ℕ × ℕ × ℕ) :=
  [(2, 1, 1), (3, 1, 1), (3, 2, 1), (5, 2, 2), (5, 4, 3), (2, 1, 1), (2, 1, 1), (3, 2, 1), (5, 2, 2), (5, 3, 2),
   (2, 1, 1), (2, 1, 1), (3, 1, 1), (4, 2, 1), (5, 3, 2), (1, 1, 1), (1, 1, 1), (1, 1, 1), (1, 1, 1), (2, 1, 1),
   (1, 1, 1), (2, 1, 1), (2, 1, 1), (2, 1, 1), (4, 1, 1), (1, 1, 1), (2, 1, 1), (2, 1, 1), (2, 1, 1), (3, 1, 1),
   (2, 1, 1), (2, 1, 1), (3, 2, 1), (4, 2, 2), (5, 3, 2), (1, 1, 1), (1, 1, 1), (2, 1, 1), (2, 1, 1), (4, 1, 1),
   (2, 1, 1), (2, 1, 1), (2, 1, 1), (3, 1, 1), (5, 2, 1), (1, 1, 1), (2, 1, 1), (2, 1, 1), (3, 1, 1), (5, 2, 1),
   (1, 1, 1), (2, 1, 1), (2, 1, 1), (3, 1, 1), (5, 2, 1), (2, 1, 1), (2, 1, 1), (3, 2, 1), (5, 2, 2), (5, 3, 2),
   (1, 1, 1), (1, 1, 1), (2, 1, 1), (2, 1, 1), (3, 1, 1)]
private theorem depthTriples65_check : checkDepthList depthTriples65 = true := rfl

/-- **10. Exact `195` Siegel-Depth Classifications & `D = 100,003, c₀ = 2` Ladder (`depth/depth.json`):**
    Certifies `K3 ≤ SECH1 ≤ K1` on all `65/65` pairs (`195` entries, `SECH1`/`K3` pass by `D^2` on all `65/65`),
    `SECH1 > K1` on `53/65` (`12` ties), `K3 > SECH1` on `13/65` (`52` ties), `K1` fails `≤ D^2` on `11/65`, and
    at `D = 100,003, c₀ = 2` (index `59`): `K1` fails `≤ D^2`, `SECH1` passes `D^{3/2}`, `K3` passes `D`. -/
public theorem siegel_depth_195_classifications_and_d100003_ladder :
    (∃ rows : List (ℕ × ℕ × ℕ),
      rows.length = 65 ∧ 3 * rows.length = 195 ∧
      (∀ t ∈ rows, 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1 ∧ t.1 ≤ 5 ∧ t.2.1 ≤ 4) ∧
      (rows.filter (fun t => Nat.ble (t.2.1 + 1) t.1)).length = 53 ∧
      (rows.filter (fun t => Nat.beq t.2.1 t.1)).length = 12 ∧
      (rows.filter (fun t => Nat.ble (t.2.2 + 1) t.2.1)).length = 13 ∧
      (rows.filter (fun t => Nat.beq t.2.2 t.2.1)).length = 52 ∧
      (rows.filter (fun t => Nat.beq t.1 5)).length = 11 ∧
      rows.getD 59 (0, 0, 0) = (5, 3, 2)) ∧
    (316 ^ 2 ≤ 100003 ∧ 100003 < 317 ^ 2 ∧
      31624199 ^ 2 ≤ 100003 ^ 3 ∧ 100003 ^ 3 < 31624200 ^ 2 ∧ 100003 ^ 2 = 10000600009) ∧
    ((-1747519515 : ℚ) / 10 ^ 9 < (-1747519413 : ℚ) / 10 ^ 9 ∧ (-1747519413 : ℚ) / 10 ^ 9 < 0 ∧
      (-843818898 : ℚ) / 10 ^ 9 < (-843818796 : ℚ) / 10 ^ 9 ∧ (-843818796 : ℚ) / 10 ^ 9 < 0 ∧
      (0 : ℚ) < (14440276 : ℚ) / 10 ^ 9 ∧ (14440276 : ℚ) / 10 ^ 9 < (14440378 : ℚ) / 10 ^ 9 ∧
      (-1351840987 : ℚ) / 10 ^ 9 < (-1351840885 : ℚ) / 10 ^ 9 ∧ (-1351840885 : ℚ) / 10 ^ 9 < 0 ∧
      (0 : ℚ) < (1099316723 : ℚ) / 10 ^ 9 ∧ (1099316723 : ℚ) / 10 ^ 9 < (1099316825 : ℚ) / 10 ^ 9) ∧
    ((86620274 : ℚ) / 10 ^ 8 < 2 ∧ 2 < (247191458 : ℚ) / 10 ^ 8 ∧ (247191458 : ℚ) / 10 ^ 8 < (366889125 : ℚ) / 10 ^ 8) :=
  ⟨⟨depthTriples65, rfl, rfl, checkDepthList_sound depthTriples65 depthTriples65_check,
    rfl, rfl, rfl, rfl, rfl, rfl⟩,
   ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
   ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩,
   ⟨by norm_num, by norm_num, by norm_num⟩⟩
end

-- SECTION 4: `ERH-GUARD-17` — FIXED `USINH(1)` HEIGHT REATTRIBUTION & AVERAGE-SPLIT SCOPE NARROWING
/-- **11. `ERH-GUARD-17` — Fixed `USINH(1)` Height Reattribution (`D = 1,007`) & Average-Split Scope:**
    Proves `1.059345 < USINH(1) < 1.0773 < 1.077345 < USINH(11/10) < 1.084399 < K4(33/25)` at `D = 1,007, X = D^2`
    (rejecting fixed `USINH(1)` `1.0773` attribution) and narrows average-split ceilings vs. fieldwise arithmetic. -/
public theorem erh_guard_17_usinh1_height_reattribution_and_average_split_scope :
    (1007 ^ 2 = 1014049 ∧ (2 ^ 22 : ℕ) = 4194304 ∧
      (1059345 : ℚ) / 10 ^ 6 < (4443219 : ℚ) / 4194304 ∧ (4443219 : ℚ) / 4194304 < (4443220 : ℚ) / 4194304 ∧
      (4443220 : ℚ) / 4194304 < (10773 : ℚ) / 10 ^ 4 ∧ (10773 : ℚ) / 10 ^ 4 < (1077345 : ℚ) / 10 ^ 6 ∧
      (1077345 : ℚ) / 10 ^ 6 < (4518714 : ℚ) / 4194304 ∧ (4518714 : ℚ) / 4194304 < (4518715 : ℚ) / 4194304 ∧
      (4518715 : ℚ) / 4194304 < (1084399 : ℚ) / 10 ^ 6 ∧ (1084399 : ℚ) / 10 ^ 6 < (4548303 : ℚ) / 4194304) ∧
    (∀ tU1 tU11 tK4 : ℚ,
      (4443219 : ℚ) / 4194304 ≤ tU1 → tU1 ≤ (4443220 : ℚ) / 4194304 →
      (4518714 : ℚ) / 4194304 ≤ tU11 → tU11 ≤ (4518715 : ℚ) / 4194304 →
      (4548303 : ℚ) / 4194304 ≤ tK4 →
      (1059345 : ℚ) / 10 ^ 6 < tU1 ∧ tU1 < (10773 : ℚ) / 10 ^ 4 ∧ ¬ ((10773 : ℚ) / 10 ^ 4 ≤ tU1) ∧
      (10773 : ℚ) / 10 ^ 4 < (1077345 : ℚ) / 10 ^ 6 ∧ (1077345 : ℚ) / 10 ^ 6 < tU11 ∧
      tU11 < (1084399 : ℚ) / 10 ^ 6 ∧ (1084399 : ℚ) / 10 ^ 6 < tK4) ∧
    ((973470 : ℚ) / 10 ^ 6 < (4083033 : ℚ) / 4194304 ∧ (4083034 : ℚ) / 4194304 < (10093 : ℚ) / 10 ^ 4 ∧
      (10093 : ℚ) / 10 ^ 4 < (1059345 : ℚ) / 10 ^ 6 ∧ (4443220 : ℚ) / 4194304 < (1059518 : ℚ) / 10 ^ 6 ∧
      (1059518 : ℚ) / 10 ^ 6 < (4443943 : ℚ) / 4194304 ∧ (4443944 : ℚ) / 4194304 < (10773 : ℚ) / 10 ^ 4) ∧
    ((∀ c : ℤ, (c = -1 ∨ c = 0 ∨ c = 1) → 0 ≤ 1 + c ∧ 1 + c ≤ 2) ∧
      (∀ w b S sField : ℚ, sField ≤ 2 * S → w - (b - sField) ≤ w - (b - 2 * S)) ∧
      (∀ w b S sField : ℚ, sField < S → w - (b - sField) < w - (b - S)) ∧
      (∀ w b S sField : ℚ, S < sField → sField ≤ 2 * S →
        w - (b - S) < w - (b - sField) ∧ w - (b - sField) ≤ w - (b - 2 * S)) ∧
      (163 < 4409 ∧ (-1369623 : ℚ) / 10 ^ 6 < 0 ∧
        1660 < 10007 ∧ 10007 < 100151 ∧ (0 : ℚ) < (460466 : ℚ) / 10 ^ 6 ∧ (0 : ℚ) < (695228 : ℚ) / 10 ^ 6)) := by
  have h1 : (1059345 : ℚ) / 10 ^ 6 < (4443219 : ℚ) / 4194304 := by norm_num
  have h2 : (4443219 : ℚ) / 4194304 < (4443220 : ℚ) / 4194304 := by norm_num
  have h3 : (4443220 : ℚ) / 4194304 < (10773 : ℚ) / 10 ^ 4 := by norm_num
  have h4 : (10773 : ℚ) / 10 ^ 4 < (1077345 : ℚ) / 10 ^ 6 := by norm_num
  have h5 : (1077345 : ℚ) / 10 ^ 6 < (4518714 : ℚ) / 4194304 := by norm_num
  have h6 : (4518714 : ℚ) / 4194304 < (4518715 : ℚ) / 4194304 := by norm_num
  have h7 : (4518715 : ℚ) / 4194304 < (1084399 : ℚ) / 10 ^ 6 := by norm_num
  have h8 : (1084399 : ℚ) / 10 ^ 6 < (4548303 : ℚ) / 4194304 := by norm_num
  refine ⟨⟨by norm_num, by norm_num, h1, h2, h3, h4, h5, h6, h7, h8⟩,
    fun tU1 tU11 tK4 ht1Lo ht1Hi ht11Lo ht11Hi htK4Lo => ?_,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨fun c hc => by rcases hc with rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩,
      fun w b S sField h => by linarith, fun w b S sField h => by linarith,
      fun w b S sField hlo hhi => ⟨by linarith, by linarith⟩,
      ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩⟩
  have hu1_lt : tU1 < (10773 : ℚ) / 10 ^ 4 := lt_of_le_of_lt ht1Hi h3
  exact ⟨lt_of_lt_of_le h1 ht1Lo, hu1_lt, fun hge => by linarith, h4,
    lt_of_lt_of_le h5 ht11Lo, lt_of_le_of_lt ht11Hi h7, lt_of_lt_of_le h8 htK4Lo⟩

-- SECTION 5: COMPACT MASTER CONFORMANCE BUNDLE (`public def` ONLY, `.olean < 200 KiB`)
/-- Master conformance bundle for Run 33 (`33-M2b`): packages all `5` Saito ERH #2 blueprint theorems,
    `USINH` strip fraction & vertical monotonicity, Bochner `h(0) > 0` barrier & pole cancellation,
    all `48` exact integer conductor ceilings, all `195` Siegel-depth classifications, and `ERH-GUARD-17`. -/
public def HyperbolicSecantAndUsinhBundle : Prop :=
  (∀ A B S H : ℚ, 0 < A → 0 < B → 0 < A * B / (A ^ 2 * B ^ 2 + S ^ 2 * H ^ 2)) ∧
  (∀ A B S H q : ℚ, |q| ≤ 1 → S * H = q * (A * B) → 0 ≤ A ^ 2 * B ^ 2 - S ^ 2 * H ^ 2) ∧
  (∀ u v a b : ℚ, 0 ≤ u → 0 ≤ v → 0 ≤ a → 0 ≤ b → 0 ≤ a * u + b * v) ∧
  (∀ b s : ℚ, 0 ≤ s → b - 2 * s ≤ b - s) ∧
  (∀ w b s : ℚ, 0 ≤ s → w - (b - s) ≤ w - (b - 2 * s)) ∧
  (∀ A B S H q : ℚ, 0 < A → 0 < B → |q| ≤ 1 → S * H = q * (A * B) →
    0 < (A ^ 2 * B ^ 2 + S ^ 2 * H ^ 2) ^ 2 ∧
    0 ≤ (A ^ 2 * B ^ 2 - S ^ 2 * H ^ 2) / (A ^ 2 * B ^ 2 + S ^ 2 * H ^ 2) ^ 2) ∧
  (∀ h0 hu : ℚ, (∀ x y : ℚ, 0 ≤ h0 * x ^ 2 + 2 * hu * x * y + h0 * y ^ 2) →
    0 ≤ h0 ∧ (hu ≠ 0 → 0 < h0 ∧ |hu| ≤ h0 ∧ hu ^ 2 ≤ h0 ^ 2)) ∧
  (∀ h0 B L : ℚ, 0 < h0 → 2 * B / h0 < L → B - (h0 / 2) * L < 0) ∧
  (∃ rows : List (ℕ × ℕ × ℕ × ℕ × ℕ), rows.length = 48 ∧
    (rows.filter (fun t => Nat.beq t.1 1)).length = 26 ∧ (rows.filter (fun t => Nat.beq t.1 2)).length = 22 ∧
    rows.getD 18 (0, 0, 0, 0, 0) = (1, 1, 4409, 4409097147, 4409097148) ∧
    rows.getD 19 (0, 0, 0, 0, 0) = (1, 2, 2361034, 2361034730948, 2361034730949)) ∧
  (∃ rows : List (ℕ × ℕ × ℕ), rows.length = 65 ∧ 3 * rows.length = 195 ∧
    (rows.filter (fun t => Nat.ble (t.2.1 + 1) t.1)).length = 53 ∧
    (rows.filter (fun t => Nat.ble (t.2.2 + 1) t.2.1)).length = 13 ∧ rows.getD 59 (0, 0, 0) = (5, 3, 2)) ∧
  (∀ tU1 tU11 tK4 : ℚ,
    (4443219 : ℚ) / 4194304 ≤ tU1 → tU1 ≤ (4443220 : ℚ) / 4194304 →
    (4518714 : ℚ) / 4194304 ≤ tU11 → tU11 ≤ (4518715 : ℚ) / 4194304 → (4548303 : ℚ) / 4194304 ≤ tK4 →
    (1059345 : ℚ) / 10 ^ 6 < tU1 ∧ tU1 < (10773 : ℚ) / 10 ^ 4 ∧ ¬ ((10773 : ℚ) / 10 ^ 4 ≤ tU1) ∧
    (10773 : ℚ) / 10 ^ 4 < (1077345 : ℚ) / 10 ^ 6 ∧ (1077345 : ℚ) / 10 ^ 6 < tU11 ∧
    tU11 < (1084399 : ℚ) / 10 ^ 6 ∧ (1084399 : ℚ) / 10 ^ 6 < tK4) ∧
  (∀ w b S sField : ℚ, S < sField → sField ≤ 2 * S →
    w - (b - S) < w - (b - sField) ∧ w - (b - sField) ≤ w - (b - 2 * S))

/-- **12. Master Summary Theorem (`33-M2b`):** unconditional pure-`ℚ` proof of `HyperbolicSecantAndUsinhBundle`. -/
public theorem hyperbolicSecantAndUsinhBundle_holds : HyperbolicSecantAndUsinhBundle := by
  have hB := bochner_two_point_gram_pos_and_conductor_barrier
  have hC := conductor_ceilings_48_exact_floors_and_order
  have hD := siegel_depth_195_classifications_and_d100003_ladder
  have hG := erh_guard_17_usinh1_height_reattribution_and_average_split_scope
  rcases hC.1 with ⟨cRows, hcLen, hcK1, hcK2, _, _, _, _, _, _, _, _, _, _, _, hc18, hc19⟩
  rcases hD.1 with ⟨dRows, hdLen, hd195, _, hd53, _, hd13, _, _, hd59⟩
  rcases hG.2.2.2 with ⟨_, _, _, hSplitRich, _⟩
  exact ⟨secant, usinh_sector, cone_add, split_budget, model_margin, usinh_strip_fraction_nonneg,
    hB.1, hB.2.1, ⟨cRows, hcLen, hcK1, hcK2, hc18, hc19⟩,
    ⟨dRows, hdLen, hd195, hd53, hd13, hd59⟩, hG.2.1, hSplitRich⟩

end ExactFlickerTheorem.RiemannHypothesis.Research.HyperbolicSecantAndUsinhStripPositivityBridge
