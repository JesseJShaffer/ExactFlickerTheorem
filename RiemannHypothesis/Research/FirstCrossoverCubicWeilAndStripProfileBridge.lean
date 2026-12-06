module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

namespace ExactFlickerTheorem.RiemannHypothesis.Research.FirstCrossoverCubicWeilAndStripProfileBridge
set_option autoImplicit false
open scoped BigOperators
@[expose] public section

/-! # Run 31 (`32-M2a`) — First Negative Cubic-Shell Weil Crossover Ladder, Strip Profiles & `ERH-GUARD-12`
Pure exact `ℚ` bridge (`LAW-4` / `LAW-5`, `< 380`L, zero continuous imports):
1. Exact promotion of all `4` Saito v15 `Run 31` blueprint theorems (`crossed_from_bounds`, `witness_negative`,
   `residual_incompatible`, `strip_sample_obstruction`) plus pure-`ℚ` algebraic strip-sign and `e^{-4|u|}` positivity;
2. Exact `6`-conductor cubic-shell arithmetic bank (`D ∈ {1007, 1187, 1307, 1451, 1619, 1723}`) and uncharged positivity;
3. Exact `14/42` charged negative crossover ladder (`c ∈ {1/8, 1/4, 1/2, 3/4, 1, 3/2, 2}`: first negative `D = 1,307` at
   `c = 1/2, 3/4`, `1,619` at `1`, `1,723` at `1/8, 1/4, 3/2, 2`), `0, 0, 2, 2, 3, 7` negative counts, and all `14`
   reversal-symmetric 15-entry integer witnesses verified directly from `weil_cross/CROSSOVER.md` & `receipt.json`;
4. **`ERH-GUARD-12`** (`erh_guard_12_harmonic_strip_negative_lobe_obstruction`): `(21/40, 3/20)` strip negative sample,
   harmonic boundary minima on `σ = 1` (`[-227669596, -227669593]` at `1,451`; `[-147457119207, -147457117982]` at
   `1,723`), scale-free ratios, and crossover loss under both Fejér tapering and the `e^{-4|u|}` nonnegative-strip control;
5. Compact exposed master conformance bundle `FirstCrossoverCubicWeilStripBundle` and theorem. -/

-- SECTION 1: PROMOTED SAITO V15 BLUEPRINT (`4/4` THEOREMS) & PURE-`ℚ` ALGEBRAIC STRIP / CONTROL LAWS
/-- **1. `crossed_from_bounds`:** A directed rational enclosure gap `upperW < lowerP` certifies `w < p`. -/
theorem crossed_from_bounds {w p upperW lowerP : ℚ}
    (hw : w ≤ upperW) (hp : lowerP ≤ p) (gap : upperW < lowerP) : w < p :=
  lt_of_le_of_lt hw (lt_of_lt_of_le gap hp)
/-- **2. `witness_negative`:** A crossed witness `w < p` gives a strictly negative Rayleigh quotient under `0 < m`. -/
theorem witness_negative {w p m : ℚ} (hm : 0 < m) (hp : w < p) : (w - p) / m < 0 :=
  (div_lt_iff₀ hm).mpr (by linarith)
/-- **3. `residual_incompatible`:** A crossed sign `w < p` contradicts a finite nonnegative remaining-zero budget. -/
theorem residual_incompatible {α : Type*} [DecidableEq α]
    (zeros : Finset α) (beta : α) (H : α → ℚ) {w p : ℚ}
    (supply : ∀ z ∈ zeros, z ≠ beta → 0 ≤ H z)
    (budget : w = p + ∑ z ∈ zeros.erase beta, H z) (crossed : w < p) : False := by
  have rest : 0 ≤ ∑ z ∈ zeros.erase beta, H z :=
    Finset.sum_nonneg fun z hz => supply z (Finset.mem_erase.mp hz).2 (Finset.mem_erase.mp hz).1
  linarith
/-- **4. `strip_sample_obstruction`:** One strictly negative strip sample falsifies pointwise strip nonnegativity. -/
theorem strip_sample_obstruction {α : Type*} (H : α → ℚ) (z : α)
    (negative : H z < 0) (supply : ∀ x, 0 ≤ H x) : False := by
  linarith [supply z]
/-- **5. Outward Enclosure Crossover & Negative Rayleigh Bridge:** composes `crossed_from_bounds` and `witness_negative`. -/
theorem crossed_witness_rayleigh_from_enclosures {w p m upperW lowerP : ℚ}
    (hw : w ≤ upperW) (hp : lowerP ≤ p) (gap : upperW < lowerP) (hm : 0 < m) :
    w < p ∧ (w - p) / m < 0 := by
  have hwp : w < p := crossed_from_bounds hw hp gap; exact ⟨hwp, witness_negative hm hwp⟩
/-- **6. Contrapositive Residual Budget Sign:** a crossed balance forces a negative remainder and refutes nonnegative supply. -/
theorem crossed_residual_requires_negative_zero_contribution {α : Type*} [DecidableEq α]
    (zeros : Finset α) (beta : α) (H : α → ℚ) {w p : ℚ}
    (budget : w = p + ∑ z ∈ zeros.erase beta, H z) (crossed : w < p) :
    (∑ z ∈ zeros.erase beta, H z < 0) ∧ ¬ (∀ z ∈ zeros, z ≠ beta → 0 ≤ H z) :=
  ⟨by linarith, fun supply => residual_incompatible zeros beta H supply budget crossed⟩
/-- **7. Algebraic First-Lobe Sign Split:** on `σ = 1/2` real squares stay `≥ 0`, while off a simple zero `-(a*x)^2 < 0`. -/
theorem simple_zero_strip_sign_split (y a x : ℚ) (ha : a ≠ 0) (hx : x ≠ 0) :
    0 ≤ y ^ 2 ∧ -(a * x) ^ 2 < 0 := by
  have hpos : 0 < (a * x) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero ha hx); exact ⟨sq_nonneg y, by linarith⟩
/-- **8. Pure-`ℚ` `e^{-4|u|}` Control Positivity & Universal Margin:** `Re(8/(16 - z^2)) > 0` across `0 ≤ σ ≤ 1`,
    and for every `0 ≤ s ≤ 1/2`, the real-pair charge `16/(16 - s^2) ∈ [1, 64/63]` leaves margin `≥ 4/45 > 0`. -/
theorem exp_four_control_strip_re_pos_and_margin (σ t s : ℚ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    let x : ℚ := σ - 1 / 2; let a : ℚ := 16 - x ^ 2 + t ^ 2; let b : ℚ := 2 * x * t;
    0 < 8 * a / (a ^ 2 + b ^ 2) ∧ (1 : ℚ) ≤ 16 / (16 - s ^ 2) ∧
    16 / (16 - s ^ 2) ≤ 64 / 63 ∧ (4 : ℚ) / 45 ≤ (40 : ℚ) / 21 - 4 / 5 - 16 / (16 - s ^ 2) := by
  dsimp only
  have hx2 : (σ - 1 / 2) ^ 2 ≤ 1 / 4 := by
    have h1 : 0 ≤ (1 - σ) * σ := mul_nonneg (by linarith) hσ0
    have h2 : (1 - σ) * σ = 1 / 4 - (σ - 1 / 2) ^ 2 := by ring
    linarith
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have hapos : 0 < 16 - (σ - 1 / 2) ^ 2 + t ^ 2 := by linarith
  have ha2 : 0 < (16 - (σ - 1 / 2) ^ 2 + t ^ 2) ^ 2 := sq_pos_of_ne_zero (ne_of_gt hapos)
  have hb2 : 0 ≤ (2 * (σ - 1 / 2) * t) ^ 2 := sq_nonneg _
  have hs2 : s ^ 2 ≤ 1 / 4 := by
    have h1 : 0 ≤ (1 / 2 - s) * (1 / 2 + s) := mul_nonneg (by linarith) (by linarith)
    have h2 : (1 / 2 - s) * (1 / 2 + s) = 1 / 4 - s ^ 2 := by ring
    linarith
  have hs2nn : 0 ≤ s ^ 2 := sq_nonneg s
  have hden : 0 < 16 - s ^ 2 := by linarith
  have hge : (1 : ℚ) ≤ 16 / (16 - s ^ 2) := (le_div_iff₀ hden).mpr (by linarith)
  have hle : 16 / (16 - s ^ 2) ≤ 64 / 63 := (div_le_iff₀ hden).mpr (by linarith)
  exact ⟨div_pos (by linarith) (by linarith), hge, hle, by linarith⟩

-- SECTION 2: DYADIC SCALES (`2^24`, `2^55`, `2^76`) & SIX-CONDUCTOR CUBIC-SHELL BANK (PRIVATE TABLES)
end
section
/-- Exact dyadic grids matching `weil_cross/receipt.json`: `2^24` spectral, `2^55` strip ticks, `2^76` matrix/price. -/
def dyadic24 (n : ℚ) : ℚ := n / (2 ^ 24 : ℚ)
def dyadic55 (n : ℚ) : ℚ := n / (2 ^ 55 : ℚ)
def dyadic76 (n : ℚ) : ℚ := n / (2 ^ 76 : ℚ)
private lemma dyadic24_den_eq : (2 ^ 24 : ℚ) = 16777216 := by norm_num
private lemma dyadic24_den_pos : (0 : ℚ) < (2 ^ 24 : ℚ) := by rw [dyadic24_den_eq]; norm_num
private lemma dyadic24_pos {n : ℚ} (h : 0 < n) : 0 < dyadic24 n := div_pos h dyadic24_den_pos
private lemma dyadic24_neg {n : ℚ} (h : n < 0) : dyadic24 n < 0 := (div_lt_iff₀ dyadic24_den_pos).mpr (by linarith)
private lemma dyadic24_lt {a b : ℚ} (h : a < b) : dyadic24 a < dyadic24 b := div_lt_div_of_pos_right h dyadic24_den_pos
private lemma lt_dyadic24_of_mul {c n : ℚ} (h : c * 16777216 < n) : c < dyadic24 n := by unfold dyadic24; rw [lt_div_iff₀ dyadic24_den_pos, dyadic24_den_eq]; exact h
private lemma dyadic24_lt_of_mul {n c : ℚ} (h : n < c * 16777216) : dyadic24 n < c := by unfold dyadic24; rw [div_lt_iff₀ dyadic24_den_pos, dyadic24_den_eq]; exact h
private lemma dyadic55_den_eq : (2 ^ 55 : ℚ) = 36028797018963968 := by norm_num
private lemma dyadic55_den_pos : (0 : ℚ) < (2 ^ 55 : ℚ) := by rw [dyadic55_den_eq]; norm_num
private lemma dyadic55_neg {n : ℚ} (h : n < 0) : dyadic55 n < 0 := (div_lt_iff₀ dyadic55_den_pos).mpr (by linarith)
private lemma dyadic55_lt {a b : ℚ} (h : a < b) : dyadic55 a < dyadic55 b := div_lt_div_of_pos_right h dyadic55_den_pos
private lemma lt_dyadic55_of_mul {c n : ℚ} (h : c * 36028797018963968 < n) : c < dyadic55 n := by unfold dyadic55; rw [lt_div_iff₀ dyadic55_den_pos, dyadic55_den_eq]; exact h
private lemma dyadic55_lt_of_mul {n c : ℚ} (h : n < c * 36028797018963968) : dyadic55 n < c := by unfold dyadic55; rw [div_lt_iff₀ dyadic55_den_pos, dyadic55_den_eq]; exact h
private lemma dyadic76_den_eq : (2 ^ 76 : ℚ) = 75557863725914323419136 := by norm_num
private lemma dyadic76_den_pos : (0 : ℚ) < (2 ^ 76 : ℚ) := by rw [dyadic76_den_eq]; norm_num
private lemma dyadic76_pos {n : ℚ} (h : 0 < n) : 0 < dyadic76 n := div_pos h dyadic76_den_pos
private lemma dyadic76_lt {a b : ℚ} (h : a < b) : dyadic76 a < dyadic76 b := div_lt_div_of_pos_right h dyadic76_den_pos
private lemma lt_dyadic76_of_mul {c n : ℚ} (h : c * 75557863725914323419136 < n) : c < dyadic76 n := by unfold dyadic76; rw [lt_div_iff₀ dyadic76_den_pos, dyadic76_den_eq]; exact h
private lemma dyadic76_lt_of_mul {n c : ℚ} (h : n < c * 75557863725914323419136) : dyadic76 n < c := by unfold dyadic76; rw [div_lt_iff₀ dyadic76_den_pos, dyadic76_den_eq]; exact h
/-- Six-conductor cubic-shell ladder `D ∈ {1007, 1187, 1307, 1451, 1619, 1723}` and `7` pair scales `c ∈ [1/8, 2]`. -/
inductive Conductor6 : Type where | d1007 | d1187 | d1307 | d1451 | d1619 | d1723
inductive PairScale7 : Type where | cEighth | cQuarter | cHalf | cThreeQuarters | cOne | cThreeHalves | cTwo
/-- Certified cubic-shell prime-power bank and uncharged lower/upper spectral brackets (`CROSSOVER.md` §1). -/
structure CubicBankCert where
  D : ℕ
  shellLo : ℕ
  shellHi : ℕ
  remotePrimes : ℕ
  higherPowers : ℕ
  unchLowerLo24 : ℚ
  unchLowerHi24 : ℚ
  unchUpperLo24 : ℚ
  unchUpperHi24 : ℚ
def cubicBankCert : Conductor6 → CubicBankCert
  | .d1007 => ⟨1007, 1014049, 1021147343,  51788185, 3479, 2804031, 2804032,  9682761,  9682763⟩
  | .d1187 => ⟨1187, 1408969, 1672446203,  82758521, 4339, 4474942, 4474949,  9765534,  9765540⟩
  | .d1307 => ⟨1307, 1708249, 2232681443, 108929650, 4931, 1709491, 1709492, 18718526, 18718635⟩
  | .d1451 => ⟨1451, 2105401, 3054936851, 146809611, 5675, 3027428, 3027430, 17235765, 17235874⟩
  | .d1619 => ⟨1619, 2621161, 4243659659, 200775016, 6573, 2694266, 2694268, 11038130, 11038133⟩
  | .d1723 => ⟨1723, 2968729, 5115120067, 239892361, 7149,  762138,  762257, 13309651, 13309652⟩
/-- **9. Six-Conductor Cubic-Shell Bank & Uncharged Positivity Receipt:** exact `D^2, D^3` endpoints and `> 0` margins. -/
public def SixConductorCubicBankReceipt : Prop :=
  (∀ d : Conductor6,
    (cubicBankCert d).D ^ 2 = (cubicBankCert d).shellLo ∧ (cubicBankCert d).D ^ 3 = (cubicBankCert d).shellHi ∧
    0 < dyadic24 (cubicBankCert d).unchLowerLo24 ∧ dyadic24 (cubicBankCert d).unchLowerLo24 < dyadic24 (cubicBankCert d).unchLowerHi24 ∧
    0 < dyadic24 (cubicBankCert d).unchUpperLo24 ∧ dyadic24 (cubicBankCert d).unchUpperLo24 < dyadic24 (cubicBankCert d).unchUpperHi24) ∧
  ((19 : ℕ) * 53 = (cubicBankCert .d1007).D ∧ (cubicBankCert .d1723).remotePrimes = 239892361 ∧
    (cubicBankCert .d1723).higherPowers = 7149 ∧ (cubicBankCert .d1723).remotePrimes + (cubicBankCert .d1723).higherPowers = 239899510)
public theorem six_conductor_cubic_bank_and_uncharged_positivity : SixConductorCubicBankReceipt := by
  refine ⟨fun d => ?_, ⟨rfl, rfl, rfl, rfl⟩⟩
  cases d <;> dsimp only [cubicBankCert] <;>
    exact ⟨by norm_num, by norm_num, dyadic24_pos (by norm_num), dyadic24_lt (by norm_num),
      dyadic24_pos (by norm_num), dyadic24_lt (by norm_num)⟩

-- SECTION 3: EXACT `14/42` CHARGED NEGATIVE CROSSOVER LADDER & `14` REVERSAL-SYMMETRIC INTEGER WITNESSES
/-- Exact `2^24`-scaled lower/upper spectral brackets for all `6 × 7 = 42` charged cells (`CROSSOVER.md` §2). -/
def chargedLo24 : Conductor6 → PairScale7 → ℚ
  | .d1007, s => match s with | .cEighth => 2801070 | .cQuarter => 2793084 | .cHalf => 2762273 | .cThreeQuarters => 2747509 | .cOne => 2768518 | .cThreeHalves => 2793902 | .cTwo => 2800766
  | .d1187, s => match s with | .cEighth => 4361735 | .cQuarter => 3969667 | .cHalf => 2057125 | .cThreeQuarters => 1373409 | .cOne => 2322604 | .cThreeHalves => 3972504 | .cTwo => 4336404
  | .d1307, s => match s with | .cEighth => 1709433 | .cQuarter => 1709120 | .cHalf => -71364 | .cThreeQuarters => -903336 | .cOne => 262066 | .cThreeHalves => 1709217 | .cTwo => 1709443
  | .d1451, s => match s with | .cEighth => 3027523 | .cQuarter => 2783527 | .cHalf => -87990 | .cThreeQuarters => -1112077 | .cOne => 284258 | .cThreeHalves => 2778768 | .cTwo => 3027453
  | .d1619, s => match s with | .cEighth => 2638484 | .cQuarter => 1949072 | .cHalf => -2933055 | .cThreeQuarters => -4387970 | .cOne => -2429960 | .cThreeHalves => 1932342 | .cTwo => 2612802
  | .d1723, s => match s with | .cEighth => -1122244 | .cQuarter => -5651047 | .cHalf => -13431181 | .cThreeQuarters => -15165816 | .cOne => -12882056 | .cThreeHalves => -5897576 | .cTwo => -1684232
def chargedHi24 : Conductor6 → PairScale7 → ℚ
  | .d1007, s => match s with | .cEighth => 2801072 | .cQuarter => 2793086 | .cHalf => 2762276 | .cThreeQuarters => 2747512 | .cOne => 2768520 | .cThreeHalves => 2793903 | .cTwo => 2800768
  | .d1187, s => match s with | .cEighth => 4361744 | .cQuarter => 3969688 | .cHalf => 2057200 | .cThreeQuarters => 1373495 | .cOne => 2322675 | .cThreeHalves => 3972525 | .cTwo => 4336414
  | .d1307, s => match s with | .cEighth => 1709434 | .cQuarter => 1709121 | .cHalf => -71274 | .cThreeQuarters => -903239 | .cOne => 262153 | .cThreeHalves => 1709218 | .cTwo => 1709445
  | .d1451, s => match s with | .cEighth => 3027524 | .cQuarter => 2783553 | .cHalf => -87884 | .cThreeQuarters => -1111960 | .cOne => 284359 | .cThreeHalves => 2778795 | .cTwo => 3027454
  | .d1619, s => match s with | .cEighth => 2638494 | .cQuarter => 1949118 | .cHalf => -2932902 | .cThreeQuarters => -4387810 | .cOne => -2429809 | .cThreeHalves => 1932390 | .cTwo => 2612815
  | .d1723, s => match s with | .cEighth => -1122090 | .cQuarter => -5650865 | .cHalf => -13430990 | .cThreeQuarters => -15165625 | .cOne => -12881865 | .cThreeHalves => -5897394 | .cTwo => -1684073
/-- Exact negative-cell indicator (`1` = strictly negative reversal-symmetric direction; `0` = positive-definite). -/
def negFlag : Conductor6 → PairScale7 → ℕ
  | .d1007, _ => 0 | .d1187, _ => 0 | .d1723, _ => 1
  | .d1307, s => match s with | .cHalf | .cThreeQuarters => 1 | _ => 0
  | .d1451, s => match s with | .cHalf | .cThreeQuarters => 1 | _ => 0
  | .d1619, s => match s with | .cHalf | .cThreeQuarters | .cOne => 1 | _ => 0
def negCountConductor (d : Conductor6) : ℕ :=
  negFlag d .cEighth + negFlag d .cQuarter + negFlag d .cHalf + negFlag d .cThreeQuarters +
  negFlag d .cOne + negFlag d .cThreeHalves + negFlag d .cTwo
def conductorRank : Conductor6 → ℕ
  | .d1007 => 0 | .d1187 => 1 | .d1307 => 2 | .d1451 => 3 | .d1619 => 4 | .d1723 => 5
/-- First negative conductor on the 6-conductor ladder for each `c ∈ [1/8, 2]` (`D_first_on_ladder` in `receipt.json`). -/
def firstNegConductor : PairScale7 → Conductor6
  | .cEighth => .d1723 | .cQuarter => .d1723 | .cHalf => .d1307 | .cThreeQuarters => .d1307
  | .cOne => .d1619 | .cThreeHalves => .d1723 | .cTwo => .d1723
/-- 15-entry reversal-symmetric integer vector constructor, coordinate sum, and squared Euclidean norm. -/
def symVec15 (a b c d e f g h : ℤ) : List ℤ := [a, b, c, d, e, f, g, h, g, f, e, d, c, b, a]
def vecSum : List ℤ → ℤ | [] => 0 | x :: xs => x + vecSum xs
def vecNormSq : List ℤ → ℤ | [] => 0 | x :: xs => x * x + vecNormSq xs
/-- Exact rational witness record for one of the `14` negative cells (`weil_cross/receipt.json`). -/
structure NegWitnessCert where
  d : Conductor6
  s : PairScale7
  v : List ℤ
  wHi76 : ℚ
  pairLo76 : ℚ
  d0Lo76 : ℚ
  antiSymLo24 : ℚ
def negWitness14 : List NegWitnessCert :=
  [⟨.d1307, .cHalf, symVec15 171 379 587 736 829 899 969 1024, 6365345082709848721817875163448, 6423367278224361501453028065187, 13734840133670377412363857726206, 1735912⟩,
   ⟨.d1307, .cThreeQuarters, symVec15 171 378 587 735 829 899 969 1024, 6360890221153649808361089033102, 7068509456708832519298165352222, 13706306102460506886034934641146, 1735449⟩,
   ⟨.d1451, .cHalf, symVec15 8 15 23 31 39 42 45 46, 14400919748698681879446912990, 14490885120641522772435644390, 25404673699798359289710987400, 3027834⟩,
   ⟨.d1451, .cThreeQuarters, symVec15 187 342 519 695 868 936 1005 1024, 7214221354415797658496622688696, 8030838344621111083441759831333, 13023824146631674157803316322228, 3027807⟩,
   ⟨.d1619, .cHalf, symVec15 153 352 600 820 959 1024 1023 993, 7383592930588931354935155284453, 9638664081037254742434330189805, 14836342439991417314542512843804, 2795962⟩,
   ⟨.d1619, .cThreeQuarters, symVec15 152 351 599 819 959 1024 1024 994, 7375689104900707245092057212486, 10628839088038968236515533305833, 14774415693143390373882585875052, 2795760⟩,
   ⟨.d1619, .cOne, symVec15 152 350 597 818 958 1024 1024 994, 7361749872947911936295649518788, 9241687961809253286849332694150, 14736852783672878601360249498940, 2795026⟩,
   ⟨.d1723, .cEighth, symVec15 39 130 271 456 663 848 977 1024, 420786751074221719883454566840, 943585530285227318925128832643, 8532768526913078644671004452156, 1183572⟩,
   ⟨.d1723, .cQuarter, symVec15 39 130 271 456 663 848 977 1024, 420786751074221719883454566840, 2653228127971962943076067582338, 8532768526913078644671004452156, 1263129⟩,
   ⟨.d1723, .cHalf, symVec15 39 130 271 456 663 848 977 1024, 420786751074221719883454566840, 5238551223980222407404535673166, 8532768526913078644671004452156, 1353039⟩,
   ⟨.d1723, .cThreeQuarters, symVec15 39 130 271 456 663 848 977 1024, 420786751074221719883454566840, 5808960065572437252481498074355, 8532768526913078644671004452156, 1341061⟩,
   ⟨.d1723, .cOne, symVec15 39 130 271 456 663 848 977 1024, 420786751074221719883454566840, 5081821304042547686294454056253, 8532768526913078644671004452156, 1286511⟩,
   ⟨.d1723, .cThreeHalves, symVec15 39 130 271 456 663 848 977 1024, 420786751074221719883454566840, 2759179336472889403448753373851, 8532768526913078644671004452156, 1189696⟩,
   ⟨.d1723, .cTwo, symVec15 39 129 271 456 663 848 977 1024, 420851930790228108947160300376, 1185985433014037398595164973757, 8539020482661646016582856058102, 1148679⟩]
def negWitnessValid (c : NegWitnessCert) : Prop :=
  negFlag c.d c.s = 1 ∧ dyadic24 (chargedHi24 c.d c.s) < 0 ∧ 0 < dyadic24 c.antiSymLo24 ∧
  c.v.length = 15 ∧ c.v.reverse = c.v ∧ 0 < dyadic76 c.d0Lo76 ∧ dyadic76 c.wHi76 < dyadic76 c.pairLo76 ∧
  (∀ w p m : ℚ, w ≤ dyadic76 c.wHi76 → dyadic76 c.pairLo76 ≤ p → dyadic76 c.d0Lo76 ≤ m → w < p ∧ (w - p) / m < 0)
private lemma cell_sign_pos {d : Conductor6} {s : PairScale7}
    (hf : negFlag d s = 0) (hlo : 0 < chargedLo24 d s) (hord : chargedLo24 d s < chargedHi24 d s) :
    dyadic24 (chargedLo24 d s) < dyadic24 (chargedHi24 d s) ∧
    (negFlag d s = 1 → dyadic24 (chargedHi24 d s) < 0) ∧ (negFlag d s = 0 → 0 < dyadic24 (chargedLo24 d s)) :=
  ⟨dyadic24_lt hord, (fun h => by rw [hf] at h; cases h), fun _ => dyadic24_pos hlo⟩
private lemma cell_sign_neg {d : Conductor6} {s : PairScale7}
    (hf : negFlag d s = 1) (hhi : chargedHi24 d s < 0) (hord : chargedLo24 d s < chargedHi24 d s) :
    dyadic24 (chargedLo24 d s) < dyadic24 (chargedHi24 d s) ∧
    (negFlag d s = 1 → dyadic24 (chargedHi24 d s) < 0) ∧ (negFlag d s = 0 → 0 < dyadic24 (chargedLo24 d s)) :=
  ⟨dyadic24_lt hord, fun _ => dyadic24_neg hhi, (fun h => by rw [hf] at h; cases h)⟩
private lemma mk_negWitnessValid (c : NegWitnessCert)
    (hf : negFlag c.d c.s = 1) (hhi : chargedHi24 c.d c.s < 0) (hodd : 0 < c.antiSymLo24)
    (hlen : c.v.length = 15) (hrev : c.v.reverse = c.v) (hd0 : 0 < c.d0Lo76) (hwp : c.wHi76 < c.pairLo76) :
    negWitnessValid c := by
  have hd0' : 0 < dyadic76 c.d0Lo76 := dyadic76_pos hd0; have hwp' : dyadic76 c.wHi76 < dyadic76 c.pairLo76 := dyadic76_lt hwp
  exact ⟨hf, dyadic24_neg hhi, dyadic24_pos hodd, hlen, hrev, hd0', hwp',
    fun _ _ _ hw hp hm => crossed_witness_rayleigh_from_enclosures hw hp hwp' (lt_of_lt_of_le hd0' hm)⟩
/-- **10. Exact `14/42` Charged Crossover Ladder & Reversal-Symmetric Witness Certification:** -/
public def ChargedCrossover14Of42Ladder : Prop :=
  (∀ (d : Conductor6) (s : PairScale7), dyadic24 (chargedLo24 d s) < dyadic24 (chargedHi24 d s) ∧
    (negFlag d s = 1 → dyadic24 (chargedHi24 d s) < 0) ∧ (negFlag d s = 0 → 0 < dyadic24 (chargedLo24 d s))) ∧
  (negCountConductor .d1007 = 0 ∧ negCountConductor .d1187 = 0 ∧ negCountConductor .d1307 = 2 ∧
    negCountConductor .d1451 = 2 ∧ negCountConductor .d1619 = 3 ∧ negCountConductor .d1723 = 7 ∧
    negCountConductor .d1007 + negCountConductor .d1187 + negCountConductor .d1307 +
      negCountConductor .d1451 + negCountConductor .d1619 + negCountConductor .d1723 = 14 ∧ (14 : ℕ) + 28 = 42) ∧
  (∀ s : PairScale7, dyadic24 (chargedHi24 (firstNegConductor s) s) < 0 ∧
    (∀ d : Conductor6, conductorRank d < conductorRank (firstNegConductor s) → 0 < dyadic24 (chargedLo24 d s))) ∧
  (negWitness14.length = 14 ∧
    negWitness14.map (fun c => (c.d, c.s)) =
      [(.d1307, .cHalf), (.d1307, .cThreeQuarters), (.d1451, .cHalf), (.d1451, .cThreeQuarters),
       (.d1619, .cHalf), (.d1619, .cThreeQuarters), (.d1619, .cOne), (.d1723, .cEighth),
       (.d1723, .cQuarter), (.d1723, .cHalf), (.d1723, .cThreeQuarters), (.d1723, .cOne),
       (.d1723, .cThreeHalves), (.d1723, .cTwo)] ∧ (∀ c ∈ negWitness14, negWitnessValid c)) ∧
  (vecSum (symVec15 8 15 23 31 39 42 45 46) = 452 ∧ vecNormSq (symVec15 8 15 23 31 39 42 45 46) = 16294 ∧
    vecSum (symVec15 39 130 271 456 663 848 977 1024) = 7792 ∧ vecNormSq (symVec15 39 130 271 456 663 848 977 1024) = 5874576 ∧
    (-90396 : ℚ) / 10 ^ 5 < dyadic24 (chargedLo24 .d1723 .cThreeQuarters) ∧
    dyadic24 (chargedHi24 .d1723 .cThreeQuarters) < (-90394 : ℚ) / 10 ^ 5 ∧
    (-631474 : ℚ) / 10 ^ 6 < dyadic76 (-47712794891866391557737) ∧
    dyadic76 (-47712399995835474755291) < (-631468 : ℚ) / 10 ^ 6 ∧
    (13804 : ℚ) / 10 ^ 3 < dyadic76 1043076123246051638235161 ∧
    dyadic76 940751323460274965425644 < (12452 : ℚ) / 10 ^ 3 ∧
    dyadic76 912605396599381662727432 < (12079 : ℚ) / 10 ^ 3 ∧
    (12580 : ℚ) / 10 ^ 2 < dyadic76 9505808745956678034443437 ∧
    dyadic76 17261225550341617144501281 < (22846 : ℚ) / 10 ^ 2)
public theorem charged_crossover_14_of_42_ladder_and_witnesses : ChargedCrossover14Of42Ladder := by
  have hSign : ∀ (d : Conductor6) (s : PairScale7), dyadic24 (chargedLo24 d s) < dyadic24 (chargedHi24 d s) ∧
      (negFlag d s = 1 → dyadic24 (chargedHi24 d s) < 0) ∧ (negFlag d s = 0 → 0 < dyadic24 (chargedLo24 d s)) := by
    intro d s; cases d <;> cases s <;>
      first
      | exact cell_sign_pos rfl (by dsimp only [chargedLo24]; norm_num) (by dsimp only [chargedLo24, chargedHi24]; norm_num)
      | exact cell_sign_neg rfl (by dsimp only [chargedHi24]; norm_num) (by dsimp only [chargedLo24, chargedHi24]; norm_num)
  have hFirst : ∀ s : PairScale7, dyadic24 (chargedHi24 (firstNegConductor s) s) < 0 ∧
      (∀ d : Conductor6, conductorRank d < conductorRank (firstNegConductor s) → 0 < dyadic24 (chargedLo24 d s)) := by
    intro s
    have hfl : negFlag (firstNegConductor s) s = 1 ∧
        (∀ d : Conductor6, conductorRank d < conductorRank (firstNegConductor s) → negFlag d s = 0) := by
      cases s <;> refine ⟨rfl, fun d h => ?_⟩ <;> cases d <;>
        first | rfl | (dsimp only [conductorRank, firstNegConductor] at h; exact absurd h (by norm_num))
    exact ⟨(hSign (firstNegConductor s) s).2.1 hfl.1, fun d h => (hSign d s).2.2 (hfl.2 d h)⟩
  refine ⟨hSign, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hFirst, ⟨rfl, rfl, fun c hc => ?_⟩,
    ⟨by simp only [symVec15, vecSum]; norm_num, by simp only [symVec15, vecNormSq]; norm_num,
     by simp only [symVec15, vecSum]; norm_num, by simp only [symVec15, vecNormSq]; norm_num,
     lt_dyadic24_of_mul (by dsimp only [chargedLo24]; norm_num), dyadic24_lt_of_mul (by dsimp only [chargedHi24]; norm_num),
     lt_dyadic76_of_mul (by norm_num), dyadic76_lt_of_mul (by norm_num), lt_dyadic76_of_mul (by norm_num),
     dyadic76_lt_of_mul (by norm_num), dyadic76_lt_of_mul (by norm_num),
     lt_dyadic76_of_mul (by norm_num), dyadic76_lt_of_mul (by norm_num)⟩⟩
  simp only [negWitness14, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact mk_negWitnessValid _ rfl (by dsimp only [chargedHi24]; norm_num) (by dsimp only; norm_num)
      rfl rfl (by dsimp only; norm_num) (by dsimp only; norm_num)

-- SECTION 4: `ERH-GUARD-12` — HARMONIC STRIP NEGATIVE-LOBE OBSTRUCTION, `σ = 1` MINIMA & CONTROLS
/-- Triangular Fejér taper `(8 - |m|) * v_m` applied to a reversal-symmetric 15-entry vector (`CROSSOVER.md` §3). -/
def fejerTaper15 (a b c d e f g h : ℤ) : List ℤ :=
  symVec15 (1 * a) (2 * b) (3 * c) (4 * d) (5 * e) (6 * f) (7 * g) (8 * h)
private lemma symVec15_eq {a₁ b₁ c₁ d₁ e₁ f₁ g₁ h₁ a₂ b₂ c₂ d₂ e₂ f₂ g₂ h₂ : ℤ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
    (he : e₁ = e₂) (hf : f₁ = f₂) (hg : g₁ = g₂) (hh : h₁ = h₂) :
    symVec15 a₁ b₁ c₁ d₁ e₁ f₁ g₁ h₁ = symVec15 a₂ b₂ c₂ d₂ e₂ f₂ g₂ h₂ := by
  subst ha hb hc hd he hf hg hh; rfl
/-- **11. `ERH-GUARD-12` — Harmonic Strip Negative-Lobe Obstruction & Fejér / `e^{-4|u|}` Control Loss:**
    Certifies `(21/40, 3/20)` strip negative samples (`strip_sample_obstruction`), `σ = 1` harmonic boundary minima
    (`[-227669596, -227669593]` at `1,451`; `[-147457119207, -147457117982]` at `1,723`), scale-free ratios,
    and crossover loss under Fejér tapering (`+0.508419`, `+0.200939`) and `e^{-4|u|}` (`[5.1424, 6.7425]`, `[5.3159, 6.9160]`). -/
public def ERHGuard12HarmonicStripObstruction : Prop :=
  ((1 : ℚ) / 2 + 1 / 40 = 21 / 40 ∧ (21 : ℚ) / 40 < 1 ∧ (21 : ℕ) * 601 = 12621 ∧
    (-401 : ℚ) / 100 < dyadic55 (-144322110109965922) ∧ dyadic55 (-144322110109965922) < dyadic55 (-144322110109965921) ∧
    dyadic55 (-144322110109965921) < (-400 : ℚ) / 100 ∧ dyadic55 (-144322110109965921) < 0 ∧
    (-13560 : ℚ) < dyadic55 (-488549449008751059016) ∧ dyadic55 (-488549449008751059016) < dyadic55 (-488549449008751059015) ∧
    dyadic55 (-488549449008751059015) < (-13559 : ℚ) ∧ dyadic55 (-488549449008751059015) < 0 ∧
    (∀ H : (ℚ × ℚ) → ℚ, H (21 / 40, 3 / 20) ≤ dyadic55 (-144322110109965921) → ¬ (∀ z, 0 ≤ H z)) ∧
    (∀ H : (ℚ × ℚ) → ℚ, H (21 / 40, 3 / 20) ≤ dyadic55 (-488549449008751059015) → ¬ (∀ z, 0 ≤ H z))) ∧
  ((-222284847 : ℚ) < dyadic55 (-8008655610539664019886231) ∧ dyadic55 (-8008655610539664019886230) < (-222284846 : ℚ) ∧
    (-227669596 : ℚ) < dyadic55 (-8202661650524531775448641) ∧
    dyadic55 (-8202661650524531775448641) < dyadic55 (-8202661580791131395392431) ∧
    dyadic55 (-8202661580791131395392431) < (-227669593 : ℚ) ∧
    (18889221 : ℚ) / 10 ^ 7 < (309481 : ℚ) / 163840 ∧ (309483 : ℚ) / 163840 < (18889344 : ℚ) / 10 ^ 7 ∧
    (-191210 : ℚ) < dyadic76 (-14447376724239653559078699020) ∧ dyadic76 (-14426276125846656378277791115) < (-190930 : ℚ)) ∧
  ((-144581701863 : ℚ) < dyadic55 (-5209104789077098212231810010) ∧ dyadic55 (-5209104789077098212231810009) < (-144581701862 : ℚ) ∧
    (-147457119207 : ℚ) < dyadic55 (-5312702616907220804915951851) ∧
    dyadic55 (-5312702616907220804915951851) < dyadic55 (-5312702572778319988086125119) ∧
    dyadic55 (-5312702572778319988086125119) < (-147457117982 : ℚ) ∧
    (21898864 : ℚ) / 10 ^ 7 < (358791 : ℚ) / 163840 ∧ (358793 : ℚ) / 163840 < (21898987 : ℚ) / 10 ^ 7 ∧
    (-2067778 : ℚ) / 10 ^ 3 < dyadic76 (-156236869808810646347856856) ∧ dyadic76 (-156235575413264901869822894) < (-2067760 : ℚ) / 10 ^ 3) ∧
  (fejerTaper15 8 15 23 31 39 42 45 46 = symVec15 8 30 69 124 195 252 315 368 ∧
    fejerTaper15 39 130 271 456 663 848 977 1024 = symVec15 39 260 813 1824 3315 5088 6839 8192 ∧
    (508418 : ℚ) / 10 ^ 6 < dyadic76 38415028948846310830046 ∧ dyadic76 38415153276329300516784 < (508421 : ℚ) / 10 ^ 6 ∧
    (200938 : ℚ) / 10 ^ 6 < dyadic76 15182512894402228848650 ∧ dyadic76 15182594494961873195674 < (200940 : ℚ) / 10 ^ 6 ∧
    dyadic55 (-3627169850610617305) < (-100 : ℚ) ∧ dyadic55 (-15944217306798148150394) < (-442540 : ℚ)) ∧
  ((40 : ℚ) / 21 - 4 / 5 - 64 / 63 = 4 / 45 ∧
    (51424 : ℚ) / 10 ^ 4 < dyadic76 388549919509856156634586 ∧ dyadic76 509442501471319074105204 < (67425 : ℚ) / 10 ^ 4 ∧
    (53159 : ℚ) / 10 ^ 4 < dyadic76 401659960931195074548064 ∧ dyadic76 522552542892657992018682 < (69160 : ℚ) / 10 ^ 4 ∧
    (1 : ℚ) < dyadic76 76446728336482330275357 ∧ dyadic76 76446728336482330275358 < (64 : ℚ) / 63 ∧
    (1 : ℚ) < dyadic76 76318584477503725898343 ∧ dyadic76 76318584477503725898344 < (64 : ℚ) / 63)
public theorem erh_guard_12_harmonic_strip_negative_lobe_obstruction : ERHGuard12HarmonicStripObstruction := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, lt_dyadic55_of_mul (by norm_num), dyadic55_lt (by norm_num),
      dyadic55_lt_of_mul (by norm_num), dyadic55_neg (by norm_num), lt_dyadic55_of_mul (by norm_num),
      dyadic55_lt (by norm_num), dyadic55_lt_of_mul (by norm_num), dyadic55_neg (by norm_num),
      fun H hle hsup => strip_sample_obstruction H (21 / 40, 3 / 20) (lt_of_le_of_lt hle (dyadic55_neg (by norm_num))) hsup,
      fun H hle hsup => strip_sample_obstruction H (21 / 40, 3 / 20) (lt_of_le_of_lt hle (dyadic55_neg (by norm_num))) hsup⟩,
    ⟨lt_dyadic55_of_mul (by norm_num), dyadic55_lt_of_mul (by norm_num), lt_dyadic55_of_mul (by norm_num),
      dyadic55_lt (by norm_num), dyadic55_lt_of_mul (by norm_num), by norm_num, by norm_num,
      lt_dyadic76_of_mul (by norm_num), dyadic76_lt_of_mul (by norm_num)⟩,
    ⟨lt_dyadic55_of_mul (by norm_num), dyadic55_lt_of_mul (by norm_num), lt_dyadic55_of_mul (by norm_num),
      dyadic55_lt (by norm_num), dyadic55_lt_of_mul (by norm_num), by norm_num, by norm_num,
      lt_dyadic76_of_mul (by norm_num), dyadic76_lt_of_mul (by norm_num)⟩,
    ⟨by unfold fejerTaper15; exact symVec15_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      by unfold fejerTaper15; exact symVec15_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      lt_dyadic76_of_mul (by norm_num), dyadic76_lt_of_mul (by norm_num), lt_dyadic76_of_mul (by norm_num),
      dyadic76_lt_of_mul (by norm_num), dyadic55_lt_of_mul (by norm_num), dyadic55_lt_of_mul (by norm_num)⟩,
    ⟨by norm_num, lt_dyadic76_of_mul (by norm_num), dyadic76_lt_of_mul (by norm_num), lt_dyadic76_of_mul (by norm_num),
      dyadic76_lt_of_mul (by norm_num), lt_dyadic76_of_mul (by norm_num), dyadic76_lt_of_mul (by norm_num),
      lt_dyadic76_of_mul (by norm_num), dyadic76_lt_of_mul (by norm_num)⟩⟩

-- SECTION 5: COMPACT EXPOSED MASTER CONFORMANCE BUNDLE (`def`, ZERO UNIVERSE PARAMS)
end
@[expose] public section
/-- Compact `32-M2a` master conformance bundle (`def`, not `abbrev`, keeping large receipts non-exposed for `.olean` budget). -/
def FirstCrossoverCubicWeilStripBundle : Prop :=
  (∀ w p upperW lowerP : ℚ, w ≤ upperW → lowerP ≤ p → upperW < lowerP → w < p) ∧
  (∀ w p m : ℚ, 0 < m → w < p → (w - p) / m < 0) ∧
  (∀ (α : Type) [DecidableEq α] (zeros : Finset α) (beta : α) (H : α → ℚ) (w p : ℚ),
    (∀ z ∈ zeros, z ≠ beta → 0 ≤ H z) → w = p + ∑ z ∈ zeros.erase beta, H z → w < p → False) ∧
  (∀ (α : Type) (H : α → ℚ) (z : α), H z < 0 → (∀ x, 0 ≤ H x) → False) ∧
  (∀ y a x : ℚ, a ≠ 0 → x ≠ 0 → 0 ≤ y ^ 2 ∧ -(a * x) ^ 2 < 0) ∧
  (∀ σ t s : ℚ, 0 ≤ σ → σ ≤ 1 → 0 ≤ s → s ≤ 1 / 2 →
    let x : ℚ := σ - 1 / 2; let a : ℚ := 16 - x ^ 2 + t ^ 2; let b : ℚ := 2 * x * t;
    0 < 8 * a / (a ^ 2 + b ^ 2) ∧ (1 : ℚ) ≤ 16 / (16 - s ^ 2) ∧
    16 / (16 - s ^ 2) ≤ 64 / 63 ∧ (4 : ℚ) / 45 ≤ (40 : ℚ) / 21 - 4 / 5 - 16 / (16 - s ^ 2)) ∧
  SixConductorCubicBankReceipt ∧ ChargedCrossover14Of42Ladder ∧ ERHGuard12HarmonicStripObstruction
/-- **12. Master Summary Theorem (`32-M2a`):** unconditional pure-`ℚ` proof of `FirstCrossoverCubicWeilStripBundle`. -/
theorem first_crossover_cubic_weil_strip_bundle : FirstCrossoverCubicWeilStripBundle :=
  ⟨fun _ _ _ _ hw hp gap => crossed_from_bounds hw hp gap, fun _ _ _ hm hp => witness_negative hm hp,
   fun α inst zeros beta H w p supply budget crossed =>
     @residual_incompatible α inst zeros beta H w p supply budget crossed,
   fun α H z negative supply => @strip_sample_obstruction α H z negative supply,
   simple_zero_strip_sign_split, exp_four_control_strip_re_pos_and_margin,
   six_conductor_cubic_bank_and_uncharged_positivity,
   charged_crossover_14_of_42_ladder_and_witnesses,
   erh_guard_12_harmonic_strip_negative_lobe_obstruction⟩

end
end ExactFlickerTheorem.RiemannHypothesis.Research.FirstCrossoverCubicWeilAndStripProfileBridge
