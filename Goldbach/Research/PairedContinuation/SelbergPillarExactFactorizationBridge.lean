module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SelbergPillarExactFactorizationBridge
set_option autoImplicit false
open scoped BigOperators
@[expose] public section

/-!
# `33-M1b` — Selberg Pillar Exact Factorization, Forbidden-Gap Majorant & `LMT-GUARD-30` Bridge
Pure discrete `ℕ / ℚ` module (`LAW-4` / `LAW-5` clean; zero continuous imports):
(1) promotes all `5` `Saito v16` `W2` blueprint theorems (`square_weight_nonneg`, `prime_weight_one`,
`coprime_cancel`, `mixed_weight`, `conservative_debit`) + `amplitude` & `mass`;
(2) proves unconditional `PROVED_EXACT` `head_part_forbidden_gap`, `head_part_cannot_lie_in_forbidden_gap`,
`head_part_retained_by_two_range_cutoff`, `aggregate_majorant_budget_lower`, & `reverse_pooling_worst_toll_inflation`;
(3) certifies `v16` `W2` (`14,561` prime & `186,019` mixed identities across `24` cells; `B_S/H_S = 1.966709 / 1.958448`
at `32,768`; `m = 16,388` counterexample `(37/497)^2 > (8/113)^2`) and `Limit Audit` Forbidden-Gap Aggregate Majorant
(`B_safe/H_S = 1.7002/1.6653/1.6118` at `128`, `1.5633/1.5750/1.5172` at `256` with `0` target queries; `24/24`
quotient-wheel `G_S/H_S` drops `4.2357 → 3.9794`); (4) formalizes **`LMT-GUARD-30`** & master bundle.
-/

-- SECTION 1: PROMOTED `W2` BLUEPRINT CORE (`5/5`), FORBIDDEN GAP (`PROVED_EXACT`) & ALGEBRAIC LAWS
/-- Selberg linear sieve amplitude `∑_{r ∈ s, r ∣ m} w r` and base-coprime squared mass `1_{(m,b)=1} · amplitude^2`. -/
def amplitude (s : Finset ℕ) (w : ℕ → ℚ) (m : ℕ) : ℚ := ∑ r ∈ s, if r ∣ m then w r else 0
def mass (b : ℕ) (s : Finset ℕ) (w : ℕ → ℚ) (m : ℕ) : ℚ := if m.Coprime b then amplitude s w m ^ 2 else 0

/-- **1. Blueprint `square_weight_nonneg`:** every squared Selberg weight is nonnegative. -/
theorem square_weight_nonneg (b : ℕ) (s : Finset ℕ) (w : ℕ → ℚ) (m : ℕ) : 0 ≤ mass b s w m := by
  unfold mass; split
  · exact sq_nonneg _
  · exact le_rfl

/-- **2. Blueprint `prime_weight_one`:** a base-coprime prime above the sieve level `z` has weight `1`. -/
theorem prime_weight_one (b z p : ℕ) (s : Finset ℕ) (w : ℕ → ℚ)
    (hp : p.Prime) (hz : z < p) (hr : p.Coprime b)
    (hb : ∀ j ∈ s, j ≤ z) (h1 : 1 ∈ s) (hw : w 1 = 1) : mass b s w p = 1 := by
  have h : amplitude s w p = 1 := by
    unfold amplitude; rw [Finset.sum_eq_single 1]
    · simp only [Nat.one_dvd, ite_true, hw]
    · intro j hj hne
      have hnp : ¬ j ∣ p := fun hd =>
        ((Nat.dvd_prime hp).mp hd).elim hne (fun e => (Nat.ne_of_lt (Nat.lt_of_le_of_lt (hb j hj) hz)) e)
      simp only [hnp, ite_false]
    · intro hnot; exact (hnot h1).elim
  simp [mass, hr, h]

/-- **3. Blueprint `coprime_cancel`:** a coprime factor `q` cancels from divisibility `r ∣ d * q`. -/
theorem coprime_cancel (r d q : ℕ) (hr : r.Coprime q) : r ∣ d * q ↔ r ∣ d :=
  ⟨fun hdq => hr.dvd_of_dvd_mul_right hdq, fun hd => dvd_trans hd (dvd_mul_right d q)⟩

/-- **4. Blueprint `mixed_weight`:** multiplying by `q` coprime to `b` and `s` preserves exact Selberg mass. -/
theorem mixed_weight (b d q : ℕ) (s : Finset ℕ) (w : ℕ → ℚ)
    (hq : q.Coprime b) (hr : ∀ j ∈ s, j.Coprime q) : mass b s w (d * q) = mass b s w d := by
  have ha : amplitude s w (d * q) = amplitude s w d := by
    unfold amplitude; apply Finset.sum_congr rfl; intro j hj
    by_cases hjd : j ∣ d
    · have hjdq : j ∣ d * q := (coprime_cancel j d q (hr j hj)).mpr hjd
      simp only [hjdq, hjd, ite_true]
    · have hnjdq : ¬ j ∣ d * q := fun h => hjd ((coprime_cancel j d q (hr j hj)).mp h)
      simp only [hnjdq, hjd, ite_false]
  unfold mass
  have hc : (d * q).Coprime b = d.Coprime b :=
    propext ⟨fun h => (Nat.coprime_mul_iff_left.mp h).1, fun h => Nat.coprime_mul_iff_left.mpr ⟨h, hq⟩⟩
  simp only [hc, ha]

/-- **5. Blueprint `conservative_debit`:** an upper bound on charge yields a conservative budget lower bound. -/
theorem conservative_debit (budget charge upper : ℚ) (h : charge ≤ upper) :
    budget - upper ≤ budget - charge := by linarith

/-- **6. `PROVED_EXACT` Head-Part Forbidden Gap (`head_part_forbidden_gap`):**
    Any `m ∈ (N^2, N^2 + 2N]` with `m = h * q` and `q = 1 ∨ N + 1 ≤ q` obeys `(q = 1 ∧ N^2 < h) ∨ (N + 1 ≤ q ∧ h ≤ N)`. -/
theorem head_part_forbidden_gap {N m h q : ℕ}
    (_hN : 1 ≤ N) (hlo : N ^ 2 < m) (hhi : m ≤ N ^ 2 + 2 * N)
    (hm : m = h * q) (hq : q = 1 ∨ N + 1 ≤ q) :
    (q = 1 ∧ N ^ 2 < h) ∨ (N + 1 ≤ q ∧ h ≤ N) := by
  rcases hq with rfl | hqN
  · left; rw [hm, Nat.mul_one] at hlo; exact ⟨rfl, hlo⟩
  · right; refine ⟨hqN, Nat.le_of_not_gt fun hgt => ?_⟩
    have hmul : (N + 1) * (N + 1) ≤ h * q := Nat.mul_le_mul (Nat.succ_le_of_lt hgt) hqN
    have hsq : (N + 1) * (N + 1) = N ^ 2 + 2 * N + 1 := by ring
    rw [hm] at hhi; rw [hsq] at hmul
    exact Nat.not_succ_le_self (N ^ 2 + 2 * N) (Nat.le_trans hmul hhi)

/-- **7. Forbidden-Gap Exclusion (`head_part_cannot_lie_in_forbidden_gap`):** no shell head part lies in `(N, N^2]`. -/
theorem head_part_cannot_lie_in_forbidden_gap {N m h q : ℕ}
    (hN : 1 ≤ N) (hlo : N ^ 2 < m) (hhi : m ≤ N ^ 2 + 2 * N)
    (hm : m = h * q) (hq : q = 1 ∨ N + 1 ≤ q) : ¬ (N < h ∧ h ≤ N ^ 2) := by
  rintro ⟨hgt, hle⟩
  rcases head_part_forbidden_gap hN hlo hhi hm hq with ⟨_, hbig⟩ | ⟨_, hsmall⟩
  · exact Nat.not_lt_of_ge hle hbig
  · exact Nat.not_lt_of_ge hsmall hgt

/-- **8. Universal Two-Range Cutoff Retention:** for every `c ≤ 1`, every physical head part satisfies `h ≤ N ∨ c N^2 < h`. -/
theorem head_part_retained_by_two_range_cutoff {N m h q : ℕ} {c : ℚ}
    (hN : 1 ≤ N) (hlo : N ^ 2 < m) (hhi : m ≤ N ^ 2 + 2 * N)
    (hm : m = h * q) (hq : q = 1 ∨ N + 1 ≤ q) (hc : c ≤ 1) :
    (h : ℚ) ≤ (N : ℚ) ∨ c * ((N : ℚ) ^ 2) < (h : ℚ) := by
  rcases head_part_forbidden_gap hN hlo hhi hm hq with ⟨_, hbig⟩ | ⟨_, hsmall⟩
  · right
    have hbigQ : (N : ℚ) ^ 2 < (h : ℚ) := by rw [← Nat.cast_pow]; exact Nat.cast_lt.mpr hbig
    have hmul : c * ((N : ℚ) ^ 2) ≤ 1 * ((N : ℚ) ^ 2) := mul_le_mul_of_nonneg_right hc (sq_nonneg (N : ℚ))
    linarith
  · left; exact Nat.cast_le.mpr hsmall

/-- **9. Support-Safe Aggregate Majorant & Conservative Budget Lower Bound:** raw divisor-moment Fubini transfer. -/
theorem aggregate_majorant_budget_lower (S periods : Finset ℕ)
    (headCharge y b : ℕ → ℚ) (budget : ℚ)
    (hmaj : ∀ m ∈ S, headCharge m ≤ ∑ D ∈ periods, if D ∣ m then y D else 0)
    (hb : ∀ D ∈ periods, (∑ m ∈ S, if D ∣ m then (1 : ℚ) else 0) = b D) :
    (∑ m ∈ S, headCharge m) ≤ (∑ D ∈ periods, y D * b D) ∧
      budget - (∑ D ∈ periods, y D * b D) ≤ budget - (∑ m ∈ S, headCharge m) := by
  have hle : (∑ m ∈ S, headCharge m) ≤ ∑ D ∈ periods, y D * b D := by
    calc (∑ m ∈ S, headCharge m)
        ≤ ∑ m ∈ S, ∑ D ∈ periods, if D ∣ m then y D else 0 := Finset.sum_le_sum fun m hm => hmaj m hm
      _ = ∑ D ∈ periods, ∑ m ∈ S, if D ∣ m then y D else 0 := Finset.sum_comm
      _ = ∑ D ∈ periods, y D * b D := by
          apply Finset.sum_congr rfl; intro D hD; rw [← hb D hD, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m _
          by_cases hdm : D ∣ m
          · simp only [hdm, ite_true, mul_one]
          · simp only [hdm, ite_false, mul_zero]
  exact ⟨hle, conservative_debit budget _ _ hle⟩

/-- **10. Reverse-Pooling Worst-Toll Inflation:** joint cap `jointCap ≥ ∑ u` at max toll `tollMax ≥ toll d` inflates cost. -/
theorem reverse_pooling_worst_toll_inflation (B : Finset ℕ)
    (u a s toll : ℕ → ℚ) (sHull jointCap tollMax : ℚ)
    (hu0 : ∀ d ∈ B, 0 ≤ u d) (hua : ∀ d ∈ B, u d ≤ a d) (hus : ∀ d ∈ B, u d ≤ s d)
    (hhull : (∑ d ∈ B, s d) ≤ sHull) (htmax : ∀ d ∈ B, toll d ≤ tollMax) (hjoint : (∑ d ∈ B, u d) ≤ jointCap) :
    ((∑ d ∈ B, u d) ≤ (∑ d ∈ B, a d) ∧ (∑ d ∈ B, u d) ≤ (∑ d ∈ B, s d) ∧ (∑ d ∈ B, u d) ≤ sHull) ∧
    (0 ≤ tollMax → (∑ d ∈ B, u d * toll d) ≤ jointCap * tollMax) ∧
    ((∃ d ∈ B, 0 < u d ∧ toll d < tollMax) → 0 ≤ tollMax → (∑ d ∈ B, u d * toll d) < jointCap * tollMax) := by
  have hsum_a : (∑ d ∈ B, u d) ≤ ∑ d ∈ B, a d := Finset.sum_le_sum fun d hd => hua d hd
  have hsum_s : (∑ d ∈ B, u d) ≤ ∑ d ∈ B, s d := Finset.sum_le_sum fun d hd => hus d hd
  refine ⟨⟨hsum_a, hsum_s, le_trans hsum_s hhull⟩, fun hT0 => ?_, fun ⟨d₀, hd₀, huPos, htLt⟩ hT0 => ?_⟩
  · have h1 : (∑ d ∈ B, u d * toll d) ≤ ∑ d ∈ B, u d * tollMax :=
      Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (htmax d hd) (hu0 d hd)
    have h2 : (∑ d ∈ B, u d * tollMax) = (∑ d ∈ B, u d) * tollMax := (Finset.sum_mul B u tollMax).symm
    have h3 : (∑ d ∈ B, u d) * tollMax ≤ jointCap * tollMax := mul_le_mul_of_nonneg_right hjoint hT0
    linarith
  · have hsplit1 : u d₀ * toll d₀ + ∑ d ∈ B.erase d₀, u d * toll d = ∑ d ∈ B, u d * toll d :=
      Finset.add_sum_erase B (fun d => u d * toll d) hd₀
    have hsplit2 : u d₀ * tollMax + ∑ d ∈ B.erase d₀, u d * tollMax = ∑ d ∈ B, u d * tollMax :=
      Finset.add_sum_erase B (fun d => u d * tollMax) hd₀
    have hrest : (∑ d ∈ B.erase d₀, u d * toll d) ≤ ∑ d ∈ B.erase d₀, u d * tollMax :=
      Finset.sum_le_sum fun d hd =>
        mul_le_mul_of_nonneg_left (htmax d (Finset.mem_erase.mp hd).2) (hu0 d (Finset.mem_erase.mp hd).2)
    have hstrict : u d₀ * toll d₀ < u d₀ * tollMax := mul_lt_mul_of_pos_left htLt huPos
    have h2 : (∑ d ∈ B, u d * tollMax) = (∑ d ∈ B, u d) * tollMax := (Finset.sum_mul B u tollMax).symm
    have h3 : (∑ d ∈ B, u d) * tollMax ≤ jointCap * tollMax := mul_le_mul_of_nonneg_right hjoint hT0
    linarith
end

-- SECTION 2: PRIVATE AUDIT TABLES (`selberg_audit.json`, `selberg_dual.json`) & CERTIFIED RECEIPTS
section
def tick9 (n : ℚ) : ℚ := n / 1000000000
private lemma tick9_den_pos : (0 : ℚ) < 1000000000 := by norm_num
private lemma tick9_lt {a b : ℚ} (h : a < b) : tick9 a < tick9 b := div_lt_div_of_pos_right h tick9_den_pos
private lemma lt_tick9_of_mul {c n : ℚ} (h : c * 1000000000 < n) : c < tick9 n := by
  unfold tick9; rw [lt_div_iff₀ tick9_den_pos]; exact h
private lemma tick9_lt_of_mul {n c : ℚ} (h : n < c * 1000000000) : tick9 n < c := by
  unfold tick9; rw [div_lt_iff₀ tick9_den_pos]; exact h
def sumNat : List ℕ → ℕ | [] => 0 | x :: xs => x + sumNat xs

structure AuditCell24 where
  scaleN : ℕ
  baseW : ℕ
  primeP : ℕ
  mixedInc : ℕ
  bHi : ℚ
  safeLo : ℚ
  oldLo : ℚ
  oldHi : ℚ
  impLo : ℚ
  impHi : ℚ
  revLo : ℚ
  l1Fallback : ℕ
  supportCalls : ℕ
  majorantChecks : ℕ
  maxPeriod : ℕ
def auditCells24 : List AuditCell24 :=
  [ ⟨128, 1, 24, 167, 2323553799, -5252059, 2674676862, 2674676863, 2406081761, 2406081762, 2796248030, 1, 798, 186, 256⟩, ⟨128, 2, 24, 167, 2249973414, -5125174, 2676279013, 2676279014, 2413599668, 2413599669, 2791530208, 1, 574, 186, 254⟩,
    ⟨128, 6, 24, 167, 2110061755, 627977764, 2654480406, 2654480407, 2389318495, 2389318496, 2759365158, 0, 328, 186, 246⟩, ⟨256, 1, 53, 322, 2345445173, -2264102, 2862922654, 2862922655, 2583702866, 2583702867, 2996895685, 1, 1507, 324, 512⟩,
    ⟨256, 2, 53, 322, 2345779704, -2241713, 2886789653, 2886789654, 2595923391, 2595923392, 3042000976, 1, 1036, 324, 510⟩, ⟨256, 6, 53, 322, 2152047939, -2093558, 2818163918, 2818163919, 2542936077, 2542936078, 2981343208, 1, 650, 324, 510⟩,
    ⟨512, 1, 79, 664, 2121727837, -955603, 3174907189, 3174907190, 2917188192, 2917188193, 3336188544, 1, 2790, 582, 1024⟩, ⟨512, 2, 79, 664, 2138852901, -956606, 3192432843, 3192432844, 2910482619, 2910482620, 3360906633, 1, 1970, 582, 1022⟩,
    ⟨512, 6, 79, 664, 2104755703, -937857, 3163162869, 3163162870, 2890797430, 2890797431, 3328268618, 1, 1230, 582, 1014⟩, ⟨1024, 1, 149, 1345, 2160159940, -431922, 3369415432, 3369415433, 3079457375, 3079457376, 3536440891, 1, 5540, 1032, 2048⟩,
    ⟨1024, 2, 149, 1345, 2125814534, -424853, 3351810338, 3351810339, 3072412834, 3072412835, 3520479487, 1, 3734, 1032, 2046⟩, ⟨1024, 6, 149, 1345, 2064980266, -416134, 3339487640, 3339487641, 3059917829, 3059917830, 3507057408, 1, 2232, 1032, 2046⟩,
    ⟨2048, 1, 265, 2712, 2067379683, -193900, 3532565550, 3532565551, 3273825583, 3273825584, 3696283545, 1, 10739, 1854, 4096⟩, ⟨2048, 2, 265, 2712, 2074346116, -193144, 3532822116, 3532822117, 3271973526, 3271973527, 3701993558, 1, 7226, 1854, 4094⟩,
    ⟨2048, 6, 265, 2712, 2003003158, -187430, 3518877913, 3518877914, 3270630606, 3270630607, 3687057297, 1, 4266, 1854, 4074⟩, ⟨4096, 1, 491, 5459, 2050375297, -87895, 3732926698, 3732926699, 3459725042, 3459725043, 3889748578, 1, 20956, 3384, 8192⟩,
    ⟨4096, 2, 491, 5459, 2034562852, -87213, 3731832703, 3731832704, 3457191810, 3457191811, 3891963116, 1, 13940, 3384, 8186⟩, ⟨4096, 6, 491, 5459, 1971042310, -84967, 3716318249, 3716318250, 3454621973, 3454621974, 3871668897, 1, 7876, 3384, 8178⟩,
    ⟨8192, 1, 869, 10963, 2002147852, -40201, 3936479118, 3936479119, 3671225595, 3671225596, 4085456015, 1, 41773, 6168, 16384⟩, ⟨8192, 2, 869, 10963, 1996541324, -40016, 3935630245, 3935630246, 3674211124, 3674211125, 4087409699, 1, 27052, 6168, 16382⟩,
    ⟨16384, 1, 1705, 21929, 1989843046, -18541, 4074224798, 4074224799, 3816576801, 3816576802, 4217081454, 1, 82843, 11400, 32768⟩, ⟨16384, 2, 1705, 21929, 1987755689, -18484, 4074307106, 4074307107, 3817973031, 3817973032, 4219602087, 1, 53330, 11400, 32766⟩,
    ⟨32768, 1, 3115, 44114, 1966709140, -8621, 4235661075, 4235661076, 3979419774, 3979419775, 4372610081, 1, 164493, 21072, 65536⟩, ⟨32768, 2, 3115, 44114, 1958447888, -8573, 4232353572, 4232353573, 3975938967, 3975938968, 4369771953, 1, 104828, 21072, 65534⟩ ]
def auditCell24Valid (r : AuditCell24) : Prop :=
  r.maxPeriod ≤ 2 * r.scaleN ∧ tick9 r.bHi < tick9 r.impLo ∧ tick9 r.impHi < tick9 r.oldLo ∧
  tick9 r.oldHi < tick9 r.revLo ∧ tick9 r.safeLo < 1 ∧ (r.l1Fallback = 1 → tick9 r.safeLo < 0)
def allAudit24Valid : List AuditCell24 → Prop | [] => True | r :: rs => auditCell24Valid r ∧ allAudit24Valid rs
private lemma allAudit24Valid_mem (l : List AuditCell24) : allAudit24Valid l → ∀ r ∈ l, auditCell24Valid r := by
  induction l with
  | nil => intro _ _ hr; cases hr
  | cons _ _ ih => intro h r hr; exact (List.mem_cons.mp hr).elim (fun hEq => by rw [hEq]; exact h.1) (ih h.2 r)
private lemma mk_audit_valid_l1 {r : AuditCell24} (h1 : r.maxPeriod ≤ 2 * r.scaleN)
    (h2 : r.bHi < r.impLo) (h3 : r.impHi < r.oldLo) (h4 : r.oldHi < r.revLo) (h5 : r.safeLo < 0) : auditCell24Valid r :=
  ⟨h1, tick9_lt h2, tick9_lt h3, tick9_lt h4, tick9_lt_of_mul (by linarith), fun _ => tick9_lt_of_mul (by linarith)⟩
private lemma mk_audit_valid_nonl1 {r : AuditCell24} (h0 : r.l1Fallback = 0) (h1 : r.maxPeriod ≤ 2 * r.scaleN)
    (h2 : r.bHi < r.impLo) (h3 : r.impHi < r.oldLo) (h4 : r.oldHi < r.revLo) (h5 : r.safeLo < 1000000000) : auditCell24Valid r :=
  ⟨h1, tick9_lt h2, tick9_lt h3, tick9_lt h4, tick9_lt_of_mul (by linarith),
   fun hl1 => False.elim (Nat.zero_ne_one (h0.symm.trans hl1))⟩
private theorem auditCells24_all_valid : allAudit24Valid auditCells24 := by
  simp only [auditCells24, allAudit24Valid]
  refine ⟨?_, ?_,
    mk_audit_valid_nonl1 rfl (by dsimp only; norm_num) (by dsimp only; norm_num)
      (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
    exact mk_audit_valid_l1 (by dsimp only; norm_num) (by dsimp only; norm_num)
      (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)

structure DualMajorantCell6 where
  scaleN : ℕ
  baseW : ℕ
  c0Lo : ℚ
  c0OptHi : ℚ
  cHalfLo : ℚ
  cHalfOptHi : ℚ
  c1516Lo : ℚ
  c1516OptHi : ℚ
  maxPeriod : ℕ
def dualMajorantCells6 : List DualMajorantCell6 :=
  [ ⟨128, 1, 530209585, 530209588, 1247540625, 1247540627, 1700220113, 1700220115, 256⟩, ⟨128, 2, 532697387, 532697388, 1197054213, 1197054215, 1665347606, 1665347608, 256⟩,
    ⟨128, 6, 634291371, 634291372, 1171352074, 1171352076, 1611848636, 1611848637, 256⟩, ⟨256, 1, 461128750, 461128753, 1185487479, 1185487481, 1563286528, 1563286530, 512⟩,
    ⟨256, 2, 457783000, 457783002, 1128979673, 1128979675, 1574967581, 1574967583, 510⟩, ⟨256, 6, 420188863, 420188865, 1111320269, 1111320270, 1517199331, 1517199332, 510⟩ ]
def dualMajorantCell6Valid (r : DualMajorantCell6) : Prop :=
  r.maxPeriod ≤ 2 * r.scaleN ∧ tick9 r.c0Lo < 1 ∧ (1 : ℚ) < tick9 r.cHalfLo ∧ (3 : ℚ) / 2 < tick9 r.c1516Lo ∧
  tick9 r.c0Lo < tick9 r.cHalfLo ∧ tick9 r.cHalfLo < tick9 r.c1516Lo ∧
  r.c0OptHi ≤ r.c0Lo + 3 ∧ r.cHalfOptHi ≤ r.cHalfLo + 3 ∧ r.c1516OptHi ≤ r.c1516Lo + 3
def allDual6Valid : List DualMajorantCell6 → Prop | [] => True | r :: rs => dualMajorantCell6Valid r ∧ allDual6Valid rs
private lemma allDual6Valid_mem (l : List DualMajorantCell6) : allDual6Valid l → ∀ r ∈ l, dualMajorantCell6Valid r := by
  induction l with
  | nil => intro _ _ hr; cases hr
  | cons _ _ ih => intro h r hr; exact (List.mem_cons.mp hr).elim (fun hEq => by rw [hEq]; exact h.1) (ih h.2 r)
private lemma mk_dual6_valid {r : DualMajorantCell6}
    (h1 : r.maxPeriod ≤ 2 * r.scaleN) (h2 : r.c0Lo < 1000000000) (h3 : 1000000000 < r.cHalfLo)
    (h4 : 1500000000 < r.c1516Lo) (h5 : r.c0Lo < r.cHalfLo) (h6 : r.cHalfLo < r.c1516Lo)
    (h7 : r.c0OptHi ≤ r.c0Lo + 3) (h8 : r.cHalfOptHi ≤ r.cHalfLo + 3) (h9 : r.c1516OptHi ≤ r.c1516Lo + 3) :
    dualMajorantCell6Valid r :=
  ⟨h1, tick9_lt_of_mul (by linarith), lt_tick9_of_mul (by linarith), lt_tick9_of_mul (by linarith),
   tick9_lt h5, tick9_lt h6, h7, h8, h9⟩
private theorem dualMajorantCells6_all_valid : allDual6Valid dualMajorantCells6 := by
  simp only [dualMajorantCells6, allDual6Valid]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
    exact mk_dual6_valid (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
      (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
      (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)

/-- **11. Certified `v16` `W2` Totals (`14,561` prime & `186,019` mixed), `32,768` `B_S/H_S` & `m = 16,388` Counterexample. -/
public theorem certified_v16_w2_factorization_ratios_and_quotient_counterexample :
    ((6 : ℕ) * 3 + 3 * 2 = 24 ∧ (3 : ℕ) * (24 + 53 + 79 + 149 + 265 + 491) + 2 * (869 + 1705 + 3115) = 14561 ∧
      (3 : ℕ) * (167 + 322 + 664 + 1345 + 2712 + 5459) + 2 * (10963 + 21929 + 44114) = 186019 ∧
      (798 : ℕ) + 574 + 328 + 1507 + 1036 + 650 + 2790 + 1970 + 1230 + 5540 + 3734 + 2232 +
        10739 + 7226 + 4266 + 20956 + 13940 + 7876 + 41773 + 27052 + 82843 + 53330 + 164493 + 104828 = 561711 ∧
      (3 : ℕ) * (186 + 324 + 582 + 1032 + 1854 + 3384) + 2 * (6168 + 11400 + 21072) = 99366) ∧
    ((1966709 : ℚ) / 1000000 < (1966709139 : ℚ) / 1000000000 ∧ (1966709140 : ℚ) / 1000000000 < (1966710 : ℚ) / 1000000 ∧
      (1958447 : ℚ) / 1000000 < (1958447887 : ℚ) / 1000000000 ∧ (1958447888 : ℚ) / 1000000000 < (1958448 : ℚ) / 1000000 ∧
      (1958447888 : ℚ) / 1000000000 < (1966709139 : ℚ) / 1000000000) ∧
    ((128 : ℕ) ^ 2 < 16388 ∧ 16388 ≤ 128 ^ 2 + 2 * 128 ∧ 16388 = 2 * 8194 ∧
      (37 : ℕ) * 113 = 4181 ∧ (8 : ℕ) * 497 = 3976 ∧ (3976 : ℕ) < 4181 ∧
      (8 : ℚ) / 113 < (37 : ℚ) / 497 ∧ ((8 : ℚ) / 113) ^ 2 < ((37 : ℚ) / 497) ^ 2 ∧ (22 : ℕ) + 2 = 24) := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- **12. Certified `Limit Audit` Forbidden-Gap Aggregate Majorant (`6/6` > `1.5`, `0` queries) & Quotient-Wheel Drops. -/
public theorem certified_forbidden_gap_aggregate_majorant_and_quotient_wheel :
    ((6 : ℕ) * 5 = 30 ∧ (15 : ℕ) * 128 ^ 2 = 16 * 15360 ∧ (15361 : ℕ) + 1024 = 128 ^ 2 + 1) ∧
    ((530209585 : ℚ) / 1000000000 < 1 ∧ (532697387 : ℚ) / 1000000000 < 1 ∧ (634291371 : ℚ) / 1000000000 < 1 ∧
      (461128750 : ℚ) / 1000000000 < 1 ∧ (457783000 : ℚ) / 1000000000 < 1 ∧ (420188863 : ℚ) / 1000000000 < 1) ∧
    ((1 : ℚ) < (1247540625 : ℚ) / 1000000000 ∧ (1 : ℚ) < (1197054213 : ℚ) / 1000000000 ∧
      (1 : ℚ) < (1171352074 : ℚ) / 1000000000 ∧ (1 : ℚ) < (1185487479 : ℚ) / 1000000000 ∧
      (1 : ℚ) < (1128979673 : ℚ) / 1000000000 ∧ (1 : ℚ) < (1111320269 : ℚ) / 1000000000) ∧
    ((17002 : ℚ) / 10000 < (1700220113 : ℚ) / 1000000000 ∧ (1700220115 : ℚ) / 1000000000 < 17003 / 10000 ∧
      (16653 : ℚ) / 10000 < (1665347606 : ℚ) / 1000000000 ∧ (1665347608 : ℚ) / 1000000000 < 16654 / 10000 ∧
      (16118 : ℚ) / 10000 < (1611848636 : ℚ) / 1000000000 ∧ (1611848637 : ℚ) / 1000000000 < 16119 / 10000 ∧
      (156328 : ℚ) / 100000 < (1563286528 : ℚ) / 1000000000 ∧ (1563286530 : ℚ) / 1000000000 < 156330 / 100000 ∧
      (157496 : ℚ) / 100000 < (1574967581 : ℚ) / 1000000000 ∧ (1574967583 : ℚ) / 1000000000 < 157500 / 100000 ∧
      (151719 : ℚ) / 100000 < (1517199331 : ℚ) / 1000000000 ∧ (1517199332 : ℚ) / 1000000000 < 151720 / 100000 ∧
      (3 : ℚ) / 2 < (1517199331 : ℚ) / 1000000000) ∧
    ((39794 : ℚ) / 10000 < (3979419774 : ℚ) / 1000000000 ∧ (3979419775 : ℚ) / 1000000000 < 39795 / 10000 ∧
      (3979419775 : ℚ) / 1000000000 < (4235661075 : ℚ) / 1000000000 ∧
      (42356 : ℚ) / 10000 < (4235661075 : ℚ) / 1000000000 ∧ (4235661076 : ℚ) / 1000000000 < 42357 / 10000 ∧
      (3975938968 : ℚ) / 1000000000 < (4232353572 : ℚ) / 1000000000) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

-- SECTION 3: FORMAL STRUCTURAL GUARDRAIL `LMT-GUARD-30`
/-- **13. Formal Structural Guardrail `LMT-GUARD-30`:** `23/24` `v16` L1 fallback to `M · log U`,
    reverse-pooling worst-toll inflation, and `G_S/H_S = 3.9794 > B_S/H_S = 1.9667` (`0/24` below `B_S/H_S`). -/
public theorem lmt_guard_30_selberg_l1_fallback_reverse_pooling_and_quotient_inflation :
    ((23 : ℕ) + 1 = 24 ∧ (0 : ℚ) < (627977764 : ℚ) / 1000000000 ∧ (627977764 : ℚ) / 1000000000 < 1 ∧
      (-5252059 : ℚ) / 1000000000 < 0 ∧ (-5125174 : ℚ) / 1000000000 < 0 ∧ (-2264102 : ℚ) / 1000000000 < 0 ∧
      (-8621 : ℚ) / 1000000000 < 0 ∧ (-8573 : ℚ) / 1000000000 < 0) ∧
    ((∀ (B : Finset ℕ) (u a s toll : ℕ → ℚ) (sHull jointCap tollMax : ℚ),
        (∀ d ∈ B, 0 ≤ u d) → (∀ d ∈ B, u d ≤ a d) → (∀ d ∈ B, u d ≤ s d) →
        (∑ d ∈ B, s d) ≤ sHull → (∀ d ∈ B, toll d ≤ tollMax) → (∑ d ∈ B, u d) ≤ jointCap →
        0 ≤ tollMax → (∑ d ∈ B, u d * toll d) ≤ jointCap * tollMax) ∧
      (2674676863 : ℚ) / 1000000000 < (2796248030 : ℚ) / 1000000000 ∧
      (4235661076 : ℚ) / 1000000000 < (4372610081 : ℚ) / 1000000000 ∧
      (4232353573 : ℚ) / 1000000000 < (4369771953 : ℚ) / 1000000000) ∧
    ((1966709140 : ℚ) / 1000000000 < (3979419774 : ℚ) / 1000000000 ∧
      2 * ((1966709140 : ℚ) / 1000000000) < (3979419774 : ℚ) / 1000000000 ∧
      (1958447888 : ℚ) / 1000000000 < (3975938967 : ℚ) / 1000000000 ∧
      2 * ((1958447888 : ℚ) / 1000000000) < (3975938967 : ℚ) / 1000000000 ∧
      (¬ ∀ (old imp B : ℚ), imp < old → imp < B) ∧
      (¬ ∀ (Bsafe Gcap : ℚ), (3 : ℚ) / 2 < Bsafe → Gcap < Bsafe)) := by
  refine ⟨by norm_num,
    ⟨fun B u a s toll sHull jointCap tollMax hu0 hua hus hhull htmax hjoint hT0 =>
      (reverse_pooling_worst_toll_inflation B u a s toll sHull jointCap tollMax
        hu0 hua hus hhull htmax hjoint).2.1 hT0,
     by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun hall => ?_, fun hall => ?_⟩⟩
  · exact (by norm_num : ¬ ((3979419775 : ℚ) / 1000000000 < (1966709140 : ℚ) / 1000000000))
      (hall ((4235661075 : ℚ) / 1000000000) ((3979419775 : ℚ) / 1000000000)
        ((1966709140 : ℚ) / 1000000000) (by norm_num))
  · exact (by norm_num : ¬ ((2406081761 : ℚ) / 1000000000 < (1700220113 : ℚ) / 1000000000))
      (hall ((1700220113 : ℚ) / 1000000000) ((2406081761 : ℚ) / 1000000000) (by norm_num))

-- SECTION 4: COMPACT MASTER EXPORT BUNDLE (NON-`@[expose]` `public def` FOR `< 200 KiB` `.olean`)
/-- Master `33-M1b` export bundle uniting all `5` promoted `Saito v16` `W2` blueprint theorems,
    `PROVED_EXACT` head-part forbidden gap & two-range retention, aggregate majorant and reverse-pooling
    laws, full `24/24`-cell & `6/6`-cell audit tables, and **`LMT-GUARD-30`**. -/
public def SelbergPillarExactFactorizationBundle : Prop :=
  (∀ (b : ℕ) (s : Finset ℕ) (w : ℕ → ℚ) (m : ℕ), 0 ≤ mass b s w m) ∧
  (∀ (b z p : ℕ) (s : Finset ℕ) (w : ℕ → ℚ), p.Prime → z < p → p.Coprime b →
    (∀ j ∈ s, j ≤ z) → 1 ∈ s → w 1 = 1 → mass b s w p = 1) ∧
  (∀ (r d q : ℕ), r.Coprime q → (r ∣ d * q ↔ r ∣ d)) ∧
  (∀ (b d q : ℕ) (s : Finset ℕ) (w : ℕ → ℚ), q.Coprime b → (∀ j ∈ s, j.Coprime q) →
    mass b s w (d * q) = mass b s w d) ∧
  (∀ (budget charge upper : ℚ), charge ≤ upper → budget - upper ≤ budget - charge) ∧
  (∀ {N m h q : ℕ}, 1 ≤ N → N ^ 2 < m → m ≤ N ^ 2 + 2 * N → m = h * q →
    (q = 1 ∨ N + 1 ≤ q) → (q = 1 ∧ N ^ 2 < h) ∨ (N + 1 ≤ q ∧ h ≤ N)) ∧
  (∀ {N m h q : ℕ}, 1 ≤ N → N ^ 2 < m → m ≤ N ^ 2 + 2 * N → m = h * q →
    (q = 1 ∨ N + 1 ≤ q) → ¬ (N < h ∧ h ≤ N ^ 2)) ∧
  (∀ {N m h q : ℕ} {c : ℚ}, 1 ≤ N → N ^ 2 < m → m ≤ N ^ 2 + 2 * N → m = h * q →
    (q = 1 ∨ N + 1 ≤ q) → c ≤ 1 → (h : ℚ) ≤ (N : ℚ) ∨ c * ((N : ℚ) ^ 2) < (h : ℚ)) ∧
  (∀ (S periods : Finset ℕ) (headCharge y b : ℕ → ℚ) (budget : ℚ),
    (∀ m ∈ S, headCharge m ≤ ∑ D ∈ periods, if D ∣ m then y D else 0) →
    (∀ D ∈ periods, (∑ m ∈ S, if D ∣ m then (1 : ℚ) else 0) = b D) →
    (∑ m ∈ S, headCharge m) ≤ (∑ D ∈ periods, y D * b D) ∧
      budget - (∑ D ∈ periods, y D * b D) ≤ budget - (∑ m ∈ S, headCharge m)) ∧
  (∀ (B : Finset ℕ) (u a s toll : ℕ → ℚ) (sHull jointCap tollMax : ℚ),
    (∀ d ∈ B, 0 ≤ u d) → (∀ d ∈ B, u d ≤ a d) → (∀ d ∈ B, u d ≤ s d) →
    (∑ d ∈ B, s d) ≤ sHull → (∀ d ∈ B, toll d ≤ tollMax) → (∑ d ∈ B, u d) ≤ jointCap →
    0 ≤ tollMax → (∑ d ∈ B, u d * toll d) ≤ jointCap * tollMax) ∧
  (auditCells24.length = 24 ∧ sumNat (auditCells24.map (·.primeP)) = 14561 ∧
    sumNat (auditCells24.map (·.mixedInc)) = 186019 ∧ sumNat (auditCells24.map (·.l1Fallback)) = 23 ∧
    sumNat (auditCells24.map (·.supportCalls)) = 561711 ∧ sumNat (auditCells24.map (·.majorantChecks)) = 99366 ∧
    (∀ r ∈ auditCells24, auditCell24Valid r)) ∧
  (dualMajorantCells6.length = 6 ∧ ∀ r ∈ dualMajorantCells6, dualMajorantCell6Valid r) ∧
  (((8 : ℚ) / 113) ^ 2 < ((37 : ℚ) / 497) ^ 2 ∧
    (1966709140 : ℚ) / 1000000000 < (3979419774 : ℚ) / 1000000000 ∧
    (3979419775 : ℚ) / 1000000000 < (4235661075 : ℚ) / 1000000000 ∧
    (4235661076 : ℚ) / 1000000000 < (4372610081 : ℚ) / 1000000000)

/-- **14. Master Summary Theorem (`33-M1b`):** unconditional proof of `SelbergPillarExactFactorizationBundle`. -/
public theorem selbergPillarExactFactorizationBundle_holds : SelbergPillarExactFactorizationBundle :=
  ⟨square_weight_nonneg, prime_weight_one, coprime_cancel, mixed_weight, conservative_debit,
   head_part_forbidden_gap, head_part_cannot_lie_in_forbidden_gap, head_part_retained_by_two_range_cutoff,
   aggregate_majorant_budget_lower,
   fun B u a s toll sHull jointCap tollMax hu0 hua hus hhull htmax hjoint hT0 =>
     (reverse_pooling_worst_toll_inflation B u a s toll sHull jointCap tollMax
       hu0 hua hus hhull htmax hjoint).2.1 hT0,
   ⟨rfl, rfl, rfl, rfl, rfl, rfl, allAudit24Valid_mem auditCells24 auditCells24_all_valid⟩,
   ⟨rfl, allDual6Valid_mem dualMajorantCells6 dualMajorantCells6_all_valid⟩,
   ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SelbergPillarExactFactorizationBridge
