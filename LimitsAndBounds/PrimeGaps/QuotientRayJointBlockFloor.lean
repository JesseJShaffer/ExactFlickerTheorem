module

public import LimitsAndBounds.PrimeGaps.MaxPrimeGapGenerator
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Factorization.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuotientRayJointBlockFloor

@[expose] public section

/-!
# Synchronized Quotient-Ray Joint-Block Floor, Masked-`U_6` Tile Exactness,
# Aggregate Tile-Debit Pigeonhole, and Zero-`gcd` Bezout-Pocklington Soundness

Promotes the universal core theorems of Saito v22.5 and Run 39C into the canonical
Stage 6 `LimitsAndBounds.PrimeGaps` spine under pure discrete `ℕ`/`ℤ` arithmetic.
-/

/-! ## Section 1: Synchronized Quotient-Ray Joint-Block Onset & Merit Budget -/

/-- Exact wave-carry coordinate translation identity for anchor `W > 0`. -/
theorem translate_wave_coord (W t r s : ℕ) (hW : 0 < W) :
    W * (t + (r + s) / W) + (r + s) % W = W * t + r + s := by
  have _ := hW
  calc W * (t + (r + s) / W) + (r + s) % W = W * t + (W * ((r + s) / W) + (r + s) % W) := by ring
    _ = W * t + (r + s) := by rw [Nat.div_add_mod]
    _ = W * t + r + s := by ring

/-- Proper-composite indicator via complete square-cutoff divisor check (`2 ≤ q`, `q^2 ≤ n`, `q ∣ n`). -/
def properBit (n : ℕ) : Bool :=
  (List.range n).any (fun q => Nat.ble 2 q && Nat.ble (q * q) n && (n % q == 0))

/-- Discrete primality predicate induced by the square-cutoff proper-composite bit. -/
def primeAt (n : ℕ) : Prop := 2 ≤ n ∧ properBit n = false

/-- Equivalence between `primeAt n` and `Nat.Prime n`. -/
theorem primeAt_iff_prime (n : ℕ) : primeAt n ↔ Nat.Prime n := by
  constructor
  · rintro ⟨hn2, hbit⟩
    by_contra hnp
    set q := n.minFac
    have hq_pr : Nat.Prime q := Nat.minFac_prime (by linarith)
    have hq_sq : q * q ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by linarith) hnp
    have hq_lt : q < n := by linarith [Nat.mul_le_mul_right q hq_pr.two_le, hq_pr.two_le]
    have htrue : properBit n = true := by
      unfold properBit; rw [List.any_eq_true]
      refine ⟨q, List.mem_range.mpr hq_lt, ?_⟩
      rw [Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨Nat.ble_eq.mpr hq_pr.two_le, Nat.ble_eq.mpr hq_sq⟩,
        beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))⟩
    rw [htrue] at hbit; exact Bool.noConfusion hbit
  · intro hp; refine ⟨hp.two_le, ?_⟩
    cases hbit : properBit n with
    | false => rfl
    | true =>
      exfalso; unfold properBit at hbit; rw [List.any_eq_true] at hbit
      obtain ⟨q, hq_mem, hq_cond⟩ := hbit
      rw [Bool.and_eq_true, Bool.and_eq_true] at hq_cond
      have hq_lt : q < n := List.mem_range.mp hq_mem
      have hq_two : 2 ≤ q := Nat.ble_eq.mp hq_cond.1.1
      have hq_dvd : q ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hq_cond.2)
      rcases hp.eq_one_or_self_of_dvd q hq_dvd with h1 | hn <;> linarith

/-- Consecutive prime gap `[x, x + g]` with prime endpoints and composite open interior. -/
def primeGap (x g : ℕ) : Prop :=
  primeAt x ∧ primeAt (x + g) ∧ ∀ n, x < n → n < x + g → ¬ primeAt n

/-- Censored first-hit wave index in `[0, M)` for a Boolean wave stream (`M` if censored). -/
def firstCut : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n + 1, bit => if bit 0 = true then 0 else firstCut n (fun j => bit (j + 1)) + 1

/-- Any witnessed hit at wave `t` bounds `firstCut m bit` above by `t`. -/
theorem firstCut_le (m : ℕ) (bit : ℕ → Bool) (t : ℕ) (h : bit t = true) :
    firstCut m bit ≤ t := by
  induction m generalizing bit t with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    cases t with
    | zero => simp [firstCut, h]
    | succ t =>
      cases hb : bit 0 with
      | true => simp [firstCut, hb]
      | false =>
        simp only [firstCut, hb, Bool.false_eq_true, ↓reduceIte]
        exact Nat.succ_le_succ (ih (fun j => bit (j + 1)) t h)

/-- Finite-bank horizon ceiling: `firstCut m bit` never exceeds the bank depth `m`. -/
theorem firstCut_le_horizon (m : ℕ) (bit : ℕ → Bool) : firstCut m bit ≤ m := by
  induction m generalizing bit with
  | zero => exact le_rfl
  | succ m ih =>
    cases hb : bit 0 <;> simp only [firstCut, hb, Bool.false_eq_true, ↓reduceIte]
    · exact Nat.succ_le_succ (ih (fun j => bit (j + 1)))
    · exact Nat.zero_le _

/-- Uncensored witness soundness: whenever `firstCut m bit < m`, the stream hits at `firstCut m bit`. -/
theorem firstCut_spec_of_lt (m : ℕ) (bit : ℕ → Bool) (h : firstCut m bit < m) :
    bit (firstCut m bit) = true := by
  induction m generalizing bit with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ m ih =>
    cases hb : bit 0 <;> simp only [firstCut, hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact ih (fun j => bit (j + 1)) (Nat.lt_of_succ_lt_succ h)

/-- Synchronized `k`-slot proper-composite block indicator at base `base` with offsets `off`. -/
def blockBit (base : ℕ) (off : ℕ → ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => blockBit base off n && properBit (base + off n)

/-- If all `k` offsets are proper composites above `a`, `blockBit a f k = true`. -/
theorem block_hit (a : ℕ) (f : ℕ → ℕ) (k : ℕ)
    (h : ∀ i, i < k → properBit (a + f i) = true) : blockBit a f k = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h' : ∀ i, i < k → properBit (a + f i) = true :=
      fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k))
    simp [blockBit, ih h', h k (Nat.lt_succ_self k)]

/-- Consecutive `W`-unit residue block geometry starting at shift `s` above phase `r`. -/
structure UnitBlock (W r s k : ℕ) (off : ℕ → ℕ) : Prop where
  head : off 0 = 0
  unit : ∀ i, i < k → Nat.gcd (r + s + off i) W = 1
  increasing : ∀ i, i + 1 < k → off i < off (i + 1)
  consecutive : ∀ i, i + 1 < k → ∀ v, off i < v → v < off (i + 1) → Nat.gcd (r + s + v) W ≠ 1

/-- Censored first synchronized wave onset `c_k^M(a)` along quotient ray `W * t + a`. -/
def onset (W a k M : ℕ) (off : ℕ → ℕ) : ℕ :=
  firstCut M (fun t => blockBit (W * t + a) off k)

/-- Every censored joint-block onset is bounded above by the finite bank depth `M`. -/
theorem onset_le_horizon (W a k M : ℕ) (off : ℕ → ℕ) : onset W a k M off ≤ M :=
  firstCut_le_horizon M (fun t => blockBit (W * t + a) off k)

/-- Synchronized Joint-Block Onset Floor: any prime gap `[W * t + r, W * t + r + g]` enclosing
a `k`-slot block at shift `s` forces `onset W ((r + s) % W) k M off - (r + s) / W ≤ t`. -/
theorem joint_block_floor (W k M g t r s : ℕ) (off : ℕ → ℕ)
    (hW : 0 < W) (hr : r < W) (slots : UnitBlock W r s k off)
    (gap : primeGap (W * t + r) g)
    (inside : ∀ j, j < k → 0 < s + off j ∧ s + off j < g) :
    onset W ((r + s) % W) k M off - (r + s) / W ≤ t := by
  have _ := hr; have _ := slots
  have loc := translate_wave_coord W t r s hW
  have hit : blockBit (W * (t + (r + s) / W) + (r + s) % W) off k = true := by
    apply block_hit; intro j hj; rw [loc]
    have bounds := inside j hj
    have hnotprime := gap.2.2 (W * t + r + s + off j) (by linarith) (by linarith)
    cases hb : properBit (W * t + r + s + off j) with
    | true => rfl
    | false => exact False.elim (hnotprime ⟨by linarith [gap.1.1], hb⟩)
  have hcut : onset W ((r + s) % W) k M off ≤ t + (r + s) / W :=
    firstCut_le M (fun a => blockBit (W * a + (r + s) % W) off k) (t + (r + s) / W) hit
  exact Nat.sub_le_of_le_add (by simpa [Nat.add_comm] using hcut)

/-- Finite-bank sharpness ceiling: any joint-block address floor on phase `rStar` with horizon `M`
is capped at `M * W + rStar`. -/
theorem finite_bank_sharpness_ceiling (W k M rStar s : ℕ) (off : ℕ → ℕ) :
    W * (onset W ((rStar + s) % W) k M off - (rStar + s) / W) + rStar ≤ M * W + rStar := by
  have h1 : onset W ((rStar + s) % W) k M off - (rStar + s) / W ≤ M :=
    Nat.le_trans (Nat.sub_le _ _) (onset_le_horizon W ((rStar + s) % W) k M off)
  linarith [Nat.mul_le_mul_left W h1]

/-- Singleton onset `c_1^M(r)` along quotient ray `W * t + r`. -/
def singletonOnset (W r M : ℕ) : ℕ := onset W r 1 M (fun _ => 0)

/-- Witnessed-only endpoint exclusion: an uncensored singleton onset `c_1 < M` excludes `t = c_1`
whenever `W * t + r` is prime (while censored `c_1 = M` carries no exclusion). -/
theorem witnessed_endpoint_exclusion (W r M t : ℕ)
    (hwit : singletonOnset W r M < M) (hprime : primeAt (W * t + r)) :
    t ≠ singletonOnset W r M := by
  intro hEq
  have hhit := firstCut_spec_of_lt M (fun u => blockBit (W * u + r) (fun _ => 0) 1) hwit
  simp only [blockBit, Bool.true_and, Nat.add_zero] at hhit
  change properBit (W * singletonOnset W r M + r) = true at hhit
  have hf := hprime.2; rw [hEq, hhit] at hf; exact Bool.noConfusion hf

/-- Rational enclosure `[lowerN / lowerD, upperN / upperD]` for an integer floor lock. -/
structure RationalBand where
  lowerN : ℕ
  lowerD : ℕ
  upperN : ℕ
  upperD : ℕ

/-- A rational band locks the floor `T` iff `T ≤ lowerN / lowerD` and `upperN / upperD < T + 1`. -/
def floorLock (B : RationalBand) (T : ℕ) : Prop :=
  0 < B.lowerD ∧ 0 < B.upperD ∧ T * B.lowerD ≤ B.lowerN ∧ B.upperN < (T + 1) * B.upperD

/-- Any rational quotient `x / y` trapped inside a `T`-locked band has exact integer floor `T`. -/
theorem bounded_floor (B : RationalBand) (T x y : ℕ)
    (lock : floorLock B T) (hy : 0 < y)
    (lo : B.lowerN * y ≤ x * B.lowerD) (hi : x * B.upperD ≤ B.upperN * y) : x / y = T := by
  obtain ⟨hl, _, a, b⟩ := lock
  have h1 : T * y ≤ x := by
    by_contra h
    have weak := Nat.le_trans (Nat.mul_le_mul_right y a) lo
    have hstrict := Nat.mul_lt_mul_of_pos_right (Nat.gt_of_not_le h) hl
    simp only [Nat.mul_comm, Nat.mul_left_comm] at weak hstrict
    exact Nat.not_lt_of_ge weak hstrict
  have h2 : x < (T + 1) * y := by
    by_contra h
    have hbad := Nat.le_trans (Nat.mul_le_mul_right B.upperD (Nat.ge_of_not_lt h)) hi
    have hstrict := Nat.mul_lt_mul_of_pos_right b hy
    simp only [Nat.mul_comm, Nat.mul_left_comm] at hbad hstrict
    exact Nat.not_lt_of_ge hbad hstrict
  exact Nat.le_antisymm
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hy).2 h2)) ((Nat.le_div_iff_mul_le hy).2 h1)

/-- Exact merit-budget feasibility equivalence along translated arithmetic ray `r0 + M * k - L`. -/
theorem exact_merit_budget (delta mu L r0 M k : ℕ) (cap : ℕ → ℕ → ℕ)
    (hdelta : 0 < delta) (hmu : 0 < mu) (hM : 0 < M)
    (available : r0 ≤ cap delta mu + L) (positive : L < r0 + M * k) :
    (0 < r0 + M * k - L ∧ r0 + M * k - L ≤ cap delta mu) ↔
      k ≤ (cap delta mu + L - r0) / M := by
  have _ := hdelta; have _ := hmu
  rw [Nat.le_div_iff_mul_le hM, Nat.mul_comm k M]
  constructor
  · intro h
    have q := Nat.add_le_add_right h.2 L
    rw [Nat.sub_add_cancel (Nat.le_of_lt positive)] at q
    exact Nat.le_sub_of_add_le (by simpa only [Nat.add_comm (M * k) r0] using q)
  · intro h
    have q := Nat.add_le_of_le_sub available h
    exact ⟨Nat.sub_pos_of_lt positive,
      Nat.sub_le_of_le_add (by simpa only [Nat.add_comm (M * k) r0] using q)⟩

/-- Merit-budget feasibility deduced directly from a `T`-locked rational pincer on `z / den`. -/
theorem merit_from_pincer (delta mu L r0 M k T z den : ℕ)
    (band : ℕ → ℕ → RationalBand) (hd : 0 < delta) (hm : 0 < mu)
    (hM : 0 < M) (hdn : 0 < den) (available : r0 ≤ T + L)
    (positive : L < r0 + M * k) (lock : floorLock (band delta mu) T)
    (lo : (band delta mu).lowerN * den ≤ z * (band delta mu).lowerD)
    (hi : z * (band delta mu).upperD ≤ (band delta mu).upperN * den) :
    (0 < r0 + M * k - L ∧ r0 + M * k - L ≤ z / den) ↔ k ≤ (T + L - r0) / M := by
  rw [bounded_floor (band delta mu) T z den lock hdn lo hi]
  exact exact_merit_budget delta mu L r0 M k (fun _ _ => T) hd hm hM available positive

/-! ## Section 2: Location-Free Aggregate Tile-Debit Pigeonhole Theorem -/

private theorem card_filter_partition (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (S.filter P).card + (S.filter (fun n => ¬ P n)).card = S.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  congr 1; ext x; by_cases hx : P x <;> simp [hx]

/-- Constructive location-free tile-debit pigeonhole theorem: if rough composite debit on `T`
is at most `D` and strictly fewer than `|T.filter isRough|`, then `T` contains a rough prime. -/
theorem tile_debit_pigeonhole_rough_prime
    (T : Finset ℕ) (isRough : ℕ → Prop) [DecidablePred isRough] (D : ℕ)
    (hdebit : ((T.filter isRough).filter (fun n => ¬ Nat.Prime n)).card ≤ D)
    (hsurplus : D < (T.filter isRough).card) : ∃ p ∈ T, isRough p ∧ Nat.Prime p := by
  set R := T.filter isRough
  have hpart := card_filter_partition R Nat.Prime
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by linarith : 0 < (R.filter Nat.Prime).card)
  obtain ⟨hpR, hpPrime⟩ := Finset.mem_filter.mp hp
  exact ⟨p, (Finset.mem_filter.mp hpR).1, (Finset.mem_filter.mp hpR).2, hpPrime⟩

/-- Cover-set form of the location-free tile-debit pigeonhole theorem. -/
theorem tile_debit_cover_pigeonhole_rough_prime
    (T C : Finset ℕ) (isRough : ℕ → Prop) [DecidablePred isRough] (D : ℕ)
    (hcover : ∀ n ∈ T, isRough n → ¬ Nat.Prime n → n ∈ C)
    (hcard : C.card ≤ D) (hsurplus : D < (T.filter isRough).card) :
    ∃ p ∈ T, isRough p ∧ Nat.Prime p :=
  tile_debit_pigeonhole_rough_prime T isRough D (le_trans (Finset.card_le_card fun n hn => by
    obtain ⟨hnR, hnp⟩ := Finset.mem_filter.mp hn
    exact hcover n (Finset.mem_filter.mp hnR).1 (Finset.mem_filter.mp hnR).2 hnp) hcard) hsurplus

/-- Clean prime-existence corollary of the aggregate tile-debit pigeonhole theorem. -/
theorem tile_debit_pigeonhole_prime
    (T : Finset ℕ) (isRough : ℕ → Prop) [DecidablePred isRough] (D : ℕ)
    (hdebit : ((T.filter isRough).filter (fun n => ¬ Nat.Prime n)).card ≤ D)
    (hsurplus : D < (T.filter isRough).card) : ∃ p ∈ T, Nat.Prime p :=
  let ⟨p, hpT, _, hpPrime⟩ := tile_debit_pigeonhole_rough_prime T isRough D hdebit hsurplus
  ⟨p, hpT, hpPrime⟩

/-! ## Section 3: Saito v22.5 Exact All-Height Per-Source Masked-`U_6` Tile-Debit Theorem -/

/-- Saito v22.5 masked-`U_6` numerator `21 * K_q + B_5` for a single source slice. -/
def maskedU6Numerator (K_q B_5 : ℕ) : ℕ := 21 * K_q + B_5

/-- Pointwise triangular `U_6` Geode numerator on residual prime-factor rank `r`. -/
def u6RankNumeratorZ (r : ℕ) : ℤ :=
  21 * ((Nat.choose r 0 : ℤ) - (Nat.choose r 1 : ℤ) + (Nat.choose r 2 : ℤ) -
        (Nat.choose r 3 : ℤ) + (Nat.choose r 4 : ℤ)) -
  20 * (Nat.choose r 5 : ℤ) + 15 * (Nat.choose r 6 : ℤ)

/-- Exact rank-`≤ 7` table for `u6RankNumeratorZ`: `(21, 0, 0, 0, 0, 1, 0, 0)`. -/
theorem u6RankNumeratorZ_eq_of_le_seven (r : ℕ) (hr : r ≤ 7) :
    u6RankNumeratorZ r = if r = 0 then (21 : ℤ) else if r = 5 then 1 else 0 := by
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | r <;> first | rfl | (exfalso; linarith)

/-- Exact rank-`≤ 7` slot decomposition connecting summed `u6RankNumeratorZ` to `21 * K_q + B_5`. -/
theorem u6_rank7_slot_decomposition (S : Finset ℕ) (rank : ℕ → ℕ)
    (hrank : ∀ k ∈ S, rank k ≤ 7) :
    (∑ k ∈ S, u6RankNumeratorZ (rank k)) =
      (maskedU6Numerator (S.filter (fun k => rank k = 0)).card
        (S.filter (fun k => rank k = 5)).card : ℤ) := by
  have hsum :
      (∑ k ∈ S, u6RankNumeratorZ (rank k)) =
        ∑ k ∈ S, ((if rank k = 0 then (21 : ℤ) else 0) + (if rank k = 5 then (1 : ℤ) else 0)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [u6RankNumeratorZ_eq_of_le_seven (rank k) (hrank k hk)]
    by_cases h0 : rank k = 0
    · simp [h0]
    · by_cases h5 : rank k = 5 <;> simp [h0, h5]
  rw [hsum, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const,
    maskedU6Numerator, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Per-source integer division recovers `K_q` exactly whenever `B_5 < 21`. -/
theorem masked_u6_exact_recovery (K_q B_5 : ℕ) (hB : B_5 < 21) :
    (21 * K_q + B_5) / 21 = K_q := by
  rw [Nat.mul_add_div (by norm_num : 0 < 21), Nat.div_eq_of_lt hB, Nat.add_zero]

/-- Any set of `q`-cofactors in a tile `[H, H + W)` has cardinality at most `(W + q - 1) / q`,
uniformly at every physical height `H`. -/
theorem tile_cofactor_card_le (H W q : ℕ) (hq : 0 < q) (S : Finset ℕ)
    (hS : ∀ k ∈ S, H ≤ q * k ∧ q * k < H + W) : S.card ≤ (W + q - 1) / q := by
  by_cases hne : S.Nonempty
  · set k0 := S.min' hne; set m := (W + q - 1) / q
    have hk0_mem : k0 ∈ S := Finset.min'_mem S hne
    have hk0_lo : H ≤ q * k0 := (hS k0 hk0_mem).1
    have hqm : W ≤ q * m := by
      have hdm : q * m + (W + q - 1) % q = W + q - 1 := Nat.div_add_mod (W + q - 1) q
      have hmod : (W + q - 1) % q < q := Nat.mod_lt _ hq
      have hsub : W + q - 1 + 1 = W + q := Nat.sub_add_cancel (by linarith [(hS k0 hk0_mem).2])
      linarith
    have hsub : S ⊆ Finset.Ico k0 (k0 + m) := by
      intro k hk; refine Finset.mem_Ico.mpr ⟨Finset.min'_le S k hk, ?_⟩
      by_contra hge
      have hmul : q * (k0 + m) ≤ q * k := Nat.mul_le_mul_left q (Nat.le_of_not_lt hge)
      linarith [Nat.mul_add q k0 m, (hS k hk).2]
    calc S.card ≤ (Finset.Ico k0 (k0 + m)).card := Finset.card_le_card hsub
      _ = m := by rw [Nat.card_Ico, Nat.add_sub_cancel_left]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

/-- On any `64`-wide tile with source `q ≥ 19`, `(64 + q - 1) / q ≤ 4 < 21`. -/
theorem tile64_ceil_le_four (q : ℕ) (hq : 19 ≤ q) : (64 + q - 1) / q ≤ 4 := by
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by linarith : 0 < q)).mpr ?_)
  have hsub : 64 + q - 1 = 63 + q := by
    rw [Nat.add_comm 64 q, Nat.add_sub_assoc (by norm_num : 1 ≤ 64), Nat.add_comm]
  linarith

/-- All-height exact recovery on a `64`-wide tile for any source `q ≥ 19` and `B_5 ≤ (64 + q - 1) / q`. -/
theorem masked_u6_exact_recovery_tile64 (K_q B_5 q : ℕ) (hq : 19 ≤ q)
    (hB : B_5 ≤ (64 + q - 1) / q) : (21 * K_q + B_5) / 21 = K_q :=
  masked_u6_exact_recovery K_q B_5 (by linarith [tile64_ceil_le_four q hq])

/-- End-to-end all-height `64`-wide tile exactness from raw `u6RankNumeratorZ` sum to head-clear count. -/
theorem masked_u6_all_height_exact_64 (H q : ℕ) (hq : 19 ≤ q) (S : Finset ℕ) (rank : ℕ → ℕ)
    (hS : ∀ k ∈ S, H ≤ q * k ∧ q * k < H + 64) (hrank : ∀ k ∈ S, rank k ≤ 7) :
    (∑ k ∈ S, u6RankNumeratorZ (rank k)).toNat / 21 =
      (S.filter (fun k => rank k = 0)).card := by
  rw [u6_rank7_slot_decomposition S rank hrank, Int.toNat_natCast]
  exact masked_u6_exact_recovery_tile64 _ _ q hq
    (le_trans (Finset.card_filter_le S _) (tile_cofactor_card_le H 64 q (by linarith) S hS))

/-! ## Section 4: Run 39C Zero-`gcd` Bezout-Pocklington Primality Soundness (`R39C-LEAN-04`) -/

private theorem zmod_eq_one_of_mod_eq_one {r p x : ℕ} (hrp : r ∣ p) (hx : x % p = 1) :
    (x : ZMod r) = 1 := by
  obtain ⟨k, hk⟩ := hrp
  have hdiv : x = r * (k * (x / p)) + 1 := by
    have hdm := Nat.div_add_mod x p; rw [hx] at hdm
    calc x = p * (x / p) + 1 := hdm.symm
      _ = r * (k * (x / p)) + 1 := by rw [hk]; ring
  rw [hdiv]; push_cast; rw [ZMod.natCast_self]; ring

/-- Run 39C Zero-`gcd` Bezout-Pocklington Primality Soundness Theorem (`R39C-LEAN-04`):
if `p ≥ 2`, `F * R = p - 1`, `p < F * F`, and every prime factor `q ∣ F` has a witness `(a, u)`
with `a ^ (p - 1) ≡ 1 (mod p)` and `u * (a ^ ((p - 1) / q) - 1) ≡ 1 (mod p)`, then `p` is prime. -/
theorem bezout_pocklington_prime (p F R : ℕ) (hp : 2 ≤ p) (hFR : F * R = p - 1) (hsq : p < F * F)
    (hwit : ∀ q : ℕ, Nat.Prime q → q ∣ F →
      ∃ a u : ℕ, a ^ (p - 1) % p = 1 ∧ (u * (a ^ ((p - 1) / q) - 1)) % p = 1) :
    Nat.Prime p := by
  by_contra hnp
  set r := p.minFac
  have hr : Nat.Prime r := Nat.minFac_prime (by linarith)
  have hrp : r ∣ p := Nat.minFac_dvd p
  have hr_sq : r * r ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by linarith) hnp
  have hr_lt_F : r < F := by
    by_contra hge
    linarith [Nat.mul_le_mul (Nat.le_of_not_lt hge) (Nat.le_of_not_lt hge)]
  have hF_ne0 : F ≠ 0 := by intro h0; rw [h0, zero_mul] at hsq; linarith
  have hr1_pos : 0 < r - 1 := Nat.sub_pos_of_lt hr.one_lt
  have hr1_ne0 : r - 1 ≠ 0 := Nat.ne_of_gt hr1_pos
  have hp1_ne0 : p - 1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (by linarith))
  have hF_dvd_p1 : F ∣ p - 1 := ⟨R, hFR.symm⟩
  have : Fact (Nat.Prime r) := ⟨hr⟩
  have hfac_le : F.factorization ≤ (r - 1).factorization := by
    intro q
    by_cases hFq : F.factorization q = 0
    · rw [hFq]; exact Nat.zero_le _
    · have hq_mem : q ∈ F.primeFactors := by rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
      have hq : Nat.Prime q := Nat.prime_of_mem_primeFactors hq_mem
      have hqF : q ∣ F := Nat.dvd_of_mem_primeFactors hq_mem
      obtain ⟨a, u, h1, h2⟩ := hwit q hq hqF
      have hpow_ge1 : 1 ≤ a ^ ((p - 1) / q) := by
        by_contra hlt
        have hz := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt))
        rw [hz] at h2; simp at h2
      have ha_pow : (a : ZMod r) ^ (p - 1) = 1 := by
        simpa [Nat.cast_pow] using zmod_eq_one_of_mod_eq_one hrp h1
      have hu_bez : (u : ZMod r) * ((a : ZMod r) ^ ((p - 1) / q) - 1) = 1 := by
        have h2z := zmod_eq_one_of_mod_eq_one hrp h2
        rwa [Nat.cast_mul, Nat.cast_sub hpow_ge1, Nat.cast_pow, Nat.cast_one] at h2z
      have ha_ne1 : (a : ZMod r) ^ ((p - 1) / q) ≠ 1 := fun heq =>
        zero_ne_one (by rwa [heq, sub_self, mul_zero] at hu_bez)
      have ha_ne0 : (a : ZMod r) ≠ 0 := fun hz =>
        zero_ne_one (by rwa [hz, zero_pow hp1_ne0] at ha_pow)
      set d := orderOf (a : ZMod r)
      have hd_p1 : d ∣ p - 1 := orderOf_dvd_iff_pow_eq_one.mpr ha_pow
      have hd_r1 : d ∣ r - 1 := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one ha_ne0)
      have hd_ndvd : ¬ (d ∣ (p - 1) / q) := fun hdq => ha_ne1 (orderOf_dvd_iff_pow_eq_one.mp hdq)
      have hd_ne0 : d ≠ 0 := fun hz => hp1_ne0 (by rwa [hz, zero_dvd_iff] at hd_p1)
      have hq_mul : q * ((p - 1) / q) = p - 1 := Nat.mul_div_cancel' (dvd_trans hqF hF_dvd_p1)
      have hquot_ne0 : (p - 1) / q ≠ 0 := fun hz => hp1_ne0 (by rw [hz, mul_zero] at hq_mul; exact hq_mul.symm)
      have hd_le_p1 := (Nat.factorization_le_iff_dvd hd_ne0 hp1_ne0).mpr hd_p1
      have hp1_le_d : (p - 1).factorization q ≤ d.factorization q := by
        by_contra hlt
        have hstrict : d.factorization q < (p - 1).factorization q := Nat.lt_of_not_ge hlt
        refine hd_ndvd ((Nat.factorization_le_iff_dvd hd_ne0 hquot_ne0).mp fun l => ?_)
        have hmul_fac : (p - 1).factorization l = q.factorization l + ((p - 1) / q).factorization l := by
          conv_lhs => rw [← hq_mul]
          rw [Nat.factorization_mul hq.ne_zero hquot_ne0, Finsupp.add_apply]
        by_cases hlq : l = q
        · subst hlq; rw [hq.factorization_self] at hmul_fac; linarith
        · rw [hq.factorization, Finsupp.single_eq_of_ne hlq, zero_add] at hmul_fac; linarith [hd_le_p1 l]
      exact le_trans ((Nat.factorization_le_iff_dvd hF_ne0 hp1_ne0).mpr hF_dvd_p1 q)
        (le_trans hp1_le_d ((Nat.factorization_le_iff_dvd hd_ne0 hr1_ne0).mpr hd_r1 q))
  have hF_le_r1 : F ≤ r - 1 := Nat.le_of_dvd hr1_pos ((Nat.factorization_le_iff_dvd hF_ne0 hr1_ne0).mp hfac_le)
  linarith [lt_of_le_of_lt hF_le_r1 (Nat.sub_lt (by linarith [hr.two_le]) zero_lt_one)]

end

end ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuotientRayJointBlockFloor
