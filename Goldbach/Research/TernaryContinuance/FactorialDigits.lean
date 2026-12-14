import Goldbach.Research.TernaryContinuance.FactorialShell

/-! Factorial mixed-radix quotient, remainder, termination, and complement.
All common-denominator sums retain the carry at the last recorded place. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.TernaryContinuance

def partialNum (u v : ℕ) : ℕ → ℕ
  | 0 => u / v
  | k + 1 => (k + 1) * partialNum u v k + factDigit u v (k + 1)

theorem rem_lt (u m : ℕ) {v : ℕ} (hv : 0 < v) : factRem u v m < v := by
  rw [factRem_eq]
  exact Nat.mod_lt _ hv

theorem digit_lt (u : ℕ) {v k : ℕ} (hv : 0 < v) (hk : 2 ≤ k) : factDigit u v k < k := by
  rw [factDigit, ite_eq_left hk, Nat.div_lt_iff_lt_mul hv]
  exact Nat.mul_lt_mul_of_pos_left (rem_lt u _ hv) (by linarith)

theorem partialNum_reconstruct (u v k : ℕ) :
    k.factorial * u = v * partialNum u v k + factRem u v k := by
  induction k with
  | zero => simpa [partialNum, factRem] using (Nat.div_add_mod u v).symm
  | succ k ih =>
    cases k with
    | zero => simpa [partialNum, factDigit, factRem] using (Nat.div_add_mod u v).symm
    | succ k =>
      have h := digit_and_remainder (u := u) (v := v) (k := k + 2) (Nat.le_add_left 2 k)
      have hsub : k + 2 - 1 = k + 1 := rfl
      rw [hsub] at h
      conv_rhs => rw [partialNum, Nat.mul_add]
      rw [Nat.factorial_succ, Nat.mul_assoc, ih, Nat.mul_add]
      rw [Nat.mul_left_comm (k + 2) v, ← h, Nat.add_assoc]

theorem partialNum_eq (u k : ℕ) {v : ℕ} (hv : 0 < v) :
    partialNum u v k = k.factorial * u / v := by
  rw [partialNum_reconstruct, Nat.mul_add_div hv, Nat.div_eq_of_lt (rem_lt u k hv), Nat.add_zero]

theorem zero_tail {u v m k : ℕ} (hm : factRem u v m = 0) (hk : m ≤ k) :
    factRem u v k = 0 ∧ (m < k → factDigit u v k = 0) := by
  have onward (j : ℕ) (hj : m ≤ j) : factRem u v j = 0 :=
    Nat.le_induction hm (fun i _ hi => by simp [factRem, hi]) j hj
  refine ⟨onward k hk, fun hlt => ?_⟩
  simp [factDigit, onward (k - 1) (Nat.le_sub_one_of_lt hlt)]

theorem remainder_zero_iff {u v m : ℕ} (hc : u.Coprime v) :
    factRem u v m = 0 ↔ v ∣ m.factorial := by
  rw [factRem_eq, ← Nat.dvd_iff_mod_eq_zero, Nat.mul_comm, hc.symm.dvd_mul_left]

private theorem terminates {v : ℕ} (hv : 2 ≤ v) : ∃ m : ℕ, factRem 1 v (m + 1) = 0 := by
  refine ⟨v - 1, ?_⟩
  rw [factRem_eq, Nat.mul_one, Nat.sub_add_cancel (by linarith : 1 ≤ v)]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial (by linarith) le_rfl)

/-- The first positive place with zero unit-numerator remainder. -/
def depth (v : ℕ) : ℕ := if h : 2 ≤ v then Nat.find (terminates h) + 1 else 1

theorem depth_spec {v : ℕ} (hv : 2 ≤ v) :
    2 ≤ depth v ∧ depth v ≤ v ∧ v ∣ (depth v).factorial ∧
    ∀ m, 1 ≤ m → (depth v ≤ m ↔ v ∣ m.factorial) := by
  let j := Nat.find (terminates hv)
  have hj : depth v = j + 1 := dite_eq_left hv
  have hd : v ∣ (j + 1).factorial :=
    (remainder_zero_iff (Nat.coprime_one_left v)).mp (Nat.find_spec (terminates hv))
  have hm (m : ℕ) (hm₁ : 1 ≤ m) : depth v ≤ m ↔ v ∣ m.factorial := by
    constructor
    · intro h
      rw [hj] at h
      exact hd.trans (Nat.factorial_dvd_factorial h)
    · intro h
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by linarith : m ≠ 0)
      exact hj ▸ Nat.succ_le_succ (Nat.find_min' (terminates hv)
        ((remainder_zero_iff (Nat.coprime_one_left v)).mpr h))
  refine ⟨?_, (hm v (by linarith)).mpr (Nat.dvd_factorial (by linarith) le_rfl), hj ▸ hd, hm⟩
  by_contra! h
  have one := (hm 1 le_rfl).mp (Nat.le_of_lt_succ h)
  linarith [Nat.eq_one_of_dvd_one (by simpa using one : v ∣ 1)]

theorem depth_prime {p : ℕ} (hp : p.Prime) : depth p = p :=
  le_antisymm (depth_spec hp.two_le).2.1 (hp.dvd_factorial.mp (depth_spec hp.two_le).2.2.1)

theorem depth_coprime_mul {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : a.Coprime b) :
    depth (a * b) = max (depth a) (depth b) := by
  have hab := depth_spec ((by norm_num : 2 ≤ 2 * 2).trans (Nat.mul_le_mul ha hb))
  have hA := depth_spec ha
  have hB := depth_spec hb
  apply le_antisymm
  · apply (hab.2.2.2 _ (((by norm_num : 1 ≤ 2).trans hA.1).trans (le_max_left ..))).mpr
    exact hc.mul_dvd_of_dvd_of_dvd (hA.2.2.1.trans (Nat.factorial_dvd_factorial (le_max_left ..)))
      (hB.2.2.1.trans (Nat.factorial_dvd_factorial (le_max_right ..)))
  · have h₁ : 1 ≤ depth (a * b) := (by norm_num : 1 ≤ 2).trans hab.1
    exact max_le ((hA.2.2.2 _ h₁).mpr ((dvd_mul_right a b).trans hab.2.2.1))
      ((hB.2.2.2 _ h₁).mpr ((dvd_mul_left b a).trans hab.2.2.1))

/-- At its own place the digit of 1/v gives Wilson's primality test. -/
theorem prime_iff_terminal_digit {v : ℕ} (hv : 2 ≤ v) :
    v.Prime ↔ factDigit 1 v v = v - 1 := by
  have hpos : 0 < v := by linarith
  have : NeZero v := ⟨hpos.ne'⟩
  have hd : factDigit 1 v v = (v - 1).factorial % v := by
    rw [factDigit, ite_eq_left hv, Nat.mul_div_cancel_left _ hpos, factRem_eq, Nat.mul_one]
  have hneg : (-1 : ZMod v).val = v - 1 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    exact ZMod.val_neg_one j
  have hw := Nat.prime_iff_fac_equiv_neg_one (by linarith : v ≠ 1)
  constructor
  · intro hp
    have h := (congrArg ZMod.val (hw.mp hp)).trans hneg
    rw [ZMod.val_natCast] at h
    exact hd.trans h
  · intro h
    exact hw.mpr (ZMod.val_injective v (by rw [ZMod.val_natCast, hneg, ← hd, h]))

/-- Wilson's last digit distinguishes the exceptional depth-four composite. -/
theorem prime_iff_depth_digit {v : ℕ} (hv : 2 ≤ v) :
    v.Prime ↔ depth v = v ∧ factDigit 1 v v = v - 1 :=
  ⟨fun hp => ⟨depth_prime hp, (prime_iff_terminal_digit hv).mp hp⟩,
   fun h => (prime_iff_terminal_digit hv).mpr h.2⟩

theorem rem_add (a b v m : ℕ) : factRem (a + b) v m = (factRem a v m + factRem b v m) % v := by
  simp only [factRem_eq, Nat.mul_add, ← Nat.add_mod]

theorem partial_add (a b k : ℕ) {v : ℕ} (hv : 0 < v) :
    partialNum (a + b) v k = partialNum a v k + partialNum b v k +
      (factRem a v k + factRem b v k) / v := by
  rw [partialNum_eq _ _ hv, Nat.mul_add, partialNum_reconstruct a, partialNum_reconstruct b]
  have regroup (x y i j : ℕ) : v*x+i+(v*y+j) = v*(x+y)+(i+j) := by rw [Nat.mul_add]; ac_rfl
  rw [regroup, Nat.mul_add_div hv]

theorem digit_carry_le_one {k a b c : ℕ} (hk : 2 ≤ k) (ha : a < k) (hb : b < k) (hc : c ≤ 1) :
    (a + b + c) / k ≤ 1 := by
  have h := (Nat.div_lt_iff_lt_mul (by linarith : 0 < k)).mpr
    (by linarith only [show a + 1 ≤ k from ha, show b + 1 ≤ k from hb, hc] : a + b + c < 2 * k)
  exact Nat.le_of_lt_succ h

theorem complement {u v : ℕ} (hv : 2 ≤ v) (hu : u < v) (hc : u.Coprime v) :
    (∀ m, 1 ≤ m → m < depth v → factRem u v m + factRem (v - u) v m = v) ∧
    (∀ k, 2 ≤ k → k < depth v → factDigit u v k + factDigit (v - u) v k = k - 1) ∧
    factDigit u v (depth v) + factDigit (v - u) v (depth v) = depth v := by
  have hv₀ : 0 < v := by linarith
  have hd := depth_spec hv
  have prior (m : ℕ) (hm : 1 ≤ m) (hlt : m < depth v) :
      factRem u v m + factRem (v - u) v m = v := by
    have hpos : factRem u v m ≠ 0 := fun h =>
      hlt.not_ge ((hd.2.2.2 m hm).mpr ((remainder_zero_iff hc).mp h))
    have htotal := rem_add u (v - u) v m
    rw [Nat.add_sub_of_le hu.le, factRem_eq v, Nat.mul_mod_left] at htotal
    obtain ⟨s, hs⟩ := Nat.dvd_iff_mod_eq_zero.mpr htotal.symm
    have hlt2 : v * s < v * 2 := by
      rw [← hs]
      linarith [rem_lt u m hv₀, rem_lt (v - u) m hv₀]
    have hs_lt : s < 2 := Nat.lt_of_mul_lt_mul_left hlt2
    rcases s with _ | _ | s
    · rw [Nat.mul_zero] at hs
      exfalso
      linarith only [hs, Nat.pos_of_ne_zero hpos, Nat.zero_le (factRem (v - u) v m)]
    · simpa using hs
    · exfalso
      linarith only [hs_lt, Nat.zero_le s]
  have last (a : ℕ) : factRem a v (depth v) = 0 := by
    rw [factRem_eq]
    exact Nat.mod_eq_zero_of_dvd (hd.2.2.1.trans (dvd_mul_right ..))
  have step (k : ℕ) (hk : 2 ≤ k) (hle : k ≤ depth v) :
      v * (factDigit u v k + factDigit (v - u) v k) +
        (factRem u v k + factRem (v - u) v k) = k * v := by
    have hsub : k - 1 + 1 = k := Nat.sub_add_cancel (by linarith : 1 ≤ k)
    have hk1 : 1 ≤ k - 1 := by linarith
    have hklt : k - 1 < depth v := by linarith
    conv_rhs => rw [← prior (k - 1) hk1 hklt, Nat.mul_add]
    rw [Nat.mul_add]
    linarith [digit_and_remainder (u := u) (v := v) hk, digit_and_remainder (u := v - u) (v := v) hk]
  refine ⟨prior, ?_, ?_⟩
  · intro k hk hlt
    have h := step k hk hlt.le
    rw [prior k (by linarith) hlt, ← Nat.mul_add_one, Nat.mul_comm k v] at h
    linarith [Nat.mul_left_cancel hv₀ h, Nat.sub_add_cancel (by linarith : 1 ≤ k)]
  · have h := step _ hd.1 le_rfl
    rw [last u, last (v-u), Nat.zero_add, Nat.add_zero, Nat.mul_comm (depth v) v] at h
    exact Nat.mul_left_cancel hv₀ h

end ExactFlickerTheorem.Goldbach.Research.TernaryContinuance
