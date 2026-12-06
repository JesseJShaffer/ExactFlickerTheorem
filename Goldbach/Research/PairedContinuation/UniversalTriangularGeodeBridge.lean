module

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.UniversalTriangularGeodeBridge

@[expose] public section

/-!
# `28-M2a1` — Universal Triangular Crystal-Geode Sign Theorem & `k`-Arm Lift Bridge

Pure standalone Lean 4.36 (`Init` core only, `LAW-4` / `LAW-5` clean) promotion of
`CrystalCaverns.TriangularGeodeTheorem` into `ExactFlickerTheorem` (`Run 27` / Pillar 20):
1. Universal Triangular Crystal-Geode Sign Theorem (`∀ d ≥ 2`, odd lower & even upper, zero rank cap);
2. Finite-population moment bounds (`d = 3, 4, 5, 6, 7`);
3. Universal `k`-arm difference-set lift (`kArm_difference_set_{odd_lower,even_upper}`);
4. Exact cubic Geode factorization (`cubicGeodePolyZ r = 2 * triangularGeodeZ 3 r`) & bundle.
-/

/-! ## Core Combinatorial Definitions -/

/-- Pure `Nat` binomial coefficient via Pascal recursion. -/
def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)
/-- Triangular number `T_d = d * (d + 1) / 2`. -/
def triNum (d : Nat) : Nat := d * (d + 1) / 2
/-- Alternating sign `(-1)^k` in `Int`. -/
def altSign (k : Nat) : Int := if k % 2 = 0 then 1 else -1
/-- Finite integer sum `∑_{k=0}^{n-1} f k`. -/
def sumRange (f : Nat → Int) : Nat → Int | 0 => 0 | n + 1 => sumRange f n + f n

/-- Universal Triangular Crystal-Geode polynomial `G_d(r)` in `Int`. -/
def triangularGeodeZ (d r : Nat) : Int :=
  (triNum d : Int) * sumRange (fun k => altSign k * (chooseNat r k : Int)) (d - 1) +
    altSign (d - 1) * ((triNum d : Int) - 1) * (chooseNat r (d - 1) : Int) +
    altSign d * (triNum (d - 1) : Int) * (chooseNat r d : Int)

/-- Sign-stripped Geode core `B_d(r)` satisfying `G_d(r) = (-1)^d * B_d(r)` for `r ≥ 1`. -/
def geodeCoreB (d r : Nat) : Int :=
  (triNum d : Int) * (chooseNat (r - 1) (d - 2) : Int) -
    ((triNum d : Int) - 1) * (chooseNat r (d - 1) : Int) +
    (triNum (d - 1) : Int) * (chooseNat r d : Int)

/-! ## Triangular, Sign, and Binomial Identities -/

theorem triNum_succ (d : Nat) : triNum (d + 1) = triNum d + (d + 1) := by
  unfold triNum
  have hmul : (d + 1) * (d + 2) = d * (d + 1) + 2 * (d + 1) := by
    rw [Nat.mul_add, Nat.mul_comm (d + 1) d, Nat.mul_comm (d + 1) 2]
  rw [hmul, Nat.add_mul_div_left _ _ (Nat.succ_pos 1)]

theorem two_mul_triNum (d : Nat) : 2 * triNum d = d * (d + 1) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [triNum_succ, Nat.mul_add, ih, Nat.mul_comm d (d + 1), Nat.mul_comm 2 (d + 1), ← Nat.mul_add]
private theorem two_mul_triNum_int (d : Nat) : (2 : Int) * (triNum d : Int) = (d : Int) * ((d : Int) + 1) := by
  have h := congrArg (fun n : Nat => (n : Int)) (two_mul_triNum d)
  simp only [Int.natCast_mul, Int.natCast_add] at h; exact h
theorem altSign_succ (k : Nat) : altSign (k + 1) = -altSign k := by
  unfold altSign
  cases Nat.mod_two_eq_zero_or_one k with
  | inl h0 => have h1 : (k + 1) % 2 = 1 := by rw [Nat.add_mod, h0]
              rw [h0, h1]; rfl
  | inr h1 => have h0 : (k + 1) % 2 = 0 := by rw [Nat.add_mod, h1]
              rw [h0, h1]; rfl
theorem altSign_add_two (k : Nat) : altSign (k + 2) = altSign k := by rw [altSign_succ, altSign_succ, Int.neg_neg]
theorem chooseNat_one (n : Nat) : chooseNat n 1 = n := by
  induction n with | zero => rfl | succ n ih => change chooseNat n 0 + chooseNat n 1 = n + 1; rw [chooseNat, ih, Nat.add_comm]

theorem chooseNat_absorb_left (r k : Nat) : (r + 1) * chooseNat r k = (k + 1) * chooseNat (r + 1) (k + 1) := by
  induction r generalizing k with
  | zero => cases k with | zero => rfl | succ _ => simp only [chooseNat, Nat.mul_zero, Nat.add_zero]
  | succ r ih =>
    cases k with
    | zero => rw [chooseNat, Nat.mul_one, Nat.zero_add, Nat.one_mul, chooseNat_one]
    | succ k' =>
      calc (r + 2) * chooseNat (r + 1) (k' + 1)
          = (r + 1) * (chooseNat r k' + chooseNat r (k' + 1)) + chooseNat (r + 1) (k' + 1) := by rw [Nat.add_one_mul (r + 1)]; rfl
        _ = (k' + 1) * chooseNat (r + 1) (k' + 1) + (k' + 2) * chooseNat (r + 1) (k' + 2) +
              chooseNat (r + 1) (k' + 1) := by rw [Nat.mul_add, ih k', ih (k' + 1)]
        _ = (k' + 2) * chooseNat (r + 2) (k' + 2) := by rw [Nat.add_right_comm, ← Nat.add_one_mul, ← Nat.mul_add]; rfl

theorem chooseNat_absorb_right_nat (r k : Nat) :
    (k + 1) * chooseNat r (k + 1) + k * chooseNat r k = r * chooseNat r k := by
  cases r with
  | zero => cases k with | zero => rfl | succ _ => simp only [chooseNat, Nat.mul_zero, Nat.add_zero]
  | succ r' =>
    cases k with
    | zero => rw [Nat.zero_add, Nat.one_mul, chooseNat_one, Nat.zero_mul, Nat.add_zero, chooseNat, Nat.mul_one]
    | succ k' => rw [← chooseNat_absorb_left r' (k' + 1), ← chooseNat_absorb_left r' k', ← Nat.mul_add, Nat.add_comm (chooseNat r' (k' + 1))]; rfl

theorem chooseNat_absorb_right_int (r k : Nat) :
    ((k + 1 : Nat) : Int) * (chooseNat r (k + 1) : Int) = ((r : Int) - (k : Int)) * (chooseNat r k : Int) := by
  have h := congrArg (fun n : Nat => (n : Int)) (chooseNat_absorb_right_nat r k)
  rw [Int.natCast_add ((k + 1) * chooseNat r (k + 1)), Int.natCast_mul, Int.natCast_mul, Int.natCast_mul] at h
  rw [Int.sub_mul, ← h, Int.add_sub_cancel]

theorem sumRange_altSign_choose_succ (r' m : Nat) :
    sumRange (fun k => altSign k * (chooseNat (r' + 1) k : Int)) (m + 1) = altSign m * (chooseNat r' m : Int) := by
  induction m with
  | zero => simp only [sumRange, chooseNat, Int.zero_add]
  | succ m ih =>
    rw [sumRange, ih]
    change altSign m * (chooseNat r' m : Int) + altSign (m + 1) * ((chooseNat r' m + chooseNat r' (m + 1) : Nat) : Int) = _
    rw [Int.natCast_add, Int.mul_add, altSign_succ m, Int.neg_mul, ← Int.add_assoc, Int.add_right_neg, Int.zero_add, ← altSign_succ m]

private theorem sumRange_altSign_choose_zero (m : Nat) :
    sumRange (fun k => altSign k * (chooseNat 0 k : Int)) (m + 1) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sumRange, ih, chooseNat]; change 1 + altSign (m + 1) * 0 = 1; rw [Int.mul_zero, Int.add_zero]

/-! ## (a) Universal Triangular Crystal-Geode Sign Theorem -/

private theorem nat_ge_two_elim {d : Nat} (hd : 2 ≤ d) : ∃ m, d = m + 2 :=
  match d, hd with
  | 0, h => False.elim (Nat.not_succ_le_zero 1 h)
  | 1, h => False.elim (Nat.not_succ_le_self 1 h)
  | m + 2, _ => ⟨m, rfl⟩
private theorem ite_succ_eq_zero {α : Type} (r' : Nat) (a b : α) : (if r' + 1 = 0 then a else b) = b := by
  split
  · exact False.elim (Nat.succ_ne_zero r' ‹_›)
  · rfl

theorem triangularGeodeZ_zero (d : Nat) (hd : 2 ≤ d) : triangularGeodeZ d 0 = (triNum d : Int) := by
  cases nat_ge_two_elim hd with
  | intro m hm =>
    subst hm; unfold triangularGeodeZ
    change (triNum (m + 2) : Int) * sumRange (fun k => altSign k * (chooseNat 0 k : Int)) (m + 1) +
      altSign (m + 1) * ((triNum (m + 2) : Int) - 1) * (chooseNat 0 (m + 1) : Int) +
      altSign (m + 2) * (triNum (m + 1) : Int) * (chooseNat 0 (m + 2) : Int) = (triNum (m + 2) : Int)
    rw [sumRange_altSign_choose_zero m, chooseNat, chooseNat]
    change (triNum (m + 2) : Int) * 1 + _ * 0 + _ * 0 = _
    rw [Int.mul_one, Int.mul_zero, Int.mul_zero, Int.add_zero, Int.add_zero]

theorem triangularGeodeZ_succ_eq_altSign_mul_core (d r' : Nat) (hd : 2 ≤ d) :
    triangularGeodeZ d (r' + 1) = altSign d * geodeCoreB d (r' + 1) := by
  cases nat_ge_two_elim hd with
  | intro m hm =>
    subst hm; unfold triangularGeodeZ geodeCoreB
    change (triNum (m + 2) : Int) * sumRange (fun k => altSign k * (chooseNat (r' + 1) k : Int)) (m + 1) +
      altSign (m + 1) * ((triNum (m + 2) : Int) - 1) * (chooseNat (r' + 1) (m + 1) : Int) +
      altSign (m + 2) * (triNum (m + 1) : Int) * (chooseNat (r' + 1) (m + 2) : Int) =
      altSign (m + 2) * ((triNum (m + 2) : Int) * (chooseNat r' m : Int) -
        ((triNum (m + 2) : Int) - 1) * (chooseNat (r' + 1) (m + 1) : Int) +
        (triNum (m + 1) : Int) * (chooseNat (r' + 1) (m + 2) : Int))
    have hsm1 : altSign (m + 1) = -altSign (m + 2) := by rw [altSign_succ (m + 1), Int.neg_neg]
    rw [sumRange_altSign_choose_succ r' m, ← altSign_add_two m, hsm1, Int.mul_left_comm (triNum (m + 2) : Int) (altSign (m + 2)),
      Int.mul_assoc (-altSign (m + 2)), Int.mul_assoc (altSign (m + 2)), Int.neg_mul, Int.mul_add, Int.mul_sub]
    simp only [Int.sub_eq_add_neg]

private theorem core_poly_identity (R x : Int) :
    x * ((x + 1) * ((x + 1) + 1)) - R * ((x + 1) * ((x + 1) + 1) - 2) + R * (x * (R - x)) =
      x * (R - (x + 1)) * (R - ((x + 1) + 1)) := by
  have hsub2 : (x + 1) * ((x + 1) + 1) - 2 = x * ((x + 1) + 2) := by
    calc (x + 1) * ((x + 1) + 1) - 2 = x * (x + 2) + (x + 2) - 2 := by rw [Int.add_assoc x 1 1]; change (x + 1) * (x + 2) - 2 = _; rw [Int.add_mul, Int.one_mul]
      _ = x * (x + 2) + x := by rw [← Int.add_assoc, Int.add_sub_cancel]
      _ = x * ((x + 1) + 2) := by rw [Int.add_assoc x 1 2]; change _ = x * (x + (2 + 1)); rw [← Int.add_assoc, Int.mul_add x (x + 2) 1, Int.mul_one]
  have hsum : x + ((x + 1) + 2) = (x + 1) + ((x + 1) + 1) := by simp only [Int.add_assoc, Int.add_left_comm]; rfl
  have hquad : (x + 1) * ((x + 1) + 1) - R * ((x + 1) + 2) + R * (R - x) = (R - (x + 1)) * (R - ((x + 1) + 1)) := by
    let D : Int := x + 1
    calc D * (D + 1) - R * (D + 2) + R * (R - x) = (R * (R - x) - R * (D + 2)) + D * (D + 1) := by simp only [Int.sub_eq_add_neg, Int.add_comm, Int.add_left_comm]
      _ = R * (R - (D + (D + 1))) + D * (D + 1) := by rw [← Int.mul_sub, Int.sub_sub, hsum]
      _ = (R - D) * (R - (D + 1)) := by
            rw [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
            simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.mul_comm D R, Int.add_assoc, Int.add_left_comm]
  rw [hsub2, Int.mul_left_comm R x ((x + 1) + 2), Int.mul_left_comm R x (R - x), ← Int.mul_sub, ← Int.mul_add, hquad, Int.mul_assoc]

theorem geodeCoreB_master_factorization (d r' : Nat) (hd : 2 ≤ d) :
    2 * ((r' + 1 : Nat) : Int) * geodeCoreB d (r' + 1) =
      (((d - 1 : Nat) : Int) * (((r' + 1 : Nat) : Int) - (d : Int)) *
        (((r' + 1 : Nat) : Int) - ((d + 1 : Nat) : Int))) * (chooseNat (r' + 1) (d - 1) : Int) := by
  cases nat_ge_two_elim hd with
  | intro m hm =>
    subst hm; unfold geodeCoreB
    let R : Int := ((r' + 1 : Nat) : Int); let x : Int := ((m + 1 : Nat) : Int); let C : Int := (chooseNat (r' + 1) (m + 1) : Int)
    have hD : ((m + 2 : Nat) : Int) = x + 1 := Int.natCast_succ (m + 1)
    have hDp1 : ((m + 3 : Nat) : Int) = (x + 1) + 1 := by rw [Int.natCast_succ, hD]
    have hab1 : R * (chooseNat r' m : Int) = x * C := by simpa only [Int.natCast_mul, R, x, C] using congrArg (fun n : Nat => (n : Int)) (chooseNat_absorb_left r' m)
    have hab2 : (x + 1) * (chooseNat (r' + 1) (m + 2) : Int) = (R - x) * C := by simpa only [hD, R, x, C] using chooseNat_absorb_right_int (r' + 1) (m + 1)
    have hT1 : (2 : Int) * (triNum (m + 2) : Int) = (x + 1) * ((x + 1) + 1) := by rw [two_mul_triNum_int (m + 2), hD]
    have hT0 : (2 : Int) * (triNum (m + 1) : Int) = x * (x + 1) := two_mul_triNum_int (m + 1)
    change 2 * R * ((triNum (m + 2) : Int) * (chooseNat r' m : Int) - ((triNum (m + 2) : Int) - 1) * C +
        (triNum (m + 1) : Int) * (chooseNat (r' + 1) (m + 2) : Int)) = (x * (R - ((m + 2 : Nat) : Int)) * (R - ((m + 3 : Nat) : Int))) * C
    rw [Int.mul_add, Int.mul_sub]
    have ht1 : 2 * R * ((triNum (m + 2) : Int) * (chooseNat r' m : Int)) = (x * ((x + 1) * ((x + 1) + 1))) * C := by
      calc 2 * R * ((triNum (m + 2) : Int) * (chooseNat r' m : Int)) = (2 * (triNum (m + 2) : Int)) * (R * (chooseNat r' m : Int)) := by simp only [Int.mul_assoc, Int.mul_left_comm]
        _ = (x * ((x + 1) * ((x + 1) + 1))) * C := by rw [hT1, hab1]; simp only [Int.mul_assoc, Int.mul_left_comm]
    have ht2 : 2 * R * (((triNum (m + 2) : Int) - 1) * C) = (R * ((x + 1) * ((x + 1) + 1) - 2)) * C := by
      rw [← Int.mul_assoc, Int.mul_comm 2 R, Int.mul_assoc R 2, Int.mul_sub, Int.mul_one, hT1]
    have ht3 : 2 * R * ((triNum (m + 1) : Int) * (chooseNat (r' + 1) (m + 2) : Int)) = (R * (x * (R - x))) * C := by
      rw [Int.mul_comm 2 R, Int.mul_assoc R 2, ← Int.mul_assoc 2 (triNum (m + 1) : Int), hT0, Int.mul_assoc x (x + 1), hab2, ← Int.mul_assoc x (R - x) C, ← Int.mul_assoc R]
    rw [ht1, ht2, ht3, ← Int.sub_mul, ← Int.add_mul, core_poly_identity R x, hD, hDp1]

private theorem int_consec_prod_nonneg (a : Int) : 0 ≤ a * (a - 1) := by
  match a with
  | Int.ofNat 0 => exact Int.le_refl 0
  | Int.ofNat (n + 1) =>
    have hs : Int.ofNat (n + 1) - 1 = Int.ofNat n := by change ((n + 1 : Nat) : Int) - 1 = (n : Int); rw [Int.natCast_succ, Int.add_sub_cancel]
    rw [hs]; exact Int.mul_nonneg (Int.natCast_nonneg (n + 1)) (Int.natCast_nonneg n)
  | Int.negSucc n => change 0 ≤ Int.ofNat ((n + 1) * (n + 2)); exact Int.natCast_nonneg _

theorem geodeCoreB_nonneg (d r' : Nat) (hd : 2 ≤ d) : 0 ≤ geodeCoreB d (r' + 1) := by
  have hprod : 0 ≤ (((r' + 1 : Nat) : Int) - (d : Int)) * (((r' + 1 : Nat) : Int) - ((d + 1 : Nat) : Int)) := by
    rw [Int.natCast_succ d, ← Int.sub_sub]; exact int_consec_prod_nonneg (((r' + 1 : Nat) : Int) - (d : Int))
  have hrhs : 0 ≤ 2 * ((r' + 1 : Nat) : Int) * geodeCoreB d (r' + 1) := by
    rw [geodeCoreB_master_factorization d r' hd, Int.mul_assoc ((d - 1 : Nat) : Int)]
    exact Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg (d - 1)) hprod) (Int.natCast_nonneg (chooseNat (r' + 1) (d - 1)))
  have hpos : 2 * ((r' + 1 : Nat) : Int) = ((2 * r' + 1 + 1 : Nat) : Int) := by
    have hc := congrArg (fun n : Nat => (n : Int)) (Nat.mul_add 2 r' 1); simp only [Int.natCast_mul] at hc; exact hc
  rw [hpos] at hrhs
  cases hb : geodeCoreB d (r' + 1) with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc n =>
    rw [hb] at hrhs
    have hmul := Int.mul_lt_mul_of_pos_left (Int.negSucc_lt_zero n) (Int.natCast_pos.mpr (Nat.succ_pos (2 * r' + 1)))
    rw [Int.mul_zero] at hmul; exact False.elim (Int.not_le.mpr hmul hrhs)

theorem triangularGeodeZ_odd_le_indicator (d : Nat) (hd : 2 ≤ d) (hodd : d % 2 = 1) (r : Nat) :
    triangularGeodeZ d r ≤ if r = 0 then (triNum d : Int) else 0 := by
  cases r with
  | zero => change triangularGeodeZ d 0 ≤ (triNum d : Int); rw [triangularGeodeZ_zero d hd]; exact Int.le_refl _
  | succ r' =>
    rw [ite_succ_eq_zero, triangularGeodeZ_succ_eq_altSign_mul_core d r' hd]
    have hsign : altSign d = -1 := by unfold altSign; rw [hodd]; rfl
    rw [hsign, Int.neg_mul, Int.one_mul]; exact Int.neg_nonpos_of_nonneg (geodeCoreB_nonneg d r' hd)
theorem triangularGeodeZ_even_ge_indicator (d : Nat) (hd : 2 ≤ d) (heven : d % 2 = 0) (r : Nat) :
    triangularGeodeZ d r ≥ if r = 0 then (triNum d : Int) else 0 := by
  cases r with
  | zero => change (triNum d : Int) ≤ triangularGeodeZ d 0; rw [triangularGeodeZ_zero d hd]; exact Int.le_refl _
  | succ r' =>
    rw [ite_succ_eq_zero, triangularGeodeZ_succ_eq_altSign_mul_core d r' hd]
    have hsign : altSign d = 1 := by unfold altSign; rw [heven]; rfl
    rw [hsign, Int.one_mul]; exact geodeCoreB_nonneg d r' hd

/-! ## (b) Finite-Population Lifting & Explicit Corollaries (`d = 3, 4, 5, 6, 7`) -/

def sumList : List Int → Int | [] => 0 | x :: xs => x + sumList xs
def popMomentZ (xs : List Nat) (k : Nat) : Int := sumList (xs.map (fun r => (chooseNat r k : Int)))
def survivorCount : List Nat → Nat | [] => 0 | r :: xs => (if r = 0 then 1 else 0) + survivorCount xs
def geodeMomentEvalZ (d : Nat) (xs : List Nat) : Int :=
  (triNum d : Int) * sumRange (fun k => altSign k * popMomentZ xs k) (d - 1) +
    altSign (d - 1) * ((triNum d : Int) - 1) * popMomentZ xs (d - 1) +
    altSign d * (triNum (d - 1) : Int) * popMomentZ xs d

private theorem sumRange_zero (n : Nat) : sumRange (fun _ => (0 : Int)) n = 0 := by
  induction n with | zero => rfl | succ _ ih => simp only [sumRange, ih, Int.add_zero]
private theorem sumRange_add (f g : Nat → Int) (n : Nat) :
    sumRange (fun k => f k + g k) n = sumRange f n + sumRange g n := by
  induction n with | zero => rfl | succ _ ih => simp only [sumRange, ih, Int.add_assoc, Int.add_left_comm]

theorem geodeMomentEvalZ_eq_sumList (d : Nat) (xs : List Nat) :
    geodeMomentEvalZ d xs = sumList (xs.map (triangularGeodeZ d)) := by
  induction xs with
  | nil => unfold geodeMomentEvalZ popMomentZ; simp only [List.map_nil, sumList, Int.mul_zero, sumRange_zero, Int.add_zero]
  | cons r rs ih =>
    simp only [List.map_cons, sumList, ← ih]; unfold geodeMomentEvalZ triangularGeodeZ
    have hpop : ∀ k, popMomentZ (r :: rs) k = (chooseNat r k : Int) + popMomentZ rs k := fun _ => rfl
    have hsum : sumRange (fun k => altSign k * popMomentZ (r :: rs) k) (d - 1) =
        sumRange (fun k => altSign k * (chooseNat r k : Int)) (d - 1) + sumRange (fun k => altSign k * popMomentZ rs k) (d - 1) := by
      rw [← sumRange_add]; congr 1; funext k; rw [hpop k, Int.mul_add]
    rw [hsum, hpop (d - 1), hpop d, Int.mul_add, Int.mul_add, Int.mul_add]; simp only [Int.add_assoc, Int.add_comm, Int.add_left_comm]

private theorem sumList_map_le {α : Type} (f g : α → Int) (h : ∀ a, f a ≤ g a) :
    ∀ xs : List α, sumList (xs.map f) ≤ sumList (xs.map g)
  | [] => Int.le_refl 0
  | x :: xs => Int.add_le_add (h x) (sumList_map_le f g h xs)
private theorem sumList_indicator_eq (c : Int) (xs : List Nat) :
    sumList (xs.map (fun r => if r = 0 then c else 0)) = c * (survivorCount xs : Int) := by
  induction xs with
  | nil => change (0 : Int) = c * 0; rw [Int.mul_zero]
  | cons r rs ih =>
    simp only [List.map_cons, sumList, survivorCount, ih, Int.natCast_add]
    cases r with
    | zero => change c + c * (survivorCount rs : Int) = c * (1 + (survivorCount rs : Int)); rw [Int.mul_add, Int.mul_one]
    | succ r' => rw [ite_succ_eq_zero, ite_succ_eq_zero]; change 0 + _ = c * (0 + _); rw [Int.zero_add, Int.zero_add]
theorem triangularGeode_pop_odd_lower (d : Nat) (hd : 2 ≤ d) (hodd : d % 2 = 1) (xs : List Nat) :
    geodeMomentEvalZ d xs ≤ (triNum d : Int) * (survivorCount xs : Int) := by
  rw [geodeMomentEvalZ_eq_sumList, ← sumList_indicator_eq (triNum d : Int) xs]
  exact sumList_map_le _ _ (triangularGeodeZ_odd_le_indicator d hd hodd) xs
theorem triangularGeode_pop_even_upper (d : Nat) (hd : 2 ≤ d) (heven : d % 2 = 0) (xs : List Nat) :
    (triNum d : Int) * (survivorCount xs : Int) ≤ geodeMomentEvalZ d xs := by
  rw [geodeMomentEvalZ_eq_sumList, ← sumList_indicator_eq (triNum d : Int) xs]
  exact sumList_map_le _ _ (triangularGeodeZ_even_ge_indicator d hd heven) xs

theorem geode_d3_lower (xs : List Nat) :
    6 * (popMomentZ xs 0 - popMomentZ xs 1) + 5 * popMomentZ xs 2 - 3 * popMomentZ xs 3 ≤ 6 * (survivorCount xs : Int) := by
  have h := triangularGeode_pop_odd_lower 3 (Nat.le_add_right 2 1) rfl xs
  change 6 * (0 + 1 * popMomentZ xs 0 + -1 * popMomentZ xs 1) + 5 * popMomentZ xs 2 + (-3) * popMomentZ xs 3 ≤ _ at h
  simp only [Int.zero_add, Int.one_mul, Int.neg_mul, ← Int.sub_eq_add_neg] at h; exact h
theorem geode_d5_lower (xs : List Nat) :
    15 * (popMomentZ xs 0 - popMomentZ xs 1 + popMomentZ xs 2 - popMomentZ xs 3) +
      14 * popMomentZ xs 4 - 10 * popMomentZ xs 5 ≤ 15 * (survivorCount xs : Int) := by
  have h := triangularGeode_pop_odd_lower 5 (Nat.le_add_right 2 3) rfl xs
  change 15 * (0 + 1 * popMomentZ xs 0 + -1 * popMomentZ xs 1 + 1 * popMomentZ xs 2 + -1 * popMomentZ xs 3) +
      14 * popMomentZ xs 4 + (-10) * popMomentZ xs 5 ≤ _ at h
  simp only [Int.zero_add, Int.one_mul, Int.neg_mul, ← Int.sub_eq_add_neg] at h; exact h
theorem geode_d7_lower (xs : List Nat) :
    28 * (popMomentZ xs 0 - popMomentZ xs 1 + popMomentZ xs 2 - popMomentZ xs 3 +
        popMomentZ xs 4 - popMomentZ xs 5) + 27 * popMomentZ xs 6 - 21 * popMomentZ xs 7 ≤ 28 * (survivorCount xs : Int) := by
  have h := triangularGeode_pop_odd_lower 7 (Nat.le_add_right 2 5) rfl xs
  change 28 * (0 + 1 * popMomentZ xs 0 + -1 * popMomentZ xs 1 + 1 * popMomentZ xs 2 + -1 * popMomentZ xs 3 +
      1 * popMomentZ xs 4 + -1 * popMomentZ xs 5) + 27 * popMomentZ xs 6 + (-21) * popMomentZ xs 7 ≤ _ at h
  simp only [Int.zero_add, Int.one_mul, Int.neg_mul, ← Int.sub_eq_add_neg] at h; exact h
theorem geode_d4_upper (xs : List Nat) :
    10 * (survivorCount xs : Int) ≤
      10 * (popMomentZ xs 0 - popMomentZ xs 1 + popMomentZ xs 2) - 9 * popMomentZ xs 3 + 6 * popMomentZ xs 4 := by
  have h := triangularGeode_pop_even_upper 4 (Nat.le_add_right 2 2) rfl xs
  change _ ≤ 10 * (0 + 1 * popMomentZ xs 0 + -1 * popMomentZ xs 1 + 1 * popMomentZ xs 2) + (-9) * popMomentZ xs 3 + 6 * popMomentZ xs 4 at h
  simp only [Int.zero_add, Int.one_mul, Int.neg_mul, ← Int.sub_eq_add_neg] at h; exact h
theorem geode_d6_upper (xs : List Nat) :
    21 * (survivorCount xs : Int) ≤
      21 * (popMomentZ xs 0 - popMomentZ xs 1 + popMomentZ xs 2 - popMomentZ xs 3 + popMomentZ xs 4) -
        20 * popMomentZ xs 5 + 15 * popMomentZ xs 6 := by
  have h := triangularGeode_pop_even_upper 6 (Nat.le_add_right 2 4) rfl xs
  change _ ≤ 21 * (0 + 1 * popMomentZ xs 0 + -1 * popMomentZ xs 1 + 1 * popMomentZ xs 2 + -1 * popMomentZ xs 3 + 1 * popMomentZ xs 4) +
      (-20) * popMomentZ xs 5 + 15 * popMomentZ xs 6 at h
  simp only [Int.zero_add, Int.one_mul, Int.neg_mul, ← Int.sub_eq_add_neg] at h; exact h

/-! ## (c) Universal `k`-Arm Difference-Set Lift -/

def allZero (rs : List Nat) : Prop := ∀ r ∈ rs, r = 0
def allZeroBool : List Nat → Bool | [] => true | r :: rs => (r == 0) && allZeroBool rs
def listSum : List Nat → Nat | [] => 0 | r :: rs => r + listSum rs
def kArmSurvivorCount : List (List Nat) → Nat | [] => 0 | rs :: xss => (if allZeroBool rs then 1 else 0) + kArmSurvivorCount xss

theorem allZero_iff_listSum_eq_zero (rs : List Nat) : allZero rs ↔ listSum rs = 0 := by
  induction rs with
  | nil => exact ⟨fun _ => rfl, fun _ _ h => nomatch h⟩
  | cons r rs ih =>
    refine ⟨fun h => ?_, fun h x hx => ?_⟩
    · simp only [listSum, h r List.mem_cons_self, ih.mp (fun x hx => h x (List.mem_cons_of_mem r hx))]
    · have hp := Nat.add_eq_zero_iff.mp h; cases hx with | head => exact hp.1 | tail _ hm => exact ih.mpr hp.2 x hm
theorem allZeroBool_eq_true_iff (rs : List Nat) : allZeroBool rs = true ↔ allZero rs := by
  induction rs with
  | nil => exact Iff.intro (fun _ _ h => nomatch h) (fun _ => rfl)
  | cons r rs ih =>
    refine ⟨fun h x hx => ?_, fun h => ?_⟩
    · have hb := Bool.and_eq_true_iff.mp h; cases hx with | head => exact Nat.eq_of_beq_eq_true hb.1 | tail _ hm => exact ih.mp hb.2 x hm
    · simp only [allZeroBool, h r List.mem_cons_self, ih.mpr (fun x hx => h x (List.mem_cons_of_mem r hx)), beq_self_eq_true, Bool.and_self]
theorem kArmSurvivorCount_eq_survivorCount_map (xss : List (List Nat)) :
    kArmSurvivorCount xss = survivorCount (xss.map listSum) := by
  induction xss with
  | nil => rfl
  | cons rs xss ih =>
    simp only [kArmSurvivorCount, List.map_cons, survivorCount, ih]
    cases hb : allZeroBool rs with
    | true => rw [(allZero_iff_listSum_eq_zero rs).mp ((allZeroBool_eq_true_iff rs).mp hb)]; rfl
    | false =>
      cases hs : listSum rs with
      | zero => have ht := (allZeroBool_eq_true_iff rs).mpr ((allZero_iff_listSum_eq_zero rs).mpr hs); rw [hb] at ht; exact False.elim (Bool.false_ne_true ht)
      | succ n => rw [ite_succ_eq_zero n]; rfl
theorem kArm_difference_set_odd_lower (d : Nat) (hd : 2 ≤ d) (hodd : d % 2 = 1) (xss : List (List Nat)) :
    geodeMomentEvalZ d (xss.map listSum) ≤ (triNum d : Int) * (kArmSurvivorCount xss : Int) := by
  rw [kArmSurvivorCount_eq_survivorCount_map]; exact triangularGeode_pop_odd_lower d hd hodd (xss.map listSum)
theorem kArm_difference_set_even_upper (d : Nat) (hd : 2 ≤ d) (heven : d % 2 = 0) (xss : List (List Nat)) :
    (triNum d : Int) * (kArmSurvivorCount xss : Int) ≤ geodeMomentEvalZ d (xss.map listSum) := by
  rw [kArmSurvivorCount_eq_survivorCount_map]; exact triangularGeode_pop_even_upper d hd heven (xss.map listSum)

/-! ## (d) Cubic Geode Indicator Closure & `28-M2a1` Bundle -/

/-- Rank-cap-free cubic Geode polynomial `(1 - r) * (3 - r) * (4 - r)` in `Int`. -/
def cubicGeodePolyZ (r : Nat) : Int := (1 - (r : Int)) * (3 - (r : Int)) * (4 - (r : Int))

theorem cubicGeodePolyZ_eq_two_mul_geode3 (r : Nat) : cubicGeodePolyZ r = 2 * triangularGeodeZ 3 r := by
  cases r with
  | zero => rfl
  | succ r' =>
    have hfac := geodeCoreB_master_factorization 3 r' (Nat.le_add_right 2 1)
    have htr := triangularGeodeZ_succ_eq_altSign_mul_core 3 r' (Nat.le_add_right 2 1)
    have hs3 : altSign 3 = -1 := rfl
    have hc2 : (2 : Int) * (chooseNat (r' + 1) 2 : Int) = (((r' + 1 : Nat) : Int) - 1) * ((r' + 1 : Nat) : Int) := by
      have h := chooseNat_absorb_right_int (r' + 1) 1; rw [chooseNat_one] at h; exact h
    let R : Int := ((r' + 1 : Nat) : Int)
    have hmul : R * cubicGeodePolyZ (r' + 1) = R * (2 * triangularGeodeZ 3 (r' + 1)) := by
      rw [htr, hs3, Int.neg_mul, Int.one_mul, Int.mul_neg, Int.mul_neg, ← Int.mul_assoc, Int.mul_comm R 2, hfac]
      change R * ((1 - R) * (3 - R) * (4 - R)) = -(2 * (R - 3) * (R - 4) * (chooseNat (r' + 1) 2 : Int))
      have hre : 2 * (R - 3) * (R - 4) * (chooseNat (r' + 1) 2 : Int) = (R - 3) * (R - 4) * (2 * (chooseNat (r' + 1) 2 : Int)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm]
      rw [hre, hc2, ← Int.neg_sub 1 R, ← Int.neg_sub 3 R, ← Int.neg_sub 4 R]
      simp only [Int.mul_neg, Int.neg_neg, Int.mul_assoc, Int.mul_comm]; rfl
    exact Int.eq_of_mul_eq_mul_left (fun h0 => Nat.succ_ne_zero r' (Int.ofNat.inj h0)) hmul

theorem cubicGeode_le_indicator_proved (r : Nat) : cubicGeodePolyZ r ≤ if r = 0 then 12 else 0 := by
  have h2 : (0 : Int) ≤ 2 := Int.natCast_nonneg 2
  have hmul := Int.mul_le_mul_of_nonneg_left (triangularGeodeZ_odd_le_indicator 3 (Nat.le_add_right 2 1) rfl r) h2
  rw [← cubicGeodePolyZ_eq_two_mul_geode3 r] at hmul
  cases r with
  | zero => exact hmul
  | succ r' => rw [ite_succ_eq_zero] at hmul ⊢; rw [Int.mul_zero] at hmul; exact hmul

/-- Summary bundle for `28-M2a1`: Universal Triangular Geode sign laws, finite-population &
    `k`-arm lifts, and cubic indicator closure. -/
def UniversalTriangularGeodeBundle : Prop :=
  (∀ d : Nat, 2 ≤ d → d % 2 = 1 → ∀ r : Nat, triangularGeodeZ d r ≤ if r = 0 then (triNum d : Int) else 0) ∧
  (∀ d : Nat, 2 ≤ d → d % 2 = 0 → ∀ r : Nat, triangularGeodeZ d r ≥ if r = 0 then (triNum d : Int) else 0) ∧
  (∀ d : Nat, 2 ≤ d → d % 2 = 1 → ∀ xs : List Nat, geodeMomentEvalZ d xs ≤ (triNum d : Int) * (survivorCount xs : Int)) ∧
  (∀ d : Nat, 2 ≤ d → d % 2 = 0 → ∀ xs : List Nat, (triNum d : Int) * (survivorCount xs : Int) ≤ geodeMomentEvalZ d xs) ∧
  (∀ d : Nat, 2 ≤ d → d % 2 = 1 → ∀ xss : List (List Nat), geodeMomentEvalZ d (xss.map listSum) ≤ (triNum d : Int) * (kArmSurvivorCount xss : Int)) ∧
  (∀ d : Nat, 2 ≤ d → d % 2 = 0 → ∀ xss : List (List Nat), (triNum d : Int) * (kArmSurvivorCount xss : Int) ≤ geodeMomentEvalZ d (xss.map listSum)) ∧
  (∀ r : Nat, cubicGeodePolyZ r = 2 * triangularGeodeZ 3 r) ∧
  (∀ r : Nat, cubicGeodePolyZ r ≤ if r = 0 then 12 else 0)

theorem universal_triangular_geode_bundle : UniversalTriangularGeodeBundle :=
  ⟨triangularGeodeZ_odd_le_indicator, triangularGeodeZ_even_ge_indicator,
   triangularGeode_pop_odd_lower, triangularGeode_pop_even_upper,
   kArm_difference_set_odd_lower, kArm_difference_set_even_upper,
   cubicGeodePolyZ_eq_two_mul_geode3, cubicGeode_le_indicator_proved⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.UniversalTriangularGeodeBridge
