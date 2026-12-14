module

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.QuarticGeodeStepAndFussCatalanBridge

@[expose] public section

/-! # Run 27 (`28-M1c`) — Depth-2 Factored Quartic Geode Step & Ternary Cubic Fuss-Catalan Bridge
Zero-import pure `Init`-core Lean 4.36 (`[propext]`-only) port of `CrystalCaverns.QuarticGeodeStep`:
1. Depth-2 factored quartic Geode `O(h0^4)` cancellation over any `PureCommRing` and cleared `Int`;
2. Pure-`Nat` Pascal binomial absorption and the exact ternary cubic Fuss-Catalan 3-op ratio law. -/

/-- Minimal standalone commutative ring interface over `Init` core. -/
class PureCommRing (R : Type) extends Add R, Mul R, Neg R, Sub R where
  zero : R
  one : R
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, zero + a = a
  add_neg_cancel : ∀ a : R, a + -a = zero
  sub_eq_add_neg : ∀ a b : R, a - b = a + -b
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, one * a = a
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c

instance (priority := low) {R : Type} [PureCommRing R] : OfNat R 0 := ⟨PureCommRing.zero⟩
instance (priority := low) {R : Type} [PureCommRing R] : OfNat R 1 := ⟨PureCommRing.one⟩
instance : PureCommRing Int where
  zero := 0; one := 1; add_assoc := Int.add_assoc; add_comm := Int.add_comm; zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg; sub_eq_add_neg := fun _ _ => Int.sub_eq_add_neg
  mul_assoc := Int.mul_assoc; mul_comm := Int.mul_comm; one_mul := Int.one_mul; mul_add := Int.mul_add

section RingOps
variable {R : Type} [PureCommRing R]
open PureCommRing

private theorem r_zero_add (a : R) : 0 + a = a := zero_add a
private theorem r_one_mul (a : R) : 1 * a = a := one_mul a
private theorem r_add_neg (a : R) : a + -a = 0 := add_neg_cancel a
private theorem r_add_zero (a : R) : a + 0 = a := by rw [add_comm, r_zero_add]
private theorem r_mul_one (a : R) : a * 1 = a := by rw [mul_comm, r_one_mul]
private theorem r_add_mul (a b c : R) : (a + b) * c = a * c + b * c := by rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]
private theorem r_add_left_comm (a b c : R) : a + (b + c) = b + (a + c) := by rw [← add_assoc, add_comm a b, add_assoc]
private theorem r_mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by rw [← mul_assoc, mul_comm a b, mul_assoc]
private theorem r_eq_neg {x y : R} (h : x + y = 0) : y = -x := by rw [← r_zero_add y, ← r_add_neg x, add_comm x (-x), add_assoc, h, r_add_zero]
private theorem r_neg_add (a b : R) : -(a + b) = -a + -b := (r_eq_neg (by rw [add_assoc, r_add_left_comm b (-a) (-b), ← add_assoc a (-a), r_add_neg, r_zero_add, r_add_neg])).symm
private theorem r_sub_add_left (a b : R) : a - (a + b) = -b := by rw [sub_eq_add_neg, r_neg_add, ← add_assoc, r_add_neg, r_zero_add]
private theorem r_mul_zero (a : R) : a * 0 = 0 := by
  have h := congrArg (-(a * 0) + ·) (show a * 0 + a * 0 = a * 0 + 0 by rw [← mul_add, r_zero_add, r_add_zero])
  rw [← add_assoc, ← add_assoc, add_comm (-(a * 0)) (a * 0), r_add_neg, r_zero_add, r_zero_add] at h; exact h
private theorem r_mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, mul_add, r_eq_neg (by rw [← mul_add, r_add_neg, r_mul_zero] : a * c + a * -c = 0), ← sub_eq_add_neg]
private theorem r_sq_add (a b : R) : (a + b) * (a + b) = a * a + (1 + 1) * a * b + b * b := by rw [r_add_mul, mul_add, mul_add, mul_comm b a, ← add_assoc, add_assoc (a * a), r_add_mul 1 1 a, r_one_mul, r_add_mul a a b]
private theorem r_cu_add (a b : R) : (a + b) * ((a + b) * (a + b)) =
    a * (a * a) + ((1 + 1 + 1) * (a * a) * b + (1 + 1 + 1) * a * (b * b) + b * (b * b)) := by
  rw [r_sq_add, r_add_mul, mul_add, mul_add, mul_add, mul_add]
  have h1 : a * ((1 + 1) * a * b) + b * (a * a) = (1 + 1 + 1) * (a * a) * b := by rw [r_add_mul (1 + 1) 1 (a * a), r_one_mul, r_add_mul ((1 + 1) * (a * a))]; congr 1 <;> simp only [mul_assoc, mul_comm, r_mul_left_comm]
  have h2 : a * (b * b) + b * ((1 + 1) * a * b) = (1 + 1 + 1) * a * (b * b) := by rw [r_add_mul (1 + 1) 1 a, r_one_mul, r_add_mul ((1 + 1) * a), add_comm]; congr 1 <;> simp only [mul_assoc, mul_comm, r_mul_left_comm]
  rw [← h1, ← h2]; simp only [add_assoc, add_comm, r_add_left_comm]
private theorem r_add6 (z a b c d e f : R) : z + (a + b + c + d) + (e + f) = (z + (a + b + e)) + (c + d + f) := by simp only [add_comm, r_add_left_comm]

/-- Depth-2 factored quartic correction `u`, step `hQuartic`, and weighted-degree `>= 3` remainder `R4`. -/
def uQuartic (t2 t3 : R) : R := t2 * (1 + (1 + 1) * t2) + t3
def hQuartic (h0 t2 t3 : R) : R := h0 * (1 + uQuartic t2 t3)
def quarticRemainderR4 (t2 t3 : R) : R :=
  let u := uQuartic t2 t3
  (1 + 1) * t2 * ((1 + 1) * t2 * t2 + t3) + t2 * (u * u) +
    t3 * ((1 + 1 + 1) * u + (1 + 1 + 1) * (u * u) + u * (u * u))

private theorem quartic_homog_cancellation (s t2 t3 : R) :
    let s2 := s * s; let s3 := s * s2; let d := s2 * s2; let u := t2 * s2 + (1 + 1) * t2 * t2 + t3 * s; let w := d + u
    s3 * (d * (d * d)) - s3 * (d * d) * w + t2 * s * d * (w * w) + t3 * (w * (w * w)) =
      (1 + 1) * t2 * s * (d * d) * ((1 + 1) * t2 * t2 + t3 * s) + t2 * s * d * (u * u) +
        t3 * ((1 + 1 + 1) * (d * d) * u + (1 + 1 + 1) * d * (u * u) + u * (u * u)) := by
  intro s2 s3 d u w
  have h1 : s3 * (d * (d * d)) - s3 * (d * d) * w = -(s3 * (d * d) * u) := by rw [show s3 * (d * (d * d)) = s3 * (d * d) * d by simp only [mul_comm, r_mul_left_comm], show w = d + u from rfl, mul_add, r_sub_add_left]
  have h2 : t2 * s * d * (w * w) = s3 * (d * d) * (t2 * s2) + s3 * (d * d) * ((1 + 1) * t2 * t2) +
      (1 + 1) * t2 * s * (d * d) * ((1 + 1) * t2 * t2 + t3 * s) + t2 * s * d * (u * u) := by
    rw [show w = d + u from rfl, r_sq_add, mul_add, mul_add]
    have ha : t2 * s * d * (d * d) = s3 * (d * d) * (t2 * s2) := by simp only [d, s3, mul_comm, r_mul_left_comm]
    have hb : t2 * s * d * ((1 + 1) * d * u) = s3 * (d * d) * ((1 + 1) * t2 * t2) + (1 + 1) * t2 * s * (d * d) * ((1 + 1) * t2 * t2 + t3 * s) := by
      rw [show t2 * s * d * ((1 + 1) * d * u) = (1 + 1) * t2 * s * (d * d) * u by simp only [mul_assoc, mul_comm, r_mul_left_comm],
        show u = t2 * s2 + ((1 + 1) * t2 * t2 + t3 * s) from add_assoc _ _ _, mul_add]; congr 1; simp only [s3, mul_assoc, mul_comm, r_mul_left_comm]
    rw [ha, hb]; simp only [add_assoc]
  have h3 : t3 * (w * (w * w)) = s3 * (d * d) * (t3 * s) + t3 * ((1 + 1 + 1) * (d * d) * u + (1 + 1 + 1) * d * (u * u) + u * (u * u)) := by rw [show w = d + u from rfl, r_cu_add, mul_add]; congr 1; simp only [d, s3, s2, mul_comm, r_mul_left_comm]
  have hc : -(s3 * (d * d) * u) + (s3 * (d * d) * (t2 * s2) + s3 * (d * d) * ((1 + 1) * t2 * t2) + s3 * (d * d) * (t3 * s)) = 0 := by rw [← mul_add, ← mul_add, add_comm (-_), r_add_neg]
  rw [h1, h2, h3, r_add6, hc, r_zero_add]
theorem quartic_unit_cancellation (t2 t3 : R) :
    1 - (1 + uQuartic t2 t3) + t2 * ((1 + uQuartic t2 t3) * (1 + uQuartic t2 t3)) +
      t3 * ((1 + uQuartic t2 t3) * ((1 + uQuartic t2 t3) * (1 + uQuartic t2 t3))) = quarticRemainderR4 t2 t3 := by
  have hu : t2 + (1 + 1) * t2 * t2 + t3 = uQuartic t2 t3 := by unfold uQuartic; rw [mul_add, r_mul_one, r_mul_left_comm t2 (1 + 1) t2, mul_assoc]
  simpa only [r_one_mul, r_mul_one, hu, quarticRemainderR4] using quartic_homog_cancellation (1 : R) t2 t3
theorem quartic_geode_step_cancellation (c0 c1 c2 c3 q : R) (hq : q * c1 = 1) :
    let h0 := c0 * q; let t2 := h0 * c2 * q; let t3 := h0 * h0 * c3 * q; let h := hQuartic h0 t2 t3
    c0 - c1 * h + c2 * (h * h) + c3 * (h * (h * h)) = c1 * h0 * quarticRemainderR4 t2 t3 := by
  intro h0 t2 t3 h; let w := 1 + uQuartic t2 t3
  have h0_eq : c0 = c1 * h0 * 1 := by dsimp only [h0]; rw [r_mul_one, r_mul_left_comm c1 c0 q, mul_comm c1 q, hq, r_mul_one]
  have h1_eq : c1 * h = c1 * h0 * w := by rw [show h = h0 * w from rfl, ← mul_assoc]
  have h2_eq : c2 * (h * h) = c1 * h0 * (t2 * (w * w)) := by rw [← r_one_mul (c2 * (h * h)), ← hq]; dsimp only [h, hQuartic, t2, w]; simp only [mul_assoc, mul_comm, r_mul_left_comm]
  have h3_eq : c3 * (h * (h * h)) = c1 * h0 * (t3 * (w * (w * w))) := by rw [← r_one_mul (c3 * (h * (h * h))), ← hq]; dsimp only [h, hQuartic, t3, w]; simp only [mul_assoc, mul_comm, r_mul_left_comm]
  rw [h0_eq, h1_eq, h2_eq, h3_eq, ← r_mul_sub, ← mul_add, ← mul_add, quartic_unit_cancellation]
end RingOps

/-- Cleared-denominator integer corollary (`c1^15` scaling, zero division, explicit `c0^4` factor). -/
theorem quartic_geode_step_int_cleared (c0 c1 c2 c3 : Int) :
    let s2 := c1 * c1; let d := s2 * s2; let v := c2 * s2 + 2 * c0 * c2 * c2 + c0 * c3 * c1; let hNum := c0 * (d + c0 * v)
    c0 * (c1 * s2 * (d * (d * d))) - (c1 * s2 * (d * d)) * hNum + c2 * (c1 * d) * (hNum * hNum) + c3 * (hNum * (hNum * hNum)) =
      (c0 * c0 * c0 * c0) * (2 * c2 * c1 * (d * d) * (2 * c2 * c2 + c3 * c1) + c2 * c1 * d * (v * v) +
        c3 * v * (3 * (d * d) + 3 * d * (c0 * v) + (c0 * v) * (c0 * v))) := by
  intro s2 d v hNum; let u := c0 * c2 * s2 + 2 * (c0 * c2) * (c0 * c2) + c0 * c0 * c3 * c1; let w := d + u
  have hm : c0 * (c1 * s2 * (d * (d * d)) - c1 * s2 * (d * d) * w + c0 * c2 * c1 * d * (w * w) + c0 * c0 * c3 * (w * (w * w))) =
      c0 * (2 * (c0 * c2) * c1 * (d * d) * (2 * (c0 * c2) * (c0 * c2) + c0 * c0 * c3 * c1) + c0 * c2 * c1 * d * (u * u) +
        c0 * c0 * c3 * (3 * (d * d) * u + 3 * d * (u * u) + u * (u * u))) := congrArg (c0 * ·) (quartic_homog_cancellation c1 (c0 * c2) (c0 * c0 * c3))
  have hu : u = c0 * v := by dsimp only [u, v]; rw [Int.mul_add, Int.mul_add]; simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have hl : c0 * (c1 * s2 * (d * (d * d)) - c1 * s2 * (d * d) * w + c0 * c2 * c1 * d * (w * w) + c0 * c0 * c3 * (w * (w * w))) =
      c0 * (c1 * s2 * (d * (d * d))) - (c1 * s2 * (d * d)) * hNum + c2 * (c1 * d) * (hNum * hNum) + c3 * (hNum * (hNum * hNum)) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_sub]; dsimp only [hNum, w]; rw [hu]; simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [← hl, hm, hu]; simp only [Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- Pure `Nat` binomial coefficient via Pascal recursion and absorption identities. -/
def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)
private theorem chooseNat_one (n : Nat) : chooseNat n 1 = n := by
  induction n with | zero => rfl | succ n ih => change chooseNat n 0 + chooseNat n 1 = n + 1; rw [chooseNat, ih, Nat.add_comm]
private theorem chooseNat_absorb_left (r k : Nat) : (r + 1) * chooseNat r k = (k + 1) * chooseNat (r + 1) (k + 1) := by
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
private theorem chooseNat_absorb_right_nat (r k : Nat) :
    (k + 1) * chooseNat r (k + 1) + k * chooseNat r k = r * chooseNat r k := by
  cases r with
  | zero => cases k with | zero => rfl | succ _ => simp only [chooseNat, Nat.mul_zero, Nat.add_zero]
  | succ r' =>
    cases k with
    | zero => rw [Nat.zero_add, Nat.one_mul, chooseNat_one, Nat.zero_mul, Nat.add_zero, chooseNat, Nat.mul_one]
    | succ k' => rw [← chooseNat_absorb_left r' (k' + 1), ← chooseNat_absorb_left r' k', ← Nat.mul_add, Nat.add_comm (chooseNat r' (k' + 1))]; rfl

/-- Ternary cubic Fuss-Catalan number `F_3(n) = C(3n, n) / (2n + 1)` and exact 3-op ratio laws. -/
def fussCatalan3 (n : Nat) : Nat := chooseNat (3 * n) n / (2 * n + 1)
private theorem chooseNat_step_up (d k : Nat) : (d + k + 1) * chooseNat (d + k) k = (d + 1) * chooseNat (d + k + 1) k := by
  have h2 := chooseNat_absorb_right_nat (d + k + 1) k
  rw [← chooseNat_absorb_left (d + k) k, show (d + k + 1) * chooseNat (d + k + 1) k = (d + 1) * chooseNat (d + k + 1) k + k * chooseNat (d + k + 1) k by rw [Nat.add_right_comm d k 1, Nat.add_mul]] at h2
  exact Nat.add_right_cancel h2
theorem fussCatalan3_mul_denom (n : Nat) : (2 * n + 1) * fussCatalan3 n = chooseNat (3 * n) n := by
  unfold fussCatalan3; cases n with
  | zero => rfl
  | succ m =>
    have hab := chooseNat_absorb_right_nat (3 * (m + 1)) m
    rw [show 3 * (m + 1) * chooseNat (3 * (m + 1)) m = (2 * (m + 1) + 1) * chooseNat (3 * (m + 1)) m + m * chooseNat (3 * (m + 1)) m by
      rw [show 3 * (m + 1) = (2 * (m + 1) + 1) + m by rw [Nat.add_one_mul 2 (m + 1), Nat.add_comm m 1, ← Nat.add_assoc], Nat.add_mul]] at hab
    have h2 : (2 * (m + 1) + 1) * chooseNat (3 * (m + 1)) (m + 1) = (2 * (m + 1) + 1) * (2 * chooseNat (3 * (m + 1)) m) + chooseNat (3 * (m + 1)) (m + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_right_cancel hab, Nat.mul_left_comm]
    rw [← (show (2 * (m + 1) + 1) * (chooseNat (3 * (m + 1)) (m + 1) - 2 * chooseNat (3 * (m + 1)) m) = chooseNat (3 * (m + 1)) (m + 1) by rw [Nat.mul_sub, h2, Nat.add_sub_cancel_left]),
      Nat.mul_div_right _ (Nat.succ_pos _)]
theorem chooseNat_3n_step (n : Nat) :
    2 * (n + 1) * (2 * n + 1) * chooseNat (3 * (n + 1)) (n + 1) = 3 * (3 * n + 1) * (3 * n + 2) * chooseNat (3 * n) n := by
  have h1 := chooseNat_step_up (2 * n) n; have h2 := chooseNat_step_up (2 * n + 1) n; have h3 := chooseNat_absorb_left (3 * n + 2) n
  have e0 : 2 * n + n = 3 * n := by rw [← Nat.add_one_mul]
  rw [e0] at h1; rw [show 2 * n + 1 + n = 3 * n + 1 by rw [Nat.add_right_comm, e0], show 2 * n + 1 + 1 = 2 * (n + 1) by rw [Nat.mul_add]] at h2
  rw [show 3 * n + 2 + 1 = 3 * (n + 1) by rw [Nat.mul_add]] at h3; apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
  have s1 : (n + 1) * (2 * (n + 1) * (2 * n + 1) * chooseNat (3 * (n + 1)) (n + 1)) = 3 * (n + 1) * (2 * n + 1) * (2 * (n + 1) * chooseNat (3 * n + 2) n) := by
    rw [Nat.mul_left_comm (n + 1), ← h3]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have s2 : 3 * (n + 1) * (2 * n + 1) * ((3 * n + 2) * chooseNat (3 * n + 1) n) = 3 * (n + 1) * (3 * n + 2) * ((2 * n + 1) * chooseNat (3 * n + 1) n) := by ac_rfl
  rw [s1, ← h2, s2, ← h1, Nat.succ_eq_add_one]; ac_rfl
theorem fussCatalan3_ratio (n : Nat) :
    2 * (n + 1) * (2 * n + 3) * fussCatalan3 (n + 1) = 3 * (3 * n + 1) * (3 * n + 2) * fussCatalan3 n := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (2 * n))
  have h1 : (2 * n + 1) * (2 * (n + 1) * (2 * n + 3) * fussCatalan3 (n + 1)) = 2 * (n + 1) * (2 * n + 1) * chooseNat (3 * (n + 1)) (n + 1) := by
    rw [← fussCatalan3_mul_denom, show 2 * (n + 1) + 1 = 2 * n + 3 by rw [Nat.mul_add]]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [h1, chooseNat_3n_step, ← fussCatalan3_mul_denom]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- **Run 27 (`28-M1c`) Summary Bundle (`[propext]`-only):** unites universal `PureCommRing`
    depth-2 quartic Geode cancellation, cleared-denominator `Int` `c0^4` scaling, and the exact
    pure-`Nat` ternary cubic Fuss-Catalan divisibility & 3-op ratio recurrence. -/
def QuarticGeodeStepAndFussCatalanBundle : Prop :=
  (∀ {R : Type} [PureCommRing R] (t2 t3 : R),
    1 - (1 + uQuartic t2 t3) + t2 * ((1 + uQuartic t2 t3) * (1 + uQuartic t2 t3)) +
      t3 * ((1 + uQuartic t2 t3) * ((1 + uQuartic t2 t3) * (1 + uQuartic t2 t3))) = quarticRemainderR4 t2 t3) ∧
  (∀ {R : Type} [PureCommRing R] (c0 c1 c2 c3 q : R), q * c1 = 1 →
    let h0 := c0 * q; let t2 := h0 * c2 * q; let t3 := h0 * h0 * c3 * q; let h := hQuartic h0 t2 t3;
    c0 - c1 * h + c2 * (h * h) + c3 * (h * (h * h)) = c1 * h0 * quarticRemainderR4 t2 t3) ∧
  (∀ c0 c1 c2 c3 : Int,
    let s2 := c1 * c1; let d := s2 * s2; let v := c2 * s2 + 2 * c0 * c2 * c2 + c0 * c3 * c1; let hNum := c0 * (d + c0 * v);
    c0 * (c1 * s2 * (d * (d * d))) - (c1 * s2 * (d * d)) * hNum + c2 * (c1 * d) * (hNum * hNum) + c3 * (hNum * (hNum * hNum)) =
      (c0 * c0 * c0 * c0) * (2 * c2 * c1 * (d * d) * (2 * c2 * c2 + c3 * c1) + c2 * c1 * d * (v * v) +
        c3 * v * (3 * (d * d) + 3 * d * (c0 * v) + (c0 * v) * (c0 * v)))) ∧
  (∀ n : Nat, (2 * n + 1) * fussCatalan3 n = chooseNat (3 * n) n) ∧
  (∀ n : Nat, 2 * (n + 1) * (2 * n + 1) * chooseNat (3 * (n + 1)) (n + 1) = 3 * (3 * n + 1) * (3 * n + 2) * chooseNat (3 * n) n) ∧
  (∀ n : Nat, 2 * (n + 1) * (2 * n + 3) * fussCatalan3 (n + 1) = 3 * (3 * n + 1) * (3 * n + 2) * fussCatalan3 n)

theorem quartic_geode_step_and_fuss_catalan_bundle : QuarticGeodeStepAndFussCatalanBundle := by
  refine ⟨?_, ?_, quartic_geode_step_int_cleared, fussCatalan3_mul_denom, chooseNat_3n_step, fussCatalan3_ratio⟩
  · intro _ _ t2 t3; exact quartic_unit_cancellation t2 t3
  · intro _ _ c0 c1 c2 c3 q hq; exact quartic_geode_step_cancellation c0 c1 c2 c3 q hq

end

end ExactFlickerTheorem.RiemannHypothesis.Research.QuarticGeodeStepAndFussCatalanBridge
