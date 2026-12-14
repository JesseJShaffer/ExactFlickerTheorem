import Lean.Elab.Tactic.Grind

set_option autoImplicit false
namespace Saito.GapEvolution

def properBit (n : Nat) : Bool :=
  (List.range n).any (fun q => Nat.ble 2 q && Nat.ble (q*q) n && (n % q == 0))

def primeAt (n : Nat) : Prop := 2 ≤ n ∧ properBit n = false

def primeGap (x g : Nat) : Prop :=
  primeAt x ∧ primeAt (x+g) ∧
    ∀ n, x < n → n < x+g → ¬ primeAt n

def firstCut : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, bit => if bit 0 = true then 0 else firstCut n (fun j => bit (j+1)) + 1

theorem firstCut_le (m : Nat) (bit : Nat → Bool) (t : Nat) (h : bit t = true) :
    firstCut m bit ≤ t := by
  induction m generalizing bit t with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    cases t with
    | zero => simp [firstCut, h]
    | succ t =>
      by_cases z : bit 0 = true
      · simp [firstCut, z]
      · simp only [firstCut, if_neg z]
        exact Nat.succ_le_succ (ih (fun j => bit (j+1)) t h)

def blockBit (base : Nat) (off : Nat → Nat) : Nat → Bool
  | 0 => true
  | n+1 => blockBit base off n && properBit (base + off n)

theorem block_hit (a : Nat) (f : Nat → Nat) (k : Nat)
    (h : ∀ i, i < k → properBit (a+f i) = true) :
    blockBit a f k = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h' : ∀ i, i < k → properBit (a+f i) = true :=
      fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k))
    simp [blockBit, ih h', h k (Nat.lt_succ_self k)]

structure UnitBlock (W r s k : Nat) (off : Nat → Nat) : Prop where
  head : off 0 = 0
  unit : ∀ i, i < k → Nat.gcd (r+s+off i) W = 1
  increasing : ∀ i, i+1 < k → off i < off (i+1)
  consecutive : ∀ i, i+1 < k → ∀ v, off i < v → v < off (i+1) →
    Nat.gcd (r+s+v) W ≠ 1

def onset (W a k M : Nat) (off : Nat → Nat) : Nat :=
  firstCut M (fun t => blockBit (W*t+a) off k)

theorem joint_block_floor (W k M g t r s : Nat) (off : Nat → Nat)
    (_hW : 0 < W) (_hr : r < W) (_slots : UnitBlock W r s k off)
    (gap : primeGap (W*t+r) g)
    (inside : ∀ j, j < k → 0 < s+off j ∧ s+off j < g) :
    onset W ((r+s)%W) k M off - ((r+s)/W) ≤ t := by
  have loc : W*(t+(r+s)/W)+(r+s)%W = W*t+r+s := by
    calc
      _ = W*t+((r+s)%W+W*((r+s)/W)) := by
        rw [Nat.mul_add]
        simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ = _ := by rw [Nat.mod_add_div, Nat.add_assoc]
  have hit : blockBit (W*(t+(r+s)/W)+(r+s)%W) off k = true := by
    apply block_hit
    intro j hj
    rw [loc]
    have bounds := inside j hj
    have left : W*t+r < W*t+r+s+off j := by grind
    have right : W*t+r+s+off j < W*t+r+g := by grind
    have notprime := gap.2.2 _ left right
    have htwo := gap.1.1
    cases hb : properBit (W*t+r+s+off j) with
    | true => rfl
    | false => exact False.elim (notprime ⟨by grind, hb⟩)
  have h := firstCut_le M (fun a => blockBit (W*a+(r+s)%W) off k) (t+(r+s)/W) hit
  change firstCut M (fun a => blockBit (W*a+(r+s)%W) off k) - (r+s)/W ≤ t
  simpa using Nat.sub_le_sub_right h ((r+s)/W)

structure RationalBand where
  lowerN : Nat
  lowerD : Nat
  upperN : Nat
  upperD : Nat

def floorLock (B : RationalBand) (T : Nat) : Prop :=
  0 < B.lowerD ∧ 0 < B.upperD ∧
  T*B.lowerD ≤ B.lowerN ∧ B.upperN < (T+1)*B.upperD

theorem bounded_floor (B : RationalBand) (T x y : Nat)
    (lock : floorLock B T) (hy : 0 < y)
    (lo : B.lowerN*y ≤ x*B.lowerD) (hi : x*B.upperD ≤ B.upperN*y) :
    x/y = T := by
  obtain ⟨hl, hu, a, b⟩ := lock
  have h1 : T*y ≤ x := by
    have weak := Nat.le_trans (Nat.mul_le_mul_right y a) lo
    by_cases h : T*y ≤ x
    · exact h
    · have gt : x < T*y := Nat.gt_of_not_le h
      have strict := Nat.mul_lt_mul_of_pos_right gt hl
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at weak strict
      exact False.elim (Nat.not_lt_of_ge weak strict)
  have h2 : x < (T+1)*y := by
    by_cases h : x < (T+1)*y
    · exact h
    · have hge : (T+1)*y ≤ x := Nat.ge_of_not_lt h
      have bad := Nat.le_trans (Nat.mul_le_mul_right B.upperD hge) hi
      have strict := Nat.mul_lt_mul_of_pos_right b hy
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at bad strict
      exact False.elim (Nat.not_lt_of_ge bad strict)
  apply Nat.le_antisymm
  · have hq := (Nat.div_lt_iff_lt_mul hy).2 h2
    exact Nat.le_of_lt_succ hq
  · exact (Nat.le_div_iff_mul_le hy).2 h1

theorem exact_merit_budget (delta mu L r0 M k : Nat) (cap : Nat → Nat → Nat)
    (_hdelta : 0 < delta) (_hmu : 0 < mu) (hM : 0 < M)
    (available : r0 ≤ cap delta mu + L) (positive : L < r0+M*k) :
    (0 < r0+M*k-L ∧ r0+M*k-L ≤ cap delta mu) ↔
      k ≤ (cap delta mu + L-r0)/M := by
  rw [Nat.le_div_iff_mul_le hM, Nat.mul_comm k M]
  constructor
  · intro h
    have q := Nat.add_le_add_right h.2 L
    rw [Nat.sub_add_cancel (Nat.le_of_lt positive)] at q
    exact Nat.le_sub_of_add_le (by simpa only [Nat.add_comm (M*k) r0] using q)
  · intro h
    have q := Nat.add_le_of_le_sub available h
    exact ⟨Nat.sub_pos_of_lt positive, Nat.sub_le_of_le_add
      (by simpa only [Nat.add_comm (M*k) r0] using q)⟩

theorem merit_from_pincer (delta mu L r0 M k T z den : Nat)
    (band : Nat → Nat → RationalBand) (hd : 0 < delta) (hm : 0 < mu)
    (hM : 0 < M) (hdn : 0 < den) (available : r0 ≤ T+L)
    (positive : L < r0+M*k) (lock : floorLock (band delta mu) T)
    (lo : (band delta mu).lowerN*den ≤ z*(band delta mu).lowerD)
    (hi : z*(band delta mu).upperD ≤ (band delta mu).upperN*den) :
    (0 < r0+M*k-L ∧ r0+M*k-L ≤ z/den) ↔ k ≤ (T+L-r0)/M := by
  rw [bounded_floor (band delta mu) T z den lock hdn lo hi]
  exact exact_merit_budget delta mu L r0 M k (fun _ _ => T) hd hm hM available positive

end Saito.GapEvolution
