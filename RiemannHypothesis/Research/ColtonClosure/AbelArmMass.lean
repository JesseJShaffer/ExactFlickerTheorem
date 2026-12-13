module

public import RiemannHypothesis.Research.ColtonClosure.ContinuousPrimeMass
public import RiemannHypothesis.Research.ColtonClosure.ColtonBand
public import RiemannHypothesis.Research.ColtonClosure.CoreTable

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoard
@[expose] public section
noncomputable section
open Finset Real Chebyshev LimitsAndBounds.GPFownershipRules

/-- Round the fourth-ninths scaling of a/d to a binary endpoint.
The Abel inequality is valid for every endpoint. -/
def armPower (s : Band) (e : Entry) : ℕ := ((s.ka-e.k)*4+2304)/4608
def armJ (s : Band) (e : Entry) := 2 ^ armPower s e
def armL (s : Band) (e : Entry) := 693147 * armPower s e
def armU (s : Band) (e : Entry) := 693148 * armPower s e

def armOn (s : Band) (e : Entry) : Bool :=
  (100000001:ℕ).ble s.a && (e.w+1).ble (armL s e) && (e.g+1).ble (armJ s e) &&
    (17*armJ s e*e.d).ble s.a

def armPrimes (s : Band) (e : Entry) : Finset ℕ :=
  if armOn s e then (armJ s e).primesLE \ e.g.primesLE else ∅

theorem arm_fresh {s : Band} {e : Entry} (h : GoodEntry 4 e) {p : ℕ}
    (hp : p ∈ armPrimes s e) :
    gpfOf e.d < p ∧ Fresh e.d p ∧ 50000 < e.d*p := by
  unfold armPrimes at hp
  split at hp
  · have t := fresh_mass_cell h.cap (h.base rfl).2 hp
    exact ⟨t.1.2,t⟩
  · simp at hp

theorem arm_logs (s : Band) (e : Entry) :
    gridScale (armL s e) ≤ log (armJ s e) ∧ log (armJ s e) ≤ gridScale (armU s e) := by
  unfold gridScale armL armU armJ
  push_cast
  rw [log_pow]
  constructor
  · nlinarith [log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (armPower s e)]
  · nlinarith [log_two_lt_d9, Nat.cast_nonneg (α := ℝ) (armPower s e)]

def armMass (s : Band) (e : Entry) :=
  let l := armL s e
  1914000*(l-e.w)/(l+e.w)+957000*1000000/armU s e - (e.i*1000000/e.g+1)

theorem mass_floor_one {l w : ℕ} {x y : ℝ} (h : w < l)
    (hx : gridScale l ≤ x) (hy : y ≤ gridScale w) (h0 : 0 < y) :
    gridScale (1914000*(l-w)/(l+w)) ≤ 0.957*(2*(x-y)/(x+y)) := by
  have l' : (w:ℝ) < l := by exact_mod_cast h
  have u : 0 < (l:ℝ) + w := by linarith [Nat.cast_nonneg (α := ℝ) w]
  unfold gridScale at *
  have p : 0 < x+y := by linarith
  refine le_trans (div_le_div_of_nonneg_right Nat.cast_div_le (by norm_num)) ?_
  rw [Nat.cast_mul,Nat.cast_sub h.le,Nat.cast_add]
  push_cast
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) w),
    mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg (α := ℝ) l)]

theorem mass_floor_two {u : ℕ} {x : ℝ} (hx : x ≤ gridScale u) (hp : 0 < x) :
    gridScale (957000*1000000/u) ≤ 0.957*(1/x) := by
  unfold gridScale at *
  have up : 0 < (u:ℝ) := by linarith
  refine le_trans (div_le_div_of_nonneg_right Nat.cast_div_le (by norm_num)) ?_
  push_cast
  field_simp
  linarith

theorem grid_clip (a b c : ℕ) {z : ℝ} (hz : 0 ≤ z)
    (h : gridScale a + gridScale b - gridScale c ≤ z) :
    gridScale (a+b-c) ≤ z := by
  rcases le_total (a+b) c with l|l
  · simpa [Nat.sub_eq_zero_of_le l,gridScale] using hz
  unfold gridScale at h ⊢
  rw [Nat.cast_sub l,Nat.cast_add]; linarith

theorem arm_mass_floor {s : Band} {e : Entry} (he : GoodEntry 4 e)
    (onB : armOn s e = true) :
    gridScale (armMass s e) ≤ ∑ p ∈ armPrimes s e, 1/(p:ℝ) := by
  have eg := (he.base rfl).1
  have gp : 0 < e.g := by linarith
  rw [armPrimes,ite_eq_left onB]
  simp only [armOn,Bool.and_eq_true,bleV] at onB
  have h : e.g ≤ armJ s e := Nat.le_of_lt onB.1.2
  have ap : 1 < (e.g:ℝ) := by exact_mod_cast (show 1 < e.g by linarith)
  have bp : (e.g:ℝ) ≤ armJ s e := by exact_mod_cast h
  have j := arm_logs s e
  have p1 := mass_floor_one (show e.w < armL s e from onB.1.1.2) j.1 he.gu (log_pos ap)
  have p2 := mass_floor_two j.2 (log_pos (ap.trans_le bp))
  have p3 : (e.g.primeCounting:ℝ)/e.g ≤ gridScale (e.i*1000000/e.g+1) := by
    rw [he.count,gridScale]
    refine le_trans ?_ (div_le_div_of_nonneg_right (round_up gp) (by norm_num))
    push_cast
    apply le_of_eq; ring
  unfold armMass
  dsimp only
  refine grid_clip _ _ _ (sum_nonneg fun p _ => by positivity) ?_
  rw [mass_slice h]
  refine le_trans ?_ (abel_closed_lower eg h)
  linarith only [p1,p2,p3]

end
end
end ExactFlickerTheorem.Research.PegBoard
