module

public import LiftedTriangle

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def liftedValue (h : ℕ) : ℚ := (h.factorial:ℚ)*h*(slotH h-1)

theorem lifted_height {h : ℕ} (hh : 2 ≤ h) : 0 < slotH h-1 := by
  have hs : slotH 2 = 3/2 := by
    rw [show 2=1+1 by rfl,slotH_step]
    norm_num [slotH]
  linarith only [hs,slotH_mono hh]

theorem lifted_value_pos {h : ℕ} (hh : 2 ≤ h) : 0 < liftedValue h := by
  unfold liftedValue
  exact mul_pos (mul_pos (by exact_mod_cast Nat.factorial_pos h)
    (by exact_mod_cast (show 0<h by linarith))) (lifted_height hh)

theorem lifted_slot_one {h : ℕ} (hh : 0 < h) : slotG h 1 = slotH h-1 := by
  rw [slotG,Nat.div_one,Nat.cast_one,mul_one,div_self (by positivity : (h:ℚ)≠0)]

theorem lifted_above {h u : ℕ} (hh : 2 ≤ h) (hu : u.Prime) (he : h < u) :
    taperedShadow h h.factorial u = liftedValue h := by
  rw [slot_full_physical (by linarith) hu.pos,hu.primeFactors,shadow_divisor_weight_single_hit,
    slotG_off he,sub_zero,lifted_slot_one (by linarith)]
  rfl

def liftedFactor (N q : ℕ) : ℚ :=
  slotBond N q 1 / ((q:ℚ)*liftedValue (N/q))

def liftedCell (N q x : ℕ) : ℚ :=
  liftedFactor N q * liftedTaper (N/q) (N/q).factorial q x

def liftedBank (N Q x : ℕ) : ℚ :=
  ∑ q ∈ rungPrimes Q,liftedCell N q x

theorem lifted_cell_clear {x q : ℕ} (N : ℕ) (hx : ¬ q ∣ x) :
    liftedCell N q x = 0 := by
  rw [liftedCell,lifted_row,ite_eq_right hx,mul_zero]

theorem lifted_cell_terminal {N q x : ℕ} (hq : 0<q) (hh : 2 ≤ N/q)
    (hd : q ∣ x) (hu : (x/q).Prime) (he : N < x/q) :
    liftedCell N q x = slotBond N q 1 := by
  have hp := lifted_value_pos hh
  rw [liftedCell,lifted_row,ite_eq_left hd,lifted_above hh hu
    ((Nat.div_le_self _ _).trans_lt he),liftedFactor]
  exact div_mul_cancel₀ _ (by positivity)


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
