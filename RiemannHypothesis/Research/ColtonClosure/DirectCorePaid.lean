module

public import RiemannHypothesis.Research.ColtonClosure.ColtonBand
public import RiemannHypothesis.Research.ColtonClosure.CoreTable

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoard
@[expose] public section
noncomputable section
open Finset Real Chebyshev LimitsAndBounds.GPFownershipRules

def bandBonus (s : Band) (d : ℕ) :=
  if (65536*d).ble s.b then min (bonus (s.a/d)) 800000 else bonus (s.a/d)

def directGross (s : Band) (e : Entry) : ℕ :=
  if s.b.beq 0 then 957000*1000000/e.d else
    let r := s.u-e.f
    (957000*r+1000000*bandBonus s e.d)*s.u*1000000/(r*r*e.d)

def directCost (s : Band) (e : Entry) : ℕ := e.i*s.h*1000000/s.a+1

def directPaid (s : Band) (e : Entry) : ℕ :=
  if (17*e.d).ble s.a then directGross s e - directCost s e else 0

theorem band_bonus {s : Band} {n d : ℕ} (o : OnBand s n) (hp : 0 < (d:ℝ))
    (hx : 17 ≤ (n:ℝ)/d) (ne : s.b ≠ 0) :
    PrimeLower ((n:ℝ)/d) (gridScale (bandBonus s d)) := by
  have xx : 0 < (n:ℝ)/d := by linarith
  rcases lt_or_ge ((n:ℝ)/d) 65536 with hh|hh
  · have z := (piStage65536.2 _ hx hh).1
    have up : bandBonus s d ≤ bonus ⌊(n:ℝ)/d⌋₊ := by
      rw [Nat.floor_div_natCast,Nat.floor_natCast]
      apply le_trans _ (bonus_mono (Nat.div_le_div_right o.left))
      unfold bandBonus
      split
      · exact min_le_left _ _
      · exact le_rfl
    unfold PrimeLower at *
    refine le_trans (mul_le_mul_of_nonneg_right (add_le_add_right ?_ _) xx.le) z
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr up) (by norm_num)
  have b : 65536*d ≤ s.b := le_trans (by exact_mod_cast (le_div_iff₀ hp).mp hh) (o.right ne)
  have u : gridScale (bandBonus s d) ≤ 0.80 := by
    rw [bandBonus,ite_eq_left (bleV.mpr b)]
    have t : ((min (bonus (s.a/d)) 800000:ℕ):ℝ) ≤ 800000 := by exact_mod_cast min_le_right _ _
    unfold gridScale
    linarith
  unfold PrimeLower
  exact le_trans (mul_le_mul_of_nonneg_right (add_le_add_right u _) xx.le) (prime_lower_14 _ hh)

theorem direct_gross_bound {s : Band} {n : ℕ} {e : Entry} (o : OnBand s n)
    (he : GoodEntry 2 e) (h : 17*e.d ≤ s.a) :
    scaled (directGross s e) ≤ pay n (n/e.d).primeCounting := by
  have hd : (2:ℝ) ≤ e.d := by exact_mod_cast he.size
  have hp : 0 < (e.d:ℝ) := by linarith
  have hx : 17 ≤ (n:ℝ)/e.d := (le_div_iff₀ hp).mpr (by exact_mod_cast h.trans o.left)
  unfold directGross
  simp only [Nat.beq_eq]
  split
  · refine le_trans (scaled_div _ _) (le_trans ?_ (endless_floor o (by linarith) hx))
    push_cast; field_simp
    norm_num
  · rename_i ne
    have h0 (a : ℕ) : 0 ≤ gridScale a := by unfold gridScale; positivity
    have z := column_floor o hp hx (band_bonus o hp hx ne) (h0 _) (h0 _) he.dl ne
    have u := z.1
    unfold gridScale at u
    have lt : (e.f:ℝ) < s.u := by linarith
    have fn : e.f ≤ s.u := by exact_mod_cast lt.le
    refine le_trans (scaled_div _ _) (le_trans ?_ z.2)
    unfold gridScale
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,
        Nat.cast_mul,Nat.cast_sub fn]
    push_cast
    have ep := sub_pos.mpr lt
    apply le_of_eq
    field_simp
    ring

theorem direct_cost_bound {s : Band} {n : ℕ} {e : Entry} (o : OnBand s n)
    (he : GoodEntry 2 e) :
    pay n (gpfOf e.d).primeCounting ≤ scaled (directCost s e) := by
  have u := card_le_card (Nat.primesLE_mono he.cap)
  rw [Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting,he.count] at u
  refine le_trans (pay_mono o u) (le_trans
    (mul_le_mul_of_nonneg_left o.loss (Nat.cast_nonneg e.i)) ?_)
  unfold directCost scaled
  refine le_trans ?_ (div_le_div_of_nonneg_right (round_up (by exact_mod_cast o.pos)) (by norm_num))
  unfold gridScale
  push_cast
  have a := o.pos
  apply le_of_eq
  field_simp
  ring

theorem direct_paid {s : Band} {n : ℕ} {e : Entry} (o : OnBand s n)
    (he : GoodEntry 2 e) :
    scaled (directPaid s e) ≤ pay n (ends n e.d).card := by
  unfold directPaid
  split
  · rename_i h
    exact clipped_floor (pay_pos o _) ((direct_gross_bound o he (bleV.mp h)).trans
      ((pay_ends o le_rfl).trans (add_le_add_right (direct_cost_bound o he) _)))
  simpa [scaled] using pay_pos o (ends n e.d).card

end
end
end ExactFlickerTheorem.Research.PegBoard
