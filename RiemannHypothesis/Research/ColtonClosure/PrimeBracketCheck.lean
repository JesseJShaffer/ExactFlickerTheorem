module

public import RiemannHypothesis.Research.ColtonClosure.WheelPrimeCounting

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoard
@[expose] public section
noncomputable section
open Finset Real Chebyshev LimitsAndBounds.GPFownershipRules

def gridScale (k : ℕ) : ℝ := k/1000000

def logRead (x k l u : ℕ) : Bool :=
  (1 <<< k).ble ((x^128)^4) && ((x^128)^4).ble (1 <<< (k+1)) &&
  (512*l).ble (693147*k) && (693148*(k+1)).ble (512*u)

theorem logRead_sound {x k l u : ℕ} (h : logRead x k l u = true) :
    gridScale l ≤ log x ∧ log x ≤ gridScale u := by
  simp only [logRead,Bool.and_eq_true,bleV] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
  have e := bit_bracket (n := (x^128)^4) (l := k) (u := k+1)
    ⟨bleV.mpr a,bleV.mpr b⟩
  rw [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow] at e
  have hc : 512*(l:ℝ) ≤ 693147*k := by exact_mod_cast c
  have hd : 693148*((k:ℝ)+1) ≤ 512*u := by exact_mod_cast d
  push_cast at e
  unfold gridScale
  constructor <;> nlinarith [log_two_lt_d9,log_two_gt_d9,Nat.cast_nonneg (α := ℝ) k]

def bonus (n : ℕ) : ℕ :=
  if n.ble 49 then 180000 else
  if n.ble 99 then 560000 else
  if n.ble 255 then 800000 else
  if n.ble 1023 then 1050000 else
  if n.ble 8191 then 1280000 else 1460000

theorem bonus_mono : Monotone bonus := by
  intro a b h
  unfold bonus
  simp only [bleV]
  split_ifs <;> linarith

theorem bonus_lower (a : ℕ) : 180000 ≤ bonus a := by
  exact le_trans (show 180000 ≤ bonus 0 by norm_num [bonus]) (bonus_mono (Nat.zero_le a))

theorem prime_lower_lift {x y l p c : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hl : 0 < l) (h : l ≤ y) (hx : 0 ≤ x)
    (e : (0.957*l+c)*x ≤ p*l*l) : (0.957*y+c)*x ≤ p*y*y := by
  apply le_of_mul_le_mul_right _ hl
  have hy := hl.trans_le h
  have hu := mul_le_mul_of_nonneg_right e hy.le
  have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ p*y*l by positivity)
  have hs := mul_le_mul_of_nonneg_left h (show 0 ≤ c*x by positivity)
  linarith

def SmallPi (b t : ℕ) :=
  b.primeCounting = t ∧
  ∀ x : ℝ, 17 ≤ x → x < b → PrimeLower x (gridScale (bonus ⌊x⌋₊)) ∧
    (⌊x⌋₊.primeCounting:ℝ) * log x ≤ 1.47*x

theorem small_start : SmallPi 17 7 := by
  have e := prime_block_exact 5 0 17 (by norm_num) (by norm_num)
  rw [Nat.primeCounting_zero,zero_add,zero_add] at e
  exact ⟨e.symm.trans (by rfl),fun x hx hy => False.elim (by push_cast at hy;linarith)⟩

def piCheck (a b p q k l u j v w : ℕ) : Bool :=
  (a+1).ble b && b.ble 65536 && (b-a).ble 65536 &&
  (p+primeBlock 16 a (b-a)).beq q && logRead a k l u && logRead b j v w &&
  (1:ℕ).ble l && ((957000*l+1000000*bonus (b-1))*b).ble (p*l*l) &&
  (q*w).ble (1470000*a)

theorem small_advance {a p : ℕ} (h : SmallPi a p) (b q k l u j v w : ℕ)
    (ok : piCheck a b p q k l u j v w = true) : SmallPi b q := by
  simp only [piCheck,Bool.and_eq_true,bleV,Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hd⟩,he⟩,f⟩,g⟩,hl⟩,lo⟩,up⟩ := ok
  have hab : a ≤ b := by linarith
  have e := prime_block_exact 16 a (b-a) hd (by rw [Nat.add_sub_of_le hab];linarith)
  rw [h.1,he,Nat.add_sub_of_le hab] at e
  refine ⟨e.symm,?_⟩
  intro x hx hy
  rcases lt_or_ge x (a:ℝ) with h0|h0
  · exact h.2 x hx h0
  have hn : a ≤ ⌊x⌋₊ := Nat.le_floor h0
  have hm : ⌊x⌋₊ < b := by exact Nat.floor_lt (by linarith) |>.mpr hy
  have hp : (p:ℝ) ≤ ⌊x⌋₊.primeCounting := by
    exact_mod_cast h.1.ge.trans (Nat.monotone_primeCounting hn)
  have hq : (⌊x⌋₊.primeCounting:ℝ) ≤ q := by
    exact_mod_cast (Nat.monotone_primeCounting hm.le).trans e.ge
  have hpos : (0:ℝ) < a := by
    by_contra! hz
    have hl0 := (logRead_sound f).1
    have : a = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hz)
    rw [this, Nat.cast_zero, log_zero] at hl0
    unfold gridScale at hl0
    linarith [show (1:ℝ) ≤ l by exact_mod_cast hl]
  have hu := (log_le_log (show 0 < x by linarith) hy.le).trans (logRead_sound g).2
  have hs := (logRead_sound f).1.trans (log_le_log hpos h0)
  have hj : 0 < gridScale l := by unfold gridScale; positivity
  constructor
  · refine prime_lower_lift (Nat.cast_nonneg _) (by unfold gridScale;positivity) hj hs (by linarith) ?_
    have hv := bonus_mono (show ⌊x⌋₊ ≤ b-1 from Nat.le_sub_one_of_lt hm)
    have z : (957000*(l:ℝ)+1000000*bonus (b-1))*b ≤ p*(l:ℝ)*l := by exact_mod_cast lo
    have y : gridScale (bonus ⌊x⌋₊) ≤ gridScale (bonus (b-1)) := by unfold gridScale;gcongr
    calc
      _ ≤ (0.957*gridScale l + gridScale (bonus (b-1))) * b := by
        gcongr; unfold gridScale; positivity
      _ ≤ p * gridScale l * gridScale l := by unfold gridScale; linarith
      _ ≤ _ := by gcongr
  · have z : (q:ℝ)*w ≤ 1470000*a := by exact_mod_cast up
    have t := mul_le_mul hq hu (log_nonneg (by linarith)) (Nat.cast_nonneg _)
    unfold gridScale at t
    linarith

/-- The same integer log tests specialize to any exact LCM anchor. -/
theorem logRead_psi {n k l u : ℕ}
    (e : logRead (FlickerWaveform.EuclideanAnchorBridge.lcmAnchorNat n) k l u = true) :
    gridScale l ≤ ψ (n:ℝ) ∧ ψ (n:ℝ) ≤ gridScale u := by
  rw [RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge.chebyshev_psi_eq_log_lcmAnchor]
  exact logRead_sound e

end
end
end ExactFlickerTheorem.Research.PegBoard
