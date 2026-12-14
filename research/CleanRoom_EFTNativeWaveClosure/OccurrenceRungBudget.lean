module

public import OccurrenceCubicShadow

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- Rung i is the last integer comparison U^i ≤ D^B. -/
def shellRung (U B D : ℕ) : ℕ := Nat.log U (D^B)

def rungFee (U B C D : ℕ) : ℤ :=
  6 * max 0 ((C : ℤ) - shellRung U B D)

def shortCharge (N U Q B C a b : ℕ) : ℤ :=
  if a*b ≤ N ∧ a*b*Q^3 ≤ U then rungFee U B C (a*b) else 0

theorem rungFee_nonneg (U B C D : ℕ) : 0 ≤ rungFee U B C D := by
  unfold rungFee
  positivity

theorem rungFee_antitone {U B C a b : ℕ} (h : a ≤ b) :
    rungFee U B C b ≤ rungFee U B C a := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply max_le_max le_rfl
  apply sub_le_sub_left
  exact Int.ofNat_le.mpr (Nat.log_mono_right (Nat.pow_le_pow_left h B))

theorem shortCharge_nonneg (N U Q B C a b : ℕ) : 0 ≤ shortCharge N U Q B C a b := by
  unfold shortCharge
  split
  · exact rungFee_nonneg _ _ _ _
  · exact le_rfl

theorem rungFee_linear (U B C D : ℕ) :
    6 * ((C : ℤ) - shellRung U B D) ≤ rungFee U B C D := by
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

def rungUnit (B C : ℕ) : ℤ := 10 * (C : ℤ) - 4 * (B : ℤ)

/-- The ten pair rungs jointly cost at most four copies of the total rung. -/
theorem five_pair_rung_cap {U B a b c d e : ℕ} (hu : 1 < U)
    (hx : 0 < a*b*c*d*e) (he : a*b*c*d*e ≤ U) :
    shellRung U B (a*b) +
      shellRung U B (a*c) +
      shellRung U B (a*d) +
      shellRung U B (a*e) +
      shellRung U B (b*c) +
      shellRung U B (b*d) +
      shellRung U B (b*e) +
      shellRung U B (c*d) +
      shellRung U B (c*e) +
      shellRung U B (d*e) ≤ 4*B := by
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro h; simp [h] at hx)
  have hb : 0 < b := Nat.pos_of_ne_zero (by intro h; simp [h] at hx)
  have hc : 0 < c := Nat.pos_of_ne_zero (by intro h; simp [h] at hx)
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at hx)
  have hf : 0 < e := Nat.pos_of_ne_zero (by intro h; simp [h] at hx)
  apply (Nat.pow_le_pow_iff_right hu).mp
  simp only [pow_add]
  refine le_trans (b := (a*b)^B * (a*c)^B * (a*d)^B * (a*e)^B * (b*c)^B * (b*d)^B * (b*e)^B * (c*d)^B * (c*e)^B * (d*e)^B) ?_ ?_
  · exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_log_le_self U (show (a*b)^B ≠ 0 by positivity))
        (Nat.pow_log_le_self U (show (a*c)^B ≠ 0 by positivity)))
        (Nat.pow_log_le_self U (show (a*d)^B ≠ 0 by positivity)))
        (Nat.pow_log_le_self U (show (a*e)^B ≠ 0 by positivity)))
        (Nat.pow_log_le_self U (show (b*c)^B ≠ 0 by positivity)))
        (Nat.pow_log_le_self U (show (b*d)^B ≠ 0 by positivity)))
        (Nat.pow_log_le_self U (show (b*e)^B ≠ 0 by positivity)))
        (Nat.pow_log_le_self U (show (c*d)^B ≠ 0 by positivity)))
        (Nat.pow_log_le_self U (show (c*e)^B ≠ 0 by positivity)))
        (Nat.pow_log_le_self U (show (d*e)^B ≠ 0 by positivity)))
  · simp only [← mul_pow]
    rw [pow_mul,show (a*b) * (a*c) * (a*d) * (a*e) * (b*c) * (b*d) * (b*e) * (c*d) * (c*e) * (d*e) = (a*b*c*d*e)^4 by ring]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left he _) _



theorem five_occurrence_charge {N U Q B C a b c d e : ℕ}
    (hu : 1 < U) (hm : U < (N+1)*(N+1)) (hQ : N < Q^3)
    (ha : Q ≤ a) (hb : Q ≤ b) (hc : Q ≤ c) (hd : Q ≤ d) (he : Q ≤ e)
    (hx : 0 < a*b*c*d*e) (hxU : a*b*c*d*e ≤ U) :
    6 * rungUnit B C ≤ occurrencePairSum (shortCharge N U Q B C) [a,b,c,d,e] := by
  have h := five_pair_rung_cap (B := B) hu hx hxU
  have hr := Int.ofNat_le.mpr h
  push_cast at hr
  have hab := occurrence_short_five (hxU.trans_lt hm) hQ (a := a) (b := b)
    (by simp only [mul_assoc]) hc hd he
  have gab : 6 * ((C : ℤ) - shellRung U B (a*b)) ≤ shortCharge N U Q B C a b := by
    unfold shortCharge
    rw [ite_eq_left ⟨hab.1,hab.2.trans hxU⟩]
    exact rungFee_linear _ _ _ _
  have hac := occurrence_short_five (hxU.trans_lt hm) hQ (a := a) (b := c)
    (by ac_rfl) hb hd he
  have gac : 6 * ((C : ℤ) - shellRung U B (a*c)) ≤ shortCharge N U Q B C a c := by
    unfold shortCharge
    rw [ite_eq_left ⟨hac.1,hac.2.trans hxU⟩]
    exact rungFee_linear _ _ _ _
  have had := occurrence_short_five (hxU.trans_lt hm) hQ (a := a) (b := d)
    (by ac_rfl) hb hc he
  have gad : 6 * ((C : ℤ) - shellRung U B (a*d)) ≤ shortCharge N U Q B C a d := by
    unfold shortCharge
    rw [ite_eq_left ⟨had.1,had.2.trans hxU⟩]
    exact rungFee_linear _ _ _ _
  have hae := occurrence_short_five (hxU.trans_lt hm) hQ (a := a) (b := e)
    (by ac_rfl) hb hc hd
  have gae : 6 * ((C : ℤ) - shellRung U B (a*e)) ≤ shortCharge N U Q B C a e := by
    unfold shortCharge
    rw [ite_eq_left ⟨hae.1,hae.2.trans hxU⟩]
    exact rungFee_linear _ _ _ _
  have hbc := occurrence_short_five (hxU.trans_lt hm) hQ (a := b) (b := c)
    (by ac_rfl) ha hd he
  have gbc : 6 * ((C : ℤ) - shellRung U B (b*c)) ≤ shortCharge N U Q B C b c := by
    unfold shortCharge
    rw [ite_eq_left ⟨hbc.1,hbc.2.trans hxU⟩]
    exact rungFee_linear _ _ _ _
  have hbd := occurrence_short_five (hxU.trans_lt hm) hQ (a := b) (b := d)
    (by ac_rfl) ha hc he
  have gbd : 6 * ((C : ℤ) - shellRung U B (b*d)) ≤ shortCharge N U Q B C b d := by
    unfold shortCharge
    rw [ite_eq_left ⟨hbd.1,hbd.2.trans hxU⟩]
    exact rungFee_linear _ _ _ _
  have hbe := occurrence_short_five (hxU.trans_lt hm) hQ (a := b) (b := e)
    (by ac_rfl) ha hc hd
  have gbe : 6 * ((C : ℤ) - shellRung U B (b*e)) ≤ shortCharge N U Q B C b e := by
    unfold shortCharge
    rw [ite_eq_left ⟨hbe.1,hbe.2.trans hxU⟩]
    exact rungFee_linear _ _ _ _
  have hcd := occurrence_short_five (hxU.trans_lt hm) hQ (a := c) (b := d)
    (by ac_rfl) ha hb he
  have gcd : 6 * ((C : ℤ) - shellRung U B (c*d)) ≤ shortCharge N U Q B C c d := by
    unfold shortCharge
    rw [ite_eq_left ⟨hcd.1,hcd.2.trans hxU⟩]
    exact rungFee_linear _ _ _ _
  have hce := occurrence_short_five (hxU.trans_lt hm) hQ (a := c) (b := e)
    (by ac_rfl) ha hb hd
  have gce : 6 * ((C : ℤ) - shellRung U B (c*e)) ≤ shortCharge N U Q B C c e := by
    unfold shortCharge
    rw [ite_eq_left ⟨hce.1,hce.2.trans hxU⟩]
    exact rungFee_linear _ _ _ _
  have hde := occurrence_short_five (hxU.trans_lt hm) hQ (a := d) (b := e)
    (by ac_rfl) ha hb hc
  have gde : 6 * ((C : ℤ) - shellRung U B (d*e)) ≤ shortCharge N U Q B C d e := by
    unfold shortCharge
    rw [ite_eq_left ⟨hde.1,hde.2.trans hxU⟩]
    exact rungFee_linear _ _ _ _
  simp only [occurrencePairSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,rungUnit]
  linarith only [hr,gab,gac,gad,gae,gbc,gbd,gbe,gcd,gce,gde]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
