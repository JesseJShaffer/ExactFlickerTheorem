module

public import TwinPrimes.Research.WakeBitmap.UniversalWOrthLaplaceNegativity
public import TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge
public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.TwinInductiveFqFloor

@[expose] public section

open Finset TwinWakeAndBitmapRuns PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge

variable {q d : ℕ} {r : ℚ}

theorem arc_prefix_mass (hd : 0 < d) (he : d ≤ q) :
    (∑ i ∈ range (q-1), if d ≤ i+1 then (q:ℚ) else 0) = ((q:ℚ)-d)*q := by
  have hs : q-1 = (d-1)+(q-d) := by
    linarith [Nat.sub_add_cancel hd,Nat.sub_add_cancel he,Nat.sub_add_cancel (hd.trans_le he)]
  rw [hs,sum_range_add]
  have hz (i : ℕ) (hi : i ∈ range (d-1)) : ¬ d ≤ i+1 := by
    linarith [mem_range.mp hi,Nat.sub_add_cancel hd]
  have hm (i : ℕ) : d ≤ d-1+i+1 := by linarith [Nat.sub_add_cancel hd]
  rw [sum_eq_zero (fun i hi => ite_eq_right (hz i hi)),zero_add]
  simp only [hm,↓reduceIte,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub he]

theorem first_moment (m : ℕ) :
    (∑ i ∈ range m, 4*((i:ℚ)+1)) = 2*m*((m:ℚ)+1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

theorem prefixS_sum_eq (hp : q.Prime) (h5 : 5 ≤ q) :
    (∑ i ∈ range (q-1), prefixS q (i+1)) = (q:ℚ)*(q-2 : ℚ) := by
  obtain ⟨_,hs,ha,hab,hb,_⟩ := twin_arc_spans_exact_laws hp h5
  have he : (twinArcA q:ℚ)+twinArcB q = q := by exact_mod_cast hs
  have step (i : ℕ) (hi : i ∈ range (q-1)) :
      prefixS q (i+1) = 4*((i:ℚ)+1) - (if twinArcA q ≤ i+1 then (q:ℚ) else 0)
        - (if twinArcB q ≤ i+1 then (q:ℚ) else 0) := by
    have hiq : i+1 < q := by linarith [mem_range.mp hi,Nat.sub_add_cancel hp.pos]
    rw [prefix_read hp h5 hiq.le,ite_eq_right hiq.not_ge,Nat.cast_succ,mul_zero,sub_zero]
  rw [sum_congr rfl step,sum_sub_distrib,sum_sub_distrib,first_moment,
    arc_prefix_mass ha (hab.trans hb).le,arc_prefix_mass (ha.trans hab) hb.le,
    Nat.cast_sub hp.pos,Nat.cast_one]
  nlinarith only [congrArg (fun x : ℚ => x*q) he]

theorem arc_weight (r : ℚ) (hd : 0 < d) (he : d ≤ q) :
    (∑ i ∈ range q, (if i+1 = d then (q:ℚ) else 0)*r^(i+1)) = q*r^d := by
  have hi (i : ℕ) : i+1 = d ↔ i = d-1 := by
    constructor <;> intro <;> linarith [Nat.sub_add_cancel hd]
  have hlt : d-1 < q := by linarith [Nat.sub_add_cancel hd]
  simp_rw [hi,ite_mul,zero_mul]
  rw [sum_ite_eq',ite_eq_left (mem_range.mpr hlt),Nat.sub_add_cancel hd]

theorem radial_sum (r : ℚ) (m : ℕ) :
    (1-r)*(∑ i ∈ range m, r^(i+1)) = r*(1-r^m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,mul_add,ih,pow_succ]; ring

theorem lag_transform (hp : q.Prime) (h5 : 5 ≤ q) (r : ℚ) :
    -(q:ℚ)^2 * finiteF q q r = 4*(∑ i ∈ range q, r^(i+1)) -
      (q:ℚ)*(r^twinArcA q + r^twinArcB q + 2*r^q) := by
  obtain ⟨_,_,ha,hab,hb,_⟩ := twin_arc_spans_exact_laws hp h5
  have step (i : ℕ) (hi : i ∈ range q) :
      -(q:ℚ)^2 * (r^(i+1)*wakeCov q (i+1)) = 4*r^(i+1)
        - (if i+1 = twinArcA q then (q:ℚ) else 0)*r^(i+1)
        - (if i+1 = twinArcB q then (q:ℚ) else 0)*r^(i+1)
        - 2*((if i+1 = q then (q:ℚ) else 0)*r^(i+1)) := by
    rw [mul_comm (r^_),← mul_assoc,lag_read hp h5 (Nat.succ_pos i) (mem_range.mp hi)]
    ring
  unfold finiteF
  rw [mul_sum,sum_congr rfl step,sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,
      ← mul_sum,← mul_sum,arc_weight _ ha (hab.trans hb).le,
      arc_weight _ (ha.trans hab) hb.le,arc_weight _ hp.pos le_rfl]
  ring

theorem finiteF_closed_form (hp : q.Prime) (h5 : 5 ≤ q) (hr : 0 < r) (hr1 : r < 1) :
    finiteF q q r / (1-r^q) = -(4*r) / ((q:ℚ)^2 * (1-r)) +
      (r^twinArcA q + r^twinArcB q + 2*r^q) / ((q:ℚ)*(1-r^q)) := by
  have hq : (0:ℚ) < q := by exact_mod_cast hp.pos
  have hd := sub_pos.mpr (pow_lt_one₀ hr.le hr1 hp.ne_zero)
  have hs := sub_pos.mpr hr1
  have he := congrArg (fun x : ℚ => (1-r)*x) (lag_transform hp h5 r)
  field_simp
  nlinarith only [he,radial_sum r q]

/-- Positive magnitude of the guaranteed injection at one incoming prime. -/
def floorMass (q : ℕ) (r : ℚ) :=
  ((if 17 ≤ q then (4:ℚ) else 1) / (q:ℚ)^2) * (r*(1-r^(q-1))/(1-r^q))

theorem floorMass_pos (hp : q.Prime) (hr : 0 < r) (hr1 : r < 1) :
    0 < floorMass q r := by
  have hq : (0:ℚ) < q := by exact_mod_cast hp.pos
  have hd := sub_pos.mpr (pow_lt_one₀ hr.le hr1 hp.ne_zero)
  have ht := sub_pos.mpr (pow_lt_one₀ hr.le hr1 (Nat.sub_pos_of_lt hp.one_lt).ne')
  unfold floorMass
  split <;> positivity

theorem finiteF_quantitative_floor (hp : q.Prime) (h5 : 5 ≤ q) (hr : 0 < r) (hr1 : r < 1) :
    finiteF q q r / (1-r^q) ≤ -((if 17 ≤ q then (4:ℚ) else 1) / (q:ℚ)^2) *
      (r*(1-r^(q-1))/(1-r^q)) := by
  let c : ℚ := if 17 ≤ q then 4 else 1
  have hm := Nat.sub_add_cancel hp.pos
  have hlow : c*(∑ i ∈ range (q-1), r^(i+1)) ≤
      ∑ i ∈ range (q-1), r^(i+1)*prefixS q (i+1) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hb : i+1 < q := by linarith [mem_range.mp hi]
    have hs := prefix_floor hp h5 (Nat.succ_pos i) hb
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left (by unfold c; split; exact hs.2 ‹_›; exact hs.1)
      (pow_nonneg hr.le _)
  have hz := full_reset hp h5
  have hend : (∑ i ∈ range q, r^(i+1)*prefixS q (i+1)) =
      ∑ i ∈ range (q-1), r^(i+1)*prefixS q (i+1) := by
    have he := sum_range_succ (fun i => r^(i+1)*prefixS q (i+1)) (q-1)
    rw [hm,hz,mul_zero,add_zero] at he
    exact he
  have hbound : c*(r*(1-r^(q-1))) ≤ -(q:ℚ)^2 * finiteF q q r := by
    rw [finite_abel,hz,mul_zero,add_zero,hend,← radial_sum,mul_left_comm c]
    exact mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr hr1.le)
  have hq : (0:ℚ) < q := by exact_mod_cast hp.pos
  have hd := sub_pos.mpr (pow_lt_one₀ hr.le hr1 hp.ne_zero)
  change _ ≤ -(c/(q:ℚ)^2) * _
  field_simp
  linarith only [hbound]

/-- Any finite collection of generated stages with nonnegative damping.
    No limit or unweighted infinite sum enters the transfer. -/
theorem damped_floor (I : Finset ℕ) (w : ℕ → ℚ) (hw : ∀ n ∈ I, 0 ≤ w n)
    (hq : ∀ n ∈ I, 5 ≤ genPrimeAt n) (hr : 0 < r) (hr1 : r < 1) :
    (∑ n ∈ I, w n * (finiteF (genPrimeAt n) (genPrimeAt n) r / (1-r^genPrimeAt n))) ≤
      -(∑ n ∈ I, w n * floorMass (genPrimeAt n) r) := by
  rw [← sum_neg_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_neg]
  apply mul_le_mul_of_nonneg_left _ (hw _ hi)
  unfold floorMass
  rw [← neg_mul]
  exact finiteF_quantitative_floor (genPrimeAt_prime i) (hq _ hi) hr hr1

end
end ExactFlickerTheorem.Research.TwinInductiveFqFloor
