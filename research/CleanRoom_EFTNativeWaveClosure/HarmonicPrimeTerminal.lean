module

public import HarmonicPrefixMass

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

def slotTerminal (N Z x : ℕ) : Prop :=
  x.minFac ∈ rungPrimes Z ∧ N < x/x.minFac ∧ (x/x.minFac).Prime

instance slotTerminalTest (N Z x : ℕ) : Decidable (slotTerminal N Z x) := by
  unfold slotTerminal
  infer_instance

def terminalPrice (N Z x : ℕ) : ℚ :=
  if slotTerminal N Z x then slotCenter N x.minFac else 0

theorem terminal_nonneg (N Z x : ℕ) : 0 ≤ terminalPrice N Z x := by
  unfold terminalPrice
  split
  · rename_i h
    exact slot_center_nonneg N (Finset.mem_filter.mp h.1).2.pos
  · exact le_rfl

theorem terminal_debit {N Z x : ℕ} (hn : 0 < N) (hz : Z ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (ht : slotTerminal N Z x) :
    taperedDebit N N.factorial x ≤ (↑N.factorial:ℚ)*N*terminalPrice N Z x := by
  let q := x.minFac
  let r := x/q
  have hp := (Finset.mem_filter.mp ht.1).2
  have hq : q ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht.1).1).2.trans hz
  have hr : N < r := ht.2.1
  have hqr : q*r=x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hs : x.primeFactors = {q,r} := by
    rw [← hqr,Nat.primeFactors_mul hp.ne_zero ht.2.2.ne_zero,hp.primeFactors,ht.2.2.primeFactors]
    rfl
  have hnp : ¬ x.Prime := by
    intro h
    have hh : q = x := h.minFac_eq
    nlinarith
  have he := tapered_shadow_split hn hl hu N.factorial
  rw [ite_eq_right hnp,mul_zero,add_zero,slot_full_physical hn (Nat.zero_lt_of_lt hl)] at he
  rw [← he,hs,shadow_divisor_weight_double_hit (hq.trans_lt hr).ne.symm,terminalPrice,ite_eq_left ht,
    slotG_off hr,slotG_off (hr.trans_le (Nat.le_mul_of_pos_left r hp.pos)),sub_zero,add_zero]
  have hc := (slot_center_range hn hp.pos (show 0<1 by norm_num) (by simpa using hq)).1
  rw [slotBond,mul_one] at hc
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hc) (by positivity)

theorem terminal_window (N Z L H : ℕ) {D : ℕ} (hD : D ≤ N) :
    (∑ x ∈ Finset.Ioc L (L+H),terminalPrice N Z x) ≤
    ∑ p ∈ rungPrimes Z, (collarClearCount L H p D:ℚ) * slotCenter N p := by
  let X := Finset.Ioc L (L+H)
  let hits (p x : ℕ) := slotTerminal N Z x ∧ x.minFac = p
  let _ : ∀ p x, Decidable (hits p x) := fun p x => by unfold hits; infer_instance
  let g (p x : ℕ) := if hits p x then slotCenter N p else 0
  have hrow (x : ℕ) : terminalPrice N Z x = ∑ p ∈ rungPrimes Z,g p x := by
    unfold terminalPrice
    by_cases ht : slotTerminal N Z x
    · rw [Finset.sum_eq_single_of_mem x.minFac ht.1 (fun p _ h => by simp [g,hits,h.symm])]
      simp [g,hits,ht]
    · simp [g,hits,ht]
  rw [Finset.sum_congr rfl (fun x _ => hrow x),Finset.sum_comm]
  refine Finset.sum_le_sum fun p hp => ?_
  have hp' := (Finset.mem_filter.mp hp).2
  have hh {x : ℕ} (h : x ∈ X.filter (hits p)) :
      p ∣ x ∧ N < x/p ∧ (x/p).Prime := by
    obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp h
    rw [← hb]
    exact ⟨Nat.minFac_dvd _,ha.2⟩
  have hc : (X.filter (hits p)).card ≤ collarClearCount L H p D := by
    unfold collarClearCount sieveCoprimeCount
    refine Finset.card_le_card_of_injOn (fun x => x/p) ?_ ?_
    · intro x h
      obtain ⟨hd,h1,h2⟩ := hh h
      have h3 := Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨(Nat.div_lt_iff_lt_mul hp'.pos).mpr (by rw [Nat.div_mul_cancel hd]; exact h3.1),
         Nat.div_le_div_right h3.2⟩,?_⟩
      intro t htm hdiv
      have he := Finset.mem_filter.mp htm
      have heq := (h2.eq_one_or_self_of_dvd _ hdiv).resolve_left he.2.ne_one
      exact h1.not_ge (heq ▸ ((Finset.mem_Icc.mp he.1).2.trans hD) : x/p ≤ N)
    · intro x hx y hy he
      change x/p=y/p at he
      rw [← Nat.div_mul_cancel (hh hx).1,← Nat.div_mul_cancel (hh hy).1,he]
  unfold g
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (slot_center_nonneg _ hp'.pos)


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
