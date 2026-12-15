import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootOverlap
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import LimitsAndBounds.GPFownershipRules

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar LimitsAndBounds.GPFownershipRules

def orderWindow (N k : ℕ) :=
  rootWindow N (irootExec N k) (irootExec (N*N) (2*k-1))

variable {N k l : ℕ}

theorem order_bounds (hn : 1 ≤ N) (hk : 1 ≤ k) :
    let b := irootExec N k
    let y := irootExec (N*N) (2*k-1)
    1 ≤ b ∧ b ≤ y ∧ b ≤ N ∧ N < (b+1)^k ∧ y^(2*k-1) ≤ N*N := by
  let b := irootExec N k
  have h1 : 1 ≤ b := (le_irootExec_iff hk).mpr (by rwa [one_pow])
  have ha := irootExec_spec (X := N) hk
  have hm := Nat.sub_add_cancel (by linarith : 1 ≤ 2*k)
  have he : 1 ≤ 2*k-1 := by linarith
  refine ⟨h1,(le_irootExec_iff he).mpr ?_,?_,ha.2,(irootExec_spec he).1⟩
  · calc
      _ ≤ b^(k*2) := Nat.pow_le_pow_right h1 (by linarith)
      _ = b^k*b^k := by rw [pow_mul,sq]
      _ ≤ _ := Nat.mul_le_mul ha.1 ha.1
  exact (pow_one b).symm.le.trans ((Nat.pow_le_pow_right h1 hk).trans ha.1)

theorem order_window_common (hn : 1 ≤ N) (hk : 1 ≤ k) (hl : k < l) :
    orderWindow N k ∩ orderWindow N l = (shellSet N).filter Nat.Prime := by
  obtain ⟨_,_,hb,ho,_⟩ := order_bounds hn hk
  have h1 : 1 ≤ l := hk.trans hl.le
  obtain ⟨_,_,hc,_,hv⟩ := order_bounds hn h1
  have ht := Nat.sub_add_cancel hk
  have hu := Nat.sub_add_cancel h1
  have hv1 := Nat.sub_add_cancel (by linarith : 1 ≤ 2*l)
  refine distinct_order_inter (d := k-1) (e := l-1) hb hc ?_ ?_ (by linarith)
  · rwa [Nat.sub_add_cancel hk]
  rwa [show 2*(l-1)+1 = 2*l-1 by linarith]

theorem composite_one_order (hn : 1 ≤ N) {x : ℕ} (hc : ¬x.Prime)
    (hk : 1 ≤ k) (hl : 1 ≤ l)
    (h : x ∈ orderWindow N k) (h' : x ∈ orderWindow N l) : k = l := by
  rcases lt_trichotomy k l with he|he|he
  · have hi := mem_inter.mpr ⟨h,h'⟩
    rw [order_window_common hn hk he] at hi
    exact (hc (mem_filter.mp hi).2).elim
  · exact he
  have hi := mem_inter.mpr ⟨h',h⟩
  rw [order_window_common hn hl he] at hi
  exact (hc (mem_filter.mp hi).2).elim

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
