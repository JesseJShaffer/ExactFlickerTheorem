import PricedCrestTurns
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

theorem paid_add (c f g : ℕ → ℤ) (N A L : ℕ) :
    paidChunk c (fun p => f p + g p) N A L =
      paidChunk c f N A L + paidChunk c g N A L := by
  simp only [paidChunk,paidRim,paidArea,sum_add_distrib,mul_add]

theorem paid_scale (c f : ℕ → ℤ) (w : ℤ) (N A L : ℕ) :
    paidChunk c (fun p => w*f p) N A L =
      w*paidChunk c f N A L := by
  simp only [paidChunk,paidRim,paidArea,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  refine sum_congr rfl fun s _ => sum_congr rfl fun p _ => ?_
  ring

theorem paid_sum (c : ℕ → ℤ) (f : ℕ → ℕ → ℤ) (N A L : ℕ) (S : Finset ℕ) :
    paidChunk c (fun p => ∑ i ∈ S, f i p) N A L =
      ∑ i ∈ S, paidChunk c (f i) N A L := by
  induction S using Finset.induction_on with
  | empty => simp [paidChunk,paidRim,paidArea]
  | @insert i S hi ih => simp only [sum_insert hi,paid_add,ih]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
