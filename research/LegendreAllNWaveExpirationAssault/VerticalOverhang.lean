import PriceShift
import Goldbach.Research.JhObstruction.JhM6Vertical
import Goldbach.Research.JhObstruction.JhHeadPromotion
import Goldbach.Research.JhObstruction.JhShellGrid
import Goldbach.Research.LegendreM7.MultiRulerShieldFallback
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open FirstWave PrimePulseGenerator.RecursivePrimeWaveBankPromotion

/-- Cost on [a,b) with the end convention of the wave ruler. -/
def edgeCost (N a b : ℕ) : ℤ :=
  (priceTrace N (b-1) + b) - (priceTrace N (a-1) + a)

def rulerCost (N W : ℕ) : ℤ :=
  edgeCost N (markStart W N*W) ((N+1)*(N+1)/W*W)

theorem common_edges (N W q t h : ℕ) :
    edgeCost N (t*(q*W)) ((t+h)*(q*W)) =
    edgeCost N (t*q*W) ((t*q+h*q)*W) := by
  rw [(promoted_marks W q t h).1,(promoted_marks W q t h).2]

/-- This applies equally to factorial, primorial and consecutive-product rungs. -/
theorem overhang_split {W q N : ℕ} (hq : 0 < q) (hf : 0 < markHeight (q*W) N) :
    let a := markStart W N
    let b := (N+1)*(N+1)/W
    let l := markStart (q*W) N*q
    let r := (N+1)*(N+1)/(q*W)*q
    a ≤ l ∧ l ≤ r ∧ r ≤ b ∧ l-a < q ∧ b-r < q ∧
    rulerCost N W =
      edgeCost N (a*W) (l*W) + rulerCost N (q*W) + edgeCost N (r*W) (b*W) := by
  obtain ⟨ha,hm,hb,_,hl,hr⟩ := vertical_overhang (A := N*N) (B := (N+1)*(N+1))
    (W := W) hq rfl rfl (Nat.lt_of_sub_pos hf).le
  refine ⟨ha,hm,hb,hl,hr,?_⟩
  simp only [rulerCost,edgeCost,mul_assoc]
  ring

/-- A lift preserves the prime and signed-spill reads. Even the edge cost
agrees before the additional marks on either side are included. -/
theorem generated_ruler_lift {N n h z t : ℕ} (ht : 1 ≤ t) (hz : genPrimeAt (n+2) ≤ z+1)
    (hf : h ≤ markHeight (genPrimorial (n+1)) N) (y : ℕ) :
    let W := genPrimorial n
    let V := genPrimorial (n+1)
    let p := genPrimeAt (n+1)
    let q := genPrimeAt (n+2)
    h*p ≤ markHeight W N ∧
    edgeCost N (t*V) ((t+h)*V) = edgeCost N (t*p*W) ((t*p+h*p)*W) ∧
    blockPure V t h = blockPure W (t*p) (h*p) ∧
    headSpill V t h q z y = headSpill W (t*p) (h*p) p z y ∧
    wideSpill V t h q z y = wideSpill W (t*p) (h*p) p z y := by
  obtain ⟨hh,hr⟩ := LegendreM7.shield_preserves_read ht hz hf y
  exact ⟨hh,by rw [genPrimorial_succ,common_edges],hr⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
