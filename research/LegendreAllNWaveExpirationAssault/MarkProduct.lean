import SourceExchange
import SignedCrest
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset PrimePulseGenerator.FactorialPrimorialGeneratorSource

theorem primorial_step {x y : ℕ} (he : x ≤ y) :
    primorialUpTo x * newSources x y = primorialUpTo y := by
  have hs : (derivedGeneratorFinset y).filter (fun p => ¬x < p) = derivedGeneratorFinset x := by
    ext p
    rw [mem_filter,mem_derivedGeneratorFinset_iff_prime,mem_derivedGeneratorFinset_iff_prime]
    exact ⟨fun h => ⟨le_of_not_gt h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans he,h.2⟩,h.1.not_gt⟩⟩
  unfold primorialUpTo newSources depthProduct
  rw [←hs,prod_filter,←prod_mul_distrib]
  exact prod_congr rfl (fun p _ => by by_cases h : x < p <;> simp [h])

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
