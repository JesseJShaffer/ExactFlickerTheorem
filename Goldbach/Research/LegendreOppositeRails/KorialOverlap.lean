import Goldbach.Research.LegendreKorialRows.KorialRows
import Goldbach.Research.LegendreKorialRows.KorialStep
import Goldbach.Research.LegendreOppositeRails.KorialChart
import Goldbach.Research.LegendreOppositeRails.KorialTerminal
import Goldbach.Research.LegendreOppositeRails.KorialBalance

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {N b x y p q : ℕ} {D : Finset ℕ}

theorem ray_face (hh : insert p D ∈ rayHits (bundleBank N b x) 4 x)
    (hp : p ∉ D) : D ∈ rayHits (bundleBank N b x) 3 x := by
  rw [ray_hits_exact (fun _ h => (bundle_prime h).2.2),mem_powersetCard] at hh ⊢
  rw [card_insert_of_notMem hp] at hh
  exact ⟨(subset_insert p D).trans hh.1,Nat.succ.inj hh.2⟩

/-- Hold any three labels of an occupied four-prime ray fixed and replace
the fourth. Both hits must be at the same physical address. In fact this
address is exactly the five-prime product, with no residual cofactor. -/
theorem fourth_replacement_lock (hb : 3 ≤ b) (hn : N < (b+1)^3)
    (hx : x ∈ bundleRows N b) (hy : y ∈ bundleRows N b)
    (hp : p ∉ D) (hq : q ∉ D) (hne : p ≠ q)
    (ha : insert p D ∈ rayHits (bundleBank N b x) 4 x)
    (hc : insert q D ∈ rayHits (bundleBank N b y) 4 y) :
    x = y ∧ x = rayProduct (insert p (insert q D)) := by
  have he := (bundle_address hb hn le_rfl hx (ray_face ha hp)).symm.trans
    (bundle_address hb hn le_rfl hy (ray_face hc hq))
  subst y
  refine ⟨rfl,fifth_ray_terminal hn hx ?_⟩
  rw [ray_hits_exact (fun _ h => (bundle_prime h).2.2),mem_powersetCard] at ha hc ⊢
  exact ⟨insert_subset (ha.1 (mem_insert_self ..)) hc.1,
    by rw [card_insert_of_notMem (by simp [hne,hp]),hc.2]⟩

/-- Count the three-label faces of the active four-label bundles once.
A five-label address accounts for twenty incidences on ten faces. -/
theorem occupied_faces (hn : N < (b+1)^3) :
    4*bundleMoment N b 4 ≤ bundleMoment N b 3 + 10*bundleMoment N b 5 := by
  simp only [bundleMoment,mul_sum,←sum_add_distrib,ray_binomial]
  refine sum_le_sum fun x hx => ?_
  have hc := bundle_depth hn hx
  generalize (bundleStrikes N b x).card = k at *
  interval_cases k <;> norm_num [Nat.choose]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
