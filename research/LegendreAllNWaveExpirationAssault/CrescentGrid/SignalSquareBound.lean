import AbsorbedLayers
import SignalTranspose
import BundleDepth
import SignedAxisLaw
import SquareBitmapCost

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N b x : ℕ}

/-- Five times the supplemental allowance. At a full five-source row there are
    ten columns and the deficit to restore is twenty-four. -/
def fifthReceipt (N x : ℕ) :=
  if axisDepth N x = 5 then 12*(bankProductsAt N N x).card else 0

def correctedSignal (N b : ℕ) : ℤ :=
  5*(signalMain N b - signalGrid N b) + ∑ x ∈ headRows N b, (fifthReceipt N x : ℤ)

theorem fifth_price (hb : N < (b+1)^3) (hz : b ≤ gridRoot N) (h2 : 2 ≤ b)
    (hx : x ∈ headRows N b) :
    fifthReceipt N x ≤ 5*axisLoss N x ∧ 5*axisLoss N x ≤ fifthReceipt N x +
      if x ∈ squareShadow N b (gridRoot N) then 20 else 0 := by
  have h1 : 1 ≤ gridRoot N := le_trans (by linarith : 1 ≤ b) hz
  by_cases h5 : axisDepth N x = 5
  · have hcap := bundle_pascal_cap hb h1 hx
    rw [h5] at hcap
    change (bankProductsAt N N x).card ≤ 10 at hcap
    by_cases hm : x ∈ squareShadow N b (gridRoot N)
    · norm_num [fifthReceipt,axisLoss,h5,hm]
      constructor <;> linarith only [hcap]
    norm_num [fifthReceipt,axisLoss,h5,hm,(full_bundle_counts hb h1 hx hm).2 h5]
  rw [fifthReceipt,ite_eq_right h5,zero_add]
  refine ⟨Nat.zero_le _,?_⟩
  unfold axisLoss
  split
  · rename_i h
    rw [ite_eq_left (absorbed_triple_visible h2 hx h.1 h.2)]
    norm_num
  split
  · rename_i h
    by_cases hm : x ∈ squareShadow N b (gridRoot N)
    · rw [ite_eq_left hm]
      exact (Nat.mul_le_mul_left 5 (Nat.sub_le 3 _)).trans (by norm_num)
    rw [(full_bundle_counts hb h1 hx hm).1 h,Nat.sub_self,mul_zero]
    exact Nat.zero_le _
  simp only [mul_zero,Nat.zero_le]

theorem corrected_signal_bracket (hb : N < (b+1)^3) (hz : b ≤ gridRoot N) (h2 : 2 ≤ b) :
    let P : ℤ := ((shellSet N).filter Nat.Prime).card
    let upper := 2*N / b + (gapPrimes b (gridRoot N)).card
    correctedSignal N b ≤ 5*P ∧
    5*P + 20*((2*N / gridRoot N : ℕ) : ℤ) ≤ correctedSignal N b + 20*(upper : ℤ) := by
  have h1 : 1 ≤ b := by linarith
  have h := signed_signal_conservation hb (h1.trans hz) (hz.trans (grid_root_le _))
  have hl := sum_le_sum (s:=headRows N b) (fun _ hx => (fifth_price hb hz h2 hx).1)
  have hu := sum_le_sum (s:=headRows N b) (fun _ hx => (fifth_price hb hz h2 hx).2)
  rw [←mul_sum] at hl
  rw [←mul_sum,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul] at hu
  have hs := square_shadow_bound (N:=N) h1 hz
  have hcard := card_le_card (show ((headRows N b).filter
    (· ∈ squareShadow N b (gridRoot N))) ⊆ squareShadow N b (gridRoot N)
      from fun _ hv => (mem_filter.mp hv).2)
  dsimp only [correctedSignal]
  constructor <;> zify at hl hu hs hcard ⊢ <;> linarith only [hl,hu,hs,hcard,h]

theorem corrected_signal_reduction
    (h : ∀ N : ℕ, 30 ≤ N → 0 < correctedSignal N (icbrtNat N)) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  intro n hn
  rcases lt_or_ge n 30 with hl|hl
  · exact FirstWave.first_thirty_shells hn hl
  have hz : icbrtNat n ≤ gridRoot n :=
    le_icbrtNat_of_cube_le ((icbrtNat_spec n).1.trans (by nlinarith))
  have h2 : 2 ≤ icbrtNat n := le_icbrtNat_of_cube_le (by linarith)
  have hp := (h n hl).trans_le (corrected_signal_bracket (icbrtNat_spec n).2 hz h2).1
  have he : (0:ℤ) < ((shellSet n).filter Nat.Prime).card := by linarith only [hp]
  obtain ⟨p,hm⟩ := card_pos.mp (show 0 < ((shellSet n).filter Nat.Prime).card by exact_mod_cast he)
  obtain ⟨hi,pp⟩ := mem_filter.mp hm
  obtain ⟨ha,hu⟩ := mem_Ioc.mp hi
  exact ⟨p,pp,ha,by nlinarith only [hu]⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
