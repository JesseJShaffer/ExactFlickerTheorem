import WaveAxisColumn
import WaveTerminalWeights
import WaveTerminalPacking
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Park01Legendre942 LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
open LegendreTail98LargeLcmAndBlockPure
variable {n c : ℕ} {B : Finset ℕ}

theorem wave_link_charge {m : ℕ} (hc : c ∈ Icc 1 (scanY n 2))
    (hb : B ⊆ cap2SetSelbergSupport n c) (hm : m ∈ waveTopLabels n c B) :
    let D := cap2SetSelbergSupport n c
    let f (d : ℕ) := |best D idQ d| / (d:ℚ)
    let T := waveTerminal n c ∪ B
    |lambda2Weight D m| / m ≤ ∑ v ∈ (T ×ˢ T).filter (fun v => v.1.lcm v.2 = m), f v.1*f v.2 := by
  intro D f T
  let w := best D idQ
  have hT : T ⊆ D := union_subset (filter_subset _ _) hb
  have hit {e d : ℕ} (he : e ∈ D) (hd : d ∈ waveLinks n c m e) : d ∈ T ∧ e ∈ T := by
    obtain ⟨hi,hv⟩ := mem_filter.mp hd
    have hz := (mem_filter.mp hm).2.2.2
    rw [← hv] at hz
    exact ⟨wave_axis_member (mem_Icc.mp hc).1 hi he hz,
      wave_axis_member (mem_Icc.mp hc).1 he hi (by rwa [Nat.lcm_comm])⟩
  have eq : lambda2Weight D m = ∑ e ∈ T, (∑ d ∈ waveLinks n c m e, w d)*w e := by
    rw [lambda2Weight,sum_filter,sum_product_right]
    trans ∑ e ∈ D, (∑ d ∈ waveLinks n c m e, w d)*w e
    · refine sum_congr rfl fun e _ => ?_
      rw [sum_mul,waveLinks,sum_filter]
    · symm
      refine sum_subset hT fun e he he' => ?_
      have ht : waveLinks n c m e = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ hd => he' (hit he hd).2
      rw [ht,sum_empty,zero_mul]
  rw [eq,sum_filter,sum_product_right]
  refine (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)).trans ?_
  rw [qsum]
  refine sum_le_sum fun e he => ?_
  change |(∑ d ∈ waveLinks n c m e, w d)*w e| / m ≤
    ∑ d ∈ T, if d.lcm e = m then f d*f e else 0
  rw [← sum_filter]
  have h0 (d : ℕ) : 0 ≤ f d * f e := by unfold f; positivity
  rcases (waveLinks n c m e).eq_empty_or_nonempty with h|⟨d,hd⟩
  · rw [h,sum_empty,zero_mul,abs_zero,zero_div]
    exact sum_nonneg fun i _ => h0 i
  obtain ⟨_,hi,hprod⟩ := wave_link_root hc (hT he) hm hd
  have he' : m/e ∈ T.filter (fun d => d.lcm e = m) :=
    mem_filter.mpr ⟨(hit (hT he) hi).1,(mem_filter.mp hi).2⟩
  refine le_trans ?_ (single_le_sum (f := fun d => f d*f e) (fun d _ => h0 d) he')
  unfold f
  rw [abs_mul,div_mul_div_comm,← Nat.cast_mul,hprod]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (wave_link_cancellation hc (hT he) hm hi) (abs_nonneg _)) (Nat.cast_nonneg _)

theorem wave_top_weights (hc : c ∈ Icc 1 (scanY n 2)) (hb : B ⊆ cap2SetSelbergSupport n c) :
    let D := cap2SetSelbergSupport n c
    ∑ m ∈ waveTopLabels n c B, |lambda2Weight D m| / m ≤
      (totalG (waveTerminal n c) idQ / totalG D idQ + ∑ i ∈ B, |best D idQ i|/(i:ℚ))^2 := by
  intro D
  let T := waveTerminal n c ∪ B
  let G := totalG D idQ
  let f (d : ℕ) := |best D idQ d| / (d:ℚ)
  let F (v : ℕ × ℕ) := f v.1 * f v.2
  let S := T ×ˢ T
  let L := cap2LcmImage D
  have hT : T ⊆ D := union_subset (filter_subset _ _) hb
  have hL (v : ℕ × ℕ) (hv : v ∈ S) : v.1.lcm v.2 ∈ L := by
    obtain ⟨hd,he⟩ := mem_product.mp hv
    exact mem_image.mpr ⟨v,mem_product.mpr ⟨hT hd,hT he⟩,rfl⟩
  have h0 (v : ℕ × ℕ) (_ : v ∈ S) : 0 ≤ F v := by unfold F f; positivity
  have hs : (∑ i ∈ T, f i) ≤ totalG (waveTerminal n c) idQ / G + ∑ i ∈ B, |best D idQ i|/(i:ℚ) := by
    have he : (∑ i ∈ waveTerminal n c, f i) = totalG (waveTerminal n c) idQ / G := by
      rw [totalG,qsum]
      exact sum_congr rfl fun i hi => wave_terminal_best (mem_Icc.mp hc).1 hi
    rw [← he]
    have hu : (∑ i ∈ T, f i) ≤ (∑ i ∈ waveTerminal n c, f i) + ∑ i ∈ B, f i := by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun i _ => by unfold f; positivity)
    exact hu
  calc
    _ ≤ ∑ m ∈ waveTopLabels n c B, ∑ v ∈ S.filter (fun v => v.1.lcm v.2 = m), F v := by
      exact sum_le_sum fun _ hm => wave_link_charge hc hb hm
    _ ≤ ∑ m ∈ L, ∑ v ∈ S.filter (fun v => v.1.lcm v.2 = m), F v :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
        sum_nonneg fun v hv => h0 v (mem_filter.mp hv).1)
    _ = (∑ i ∈ T, f i)^2 := by
      rw [sum_fiberwise_of_maps_to hL]
      change ∑ v ∈ T ×ˢ T, f v.1*f v.2 = _
      rw [sum_product,pow_two,sum_mul]
      exact sum_congr rfl fun i _ => (mul_sum T f (f i)).symm
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun i _ => by unfold f; positivity) hs 2

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
