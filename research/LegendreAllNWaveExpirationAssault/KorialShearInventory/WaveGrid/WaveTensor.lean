import FTDM_Orthogonal_WaveModulator.CosetTensorBridge
import FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import WaveRadii
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
open FTDM_Orthogonal_WaveModulator.CosetTensorBridge
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth
open Park01Legendre942 PowerBitmapAndBackfillClock
variable {d e p m n t c R x a b : ℕ}

theorem wave_lcm_support (hm : m ∈ cap2LcmImage (cap2SetSelbergSupport n c)) :
    0 < m ∧ (∏ p ∈ m.primeFactors, p) = m ∧
    ∀ p ∈ m.primeFactors, p ≤ scanY n 2 := by
  obtain ⟨⟨d,e⟩,h,rfl⟩ := mem_image.mp hm
  obtain ⟨hd,he⟩ := mem_product.mp h
  obtain ⟨hi,hr,hp⟩ := mem_filter.mp hd
  obtain ⟨hj,hs,hq⟩ := mem_filter.mp he
  have hd0 : 0 < d := (mem_Icc.mp hi).1
  have he0 : 0 < e := (mem_Icc.mp hj).1
  have h0 := Nat.lcm_pos hd0 he0
  refine ⟨h0,Nat.dvd_antisymm (Nat.prod_primeFactors_dvd _) (Nat.lcm_dvd ?_ ?_),?_⟩
  · exact dvd_trans (dvd_of_eq hr.symm) (prod_dvd_prod_of_subset d.primeFactors _ (fun k : ℕ => k)
      (Nat.primeFactors_mono (Nat.dvd_lcm_left d e) h0.ne'))
  · exact dvd_trans (dvd_of_eq hs.symm) (prod_dvd_prod_of_subset e.primeFactors _ (fun k : ℕ => k)
      (Nat.primeFactors_mono (Nat.dvd_lcm_right d e) h0.ne'))
  · intro p hpm
    have hL := Nat.lcm_dvd (dvd_mul_right d e) (dvd_mul_left e d)
    have hpp := Nat.prime_of_mem_primeFactors hpm
    rcases hpp.dvd_mul.mp ((Nat.dvd_of_mem_primeFactors hpm).trans hL) with h|h
    · exact (hp p (Nat.mem_primeFactors.mpr ⟨hpp,h,hd0.ne'⟩)).2
    · exact (hq p (Nat.mem_primeFactors.mpr ⟨hpp,h,he0.ne'⟩)).2

theorem wave_tensor_bit (p x : ℕ) :
    depthBand p 0 x + 1 = if p ∣ x then (p:ℤ) else 0 := by
  simp [depthBand,depthPulse,Int.natCast_dvd_natCast]

/-- Sum every nonempty strand before charging its modulus. -/
def waveInteraction (m x : ℕ) : ℤ :=
  ∑ s ∈ m.primeFactors.powerset.erase ∅, multiStrandBurauTensor s (fun _ => 0) x

theorem wave_interaction_exact (hx : 0 < x) (hr : (∏ p ∈ m.primeFactors, p) = m) :
    waveInteraction m x + 1 = if m ∣ x then (m:ℤ) else 0 := by
  have he : m ∣ x ↔ m.primeFactors ⊆ x.primeFactors := by
    simpa only [hr] using (Nat.prod_primeFactors_dvd_iff (n := m) hx.ne')
  have hadd := sum_erase_add _ (fun s => multiStrandBurauTensor s (fun _ => 0) x)
    (show ∅ ∈ m.primeFactors.powerset from mem_powerset.mpr (empty_subset _))
  rw [waveInteraction,show (1:ℤ) = multiStrandBurauTensor ∅ (fun _ => 0) x from
    (prod_empty).symm,hadd]
  simp only [multiStrandBurauTensor,← prod_one_add]
  by_cases h : m ∣ x
  · rw [ite_eq_left h]
    conv_rhs => rw [← hr,Nat.cast_prod]
    apply prod_congr rfl
    intro p hp
    rw [add_comm,wave_tensor_bit,ite_eq_left (Nat.dvd_of_mem_primeFactors (he.mp h hp))]
  · rw [ite_eq_right h]
    obtain ⟨p,hp,hn⟩ := not_subset.mp (mt he.mpr h)
    apply prod_eq_zero hp
    rw [add_comm,wave_tensor_bit,ite_eq_right]
    exact fun hd => hn (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hd,hx.ne'⟩)

theorem wave_tensor_transport (ha : scanY n 2 < a) (hg : waveGate (scanY n 2) R d)
    (hp : p.Prime) (hle : p ≤ scanY n 2) (pa : a.Prime) (b : ℕ) :
    depthBand p 0 (↑(d*a*b)) = depthBand p 0 b := by
  have h1 : ¬p ∣ d := fun h => (above_bank_iff.mp hg.1 p hp h).not_ge hle
  have h2 : ¬p ∣ a := fun h => (hle.trans_lt ha).ne ((Nat.prime_dvd_prime_iff_eq hp pa).mp h)
  apply add_right_cancel (b := (1:ℤ))
  rw [wave_tensor_bit,wave_tensor_bit]
  simp only [hp.dvd_mul,h1,h2,false_or]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
