import WavePrimeWeight
import WaveSharedPrime
import WaveTensor
import WaveTerminalWeights
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Park01Legendre942 LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
variable {n c d e m u : ℕ} {B : Finset ℕ}

def waveLinks (n c m e : ℕ) :=
  (cap2SetSelbergSupport n c).filter fun d => d.lcm e = m

theorem wave_link_root (hc : c ∈ Icc 1 (scanY n 2)) (he : e ∈ cap2SetSelbergSupport n c)
    (hm : m ∈ waveTopLabels n c B) (hd : d ∈ waveLinks n c m e) :
    m/e = d/(d.gcd e) ∧ m/e ∈ waveLinks n c m e ∧ m/e * e = m := by
  obtain ⟨hl,hr⟩ := mem_filter.mp hd
  subst m
  have hs := cap2Set_quadSupport n c (mem_Icc.mp hc).1
  have hd0 := support_pos hs hl
  have he0 := support_pos hs he
  have h0 := Nat.div_mul_cancel (Nat.dvd_lcm_right d e)
  have hdiv : d.lcm e/e = d/(d.gcd e) := by
    apply Nat.div_eq_of_eq_mul_left he0
    apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left _ hd0)
    rw [Nat.gcd_mul_lcm,← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  have hf : Squarefree (d.lcm e/e*e) := by
    rw [h0,← (wave_lcm_support (mem_filter.mp hm).1).2.1]
    exact Nat.squarefree_prod_primeFactors _
  refine ⟨hdiv,mem_filter.mpr ⟨?_,(Nat.coprime_of_squarefree_mul hf).lcm_eq_mul.trans h0⟩,h0⟩
  rw [hdiv]
  exact hs.closed (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d e)) hl

theorem wave_link_extra (hc : c ∈ Icc 1 (scanY n 2)) (he : e ∈ cap2SetSelbergSupport n c)
    (hm : m ∈ waveTopLabels n c B) (hd : d ∈ (waveLinks n c m e).erase (m/e)) :
    let D := cap2SetSelbergSupport n c
    ∃ g, Nat.Prime g ∧ g ∣ e ∧ (e/g).Prime ∧ d = g*(m/e) ∧
      0 ≤ best D idQ d ∧ best D idQ d ≤ -best D idQ (m/e) := by
  intro D
  obtain ⟨hne,hd⟩ := mem_erase.mp hd
  have hx := (wave_link_root hc he hm hd).1
  have hg : d.gcd e ≠ 1 := fun h => hne (by rw [hx,h,Nat.div_one])
  obtain ⟨hi,hh⟩ := mem_filter.mp hd
  obtain ⟨hu,hp,hk,ht⟩ := wave_shared_prime hc hi he (hh ▸ hm) hg
  have hj : d = d.gcd e * (m/e) := by rw [hx,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  refine ⟨_,hp,Nat.gcd_dvd_right d e,hk,hj,?_⟩
  have ht' := wave_prime_weight (n := n) (c := c) (mem_Icc.mp hc).1 hp
    (show (m/e).Prime by rw [hx]; exact hu) (hj ▸ ht)
  rwa [← hj] at ht'

theorem wave_link_cancellation (hc : c ∈ Icc 1 (scanY n 2))
    (he : e ∈ cap2SetSelbergSupport n c) (hm : m ∈ waveTopLabels n c B)
    (hi : m/e ∈ waveLinks n c m e) :
    let w := best (cap2SetSelbergSupport n c) idQ
    |∑ d ∈ waveLinks n c m e, w d| ≤ |w (m/e)| := by
  intro w
  let S := (waveLinks n c m e).erase (m/e)
  rw [← sum_erase_add _ w hi]
  by_cases h : S.Nonempty
  · obtain ⟨d,hd⟩ := h
    obtain ⟨g,hg,hge,hk,_,h1,h2⟩ := wave_link_extra hc he hm hd
    have h0 : 0 ≤ -w (m/e) := h1.trans h2
    have hsub : S ⊆ {g*(m/e),(e/g)*(m/e)} := by
      intro j hj
      obtain ⟨p,hp,hpe,_,eq,_⟩ := wave_link_extra hc he hm hj
      rcases hp.dvd_mul.mp (show p ∣ g*(e/g) by rwa [Nat.mul_div_cancel' hge]) with ha|ha
      · rw [eq,(Nat.prime_dvd_prime_iff_eq hp hg).mp ha]
        exact mem_insert_self _ _
      · rw [eq,(Nat.prime_dvd_prime_iff_eq hp hk).mp ha]
        exact mem_insert_of_mem (mem_singleton_self _)
    have hle : S.card ≤ 2 := (card_le_card hsub).trans
      ((card_insert_le _ _).trans (by rw [card_singleton]))
    have he' (j : ℕ) (hj : j ∈ S) : 0 ≤ w j ∧ w j ≤ -w (m/e) := by
      obtain ⟨_,_,_,_,_,h⟩ := wave_link_extra hc he hm hj
      exact h
    have hu : (∑ j ∈ S, w j) ≤ 2 * -w (m/e) := calc
      _ ≤ ∑ _j ∈ S, -w (m/e) := sum_le_sum fun j hj => (he' j hj).2
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) h0
    have hl : 0 ≤ ∑ j ∈ S, w j := sum_nonneg fun j hj => (he' j hj).1
    rw [abs_of_nonpos (neg_nonneg.mp h0),abs_le]
    change - - w (m/e) ≤ (∑ j ∈ S, w j) + w (m/e) ∧ _
    constructor <;> linarith only [hu,hl]
  · change |(∑ d ∈ S, w d) + _| ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty,zero_add]


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
