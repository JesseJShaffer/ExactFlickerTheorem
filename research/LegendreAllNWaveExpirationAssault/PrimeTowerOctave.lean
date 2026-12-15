import PowerTailPayment
import VerticalPowerTail
import OwnerPairs
import Goldbach.limits.PureNDyadicPrimeSupply
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open Goldbach.limits.PureNDyadicPrimeSupply PrimePulseGenerator.FactorialPrimorialGeneratorSource

def nextOwnerBand (z : ℕ) := (derivedGeneratorFinset (2*z)).filter (z < ·)

theorem nextOwnerBand_size {z k : ℕ} (hk : 2^k ≤ z) :
    k*(nextOwnerBand z).card ≤ 4*z := by
  have h : 2^(k*(nextOwnerBand z).card) ≤ 2^(4*z) := by
    rw [pow_mul,←prod_const]
    apply le_trans _ (show primorialUpTo (2*z) ≤ 2^(4*z) by
      have h := odd_primorial_le_four_pow (2*z)
      rwa [show (4:ℕ)=2^2 by norm_num,←pow_mul,←mul_assoc] at h)
    apply le_trans (b := ∏ p ∈ nextOwnerBand z, p)
    · exact prod_le_prod fun _ hp => hk.trans (mem_filter.mp hp).2.le
    exact prod_le_prod_of_subset_of_one_le (filter_subset _ _)
      (fun _ hp _ => (mem_derivedGeneratorFinset_iff_prime.mp hp).2.pos)
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h

theorem tier_octave {z N r k : ℕ} (hk : 2^k ≤ z) :
    k*z^r*(latePowers N z r).card ≤
    12*N + k*z^r*(latePowers N (2*z) r).card := by
  let B := nextOwnerBand z
  let s := latePowers N z r \ latePowers N (2*z) r
  have hz : 0 < z := (show 0 < 2^k by positivity).trans_le hk
  have hs : s.image pairAddress ⊆ B.biUnion fun q => priorTower N q (r+1) := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hv
    obtain ⟨hm,q,hq,hp,hd⟩ := mem_filter.mp h1
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hq
    have hc : q ≤ 2*z := le_of_not_gt fun h =>
      h2 (mem_filter.mpr ⟨hm,q,mem_Ioc.mpr ⟨h,hu⟩,hp,hd⟩)
    obtain ⟨_,_,_,hu',ha,hb⟩ := paid_pair_spec hm
    have he := (Nat.le_of_dvd (Nat.succ_pos _) hd).trans hu'
    refine mem_biUnion.mpr ⟨q,mem_filter.mpr
      ⟨mem_derivedGeneratorFinset_iff_prime.mpr ⟨hc,hp⟩,hl⟩,?_⟩
    rw [priorTower,ite_eq_left he]
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha,hb⟩,dvd_mul_of_dvd_right hd _⟩
  have hc : z^(r+1)*s.card ≤ B.card*(3*N) := by
    have hi := (paid_address_unique N).mono (show (s : Set (ℕ × ℕ)) ⊆ ownerPairs N from
      fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).1)
    rw [←card_image_of_injOn hi]
    apply (Nat.mul_le_mul_left _ ((card_le_card hs).trans card_biUnion_le)).trans
    rw [mul_sum]
    apply (sum_le_sum (g := fun _ => 3*N) ?_).trans (by simp)
    intro q hq
    have h : z < q := (mem_filter.mp hq).2
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h.le _)).trans (priorTower_cap (hz.trans h))
  have hv : k*z^r*s.card ≤ 12*N := by
    apply Nat.le_of_mul_le_mul_left _ hz
    rw [pow_succ] at hc
    linarith only [Nat.mul_le_mul_left k hc,Nat.mul_le_mul_right N
      (show k*B.card ≤ 4*z from nextOwnerBand_size hk)]
  have h1 : (latePowers N z r).card ≤ s.card+(latePowers N (2*z) r).card :=
    le_trans (card_le_card (show latePowers N z r ⊆ s ∪ latePowers N (2*z) r from
      fun a ha => mem_union.mpr (or_iff_not_imp_right.mpr
        (fun hi => mem_sdiff.mpr ⟨ha,hi⟩)))) (card_union_le _ _)
  linarith only [Nat.mul_le_mul_left (k*z^r) h1,hv]

theorem lifted_tower_count {N z r k : ℕ} (hk : 2^k ≤ z) (hr : 1 ≤ r) :
    k*z^r*(latePowers N z r).card ≤ 24*N := by
  have hz : 0 < z := (show 0 < 2^k by positivity).trans_le hk
  have hb : ∀ m : ℕ, N ≤ 2^m*z → k*z^r*(latePowers N z r).card ≤ 24*N := by
    intro m
    induction m generalizing z with
    | zero =>
      intro h
      rw [pow_zero,one_mul] at h
      have he : latePowers N z r = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨_,q,hq,_⟩ := mem_filter.mp hv
        exact (mem_Ioc.mp hq).1.not_ge ((mem_Ioc.mp hq).2.trans h)
      simp [he]
    | succ m ih =>
      intro h
      have hh : z ≤ 2*z := by linarith
      have hc := ih (hk.trans hh) (hz.trans_le hh) (by rwa [←mul_assoc,←pow_succ])
      have hd : 2*(k*z^r) ≤ k*(2*z)^r := by
        rw [mul_pow]
        linarith only [Nat.mul_le_mul_right (k*z^r) (show 2 ≤ (2:ℕ)^r from
          Nat.le_self_pow (by linarith) 2)]
      linarith only [Nat.mul_le_mul_right (latePowers N (2*z) r).card hd,
        hc,tier_octave (N := N) (r := r) hk]
  exact hb (Nat.log 2 N+1) ((Nat.lt_pow_succ_log_self (by norm_num : 1<2) N).le.trans
    (Nat.le_mul_of_pos_right _ hz))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
