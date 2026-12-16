import Goldbach.Research.LegendreWavePayment.ReciprocalPromotion

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock

variable {x y z b N p : ℕ}

/-- A positive terminal charge has the same lower product and the same
    two upper factors at every preceding cut above the cube frontier. -/
theorem unpaid_persists_backwards (hx : x ∈ shellSet N) (hc : isZRough y x)
    (he : N < (y+1)*(z+1)) (hu : x < (z+1)^3)
    (hb : z ≤ b) (hn : b ≤ N) (h : 0 < unpaid N b x) :
    bankPart z x = bankPart b x ∧ upperBand z x = upperBand b x := by
  have hd : 1 < bankPart b x ∧ bankPart b x ≤ N := by
    by_contra h'
    simp only [unpaid,ite_eq_right h',lt_self_iff_false] at h
  rw [unpaid,ite_eq_left hd] at h
  obtain ⟨p,hp⟩ := card_pos.mp h
  obtain ⟨hD,_,_,q,pq,hq,_,hqv,_⟩ := short_bank_upper_pair hx hc
    (he.trans_le (Nat.mul_le_mul_left _ (Nat.succ_le_succ hb)))
    (hu.trans_le (Nat.pow_le_pow_left (Nat.succ_le_succ hb) 3)) hd.1 hd.2 hp
  have hx1 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have ha := Nat.mul_div_cancel' (bank_dvd b hx1)
  rw [hqv] at ha
  have hD0 : bankPart b x ≤ z := le_of_not_gt fun ht => hu.not_ge (by
    rw [pow_succ',sq]
    exact (Nat.mul_le_mul ht (Nat.mul_le_mul (hb.trans_lt (mem_filter.mp hp).2)
      (hb.trans_lt hq))).trans ha.le)
  refine no_promotion_read hx hb hn fun r hr => ?_
  obtain ⟨hr,hz⟩ := mem_filter.mp hr
  obtain ⟨pr,_,dr⟩ := (proper_read_on_shell hx).mp hr
  have hdv : r ∣ bankPart b x * (p*q) := by rwa [ha]
  rcases pr.dvd_mul.mp hdv with hl|ht
  · exact (hz.not_ge (((Nat.prime_dvd_prime_iff_eq pr hD).mp hl).le.trans hD0)).elim
  rcases pr.dvd_mul.mp ht with h'|h'
  · rw [(Nat.prime_dvd_prime_iff_eq pr ((upper_residual_iff hx).mp hp).1).mp h']
    exact (mem_filter.mp hp).2
  · rwa [(Nat.prime_dvd_prime_iff_eq pr pq).mp h']

theorem unpaid_after_promotion (hx : x ∈ shellSet N) (hc : isZRough y x)
    (he : N < (y+1)*(z+1)) (hu : x < (z+1)^3)
    (hb : z ≤ b) (hn : b ≤ N) :
    unpaid N b x =
      if ∀ p ∈ upperBand z x, b < p then unpaid N z x else 0 := by
  split
  · rename_i h
    obtain ⟨hr,hr'⟩ := no_promotion_read hx hb hn h
    rw [unpaid,unpaid,hr,hr']
  · rename_i h
    exact Nat.eq_zero_of_not_pos fun hh => h (fun _ hp => (mem_filter.mp
      ((unpaid_persists_backwards hx hc he hu hb hn hh).2 ▸ hp :
        _ ∈ upperBand b x)).2)

/-- Scanning short integer factors pays exactly the expired charges.
    The new bank does not need to be built. -/
theorem unpaid_scan_transfer (hx : x ∈ shellSet N) (hc : isZRough y x)
    (he : N < (y+1)*(z+1)) (hu : x < (z+1)^3)
    (hb : z ≤ b) (hn : b ≤ N) :
    unpaid N z x = unpaid N b x +
      if 1 < bankPart z x ∧ bankPart z x ≤ N then (pairRead z b (x / bankPart z x)).card
      else 0 := by
  rw [unpaid_after_promotion hx hc he hu hb hn]
  by_cases h : 1 < bankPart z x ∧ bankPart z x ≤ N
  · rw [ite_eq_left h,unpaid,ite_eq_left h]
    by_cases hr : ∀ p ∈ upperBand z x, b < p
    · have hem : shortDoors z b (x / bankPart z x) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
        have hl := hr p (short_door_upper hx hc he hu h.1 hp)
        exact hl.not_ge ((mem_Ioc.mp (mem_filter.mp hp).1).2.trans (min_le_left _ _))
      rw [ite_eq_left hr]
      simp [pairRead,hem]
    rw [ite_eq_right hr,zero_add]
    rcases pair_read_or_miss (b := b) hx hc he hu h.1 h.2 with h'|h'
    · rw [h']
    exact (hr fun _ hp => (short_pair_missed hx hc he hu h.1 h.2 hp h').2.2.2.2.1).elim
  · simp [unpaid,h]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
