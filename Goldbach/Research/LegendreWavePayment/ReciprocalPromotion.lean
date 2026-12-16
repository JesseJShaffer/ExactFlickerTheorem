import Goldbach.Research.LegendreDivisorLedger.ReciprocalUpperCredit

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx

variable {x y z b N p : ℕ}

/-- Outstanding charge at a given bank. It requires a single lower prime
    followed by two factors strictly above the bank. -/
def unpaid (N z x : ℕ) :=
  if 1 < bankPart z x ∧ bankPart z x ≤ N then (upperBand z x).card else 0

theorem bank_base_balance (hx : x ∈ shellSet N) (hc : isZRough y x)
    (he : N < (y+1)*(z+1)) (hu : x < (z+1)^3) (hy : y ≤ z) (hz : z ≤ N) :
    (if bankPart z x = 1 then 1 else 0) + (if N < bankPart z x ∧ bankPart z x < x
      then 1 else 0) + unpaid N z x =
    (if x.Prime then 1 else 0) + (upperBand z x).card := by
  have hx1 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have hD := Nat.pos_of_dvd_of_pos (bank_dvd z hx1) hx1
  by_cases h : 1 < bankPart z x ∧ bankPart z x ≤ N
  · have hnp : ¬ x.Prime := fun hp => h.2.not_gt (by
      have hl := hp.eq_one_or_self_of_dvd _ (bank_dvd z hx1)
      rw [hl.resolve_left h.1.ne']
      exact (show N ≤ N*N by nlinarith).trans_lt (mem_Ioc.mp hx).1)
    simp [h.2.not_gt,unpaid,h,h.1.ne',hnp]
  have hb := (upper_credit_or_unread (b := 0) hx hc he hu hy hz).resolve_right
    (fun hr => h ⟨hr.2.1.one_lt,hr.2.2.2.1.trans hz⟩)
  rw [unpaid,ite_eq_right h,add_zero,← hb]
  apply congrArg (fun a : ℕ => (if bankPart z x = 1 then 1 else 0) + a)
  simp only [upperCredit]
  by_cases hn : N < bankPart z x
  · have hN : 0 < N := Nat.pos_of_ne_zero (fun h0 => by
      have := (mem_Ioc.mp hx).2
      simp [h0] at this
      exact (Nat.not_le_of_gt hx1) this.le)
    simp [hn,show bankPart z x ≠ 1 by linarith]
  · have h1 : bankPart z x = 1 := by
      exact le_antisymm (le_of_not_gt fun h2 => h ⟨h2,le_of_not_gt hn⟩) hD
    simp only [ite_eq_right (show ¬(N < bankPart z x ∧ bankPart z x < x) from fun H => hn H.1),ite_eq_left h1]

/-- A new upper signal on a previously struck address lifts the absorbed
    product across N in one step, even for repeated powers. -/
theorem promoted_bank_across_root (hx : x ∈ shellSet N) (hc : isZRough y x)
    (he : N < (y+1)*(z+1)) (hb : z ≤ b)
    (hd : 1 < bankPart z x) (hp : p ∈ upperBand z x) (hpb : p ≤ b) :
    N < bankPart b x := by
  have hx1 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have hv := bank_dvd z hx1
  have hr : isZRough y (bankPart z x) := fun a hm h => hc a hm (h.trans hv)
  let r := (bankPart z x).minFac
  have pr : r.Prime := Nat.minFac_prime hd.ne'
  obtain ⟨dr,hz⟩ := (bank_support hx1 pr).mp (Nat.minFac_dvd _)
  have hrl := above_head hd hr
  obtain ⟨hp,hl⟩ := mem_filter.mp hp
  obtain ⟨pp,_,dp⟩ := (proper_read_on_shell hx).mp hp
  have hh := ((Nat.coprime_primes pr pp).mpr (hz.trans_lt hl).ne).mul_dvd_of_dvd_of_dvd
    ((bank_support hx1 pr).mpr ⟨dr,hz.trans hb⟩) ((bank_support hx1 pp).mpr ⟨dp,hpb⟩)
  exact he.trans_le ((Nat.mul_le_mul hrl hl).trans
    (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (bank_dvd b hx1) hx1) hh))

theorem no_promotion_read (hx : x ∈ shellSet N) (hb : z ≤ b) (hn : b ≤ N)
    (h : ∀ p ∈ upperBand z x, b < p) :
    bankPart z x = bankPart b x ∧ upperBand z x = upperBand b x := by
  have hx1 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  constructor
  · unfold bankPart
    refine prod_congr ?_ (fun _ _ => rfl)
    ext p
    rw [mem_filter,mem_filter,mem_primeDivisorSupport_iff hx1]
    refine ⟨fun ⟨hp,hz⟩ => ⟨hp,hz.trans hb⟩,fun ⟨hp,hl⟩ => ⟨hp,le_of_not_gt fun hz => ?_⟩⟩
    exact (h p (mem_filter.mpr ⟨(proper_read_on_shell hx).mpr
      ⟨hp.1,hl.trans hn,hp.2⟩,hz⟩)).not_ge hl
  · ext p
    exact ⟨fun hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,h p hp⟩,fun hp =>
      mem_filter.mpr ⟨(mem_filter.mp hp).1,hb.trans_lt (mem_filter.mp hp).2⟩⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
