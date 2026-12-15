import Goldbach.Research.LegendreReciprocalTurnover.TurnColumns
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N x v p q b : ℕ}

theorem exterior_column_value (hx : x ∈ shellSet N) (he : bankPart N.sqrt x*v = x)
    (hv : N < v) (hp : v.Prime) : tileValue N x = 1 := by
  have hd := (reciprocal_shell_cut (show bankPart N.sqrt x*v ∈ shellSet N by rwa [he])).mpr hv
  have heal (r : ℕ) (hr : r ∈ innerBand N x ∨ r ∈ outerBand N x) : False := by
    obtain ⟨pr,hl,hn,hrd⟩ := (late_labels hx).mp hr
    have h := (Nat.prime_dvd_prime_iff_eq pr hp).mp ((residual_late_label hx he pr hl).mp hrd)
    exact hv.not_ge (h ▸ hn)
  have hi := eq_empty_iff_forall_notMem.mpr fun r h => heal r (.inl h)
  have ho := eq_empty_iff_forall_notMem.mpr fun r h => heal r (.inr h)
  simp [tileValue,hd,lateValue,hi,ho]

theorem inner_pair_exact (hx : x ∈ shellSet N) (he : bankPart N.sqrt x*v = x)
    (hv : v < (N.sqrt+1)^3) (hr : isZRough N.sqrt v)
    (hp : p ∈ innerBand N x) (hq : q ∈ innerBand N x) (hne : p ≠ q) :
    v = p*q ∧ innerBand N x = {p,q} ∧ outerBand N x = ∅ := by
  obtain ⟨pp,lp,_,dp⟩ := (late_labels hx).mp (.inl hp)
  obtain ⟨pq,lq,_,dq⟩ := (late_labels hx).mp (.inl hq)
  have hdiv := ((Nat.coprime_primes pp pq).mpr hne).mul_dvd_of_dvd_of_dvd
    ((residual_late_label hx he pp lp).mp dp) ((residual_late_label hx he pq lq).mp dq)
  have hval : v = p*q := by
    obtain ⟨t,ht⟩ := hdiv
    have hx1 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
    have hv1 : 0 < v := Nat.pos_of_mul_pos_left (he.symm ▸ hx1 : 0 < bankPart N.sqrt x*v)
    have ht1 : 0 < t := Nat.pos_of_mul_pos_left (ht ▸ hv1 : 0 < p*q*t)
    have ht2 : t ≤ 1 := le_of_not_gt fun h => by
      have hu := above_head h (bilateral_read.mp (ht ▸ hr : isZRough N.sqrt (p*q*t))).2
      have ha := Nat.mul_le_mul (Nat.mul_le_mul lp lq) (hu.trans_le (Nat.minFac_le ht1))
      exact hv.not_ge (by rw [pow_succ,sq,ht]; exact ha)
    rwa [le_antisymm ht2 ht1,mul_one] at ht
  have hl (r : ℕ) (h : r ∈ innerBand N x ∨ r ∈ outerBand N x) : r = p ∨ r = q := by
    obtain ⟨pr,lr,_,dr⟩ := (late_labels hx).mp h
    have hd := (residual_late_label hx he pr lr).mp dr
    rwa [hval,pr.dvd_mul,Nat.prime_dvd_prime_iff_eq pr pp,Nat.prime_dvd_prime_iff_eq pr pq] at hd
  refine ⟨hval,?_,eq_empty_iff_forall_notMem.mpr ?_⟩
  · ext r
    rw [mem_insert,mem_singleton]
    exact ⟨fun h => hl r (.inl h),fun h => h.elim (fun e => e.symm ▸ hp) (fun e => e.symm ▸ hq)⟩
  intro r h
  have hm := (mem_filter.mp h).2
  rcases hl r (.inr h) with e|e
  · exact hm.not_ge (e.symm ▸ (mem_filter.mp (mem_filter.mp hp).1).2)
  exact hm.not_ge (e.symm ▸ (mem_filter.mp (mem_filter.mp hq).1).2)

/-- Opposite signs on the two surviving shapes. Repeated lower factors,
    a leftover short prime, and a mixed pair have no nonzero charge. -/
theorem pair_charge_cases (hx : x ∈ shellSet N) (hr : isZRough b x)
    (hb : N < (b+1)^3) (hp : p ∈ gapPrimes b N.sqrt)
    (hq : q ∈ gapPrimes b N.sqrt) (hne : p ≠ q) (he : p*q*v = x)
    (hval : tileValue N x ≠ 0) :
    (v.Prime ∧ N < v ∧ tileValue N x = 1) ∨
    (∃ a c : ℕ, a.Prime ∧ c.Prime ∧ N.sqrt < a ∧ a < c ∧
      c ≤ icbrtNat (N*N+2*N) ∧ v = a*c ∧ tileValue N x = -1) := by
  obtain ⟨hd,hl⟩ := pair_bank_column hx hr hb hp hq hne ⟨_,he.symm⟩ hval
  have ht := (Nat.mul_le_mul (mem_Ioc.mp (mem_filter.mp hp).1).2
    (mem_Ioc.mp (mem_filter.mp hq).1).2).trans (Nat.sqrt_le N)
  obtain ⟨hv,hu,hu',hr'⟩ := column_factor_limits hx hd he hl ht
  have hh : bankPart N.sqrt x*v = x := by rwa [hd]
  by_cases hpv : v.Prime
  · exact Or.inl ⟨hpv,hv,exterior_column_value hx hh hv hpv⟩
  right
  have hv1 : 1 < v := lt_of_le_of_lt ((mem_filter.mp hp).2.pos.trans_le
    ((mem_Ioc.mp (mem_filter.mp hp).1).2.trans (Nat.sqrt_le_self N))) hv
  have hm := Nat.minFac_prime hv1.ne'
  have hlim : v.minFac ≤ icbrtNat (N*N+2*N) := le_of_not_gt fun h =>
    hu.not_ge ((Nat.pow_le_pow_left h 2).trans (Nat.minFac_sq_le_self (by linarith) hpv))
  have hdv := Nat.minFac_dvd v
  have hj := above_head hv1 hr'
  have hN : v.minFac ≤ N := hlim.trans (hl.le.trans ht)
  have hi : v.minFac ∈ innerBand N x := mem_filter.mpr
    ⟨mem_filter.mpr ⟨(proper_read_on_shell hx).mpr
      ⟨hm,hN,(residual_late_label hx hh hm hj).mpr hdv⟩,hlim⟩,hj⟩
  have hs : 1 < (innerBand N x).card := lt_of_le_of_ne (card_pos.mpr ⟨_,hi⟩)
    (fun e => hval (by simp [tileValue,lateValue,←e]))
  obtain ⟨a,h1,c,h2,hac⟩ := one_lt_card.mp hs
  wlog hn : a < c generalizing a c
  · exact this c h2 a h1 hac.symm (lt_of_le_of_ne (le_of_not_gt hn) hac.symm)
  obtain ⟨hf,hi',ho⟩ := inner_pair_exact hx hh hu' hr' h1 h2 hac
  have hpa := (late_labels hx).mp (.inl h1)
  have hpc := (late_labels hx).mp (.inl h2)
  refine ⟨a,c,hpa.1,hpc.1,hpa.2.1,hn,(mem_filter.mp (mem_filter.mp h2).1).2,hf,?_⟩
  rw [tileValue,ite_eq_left (hd.trans_le ht),lateValue,hi',ho,card_pair hac]
  norm_num

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
