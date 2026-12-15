import TurnSurvival
import TurnReturn
import TurnFloor
import TurnPulse

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock

variable {N W b c q : ℕ}

theorem floor_conservation (hW : 2 ∣ W) (hb : N < (b+1)^3) (h1 : 1 ≤ b)
    (hw : b ≤ N.sqrt) :
    placedFloor W N b + (∑ x ∈ pulse1Survivors W N b, headRebate N x) =
      (((unitShell W N).filter Nat.Prime).card:ℤ) := by
  let A := pulse1Survivors W N b
  have he : A.filter Nat.Prime = (unitShell W N).filter Nat.Prime := by
    ext x
    simp only [A,pulse1Survivors,mem_filter]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    apply above_bank_iff.mpr
    intro p hp hd
    rw [(Nat.prime_dvd_prime_iff_eq hp h.2).mp hd]
    exact (hw.trans (Nat.sqrt_le_self N)).trans_lt (lt_of_le_of_lt (by nlinarith)
      (mem_Ioc.mp (mem_filter.mp h.1).1).1)
  have hh (x : ℕ) (hx : x ∈ A) :
      placedScore N b x + headRebate N x = (if x.Prime then (1:ℤ) else 0) +
        if 1 < (struckLabels (gapPrimes b N.sqrt) x).card ∧ tileValue N x < 0 then 1 else 0 := by
    obtain ⟨hx,hr⟩ := mem_filter.mp hx
    obtain ⟨hs,hc⟩ := mem_filter.mp hx
    rw [placed_score_exact hs hr hb h1 hw]
    exact first_order_rebate hs hc hW hr hb hw
  have h := sum_congr (s₁ := A) rfl hh
  simp only [sum_add_distrib,sum_boole] at h
  rw [placedFloor,←he,←split_loss_exact hW hb hw,sub_add_eq_add_sub,sub_eq_iff_eq_add]
  exact h

theorem bank_carrier_antitone (W N : ℕ) (h : b ≤ c) :
    pulse1Survivors W N c ⊆ pulse1Survivors W N b := by
  intro x hx
  obtain ⟨hx,hr⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,above_bank_iff.mpr fun p hp hd =>
    h.trans_lt (above_bank_iff.mp hr _ hp hd)⟩

/-- All removed addresses are disjointly paid. Both endpoints may be
    composite, and a simultaneous batch need not use consecutive primes. -/
theorem floor_rebound (hW : 2 ∣ W) (hb : N < (b+1)^3) (h1 : 1 ≤ b)
    (hbc : b ≤ c) (hw : c ≤ N.sqrt) :
    placedFloor W N c = placedFloor W N b +
      ∑ x ∈ pulse1Survivors W N b \ pulse1Survivors W N c, headRebate N x := by
  have h := floor_conservation hW hb h1 (hbc.trans hw)
  have h' := floor_conservation hW (hb.trans_le
    (Nat.pow_le_pow_left (Nat.succ_le_succ hbc) 3)) (h1.trans hbc) hw
  have he := sum_sdiff (bank_carrier_antitone W N hbc) (f := headRebate N)
  linarith

theorem floor_monotone (hW : 2 ∣ W) (hb : N < (b+1)^3) (h1 : 1 ≤ b)
    (hbc : b ≤ c) (hw : c ≤ N.sqrt) : placedFloor W N b ≤ placedFloor W N c := by
  rw [floor_rebound hW hb h1 hbc hw]
  exact le_add_of_nonneg_right (sum_nonneg fun x _ => head_rebate_nonnegative N x)

theorem next_owner_rebound (hW : 2 ∣ W) (hb : N < q^3) (hq : q.Prime)
    (hw : q ≤ N.sqrt) :
    placedFloor W N q = placedFloor W N (q-1) +
      strikeMass (headRebate N) (pulse1Survivors W N (q-1)) q := by
  have he : pulse1Survivors W N (q-1) \ pulse1Survivors W N q =
      strikeOn (pulse1Survivors W N (q-1)) q := by
    ext x
    rw [mem_sdiff,strikeOn,mem_filter]
    apply and_congr_right
    intro hx
    obtain ⟨hx,hr⟩ := mem_filter.mp hx
    constructor
    · intro h
      by_contra hd
      apply h
      refine mem_filter.mpr ⟨hx,above_bank_iff.mpr fun p hp hp' => ?_⟩
      have hl := above_bank_iff.mp hr p hp hp'
      have ht := Nat.sub_add_cancel hq.one_le
      exact lt_of_le_of_ne (by linarith) fun e => hd (e.symm ▸ hp')
    intro hd h
    exact (above_bank_iff.mp (mem_filter.mp h).2 q hq hd).false
  rw [floor_rebound hW (b := q-1) (by rwa [Nat.sub_add_cancel hq.one_le])
    (by have hh := Nat.sub_add_cancel hq.one_le; linarith [hq.two_le]) (Nat.sub_le q 1) hw,
    he,strikeMass]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
