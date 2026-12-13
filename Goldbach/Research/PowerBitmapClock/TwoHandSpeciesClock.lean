module

public import Goldbach.Research.PowerBitmapClock.StaticValuationBitmap
public import PrimePulseGenerator.PrimePulseGeneratorSource
public import ExactSpecies.NativeOmegaV4_QuarterTurnRotor
public import ExactSpecies.RSC_canonicalDefinitions
public import ExactSpecies.PrimeEX.PrimeExDefinitions
public import Topologies.Domains.ExactExponentDomains_PrimeEx
public import LimitsAndBounds.GPFownershipRules
public import LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
public import Operations.OMC.OMC5iBER_Definition

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.PowerBitmapAndBackfillClock

@[expose] public section


open PrimePulseGenerator.PrimePulseGeneratorSource
open Finset Topologies.Domains.ExactExponentDomains_PrimeEx
open ExactSpecies.RSC_canonicalDefinitions ExactSpecies.PrimeEX.PrimeExDefinitions
open LimitsAndBounds.GPFownershipRules Operations.OMC.OMC5iBER_Definition
open LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge

variable {n k d u x y E : ℕ}

/-- A witness for i additional factors above the head. Only physical divisor
    pulses and the residual quotient are read. No prime labels enter this test. -/
def extraPulse (z : ℕ) : ℕ → ℕ → Bool
  | 0, a => (z+1).ble a
  | i+1, a => (List.range (a.sqrt+1)).any fun d =>
    (z+1).ble d && (bPulse d 0 a == 1) && extraPulse z i (a/d)

/-- Retain both readings of the native procession chart at the same address. -/
def speciesClock (m : ℕ) : ℕ × ℕ :=
  ((omegaProcessionChart m).2.2, (omegaProcessionChart m).2.1)

theorem clock_indexed (hn : 1 ≤ n) :
    let I : IndexedRSC5Tuple := indexedRSC5Of n
    speciesClock n = (I.k + I.j + I.ell - I.s, I.k + 2*I.B + 3*I.ell) := by
  obtain ⟨_,_,_,_,_,hw,hv⟩ := indexedRSC5_omega_and_bigOmega_conservation hn
  exact Prod.ext hw.symm hv.symm

theorem clock_tower (hn : 1 ≤ n) :
    bigOmega n = ∑ p ∈ primeDivisorSupport n, vpNat p n := by
  exact sum_congr rfl fun _ h => (shadow_depth_eq_primeEX
    ((mem_primeDivisorSupport_iff hn).mp h).1 hn).symm

theorem clock_bounds (hn : 1 ≤ n) : smallOmega n ≤ bigOmega n := by
  have h : ∑ _p ∈ primeDivisorSupport n, (1 : ℕ) ≤ bigOmega n := by
    refine sum_le_sum fun p h => ?_
    obtain ⟨hp,hd⟩ := (mem_primeDivisorSupport_iff hn).mp h
    exact (depth_gate hp hn).mpr (by rwa [pow_one])
  simpa [smallOmega] using h

theorem clock_nonunit (hn : 2 ≤ n) : 1 ≤ smallOmega n := by
  have h := Nat.minFac_prime (show n ≠ 1 by linarith)
  exact card_pos.mpr ⟨_, (mem_primeDivisorSupport_iff (by linarith : 1 ≤ n)).mpr
    ⟨h, Nat.minFac_dvd n⟩⟩

theorem clock_prime_iff (n : ℕ) :
    repeatIndexDelta n = 0 ∧ smallOmega n = 1 ↔ n.Prime := by
  constructor
  · rintro ⟨he,hw⟩
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (primeDivisorSupport n).card from Nat.zero_lt_one.trans_eq hw.symm)
    have h2 : 2 ≤ n := (mem_Icc.mp (mem_filter.mp hp).1).1.trans (mem_Icc.mp (mem_filter.mp hp).1).2
    have hc := clock_bounds (show 1 ≤ n by linarith)
    exact bigOmega_eq_one_imp_prime h2 (by linarith [Nat.sub_eq_zero_iff_le.mp he])
  · intro hp
    have hc := clock_bounds hp.pos
    have hw := clock_nonunit hp.two_le
    have he := bigOmega_prime_eq_one hp
    exact ⟨Nat.sub_eq_zero_of_le (he.trans_le hw), le_antisymm (hc.trans he.le) hw⟩

/-- Repeated factors keep their indexed square and cube registers. -/
theorem clock_pure_iff (hn : 1 ≤ n) :
    IsPurePk k n ↔ repeatIndexDelta n = 0 ∧ bigOmega n = k := by
  obtain ⟨hs,_,_,_,_,hw,hv⟩ := indexedRSC5_omega_and_bigOmega_conservation hn
  constructor
  · rintro ⟨_,hk,hj,hc⟩
    have hb := B_eq_zero_of_j_eq_zero hj
    have h0 := Nat.eq_zero_of_le_zero (hs.trans hj.le)
    simp only [hk,hj,hc,hb,h0, mul_zero, add_zero, Nat.sub_zero] at hw hv
    exact ⟨Nat.sub_eq_zero_of_le (hv.symm.trans_le hw.le), hv.symm⟩
  · rintro ⟨he,hk⟩
    have ha := (repeatIndexDelta_eq_zero_iff_all_exp_one hn).mp he
    have hj : (indexedRSC5Of n).j = 0 := by
      dsimp only [indexedRSC5Of]
      refine sum_eq_zero fun p hp => ?_
      change sqInd (eDepthExec n p) = 0
      rw [ha p hp]; rfl
    have hc : (indexedRSC5Of n).ell = 0 := by
      dsimp only [indexedRSC5Of]
      refine sum_eq_zero fun p hp => ?_
      change cbExp (eDepthExec n p) = 0
      rw [ha p hp]; rfl
    exact ⟨hn, by linarith [B_eq_zero_of_j_eq_zero hj], hj, hc⟩

theorem clock_support_mul (hd : 1 ≤ d) (hu : 1 ≤ u) :
    primeDivisorSupport (d*u) = primeDivisorSupport d ∪ primeDivisorSupport u := by
  ext p
  rw [mem_primeDivisorSupport_iff (Nat.mul_pos hd hu), mem_union,
    mem_primeDivisorSupport_iff hd, mem_primeDivisorSupport_iff hu, ← and_or_left]
  exact and_congr_right fun hp => hp.dvd_mul

theorem clock_hyperbola (hd : 1 ≤ d) (hu : 1 ≤ u) :
    bigOmega (d*u) = bigOmega d + bigOmega u ∧
    smallOmega d + smallOmega u =
      smallOmega (d*u) + (primeDivisorSupport d ∩ primeDivisorSupport u).card := by
  constructor
  · exact ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP_mul hd hu
  · unfold smallOmega
    rw [clock_support_mul hd hu, card_union_add_card_inter]

theorem extraPulse_read {z : ℕ} (hz : 1 ≤ z) (i : ℕ) (hx : 1 ≤ x)
    (clear : ∀ p : ℕ, p.Prime → p ∣ x → z < p) :
    extraPulse z i x = true ↔ i < bigOmega x := by
  induction i generalizing x with
  | zero =>
    rw [extraPulse,Nat.ble_eq]
    rcases Nat.eq_or_lt_of_le hx with he | he
    · rw [← he, show bigOmega 1 = 0 from rfl]
      exact iff_of_false (fun h => Nat.not_succ_le_self 1 ((Nat.succ_le_succ hz).trans h)) (Nat.lt_irrefl _)
    · have hmin := clear _ (Nat.minFac_prime he.ne') (Nat.minFac_dvd x)
      exact iff_of_true (hmin.trans_le (Nat.minFac_le hx)) ((clock_nonunit he).trans (clock_bounds hx))
  | succ i ih =>
    rw [extraPulse, List.any_eq_true]
    simp only [List.mem_range, Nat.lt_succ_iff, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq]
    have aux (a : ℕ) (ha : 1 ≤ a) : bPulse a 0 x = 1 ↔ a ∣ x := by
      simpa using (bPulse_eq_one_iff_dvd (q := a) (p := 0) (d := x) ha (by simpa))
    have recRead (a : ℕ) (ha : 1 ≤ a) (hd : a ∣ x) :
        extraPulse z i (x/a) = true ↔ i < bigOmega (x/a) := by
      apply ih (Nat.div_pos (Nat.le_of_dvd hx hd) ha)
      exact fun p h hp => clear p h (hp.trans (Nat.div_dvd_of_dvd hd))
    constructor
    · rintro ⟨a,_,⟨ha,hb⟩,hc⟩
      have ha' : 2 ≤ a := (Nat.succ_le_succ hz).trans ha
      have ha1 : 1 ≤ a := by linarith
      have hd := (aux a ha1).mp hb
      have hmul := (clock_hyperbola ha1 (Nat.div_pos (Nat.le_of_dvd hx hd) ha1)).1
      rw [Nat.mul_div_cancel' hd] at hmul
      linarith [(recRead a ha1 hd).mp hc, clock_nonunit ha',clock_bounds ha1]
    · intro h
      have hne : x ≠ 1 := by
        rintro rfl
        rw [show bigOmega 1 = 0 from rfl] at h
        exact (Nat.not_lt_zero _ h)
      have hn : ¬x.Prime := fun hp => by linarith [bigOmega_prime_eq_one hp]
      have hp := Nat.minFac_prime hne
      have hd := Nat.minFac_dvd x
      refine ⟨x.minFac,Nat.le_sqrt.mpr (by rw [← pow_two]; exact Nat.minFac_sq_le_self hx hn),
        ⟨clear _ hp hd,(aux _ hp.pos).mpr hd⟩,(recRead _ hp.pos hd).mpr ?_⟩
      have hmul := bigOmega_mul_prime_gpf hp (Nat.div_pos (Nat.minFac_le hx) hp.pos)
      rw [Nat.mul_div_cancel' hd] at hmul
      linarith

theorem clock_mirror (hx : 1 ≤ x) (hy : 1 ≤ y) (he : x+y = E) (hc : x.Coprime E) :
    primeDivisorSupport x ∩ primeDivisorSupport y = ∅ ∧
    ∀ p ∈ primeDivisorSupport y,
      (mkOMCComplementFiberEntry (E-x) p).qr = (y/p,0) ∧
      (mkOMCComplementFiberEntry (E-x) p).vDepth = vpNat p y := by
  subst E
  constructor
  · apply disjoint_iff_inter_eq_empty.mp
    refine disjoint_left.mpr fun p h1 h2 => ?_
    obtain ⟨hp,hpx⟩ := (mem_primeDivisorSupport_iff hx).mp h1
    have hpy := ((mem_primeDivisorSupport_iff hy).mp h2).2
    exact hp.ne_one ((hc.of_dvd_left hpx).eq_one_of_dvd (Nat.dvd_add hpx hpy))
  · intro p h
    obtain ⟨hp,hpy⟩ := (mem_primeDivisorSupport_iff hy).mp h
    rw [Nat.add_sub_cancel_left]
    exact ⟨Prod.ext rfl (Nat.mod_eq_zero_of_dvd hpy), (shadow_depth_eq_primeEX hp hy).symm⟩

/-- PA-PA, lower miss, reflected miss, CC. A unit arm is excluded. -/
theorem clock_mirror_quadrants (hx : 2 ≤ x) (hy : 2 ≤ y) (he : x+y = E) :
    ((bigOmega x = 1 ∧ bigOmega (E-x) = 1) ↔ x.Prime ∧ y.Prime) ∧
    ((bigOmega x = 1 ∧ 2 ≤ bigOmega (E-x)) ↔ x.Prime ∧ ¬y.Prime) ∧
    ((2 ≤ bigOmega x ∧ bigOmega (E-x) = 1) ↔ ¬x.Prime ∧ y.Prime) ∧
    ((2 ≤ bigOmega x ∧ 2 ≤ bigOmega (E-x)) ↔ ¬x.Prime ∧ ¬y.Prime) := by
  have core (a : ℕ) (ha : 2 ≤ a) :
      (bigOmega a = 1 ↔ a.Prime) ∧ (2 ≤ bigOmega a ↔ ¬a.Prime) := by
    have lower := (clock_nonunit ha).trans (clock_bounds (by linarith))
    have h : bigOmega a = 1 ↔ a.Prime := ⟨bigOmega_eq_one_imp_prime ha,bigOmega_prime_eq_one⟩
    exact ⟨h, by rw [← h]; exact ⟨fun h e => by linarith,fun e => lt_of_le_of_ne lower (Ne.symm e)⟩⟩
  obtain ⟨px,cx⟩ := core x hx
  obtain ⟨py,cy⟩ := core y hy
  simp only [← he, Nat.add_sub_cancel_left, px,py,cx,cy, iff_self, and_self]

theorem two_hand_omega_Omega_clock_conservation (hd : 1 ≤ d) (hu : 1 ≤ u)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (he : x+y = E) (hc : x.Coprime E) :
    let I := indexedRSC5Of (d*u)
    speciesClock (d*u) = (I.k+I.j+I.ell-I.s, I.k+2*I.B+3*I.ell) ∧
    bigOmega (d*u) = bigOmega d + bigOmega u ∧
    smallOmega d + smallOmega u =
      smallOmega (d*u) + (primeDivisorSupport d ∩ primeDivisorSupport u).card ∧
    primeDivisorSupport x ∩ primeDivisorSupport y = ∅ ∧
    (bigOmega x = 1 ∧ bigOmega (E-x) = 1 ↔ x.Prime ∧ y.Prime) :=
  ⟨clock_indexed (Nat.mul_pos hd hu), (clock_hyperbola hd hu).1, (clock_hyperbola hd hu).2,
    (clock_mirror (by linarith) (by linarith) he hc).1, (clock_mirror_quadrants hx hy he).1⟩

end

end ExactFlickerTheorem.Research.PowerBitmapAndBackfillClock
