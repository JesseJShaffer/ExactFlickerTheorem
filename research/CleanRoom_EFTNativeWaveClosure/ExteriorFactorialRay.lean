module

public import ExteriorNewtonColumns

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open Topologies.Domains.ExactExponentDomains_PrimeEx (eDepthExec eMaxExec)
open Topologies.EuclideanFractionSignatures (radixAnchor_prod)
open Goldbach.Research.PairedContinuation.NewtonianAtomAndKorialRadixWitnessBridge
  (additiveRung additiveRung_eq_radix)

@[expose] public section

/-- All cofactors including the unit. A ray d greater than one
has no contribution from the unit. -/
def exteriorRay (N A B d : ℕ) (a : ℕ → ℤ) : ℤ :=
  ∑ v ∈ (Finset.Icc 1 N).filter (fun u => d ∣ u),
    ∑ p ∈ gpfTerminals N v (Finset.Ioc A B), a p

def exteriorFactorialTerm (A B d p : ℕ) : ℤ :=
  (eDepthExec (B/d).factorial p : ℤ) - eDepthExec (A/d).factorial p

def exteriorPulseTerm (U A B d p : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 (eMaxExec U p),
    (((B/d/additiveRung p j : ℕ) : ℤ) - ((A/d/additiveRung p j : ℕ) : ℤ))

theorem exterior_factorial_pulses {U A B p : ℕ} (d : ℕ) (hU : 2 ≤ U)
    (ha : A ≤ B) (hb : B ≤ U) (hp : p.Prime) :
    exteriorFactorialTerm A B d p = exteriorPulseTerm U A B d p := by
  have h1 := (Nat.div_le_self A d).trans (ha.trans hb)
  have h2 := (Nat.div_le_self B d).trans hb
  rw [exteriorFactorialTerm,newton_factorial_top h2 hU hp,newton_factorial_top h1 hU hp,
    ← Finset.sum_sub_distrib]
  simp only [exteriorPulseTerm,Int.natCast_ediv]

/-- Every exterior base has precisely its first pulse at the global top. -/
theorem exterior_height_one {N U p : ℕ} (hp : p.Prime) (h : N < p)
    (hu : U ≤ N*N+2*N) (hpu : p ≤ U) : eMaxExec U p = 1 := by
  have ha := (newton_height_anchor (hp.two_le.trans hpu) hp.two_le).2
  have hb : eMaxExec U p < 2 := by
    by_contra! he
    have hf := (Nat.pow_le_pow_right hp.pos he).trans (ha.1.trans hu)
    nlinarith [Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt h)]
  have hc : eMaxExec U p ≠ 0 := by
    intro hz
    have ht := ha.2
    rw [hz,zero_add,pow_one] at ht
    exact ht.not_ge hpu
  exact le_antisymm (Nat.le_of_lt_succ hb) (Nat.pos_of_ne_zero hc)

theorem exterior_ray_count {N A B d p : ℕ} (hd : 0 < d) (hp : N < p)
    (hu : B ≤ N*N+2*N) :
    (((Finset.Icc 1 N).filter (fun v => d ∣ v)).filter
      (fun v => A < v*p ∧ v*p ≤ B)).card = B/d/p - A/d/p := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  have he (j : ℕ) : j ∈ Finset.Ioc (A/d/p) (B/d/p) ↔ A < d*j*p ∧ d*j*p ≤ B := by
    rw [Finset.mem_Ioc,Nat.div_lt_iff_lt_mul hp0,Nat.div_lt_iff_lt_mul hd,
      Nat.le_div_iff_mul_le hp0,Nat.le_div_iff_mul_le hd]
    rw [mul_comm (j*p) d,← mul_assoc]
  rw [← Nat.card_Ioc]
  apply Finset.card_bij (fun v _ => v/d)
  · intro v hv
    obtain ⟨hv,hs⟩ := Finset.mem_filter.mp hv
    rw [he,Nat.mul_div_cancel' (Finset.mem_filter.mp hv).2]
    exact hs
  · intro v hv w hw heq
    have hvd := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
    have hwd := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
    exact (Nat.mul_div_cancel' hvd).symm.trans
      ((congrArg (d*·) heq).trans (Nat.mul_div_cancel' hwd))
  · intro j hj
    have hs := (he j).mp hj
    have h1 : 0 < d*j := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hs.1)
    have hn : d*j ≤ N := by
      by_contra! hh
      have ht := hs.2.trans hu
      nlinarith [Nat.mul_le_mul (Nat.succ_le_of_lt hh) (Nat.succ_le_of_lt hp)]
    exact ⟨d*j, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨h1,hn⟩,dvd_mul_right _ _⟩,hs⟩,Nat.mul_div_cancel_left j hd⟩

/-- The terminal sum equals the whole factorial valuation difference
less the internal prime powers, at one common physical phase. -/
theorem exterior_ray_factorial {N A B d : ℕ} (a : ℕ → ℤ)
    (hn : 2 ≤ N) (hd : 0 < d) (hl : N*N ≤ A) (ha : A ≤ B) (hu : B ≤ N*N+2*N) :
    let U := N*N+2*N
    let S := (Finset.Icc 2 U).filter Nat.Prime
    exteriorRay N A B d a =
      (∑ p ∈ S, a p * exteriorFactorialTerm A B d p) -
      ∑ p ∈ S.filter (fun p => p ≤ N), a p * exteriorPulseTerm U A B d p := by
  intro U S
  have hU : 2 ≤ U := by unfold U; nlinarith
  have hR (v : ℕ) : gpfTerminals N v (Finset.Ioc A B) =
      S.filter (fun p => A < v*p ∧ v*p ≤ B) := by
    ext p
    simp [gpfTerminals,S,U,and_assoc]
  rw [exteriorRay,Finset.sum_filter (s := S),← Finset.sum_sub_distrib]
  simp_rw [hR,Finset.sum_filter (s := S)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hm,hp'⟩ := Finset.mem_filter.mp hp
  rw [exterior_factorial_pulses d hU ha hu hp']
  by_cases h : p ≤ N
  · rw [ite_eq_left h,sub_self]
    apply Finset.sum_eq_zero
    intro v hv
    have hvn := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).2
    exact ite_eq_right fun he => he.1.not_ge ((Nat.mul_le_mul hvn h).trans hl)
  · have hpN := lt_of_not_ge h
    have hm1 := exterior_height_one hp' hpN (le_refl (N*N+2*N)) (Finset.mem_Icc.mp hm).2
    have hr : additiveRung p 1 = p := by
      rw [additiveRung_eq_radix p hp'.pos,radixAnchor_prod,pow_one]
    rw [ite_eq_right h,sub_zero,exteriorPulseTerm,hm1,Finset.Icc_self,
      Finset.sum_singleton,hr,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
      exterior_ray_count hd hpN hu,Nat.cast_sub
        (Nat.div_le_div_right (Nat.div_le_div_right ha)),mul_comm]

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
