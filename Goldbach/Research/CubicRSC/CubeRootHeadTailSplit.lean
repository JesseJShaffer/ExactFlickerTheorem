module

public import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
public import Goldbach.Research.CubicRSC.NestingDollRSC
public import PrimePulseGenerator.PrimePulseGeneratorSource
public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
public import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CubicRSCTrapezoidGrammar

@[expose] public section

open Finset PrimePulseGenerator.PrimePulseGeneratorSource
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
open LimitsAndBounds.GPFownershipRules

def pulseBank (z : ℕ) := (Icc 2 z).filter Nat.Prime
def isZRough (z m : ℕ) : Prop := ∀ p ∈ pulseBank z, ¬p ∣ m
instance instClear (z m : ℕ) : Decidable (isZRough z m) :=
  inferInstanceAs (Decidable (∀ p ∈ pulseBank z, ¬p ∣ m))

def pulse1Survivors (W N z : ℕ) := (unitShell W N).filter (isZRough z)
def zRoughTrapezoids (W N z : ℕ) := (trapezoidPairs W N).filter fun b =>
  z < (sides N b).1 ∧ isZRough z (sides N b).1 ∧ isZRough z (sides N b).2
def pulse2Image (W N z : ℕ) := (zRoughTrapezoids W N z).image (area N)

variable {W N z x d u : ℕ} {b : ℕ × ℕ}

theorem generated_pulse_read (n : ℕ) (h : z ≤ (generatedStage n).bankLead)
    {t r : ℕ} (hx : 1 ≤ t * (generatedStage n).primorial + r) :
    isZRough z (t * (generatedStage n).primorial + r) ↔
    ∀ p ∈ (generatedStage n).bank, p ≤ z → bPulse p (t * (generatedStage n).primorial) r = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,hb⟩ := generatedStage_invariant n
  constructor
  · intro hc p hp hz
    obtain ⟨h2,_,hpr⟩ := (hb p).mp hp
    exact (bPulse_eq_zero_iff_not_dvd hpr.pos hx).mpr (hc p (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨h2,hz⟩,hpr⟩))
  · intro hc p hp
    obtain ⟨hI,hpr⟩ := mem_filter.mp hp
    obtain ⟨h2,hz⟩ := mem_Icc.mp hI
    exact (bPulse_eq_zero_iff_not_dvd hpr.pos hx).mp
      (hc p ((hb p).mpr ⟨h2,hz.trans h,hpr⟩) hz)

theorem bilateral_read : isZRough z (d*u) ↔ isZRough z d ∧ isZRough z u := by
  exact ⟨fun h => ⟨fun p hp hd => h p hp (dvd_mul_of_dvd_left hd _),
    fun p hp hu => h p hp (dvd_mul_of_dvd_right hu _)⟩,
    fun h p hp => (mem_filter.mp hp).2.not_dvd_mul (h.1 p hp) (h.2 p hp)⟩

theorem above_head (hd : 1 < d) (h : isZRough z d) : z < d.minFac := by
  have hp := Nat.minFac_prime hd.ne'
  exact lt_of_not_ge fun he => h _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,he⟩,hp⟩)
    (Nat.minFac_dvd d)

theorem factor_forced (hd : 1 < d) (hu : 1 < u) (h : d*u < (z+1)^3)
    (hr : isZRough z (d*u)) : d.Prime ∧ u.Prime := by
  have go (a b : ℕ) (ha : 1 < a) (hb : 1 < b) (ht : a*b < (z+1)^3)
      (hc : isZRough z (a*b)) : a.Prime := by
    by_contra hn
    obtain ⟨ra,rb⟩ := bilateral_read.mp hc
    have hl := (Nat.pow_le_pow_left (show z+1 ≤ a.minFac from above_head ha ra) 2).trans
      (Nat.minFac_sq_le_self (by linarith) hn)
    have hq : z+1 ≤ b := (above_head hb rb).trans_le (Nat.minFac_le (by linarith))
    exact ht.not_ge (by rw [pow_succ]; exact Nat.mul_le_mul hl hq)
  exact ⟨go _ _ hd hu h hr, go _ _ hu hd (by rwa [mul_comm]) (by rwa [mul_comm])⟩

theorem zRough_trapezoid_unique_split (hU : N*N+2*N < (z+1)^3)
    (hx : x ∈ shellSet N) (hr : isZRough z x) (hc : ¬x.Prime) :
    ∃! a : ℕ × ℕ, a.1.Prime ∧ a.2.Prime ∧ z < a.1 ∧ a.1 < a.2 ∧ a.1*a.2 = x := by
  obtain ⟨h2,hn⟩ := shell_bounds hx
  let p := x.minFac
  let v := x/p
  have he : p*v = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hp : p.Prime := Nat.minFac_prime (by linarith)
  have hlt : p < v := lt_of_le_of_ne (Nat.minFac_le_div (by linarith) hc)
    (fun e => hn p (by rw [show p*p = p*v by rw [e], he]))
  have hz : z < p := above_head h2 hr
  have hv := (factor_forced hp.one_lt (hp.one_lt.trans hlt)
    (he ▸ (mem_Ioc.mp hx).2.trans_lt hU : p*v < (z+1)^3) (he ▸ hr)).2
  refine ⟨(p,v),⟨hp,hv,hz,hlt,he⟩,?_⟩
  rintro ⟨a,b⟩ ⟨ha,hb,_,hab,he'⟩
  change a*b = x at he'
  have hpa : p ≤ a := Nat.minFac_le_of_dvd ha.two_le ⟨b,he'.symm⟩
  have hd : p ∣ a*b := by rw [he']; exact Nat.minFac_dvd x
  rcases hp.dvd_mul.mp hd with hl | hu
  · have e : p = a := (Nat.prime_dvd_prime_iff_eq hp ha).mp hl
    subst a
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp.pos (he'.trans he.symm))
  · exact False.elim (hab.not_ge (((Nat.prime_dvd_prime_iff_eq hp hb).mp hu).symm.le.trans hpa))

theorem pulse2_pair_automatically_prime_factors (hW : 2 ∣ W) (hU : N*N+2*N < (z+1)^3)
    (hb : b ∈ zRoughTrapezoids W N z) : (sides N b).1.Prime ∧ (sides N b).2.Prime := by
  obtain ⟨ht,_,hr⟩ := mem_filter.mp hb
  obtain ⟨hx,hd,hu⟩ := mem_factorPairs.mp (sides_read hW ht).1
  exact factor_forced hd (hd.trans hu) ((mem_Ioc.mp (mem_filter.mp hx).1).2.trans_lt hU)
    (bilateral_read.mpr hr)

theorem tail_iff (hW : 2 ∣ W) : b ∈ zRoughTrapezoids W N z ↔
    b ∈ trapezoidPairs W N ∧ isZRough z (area N b) := by
  rw [zRoughTrapezoids, mem_filter]
  refine and_congr_right fun ht => ?_
  obtain ⟨hf,_,hv,_⟩ := sides_read hW ht
  rw [hv, bilateral_read]
  exact ⟨And.right, fun hr => ⟨(above_head (mem_factorPairs.mp hf).2.1 hr.1).trans_le
    (Nat.minFac_le (by linarith [(mem_factorPairs.mp hf).2.1])), hr⟩⟩

theorem tail_value (hW : 2 ∣ W) (hb : b ∈ zRoughTrapezoids W N z) :
    area N b ∈ pulse1Survivors W N z ∧ ¬(area N b).Prime := by
  obtain ⟨ht,hr⟩ := (tail_iff hW).mp hb
  obtain ⟨hf,_,hv,_⟩ := sides_read hW ht
  obtain ⟨hx,hd,hu⟩ := mem_factorPairs.mp hf
  refine ⟨mem_filter.mpr ⟨hv ▸ hx,hr⟩, ?_⟩
  rw [hv]
  exact Nat.not_prime_of_dvd_of_lt (dvd_mul_right _ _) hd (by nlinarith)

theorem tail_hit_one (hW : 2 ∣ W) (hU : N*N+2*N < (z+1)^3)
    (hx : x ∈ pulse1Survivors W N z) (hc : ¬x.Prime) : trapezoid_hitCount W N x = 1 := by
  obtain ⟨hu,hr⟩ := mem_filter.mp hx
  have hs := (mem_filter.mp hu).1
  obtain ⟨a,⟨hp,hq,_,hlt,he⟩,_⟩ := zRough_trapezoid_unique_split hU hs hr hc
  exact (hitCount_eq_one_iff_semiprime_or_primeCube hW hu).mpr (Or.inl
    ((isPurePk_two_iff (shell_bounds hs).1).mpr ⟨_,_,hp,hq,hlt,he.symm⟩))

theorem zRough_trapezoid_injective_on_targets (hW : 2 ∣ W) (hU : N*N+2*N < (z+1)^3) :
    Set.InjOn (area N) (zRoughTrapezoids W N z) := by
  intro a ha b hb he
  have h := tail_value hW ha
  have hu := tail_hit_one hW hU h.1 h.2
  unfold trapezoid_hitCount at hu
  exact card_le_one.mp hu.le _ (mem_filter.mpr ⟨(mem_filter.mp ha).1,rfl⟩)
    _ (mem_filter.mpr ⟨(mem_filter.mp hb).1,he.symm⟩)

theorem all_multi_credit_in_head (hW : 2 ∣ W) (hU : N*N+2*N < (z+1)^3)
    (hx : x ∈ unitShell W N) (hm : 1 < trapezoid_hitCount W N x) :
    ∃ p ∈ pulseBank z, p ∣ x := by
  by_contra! h
  have hc := mt (hitCount_eq_zero_iff_prime hW hx).mpr (show trapezoid_hitCount W N x ≠ 0 by linarith)
  exact hm.ne' (tail_hit_one hW hU (mem_filter.mpr ⟨hx,h⟩) hc)

theorem pulse2Image_eq (hW : 2 ∣ W) :
    pulse2Image W N z = (pulse1Survivors W N z).filter fun x => ¬ x.Prime := by
  ext x
  constructor
  · intro hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr (tail_value hW hb)
  · intro hx
    obtain ⟨hs,hc⟩ := mem_filter.mp hx
    obtain ⟨hu,hr⟩ := mem_filter.mp hs
    have hn := mt (hitCount_eq_zero_iff_prime hW hu).mp hc
    obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
    obtain ⟨ht,he⟩ := mem_filter.mp hb
    exact mem_image.mpr ⟨b,(tail_iff hW).mpr ⟨ht,he ▸ hr⟩,he⟩

theorem pulse2Image_iff_P2t (hW : 2 ∣ W) (hU : N*N+2*N < (z+1)^3) :
    x ∈ pulse2Image W N z ↔ x ∈ pulse1Survivors W N z ∧ ExactSpecies.RSC_canonicalDefinitions.IsPurePk 2 x := by
  rw [pulse2Image_eq hW,mem_filter]
  refine and_congr_right fun hx => ?_
  obtain ⟨hu,hr⟩ := mem_filter.mp hx
  have hs := (mem_filter.mp hu).1
  rw [isPurePk_two_iff (shell_bounds hs).1]
  constructor
  · intro hc
    obtain ⟨a,⟨hp,hq,_,hlt,he⟩,_⟩ := zRough_trapezoid_unique_split hU hs hr hc
    exact ⟨_,_,hp,hq,hlt,he.symm⟩
  · rintro ⟨p,q,hp,_,hlt,rfl⟩
    exact Nat.not_prime_of_dvd_of_lt (dvd_mul_right p q) hp.two_le (by nlinarith [hp.two_le])

/-- A head reaching into the shell would erase a prime's own address. -/
theorem pulse1_sdiff_pulse2_eq_primes (hW : 2 ∣ W) (hz : z ≤ N*N) :
    pulse1Survivors W N z \ pulse2Image W N z = (unitShell W N).filter Nat.Prime := by
  rw [pulse2Image_eq hW]
  ext x
  simp only [mem_sdiff,mem_filter,not_and,not_not]
  constructor
  · exact fun h => ⟨(mem_filter.mp h.1).1,h.2 h.1⟩
  · rintro ⟨hx,hp⟩
    refine ⟨mem_filter.mpr ⟨hx,?_⟩,fun _ => hp⟩
    intro p hm hd
    obtain ⟨hi,hq⟩ := mem_filter.mp hm
    have hlt := ((mem_Icc.mp hi).2.trans hz).trans_lt (mem_Ioc.mp (mem_filter.mp hx).1).1
    exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd)

theorem cube_root_illumination (hW : 2 ∣ W) (N : ℕ) :
    let z := icbrtNat (N*N+2*N)
    pulse1Survivors W N z \ pulse2Image W N z = (unitShell W N).filter Nat.Prime ∧
    ((unitShell W N).filter Nat.Prime).card + (zRoughTrapezoids W N z).card =
      (pulse1Survivors W N z).card := by
  let z := icbrtNat (N*N+2*N)
  have hU := (icbrtNat_spec (N*N+2*N)).2
  have hz' : z < N+1 := icbrtNat_lt_of_lt_cube (by nlinarith [Nat.zero_le (N^3)])
  have hz : z ≤ N*N := (Nat.le_of_lt_succ hz').trans (by nlinarith)
  have he := pulse1_sdiff_pulse2_eq_primes hW hz
  have hs : pulse2Image W N z ⊆ pulse1Survivors W N z := by
    rw [pulse2Image_eq hW]; exact filter_subset _ _
  have hi : (pulse2Image W N z).card = (zRoughTrapezoids W N z).card :=
    card_image_of_injOn (zRough_trapezoid_injective_on_targets hW hU)
  exact ⟨he,by rw [← he, ← hi]; exact card_sdiff_add_card_eq_card hs⟩

theorem generated_illumination (n N : ℕ) :
    let W := (generatedStage n).primorial
    let z := icbrtNat (N*N+2*N)
    pulse1Survivors W N z \ pulse2Image W N z = (unitShell W N).filter Nat.Prime := by
  have he : 2 ∣ (generatedStage n).primorial := by
    induction n with
    | zero => exact dvd_refl 2
    | succ m ih =>
      rw [(generatedStage_step_fields m).2.2.1]
      exact dvd_mul_of_dvd_right ih _
  exact (cube_root_illumination he N).1

end

end ExactFlickerTheorem.Research.CubicRSCTrapezoidGrammar
