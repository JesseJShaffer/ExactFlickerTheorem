module

public import ExactSpecies.PrimeEX.PrimeExDefinitions
public import LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
public import FlickerWaveform.EuclideanAnchorBridge
public import Topologies.Domains.ExactExponentDomains_PrimeEx

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.PowerBitmapAndBackfillClock

@[expose] public section


open Topologies.Domains.ExactExponentDomains_PrimeEx
open ExactSpecies.PrimeEX.PrimeExDefinitions
open LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
open FlickerWaveform.EuclideanAnchorBridge

variable {A r p k x : ℕ}

/-- Slots at the clipped depth k. The upper endpoint belongs to the next wave. -/
def powerSlots (A p k : ℕ) := (Finset.Ico 1 A).filter fun r => p^k ∣ r

theorem shadow_depth_eq_primeEX (hp : Nat.Prime p) (hx : 1 ≤ x) :
    vpNat p x = eDepthExec x p :=
  (vpNat_eq_iff hp.two_le hx).mpr (eDepthExec_spec hx hp.two_le)

theorem depth_gate (hp : Nat.Prime p) (hx : 1 ≤ x) :
    k ≤ eDepthExec x p ↔ p^k ∣ x := by
  obtain ⟨hd, hn⟩ := eDepthExec_spec hx hp.two_le
  exact ⟨fun h => (Nat.pow_dvd_pow p h).trans hd, fun h =>
    le_of_not_gt fun he => hn ((Nat.pow_dvd_pow p he).trans h)⟩

theorem wave_power_iff (h : p^k ∣ A) (t r : ℕ) :
    p^k ∣ t*A + r ↔ p^k ∣ r :=
  Nat.dvd_add_right (dvd_mul_of_dvd_right h t)

theorem powerSlots_read (h : p^k ∣ A) (t r : ℕ) :
    r ∈ powerSlots A p k ↔ 1 ≤ r ∧ r < A ∧ p^k ∣ t*A+r := by
  rw [powerSlots, Finset.mem_filter, Finset.mem_Ico, wave_power_iff h, and_assoc]

theorem static_power_bitmap (hr : p^k ∣ r) (h : p^k ∣ A) (t : ℕ) :
    p^k ∣ t*A + r := (wave_power_iff h t r).mpr hr

/-- All visible levels are invariant, including the anchor's last level. -/
theorem visibleDepth_wave_invariant (hp : Nat.Prime p) (hA : 1 ≤ A) (hr : 1 ≤ r) (t : ℕ) :
    visibleDepthExec (t*A+r) p A = visibleDepthExec r p A := by
  have hx : 1 ≤ t*A+r := hr.trans (Nat.le_add_left _ _)
  simp only [visibleDepthExec, Topologies.Domains.NaturalNumbers.natMin, Nat.sub_sub_eq_min]
  apply eq_of_forall_le_iff
  intro j
  rw [le_min_iff, le_min_iff, depth_gate hp hr, depth_gate hp hx, depth_gate hp hA]
  exact ⟨fun h => ⟨(wave_power_iff h.2 t r).mp h.1,h.2⟩,
    fun h => ⟨static_power_bitmap h.1 h.2 t,h.2⟩⟩

theorem padicVal_wave_freeze_of_lt (hp : Nat.Prime p) (hr : 0 < r)
    (hlt : eDepthExec r p < eDepthExec A p) (t : ℕ) :
    eDepthExec (t*A+r) p = eDepthExec r p := by
  have ha : 1 ≤ A := by
    by_contra! he
    have h0 : A = 0 := Nat.eq_zero_of_le_zero (Nat.lt_one_iff.mp he).le
    rw [h0, show eDepthExec 0 p = 0 from rfl] at hlt
    exact (Nat.not_lt_zero _ hlt)
  have hx : 1 ≤ t*A+r := hr.trans_le (Nat.le_add_left _ _)
  rw [← shadow_depth_eq_primeEX hp hx, vpNat_eq_iff hp.two_le hx]
  obtain ⟨hd, hn⟩ := eDepthExec_spec hr hp.two_le
  exact ⟨static_power_bitmap hd ((depth_gate hp ha).mp hlt.le) t,
    fun h => hn ((wave_power_iff ((depth_gate hp ha).mp hlt) t r).mp h)⟩

theorem static_squarefree_lock_vp_one (ha : p^2 ∣ A) (hr : p ∣ r) (hs : ¬p^2 ∣ r)
    (t : ℕ) : p ∣ t*A+r ∧ ¬p^2 ∣ t*A+r := by
  have h : p ∣ A := dvd_trans (by rw [pow_two]; exact Nat.dvd_mul_right _ _) ha
  exact ⟨Nat.dvd_add (dvd_mul_of_dvd_right h _) hr, fun e => hs ((wave_power_iff ha t r).mp e)⟩

theorem static_squareful_mu_zero_bitmap (hr : p^2 ∣ r) (ha : p^2 ∣ A) (t : ℕ) :
    p^2 ∣ t*A+r := static_power_bitmap hr ha t

theorem higher_anchor_power_locks {n : ℕ} (hp : p ∣ primorialAnchor.prod n) (t : ℕ) :
    (p^2 ∣ t * squareorialAnchor.prod n + r ↔ p^2 ∣ r) ∧
    (p^3 ∣ t * cuborialAnchor.prod n + r ↔ p^3 ∣ r) := by
  obtain ⟨h2,h3⟩ := sc_ef02_squareorial_cuborial_pow_identities n
  rw [h2,h3]
  exact ⟨wave_power_iff (pow_dvd_pow_of_dvd hp 2) t r,
    wave_power_iff (pow_dvd_pow_of_dvd hp 3) t r⟩

theorem factorial_power_lock {n : ℕ} (hn : 1 ≤ n) (hp : Nat.Prime p)
    (hk : k ≤ legendreFactorialDepth n p) (t r : ℕ) :
    p^k ∣ t*n.factorial+r ↔ p^k ∣ r := by
  have h := primeEX_visibleDepth_legendre_and_qrPower_laws hn hn hp
    (Nat.zero_le _) hp.two_le hn
  apply wave_power_iff
  exact (depth_gate hp (Nat.factorial_pos n)).mp (by rwa [h.2.2.1])

theorem primorial_single_level (hp : Nat.Prime p) (n : ℕ) :
    p ∣ primorialAnchor.prod n → p < nativePrimeAt n ∧ ¬p^2 ∣ primorialAnchor.prod n := by
  induction n with
  | zero =>
    intro hd
    exact False.elim (hp.not_dvd_one hd)
  | succ n ih =>
    have hstep : primorialAnchor.prod (n+1) = primorialAnchor.prod n * nativePrimeAt n :=
      fp_ef01_primorialAnchor_prod_step nativePrimeAt nativePrimeAt_prime n
    rw [hstep]
    intro hd
    have hlt := nativePrimeAt_strictMono (Nat.lt_succ_self n)
    rcases hp.dvd_mul.mp hd with hl | hr
    · obtain ⟨hlt',hns⟩ := ih hl
      refine ⟨hlt'.trans hlt, fun hs => ?_⟩
      obtain ⟨u,hu⟩ := hl
      rw [hu, pow_two, mul_assoc] at hs
      rcases hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hp.pos hs) with h | h
      · exact hns (by rw [hu, pow_two]; exact Nat.mul_dvd_mul_left _ h)
      · exact hlt'.ne ((Nat.prime_dvd_prime_iff_eq hp (nativePrimeAt_prime n)).mp h)
    · have he := (Nat.prime_dvd_prime_iff_eq hp (nativePrimeAt_prime n)).mp hr
      refine ⟨he.trans_lt hlt, fun hs => ?_⟩
      rw [← he, pow_two, mul_comm (primorialAnchor.prod n)] at hs
      exact (ih (Nat.dvd_of_mul_dvd_mul_left hp.pos hs)).1.ne he

/-- Every slot containing a square of p drops back to depth one on these waves. -/
theorem bare_primorial_depth_drop {n t : ℕ} (hp : Nat.Prime p)
    (hw : p ∣ primorialAnchor.prod n) (ht : ¬p ∣ t) (hr : p^2 ∣ r) (hr0 : 1 ≤ r) :
    eDepthExec (t * primorialAnchor.prod n + r) p = 1 := by
  have hf := (primorial_single_level hp n hw).2
  have hx : 1 ≤ t * primorialAnchor.prod n + r := hr0.trans (Nat.le_add_left _ _)
  rw [← shadow_depth_eq_primeEX hp hx, vpNat_eq_iff hp.two_le hx, pow_one]
  have hrp : p ∣ r := dvd_trans (by rw [pow_two]; exact Nat.dvd_mul_right _ _) hr
  refine ⟨Nat.dvd_add (dvd_mul_of_dvd_right hw _) hrp, fun h => ?_⟩
  have hd : p^2 ∣ t * primorialAnchor.prod n := (Nat.dvd_add_left hr).mp h
  obtain ⟨u,hu⟩ := hw
  rw [hu, pow_two, mul_left_comm] at hd
  have hpu := (hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)).resolve_left ht
  exact hf (by rw [hu, pow_two]; exact Nat.mul_dvd_mul_left _ hpu)

end

end ExactFlickerTheorem.Research.PowerBitmapAndBackfillClock
