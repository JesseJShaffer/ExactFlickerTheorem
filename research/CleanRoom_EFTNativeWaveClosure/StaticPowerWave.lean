module

public import TieredIntervalShadow
public import AdaptiveBankWaveShearBridge
public import Topologies.Domains.ExactExponentDomains_PrimeEx
public import FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse
public import LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
open ExactFlickerTheorem.FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
open LegendreHeadAlignedPulseAndPhaseFreeWideBridge (shellIoc)
open LegendrePhaseTwoLemniscateAbelAndDualPrefixBridge (shell_lemniscate_placement)
open ComplexOMCAndRational3DInversionBridge (inv3D)

theorem wave_depth_iff {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) (j : ℕ) :
    j ≤ eDepthExec n p ↔ p^j ∣ n := by
  obtain ⟨h,h'⟩ := eDepthExec_spec hn hp
  exact ⟨fun hj => dvd_trans (pow_dvd_pow p hj) h, fun hd => le_of_not_gt
    fun hj => h' (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt hj)) hd)⟩

/-- The anchor controls every rung through h. The top class includes all
higher depths and must be read again for an exact exponent above it. -/
theorem wave_depth_clip {p h A r : ℕ} (hr : 1 ≤ r) (hp : 2 ≤ p)
    (ha : p^h ∣ A) (t : ℕ) :
    min (eDepthExec (r+t*A) p) h = min (eDepthExec r p) h := by
  have hx : 1 ≤ r+t*A := hr.trans (Nat.le_add_right _ _)
  have hj (j : ℕ) (hh : j ≤ h) :
      j ≤ eDepthExec (r+t*A) p ↔ j ≤ eDepthExec r p := by
    rw [wave_depth_iff hx hp, wave_depth_iff hr hp]
    exact Nat.dvd_add_left ((dvd_trans (pow_dvd_pow p hh) ha).trans (dvd_mul_left _ _))
  exact le_antisymm (le_min ((hj _ (min_le_right _ _)).mp (min_le_left _ _)) (min_le_right _ _))
    (le_min ((hj _ (min_le_right _ _)).mpr (min_le_left _ _)) (min_le_right _ _))

theorem wave_depth_exact {p h A r : ℕ} (hr : 1 ≤ r) (hp : 2 ≤ p)
    (ha : p^h ∣ A) (he : eDepthExec r p < h) (t : ℕ) :
    eDepthExec (r+t*A) p = eDepthExec r p := by
  have hl := wave_depth_clip hr hp ha t
  rw [min_eq_left he.le] at hl
  rcases le_total (eDepthExec (r+t*A) p) h with hle|hge
  · rwa [min_eq_left hle] at hl
  · rw [min_eq_right hge] at hl
    exact False.elim (he.ne hl.symm)

theorem power_lighthouse_depth {n p r : ℕ} (hr : 1 ≤ r) (hp : p.Prime) (hle : p ≤ n) (t : ℕ) :
    (eDepthExec r p = 1 → eDepthExec (r+t*squareorialLighthouse n) p = 1) ∧
    (eDepthExec r p = 2 → eDepthExec (r+t*cuborialLighthouse n) p = 2) := by
  obtain ⟨v,hv⟩ : p ∣ ExactFlickerTheorem.FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse n :=
    (ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource.prime_dvd_primorialUpTo_iff hp).mpr hle
  constructor
  · intro he
    have h : p^2 ∣ squareorialLighthouse n := by
      rw [squareorialLighthouse,hv,mul_pow]
      exact dvd_mul_right _ _
    exact (wave_depth_exact hr hp.two_le h (by rw [he]; norm_num) t).trans he
  · intro he
    have h : p^3 ∣ cuborialLighthouse n := by
      rw [cuborialLighthouse,hv,mul_pow]
      exact dvd_mul_right _ _
    exact (wave_depth_exact hr hp.two_le h (by rw [he]; norm_num) t).trans he

/-- A permanent valuation class and its proper-owner clock have different
onsets. Once the square has been reached both are constant. -/
theorem wave_static_proper_source {A B p k r : ℕ} (hr : 1 ≤ r) (hp : 2 ≤ p)
    (hA : p^k*(p*B) ∣ A) (he : eDepthExec r p = k) (hs : p*p ≤ r) (t : ℕ) :
    eDepthExec (r+t*A) p = k ∧ shadowShellOwner B p k (r+t*A) = shadowShellOwner B p k r := by
  have hd : p^(k+1) ∣ A := by
    rw [pow_succ]
    apply dvd_trans _ hA
    rw [← mul_assoc]
    exact dvd_mul_right _ _
  refine ⟨(wave_depth_exact hr hp hd (by rw [he]; exact Nat.lt_succ_self _) t).trans he, ?_⟩
  apply sub_eq_zero.mp
  rw [newtons_shadow_clock_kshell_cancel (hA.trans (dvd_mul_left _ _)), ite_eq_right]
  exact fun h => hs.not_gt h.1

/-- Every short subset on z comes from the same physical waveform at K*u.
Single marks have c above C. No large label can enter this prefix. -/
theorem marked_shared_prefix {K u c A C : ℕ} (hK : 0 < K) (h : c ∈ singlePrimeMarks K u C)
    (ha : A ≤ C) (hb : ∀ p ∈ K.primeFactors, A < p) :
    vaughanLow (u/c) A = vaughanLow (K*u) A := by
  obtain ⟨hm,hc,_⟩ := Finset.mem_filter.mp h
  obtain ⟨hp,hd,hu⟩ := Nat.mem_primeFactors.mp hm
  have hz := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hu) hd) hp.pos
  have hx : K*u = K*(c*(u/c)) := by rw [Nat.mul_div_cancel' hd]
  have he : ((K*u).primeFactors.filter fun p => p ≤ A) =
      ((u/c).primeFactors.filter fun p => p ≤ A) := by
    rw [hx,Nat.primeFactors_mul hK.ne' (Nat.mul_pos hp.pos hz).ne',
      Nat.primeFactors_mul hp.ne_zero hz.ne',hp.primeFactors]
    ext p
    simp only [Finset.mem_filter,Finset.mem_union,Finset.mem_singleton]
    constructor
    · rintro ⟨h₁|h₂|h₃,hle⟩
      · exact False.elim ((hb p h₁).not_ge hle)
      · exact False.elim (hc.not_ge (h₂ ▸ hle.trans ha))
      · exact ⟨h₃,hle⟩
    · exact fun e => ⟨Or.inr (Or.inr e.1),e.2⟩
  have hm' (x : ℕ) (p : ℕ) (h : p ∈ x.primeFactors) := (Nat.mem_primeFactors.mp h).1.pos
  change fullShadowLow _ A = fullShadowLow _ A
  rw [tier_shadow_restrict (hm' (u/c)),tier_shadow_restrict (hm' (K*u)),he]

theorem marked_shared_read {K u c A C d : ℕ} (hK : 0 < K) (h : c ∈ singlePrimeMarks K u C)
    (ha : A ≤ C) (hb : ∀ p ∈ K.primeFactors, A < p) (hd : d ≤ A) :
    let v := vaughanLow (K*u) A - vaughanLow (K*u) d
    markedLow (u/c) A d = v ∧ markedHigh (u/c) A d = (if u = c then 1 else 0) - v := by
  have ht := marked_source_cancellation (Finset.mem_filter.mp h).1 A d
  have he : markedLow (u/c) A d = vaughanLow (K*u) A - vaughanLow (K*u) d := by
    rw [markedLow,marked_shared_prefix hK h ha hb,
      marked_shared_prefix hK h (hd.trans ha) (fun p hp => hd.trans_lt (hb p hp))]
  exact ⟨he,by rw [← he,← ht]; ring⟩

/-- Invert the exact marked factor pair with the divisor, quotient, and
clipped row still attached to the original grid. -/
theorem marked_grid_lemniscate {K u c N C W : ℕ} (hW : 0 < W)
    (h : c ∈ singlePrimeMarks K u C) (hf : K*u ∈ shellIoc N) (hK : N < K) :
    ∃ w : WaveShearQuotientWitness, w.A = W ∧ w.d = K*c ∧ w.cardinal = K*u ∧
      w.u_cof = u/c ∧ w.isZeroFiberHit ∧ w.u_cof ≤ N ∧ N < w.d ∧
      let P := inv3D 1 ((w.u_cof : ℚ), (w.d : ℚ), 0)
      P.1 < P.2.1 ∧ (P.1 ^ 2 + P.2.1 ^ 2) ^ 2 = (1 / (K*u : ℕ) : ℚ) * P.1 * P.2.1 := by
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).1
  have he : K*c*(u/c) = K*u := by rw [mul_assoc,Nat.mul_div_cancel' hd]
  have hl := hK.trans_le (Nat.le_mul_of_pos_right K hp.pos)
  have hrow : u/c*(K*c) ∈ shellIoc N := by rwa [mul_comm,he]
  have huv : u/c ≤ N := le_of_not_gt fun hn => by
    have ht := (Finset.mem_Ioc.mp hrow).2
    have hbad := (Nat.mul_le_mul (Nat.succ_le_of_lt hn) (Nat.succ_le_of_lt hl)).trans ht
    have hpos : 0 < (N+1)*(N+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    exact (Nat.sub_lt hpos (by norm_num : 0 < 1)).not_ge hbad
  obtain ⟨_,w,_,hw,hd',hx,hz,hh⟩ := source_cofactor_grid_zero_fiber W (K*c) (u/c)
    hW (Nat.zero_le N |>.trans_lt hl)
  obtain ⟨hn,hbig,horder,hid⟩ := shell_lemniscate_placement (by norm_num : (0:ℚ) < 1)
    (huv.trans hl.le) hrow
  rw [he] at hx
  refine ⟨w,hw,hd',hx,hz,hh,?_,?_,?_⟩
  · rwa [hz]
  · rwa [hd']
  · rw [hd',hz,← he,mul_comm (K*c),one_pow] at *
    exact ⟨horder,hid⟩

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
