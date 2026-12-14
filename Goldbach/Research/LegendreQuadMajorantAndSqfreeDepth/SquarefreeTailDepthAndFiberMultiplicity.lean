import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import Goldbach.Research.LegendreHeadCapAndAdaptiveGeode.AdaptiveEvenGeodeRelayCapstone
import Goldbach.Research.LegendreCubeLPFGeode.Gem07cEvenGeodeMajorant
import Goldbach.Research.LegendreCubeLPFGeode.TransposedSingleQuotientLPF
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.LegendreCubeLPFGeode.StrictCubeHeadAdmissibility
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreQuadMajorantAndSqfreeDepth

open Park01Legendre942
open Finset FirstWave LegendreM7 LegendreCubeLPFGeode LegendreHeadCapAndAdaptiveGeode
open GoldbachO1GreedyDualOffDiag PrimePulseGenerator.RecursivePrimeWaveBankPromotion

open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {W t h q z y a p b n x : ℕ}

theorem cap2set_a_le_z (hu : (t+h)*W-1 < (z+1)^3)
    (hx : ⟨a,⟨p,b⟩⟩ ∈ Cap2Set W t h q z y) : a ≤ z ∧ a < p := by
  obtain ⟨ha,hr⟩ := mem_sigma.mp hx
  obtain ⟨hp,hm⟩ := mem_sigma.mp hr
  have hs := (mem_filter.mp hp).1
  have hz : z < p := (mem_filter.mp hs).2.1
  obtain ⟨⟨_,hw⟩,⟨ho,_⟩,_⟩ := (mem_unitB (mem_filter.mp ha).2.pos (trimmed_prime hs).pos).mp hm
  have hl : a ≤ z := by
    apply le_of_not_gt
    intro he
    apply hu.not_ge
    rw [pow_succ,sq]
    exact (Nat.mul_le_mul (Nat.mul_le_mul hz he) (he.trans_le ho)).trans hw
  exact ⟨hl,hl.trans_lt hz⟩

/-- A second eligible divisor in the last cofactor would cross its strict square ceiling. -/
theorem unique_large_divisor {r s : ℕ} (hb : 0 < b) (hu : b < (y+1)^2)
    (hr : r.Prime) (hs : s.Prime) (hl : y < r) (hk : y < s) (dr : r ∣ b) (ds : s ∣ b) :
    r = s := by
  apply by_contradiction
  intro hne
  have hc := hr.coprime_iff_not_dvd.mpr (fun dv => hne ((Nat.prime_dvd_prime_iff_eq hr hs).mp dv))
  exact hu.not_ge (by rw [sq]; exact (Nat.mul_le_mul hl hk).trans (Nat.le_of_dvd hb (hc.mul_dvd_of_dvd_of_dvd dr ds)))

theorem fresh_large_dvd {r : ℕ} (hr : r.Prime) (hp : p.Prime) (ha : a.Prime)
    (hne : r ≠ p) (hn : r ≠ a) (hd : r ∣ p*a*b) : r ∣ b := by
  refine (hr.dvd_mul.mp hd).resolve_left fun hm => ?_
  exact (hr.dvd_mul.mp hm).elim (fun h => hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp h))
    (fun h => hn ((Nat.prime_dvd_prime_iff_eq hr ha).mp h))

/-- Relative to a fixed placement every other placement is encoded by one
large divisor of b. The side of z specifies which coordinate changed. -/
theorem alternative_key {c r s : ℕ} (hu : (t+h)*W-1 < (z+1)^3)
    (hc : (t+h)*W-1 < (z+1)*(y+1)^3) (hx : ⟨a,⟨p,b⟩⟩ ∈ Cap2Set W t h q z y)
    (hv : ⟨c,⟨r,s⟩⟩ ∈ Cap2Set W t h q z y) (he : r*c*s = p*a*b)
    (hne : (⟨c,⟨r,s⟩⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) ≠ ⟨a,⟨p,b⟩⟩) :
    ∃ d : ℕ, d.Prime ∧ y < d ∧ d ∣ b ∧ c = (if d ≤ z then d else a) ∧
      r = (if d ≤ z then p else d) := by
  have row {i j k : ℕ} (hm : ⟨i,⟨j,k⟩⟩ ∈ Cap2Set W t h q z y) :
      i.Prime ∧ j.Prime ∧ y < i ∧ i ≤ z ∧ z < j := by
    obtain ⟨hi,hjk⟩ := mem_sigma.mp hm
    have hj := (mem_filter.mp (mem_sigma.mp hjk).1).1
    exact ⟨(mem_filter.mp hi).2,trimmed_prime hj,(mem_Ioc.mp (mem_filter.mp hi).1).1,
      (cap2set_a_le_z hu hm).1,(mem_filter.mp hj).2.1⟩
  obtain ⟨ha,hp,_,haz,hzp⟩ := row hx
  obtain ⟨hc',hr,hy,hcz,hzr⟩ := row hv
  have hcr := hcz.trans_lt hzr
  have hyr := hy.trans hcr
  have dr (hn : r ≠ p) : r ∣ b := fresh_large_dvd hr hp ha hn (haz.trans_lt hzr).ne'
    (he ▸ dvd_mul_of_dvd_left (dvd_mul_right r c) s : r ∣ p*a*b)
  by_cases hca : c = a
  · subst c
    have hn : r ≠ p := by
      rintro rfl
      have hh := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hr.pos ha.pos) he
      exact hne (by rw [hh])
    exact ⟨r,hr,hyr,dr hn,by simp [hzr.not_ge],by simp [hzr.not_ge]⟩
  have dc := fresh_large_dvd hc' hp ha (hcz.trans_lt hzp).ne hca
    (he ▸ dvd_mul_of_dvd_left (dvd_mul_left c r) s : c ∣ p*a*b)
  have hrp : r = p := by
    apply by_contradiction
    intro hn
    obtain ⟨hl,_,_,hs⟩ := cap_bounds hc hx
    exact hcr.ne (unique_large_divisor (by linarith) hs hc' hr hy hyr dc (dr hn))
  exact ⟨c,hc',hy,dc,by simp [hcz],by simp [hcz,hrp]⟩

theorem cap2set_physical_fiber_card_le_two (hu : (t+h)*W-1 < (z+1)^3)
    (hc : (t+h)*W-1 < (z+1)*(y+1)^3) (x : ℕ) :
    ((Cap2Set W t h q z y).filter fun v => v.2.1 * v.1 * v.2.2 = x).card ≤ 2 := by
  let T := (Cap2Set W t h q z y).filter fun v => v.2.1 * v.1 * v.2.2 = x
  change T.card ≤ 2
  rcases T.eq_empty_or_nonempty with he|⟨⟨a,⟨p,b⟩⟩,hb⟩
  · simp [he]
  rw [← card_erase_add_one hb]
  apply Nat.succ_le_succ
  apply card_le_one.mpr
  rintro ⟨c,⟨r,s⟩⟩ hv ⟨f,⟨g,i⟩⟩ hw
  obtain ⟨hx,he⟩ := mem_filter.mp hb
  obtain ⟨nv,hv'⟩ := mem_erase.mp hv
  obtain ⟨nw,hw'⟩ := mem_erase.mp hw
  obtain ⟨ht,h1⟩ := mem_filter.mp hv'
  obtain ⟨hk,h2⟩ := mem_filter.mp hw'
  obtain ⟨d,hd,hl,dm,ec,er⟩ := alternative_key hu hc hx ht (h1.trans he.symm) nv
  obtain ⟨e,hh,hs,em,ef,eg⟩ := alternative_key hu hc hx hk (h2.trans he.symm) nw
  obtain ⟨hlo,_,_,hup⟩ := cap_bounds hc hx
  have eq := unique_large_divisor (by linarith : 0 < b) hup hd hh hl hs dm em
  subst e
  have hcf := ec.trans ef.symm
  have hrg := er.trans eg.symm
  subst hcf hrg
  obtain ⟨ha,hp⟩ := mem_sigma.mp ht
  have pos := Nat.mul_pos (trimmed_prime (mem_filter.mp (mem_sigma.mp hp).1).1).pos
    (mem_filter.mp ha).2.pos
  have hi : s = i := Nat.eq_of_mul_eq_mul_left pos (h1.trans h2.symm)
  rw [hi]


theorem generated_fiber_le_two (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2) (x : ℕ) :
    ((Cap2Set (genPrimorial n) t 2 (genPrimeAt (n+1)) (scanCut n 2) (scanY n 2)).filter
      fun v => v.2.1 * v.1 * v.2.2 = x).card ≤ 2 := by
  have hu := (mem_Icc.mp (mem_filter.mp ht).1).2
  have he : (t+2)*genPrimorial n-1 ≤ scanTop n 2 :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right hu 2)) 1
  exact cap2set_physical_fiber_card_le_two (he.trans_lt (icbrtNat_spec _).2)
    ((scan_head_admissible (scan_head_cap_unconditional_all_n_ge_2 n hn)).2.2 t hu) x

open Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard

/-- A terminal strike gives a zero-remainder physical address with exact quotient. -/
theorem cap2_zero_address {d : ℕ} (hw : 0 < W) (hd : 0 < d) (hdb : d ∣ b) :
    ∃ v : WaveShearQuotientWitness, v.A = W ∧ v.d = d ∧ v.cardinal = p*a*b ∧
      v.isZeroFiberHit ∧ v.u_cof = p*a*(b/d) := by
  obtain ⟨v,hw',hd',he,hit⟩ := lcm_zero_fiber W (p*a*b) d 1 hw hd Nat.one_pos
  rw [Nat.lcm_one_right] at hd'
  have hm := hit.mpr ⟨dvd_mul_of_dvd_right hdb _,one_dvd _⟩
  refine ⟨v,hw',hd',he,hm,Nat.eq_of_mul_eq_mul_left hd ?_⟩
  calc
    d*v.u_cof = p*a*b := by rw [← hd',← hm.2,he]
    _ = d*(p*a*(b/d)) := by rw [mul_left_comm d,Nat.mul_div_cancel' hdb]

/-- Once a divisor built from primes through y exceeds y, b cannot also
hold the large prime that would encode a competing placement. -/
theorem cap2set_large_mark_unique {d : ℕ} (hu : (t+h)*W-1 < (z+1)^3)
    (hc : (t+h)*W-1 < (z+1)*(y+1)^3) (hd : y < d)
    (hprime : ∀ s : ℕ, s.Prime → s ∣ d → s ≤ y) (x : ℕ) :
    (((Cap2Set W t h q z y).filter fun v => d ∣ v.2.2).filter
      fun v => v.2.1 * v.1 * v.2.2 = x).card ≤ 1 := by
  apply card_le_one.mpr
  rintro ⟨a,⟨p,b⟩⟩ hv ⟨c,⟨r,s⟩⟩ hw
  obtain ⟨ht,he⟩ := mem_filter.mp hv
  obtain ⟨hs,hf⟩ := mem_filter.mp hw
  obtain ⟨hx,hdb⟩ := mem_filter.mp ht
  apply Eq.symm
  apply by_contradiction
  intro hn
  obtain ⟨k,hk,hy,hkb,_⟩ := alternative_key hu hc hx (mem_filter.mp hs).1 (hf.trans he.symm) hn
  have hkd := hk.coprime_iff_not_dvd.mpr (fun dvd => hy.not_ge (hprime k hk dvd))
  obtain ⟨hl,_,_,hup⟩ := cap_bounds hc hx
  have hbound := Nat.le_of_dvd (by linarith : 0 < b) (hkd.mul_dvd_of_dvd_of_dvd hkb hdb)
  rw [sq] at hup
  exact hup.not_ge ((Nat.mul_le_mul hy hd).trans hbound)

/-- The base restriction supplies the two owner coprimalities. unitB supplies the third. -/
theorem marked_card_of_fiber (hw : 0 < W)
    (base : ∀ s : ℕ, s.Prime → s ∣ W → s ≤ y)
    (hu : (t+h)*W-1 < (z+1)^3) (d k : ℕ)
    (hbound : ∀ x : ℕ, (((Cap2Set W t h q z y).filter fun v => d ∣ v.2.2).filter
      fun v => v.2.1 * v.1 * v.2.2 = x).card ≤ k) :
    ((Cap2Set W t h q z y).filter fun v => d ∣ v.2.2).card ≤
      k * ((Ico (t*W) ((t+h)*W)).filter fun x => d ∣ x ∧ x.Coprime W).card := by
  refine card_le_mul_card_image_of_maps_to (f := fun v => v.2.1 * v.1 * v.2.2) ?_ k (fun x _ => hbound x)
  · rintro ⟨a,⟨p,b⟩⟩ hv
    obtain ⟨hx,hd⟩ := mem_filter.mp hv
    obtain ⟨ha,hr⟩ := mem_sigma.mp hx
    obtain ⟨hp,hm⟩ := mem_sigma.mp hr
    have hpp := trimmed_prime (mem_filter.mp hp).1
    obtain ⟨hai,hap⟩ := mem_filter.mp ha
    have hy := (mem_Ioc.mp hai).1
    obtain ⟨⟨hl,hh⟩,⟨ho,_⟩,hb⟩ := (mem_unitB hap.pos hpp.pos).mp hm
    have hpa := (cap2set_a_le_z hu hx).2
    have ca := hap.coprime_iff_not_dvd.mpr fun dv => hy.not_ge (base a hap dv)
    have cp := hpp.coprime_iff_not_dvd.mpr fun dv => (hy.trans hpa).not_ge (base p hpp dv)
    have hpab := Nat.mul_pos (Nat.mul_pos hpp.pos hap.pos) (hap.pos.trans_le ho)
    have hpos : 0 < (t+h)*W := Nat.pos_of_ne_zero fun he => by
      rw [he] at hh
      exact hpab.not_ge hh
    have dp : 0 < d := Nat.pos_of_dvd_of_pos hd (hap.pos.trans_le ho)
    obtain ⟨v,_,he,hm,hit,_⟩ := cap2_zero_address (p := p) (a := a) hw dp hd
    have marked := (zeroFiberHit_iff_dvd v).mp hit
    rw [he,hm] at marked
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,hh.trans_lt (Nat.sub_lt hpos Nat.one_pos)⟩,
      marked,(cp.mul_left ca).mul_left hb⟩

theorem cap2set_div_count_le_two_mul_zero_fiber (hw : 0 < W)
    (base : ∀ s : ℕ, s.Prime → s ∣ W → s ≤ y)
    (hu : (t+h)*W-1 < (z+1)^3) (hc : (t+h)*W-1 < (z+1)*(y+1)^3) (d : ℕ) :
    ((Cap2Set W t h q z y).filter fun v => d ∣ v.2.2).card ≤
      2 * ((Ico (t*W) ((t+h)*W)).filter fun x => d ∣ x ∧ x.Coprime W).card := by
  apply marked_card_of_fiber hw base hu
  intro x
  refine (card_le_card ?_).trans (cap2set_physical_fiber_card_le_two (q := q) hu hc x)
  intro v hv
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hv).1).1,(mem_filter.mp hv).2⟩

theorem cap2set_large_div_count_le_zero_fiber (hw : 0 < W)
    (base : ∀ s : ℕ, s.Prime → s ∣ W → s ≤ y)
    (hu : (t+h)*W-1 < (z+1)^3) (hc : (t+h)*W-1 < (z+1)*(y+1)^3) (d : ℕ)
    (hd : y < d) (hprime : ∀ s : ℕ, s.Prime → s ∣ d → s ≤ y) :
    ((Cap2Set W t h q z y).filter fun v => d ∣ v.2.2).card ≤
      ((Ico (t*W) ((t+h)*W)).filter fun x => d ∣ x ∧ x.Coprime W).card := by
  simpa only [one_mul] using marked_card_of_fiber (q := q) hw base hu d 1
    (cap2set_large_mark_unique hu hc hd hprime)

/-- The large LCM entries in the Gram matrix charge each physical zero at most once. -/
theorem generated_large_lcm_single_charge {D d e : ℕ} (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2)
    (hd : d ∈ cap2SetSelbergSupport n D) (he : e ∈ cap2SetSelbergSupport n D)
    (hl : scanY n 2 < d.lcm e) :
    cap2DivCount n t (d.lcm e) ≤
      ((Ico (t*genPrimorial n) ((t+2)*genPrimorial n)).filter
        fun x => d.lcm e ∣ x ∧ x.Coprime (genPrimorial n)).card := by
  classical
  have hu := (mem_Icc.mp (mem_filter.mp ht).1).2
  have hs : (t+2)*genPrimorial n-1 ≤ scanTop n 2 :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right hu 2)) 1
  have hc := (scan_head_admissible (scan_head_cap_unconditional_all_n_ge_2 n hn)).2.2 t hu
  have hb := scan_covers_base hn (by norm_num : 1 ≤ (2:ℕ))
  have hw := lt_of_lt_of_le (by norm_num : 0 < 2) (genPrimorial_two_le n)
  refine cap2set_large_div_count_le_zero_fiber (q := genPrimeAt (n+1)) hw ?_
    (hs.trans_lt (icbrtNat_spec _).2) hc (d.lcm e) hl ?_
  · exact fun s hp h => ((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 s hp |>.mp h).trans hb
  · intro s hp hdv
    have hm := hdv.trans (Nat.lcm_dvd (dvd_mul_right d e) (dvd_mul_left e d))
    exact (hp.dvd_mul.mp hm).elim
      (fun h => ((mem_filter.mp hd).2.2 s (Nat.mem_primeFactors.mpr ⟨hp, h, Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hd).1).1⟩)).2)
      (fun h => ((mem_filter.mp he).2.2 s (Nat.mem_primeFactors.mpr ⟨hp, h, Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp he).1).1⟩)).2)

def primorialTail (n k : ℕ) : ℕ := ∏ j ∈ range k, genPrimeAt (n + 1 + j)

theorem tail_le_distinct_product (k n : ℕ) (A : Finset ℕ) (hk : k ≤ A.card)
    (ha : ∀ p ∈ A, p.Prime ∧ genPrimeAt n < p) : primorialTail n k ≤ ∏ p ∈ A, p := by
  induction k generalizing n A with
  | zero =>
    simp only [primorialTail,range_zero,prod_empty]
    exact prod_pos (fun p hp => (ha p hp).1.pos)
  | succ k ih =>
    have ne := card_pos.mp (lt_of_lt_of_le (Nat.succ_pos k) hk)
    let p := A.min' ne
    have hp : p ∈ A := min'_mem A ne
    obtain ⟨hpr,hl⟩ := ha p hp
    have hle : genPrimeAt (n+1) ≤ p :=
      le_of_not_gt fun hh => (genPrimeAt_and_genPrimorial_spec n).2.2.2.2.2 p hl hh hpr
    have hc : k ≤ (A.erase p).card := Nat.succ_le_succ_iff.mp (hk.trans_eq (card_erase_add_one hp).symm)
    have htail := ih (n+1) (A.erase p) hc (by
      intro r hr
      obtain ⟨hn,hm⟩ := mem_erase.mp hr
      exact ⟨(ha r hm).1,hle.trans_lt (lt_of_le_of_ne (min'_le A r hm) hn.symm)⟩)
    unfold primorialTail
    rw [prod_range_succ',← prod_erase_mul _ _ hp]
    simp only [← Nat.add_assoc,Nat.add_right_comm (n+1) _ 1,Nat.add_zero]
    exact Nat.mul_le_mul htail hle

theorem mid_bank_depth_sqfree {k : ℕ} (_hb : b.Coprime (genPrimorial n))
    (hl : 1 ≤ b) (hu : b < primorialTail n k) :
    midBankOmega (genPrimeAt n) y b < k := by
  let A := ((Ioc (genPrimeAt n) y).filter Nat.Prime).filter fun p => p ∣ b
  have hp (p : ℕ) (h : p ∈ A) : p.Prime ∧ genPrimeAt n < p := by
    obtain ⟨hi,hp⟩ := mem_filter.mp (mem_filter.mp h).1
    exact ⟨hp,(mem_Ioc.mp hi).1⟩
  have sub : A ⊆ b.primeFactors := fun p h =>
    Nat.mem_primeFactors.mpr ⟨(hp p h).1,(mem_filter.mp h).2,Nat.ne_of_gt hl⟩
  have dv : (∏ p ∈ A, p) ∣ b := by
    have h := Nat.prod_primeFactors_dvd_iff (n := ∏ p ∈ A, p) (Nat.ne_of_gt hl)
    rw [Nat.primeFactors_prod (fun p h => (hp p h).1)] at h
    exact h.mpr sub
  exact lt_of_not_ge fun hk => hu.not_ge ((tail_le_distinct_product k n A hk hp).trans
    (Nat.le_of_dvd hl dv))

theorem head_stage_8 : scanCut 8 2 = 4549705 ∧ scanY 8 2 = 27457 := by
  apply head_values <;> exact Nat.le_of_ble_eq_true rfl

theorem generated_mid_rank_lt {k : ℕ} (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2)
    (htail : (scanY n 2+1)^2 ≤ primorialTail n k)
    (hx : ⟨a,⟨p,b⟩⟩ ∈ Cap2Set (genPrimorial n) t 2 (genPrimeAt (n+1)) (scanCut n 2) (scanY n 2)) :
    midBankOmega (genPrimeAt n) (scanY n 2) b < k := by
  have hc := (scan_head_admissible (scan_head_cap_unconditional_all_n_ge_2 n hn)).2.2 t
    (mem_Icc.mp (mem_filter.mp ht).1).2
  obtain ⟨hl,_,hb,hu⟩ := cap_bounds hc hx
  exact mid_bank_depth_sqfree hb (by linarith) (hu.trans_le htail)

theorem adaptive_exact_sqfree (m : ℕ → ℕ) (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2)
    (htail : (scanY n 2+1)^2 ≤ primorialTail n (2*m n+1)) :
    (spill4 n 2 t : ℤ) = adaptiveScore m n 2 t := by
  rw [adaptive_excess _ hn ht]
  symm
  apply add_eq_left.mpr
  apply sum_eq_zero
  rintro ⟨a,⟨p,b⟩⟩ hx
  have hr := generated_mid_rank_lt hn ht htail hx
  split
  · rfl
  · rename_i hz
    have hl : 1 ≤ midBankOmega (genPrimeAt n) (scanY n 2) b := Nat.pos_of_ne_zero hz
    have hlt : midBankOmega (genPrimeAt n) (scanY n 2) b - 1 < 2*m n := by
      linarith only [hr,Nat.sub_add_cancel hl]
    rw [Nat.choose_eq_zero_of_lt hlt,Nat.cast_zero]

theorem generated_mid_rank_le (n k : ℕ) (hn : 2 ≤ n)
    (hbound : (scanY n 2+1)^2 ≤ primorialTail n (k+1)) (t : ℕ) (ht : t ∈ freshGaps n 2) :
    ∀ v ∈ Cap2Set (genPrimorial n) t 2 (genPrimeAt (n+1)) (scanCut n 2) (scanY n 2),
      midBankOmega (genPrimeAt n) (scanY n 2) v.2.2 ≤ k := by
  rintro ⟨i,⟨j,u⟩⟩ hx
  exact Nat.le_of_lt_succ (generated_mid_rank_lt hn ht hbound hx)

theorem stage_eight_midBankOmega_le_five (t : ℕ) (ht : t ∈ freshGaps 8 2) :
    ∀ v ∈ Cap2Set (genPrimorial 8) t 2 (genPrimeAt (8+1)) (scanCut 8 2) (scanY 8 2),
      midBankOmega (genPrimeAt 8) (scanY 8 2) v.2.2 ≤ 5 := by
  have ht' : (scanY 8 2+1)^2 ≤ primorialTail 8 6 := by
    rw [head_stage_8.2]
    exact Nat.le_of_ble_eq_true rfl
  exact generated_mid_rank_le 8 5 (by norm_num) ht' t ht

theorem bonf2_exact_at_stage_three (t : ℕ) (ht : t ∈ freshGaps 3 2) :
    (spill4 3 2 t : ℤ) = adaptiveScore (fun _ => 1) 3 2 t := by
  apply adaptive_exact_sqfree _ (by norm_num) ht
  rw [head_stage_3.2]
  exact Nat.le_of_ble_eq_true rfl

end ExactFlickerTheorem.Research.LegendreQuadMajorantAndSqfreeDepth
