module

public import Goldbach.Research.PowerBitmapClock.StaticValuationBitmap
public import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock
public import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
public import Goldbach.Research.FLogCurves.RulerCuts
public import Topologies.Domains.ExactExponentDomains_PrimeEx
public import ExactSpecies.RSC_canonicalDefinitions
public import ExactSpecies.PrimeEX.PrimeExDefinitions
public import LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds
public import LimitsAndBounds.CompositeKnowledgeRules
public import FlickerWaveform.EuclideanAnchorBridge
public import Goldbach.Research.PairedContinuation.ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.PowerBitmapAndBackfillClock

@[expose] public section


open Finset FLogPLogGLogCurves Topologies.Domains.ExactExponentDomains_PrimeEx
open ExactSpecies.RSC_canonicalDefinitions ExactSpecies.PrimeEX.PrimeExDefinitions
open LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds
open LimitsAndBounds.CompositeKnowledgeRules FlickerWaveform.EuclideanAnchorBridge
open Goldbach.Research.PairedContinuation.ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge

variable {p r A x z k : ℕ}

/-- A prime shared by the square and cube registers occupies just one position. -/
def repeatedSources (x : ℕ) := (primeDivisorSupport x).filter fun p => 2 ≤ eDepthExec x p

def forcedSources (A r : ℕ) := (repeatedSources r).filter fun p => p^2 ∣ A

theorem repeated_read (hx : 1 ≤ x) :
    p ∈ repeatedSources x ↔ p.Prime ∧ p^2 ∣ x := by
  rw [repeatedSources, mem_filter, mem_primeDivisorSupport_iff hx]
  exact ⟨fun h => ⟨h.1.1, (depth_gate h.1.1 hx).mp h.2⟩, fun h =>
    ⟨⟨h.1, (by rw [pow_two] at h; exact dvd_trans (Nat.dvd_mul_right _ _) h.2)⟩,
      (depth_gate h.1 hx).mpr h.2⟩⟩

theorem forced_all_waves (hr : 1 ≤ r) (t : ℕ) :
    forcedSources A r ⊆ repeatedSources (t*A+r) := by
  intro q h
  obtain ⟨hm,ha⟩ := mem_filter.mp h
  obtain ⟨hp,hs⟩ := (repeated_read hr).mp hm
  exact (repeated_read (hr.trans (Nat.le_add_left _ _))).mpr
    ⟨hp,static_squareful_mu_zero_bitmap hs ha t⟩

theorem repeat_count_indexed (hx : 1 ≤ x) :
    (repeatedSources x).card = (indexedRSC5Of x).j0 + (indexedRSC5Of x).ell := by
  have hsum : (indexedRSC5Of x).k + (repeatedSources x).card = smallOmega x := by
    change (∑ p ∈ primeDivisorSupport x, linExp (eDepthExec x p)) +
      (repeatedSources x).card = (primeDivisorSupport x).card
    rw [repeatedSources,card_filter,← sum_add_distrib]
    have hlocal (e : ℕ) (he : 1 ≤ e) : linExp e + (if 2 ≤ e then 1 else 0) = 1 := by
      rcases Nat.eq_or_lt_of_le he with h | h
      · rw [← h]; rfl
      rw [ite_eq_left (show 2 ≤ e from h)]
      obtain ⟨ha,hb,_,hc,hd,_⟩ := local_primeEx_reconstruct_and_exclusivity e
      rcases Nat.eq_zero_or_pos (linExp e) with hz | hz
      · rw [hz,zero_add]
      · have h1 := le_antisymm hb hz
        rw [h1,one_mul] at hc hd
        linarith
    calc
      _ = ∑ _p ∈ primeDivisorSupport x, (1 : ℕ) := by
        refine sum_congr rfl fun p hm => hlocal _ ?_
        obtain ⟨hp,hp'⟩ := (mem_primeDivisorSupport_iff hx).mp hm
        exact (depth_gate hp hx).mpr (by rwa [pow_one])
      _ = _ := by simp
  obtain ⟨_,_,_,_,hw,_,_⟩ := indexedRSC5_omega_and_bigOmega_conservation hx
  exact Nat.add_left_cancel (hsum.trans (by rw [← hw,add_assoc]))

theorem repeat_count_le_excess (hx : 1 ≤ x) :
    (repeatedSources x).card ≤ repeatIndexDelta x := by
  rw [t5_repeatIndexDelta_eq_sum_pred_eDepth hx]
  calc
    _ = ∑ _p ∈ repeatedSources x, (1 : ℕ) := by simp
    _ ≤ ∑ p ∈ repeatedSources x, (eDepthExec x p - 1) :=
      sum_le_sum fun _ h => Nat.le_sub_of_add_le (mem_filter.mp h).2
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

/-- Charge the product of the repeated sources once, then square it.
    No repeated source can use another's factor budget. -/
theorem repeat_ruler_ceiling (hx : 1 ≤ x) :
    (repeatedSources x).card ≤ sqPlog x ∧ sqPlog x < sqFlog x := by
  let S := repeatedSources x
  have hp : ∀ p ∈ S, p.Prime ∧ nativePrimeAt 0 ≤ p := by
    intro p h
    have hpr := ((repeated_read hx).mp h).1
    exact ⟨hpr,hpr.two_le⟩
  have hlow := korialPrimeProdNat_le_prod_primes 0 S.card S hp rfl
  change primorialProdNat S.card ≤ _ at hlow
  rw [primorialProdNat_eq_primorialAnchor_prod,pexp_mark] at hlow
  have hd : (∏ p ∈ S, p)^2 ∣ x := by
    rw [← prod_pow]
    have h1 : (∏ p ∈ S, p^2) ∣ ∏ p ∈ S, p^eDepthExec x p :=
      prod_dvd_prod_of_dvd _ _ fun p h => Nat.pow_dvd_pow p (mem_filter.mp h).2
    have h2 := prod_dvd_prod_of_subset S (primeDivisorSupport x) (fun p => p^eDepthExec x p)
      (filter_subset _ _)
    exact (h1.trans h2).trans (dvd_of_eq (prod_primePower_eq_self hx))
  exact ⟨(sqPlog_galois hx _).mp ((Nat.pow_le_pow_left hlow 2).trans (Nat.le_of_dvd hx hd)),
    plog_lt_flog (Nat.sqrt_pos.mpr hx)⟩

theorem bitmap_clock_bounds (hr : 1 ≤ r) (A t : ℕ) :
    let m := t*A+r
    (forcedSources A r).card ≤ (indexedRSC5Of m).j0 + (indexedRSC5Of m).ell ∧
    (indexedRSC5Of m).j0 + (indexedRSC5Of m).ell ≤ repeatIndexDelta m ∧
    (indexedRSC5Of m).j0 + (indexedRSC5Of m).ell ≤ sqPlog m ∧ sqPlog m < sqFlog m := by
  dsimp only
  have hx : 1 ≤ t*A+r := hr.trans (Nat.le_add_left _ _)
  rw [← repeat_count_indexed hx]
  exact ⟨card_le_card (forced_all_waves hr t),repeat_count_le_excess hx,repeat_ruler_ceiling hx⟩

theorem static_vertical_excess (hp : Nat.Prime p) (hr : 1 ≤ r)
    (hs : 2 ≤ eDepthExec r p) (ha : p^2 ∣ A) (t : ℕ) :
    smallOmega (t*A+r) < bigOmega (t*A+r) ∧ ∀ i, ¬IsPurePk i (t*A+r) := by
  have hx : 1 ≤ t*A+r := hr.trans (Nat.le_add_left _ _)
  have hmem : p ∈ forcedSources A r := mem_filter.mpr
    ⟨(repeated_read hr).mpr ⟨hp,(depth_gate hp hr).mp hs⟩,ha⟩
  obtain ⟨h1,h2,_⟩ := bitmap_clock_bounds hr A t
  have hpos := (card_pos.mpr ⟨p,hmem⟩).trans_le (h1.trans h2)
  exact ⟨Nat.lt_of_sub_pos hpos, fun _ h => hpos.ne' (((clock_pure_iff hx).mp h).1)⟩

theorem squareorial_clock {n : ℕ} (hp : Nat.Prime p) (hw : p ∣ primorialAnchor.prod n)
    (hr : 1 ≤ r) (hs : 2 ≤ eDepthExec r p) (t : ℕ) :
    smallOmega (t*squareorialAnchor.prod n+r) < bigOmega (t*squareorialAnchor.prod n+r) ∧
    sqPlog (squareorialAnchor.prod n) = n := by
  have he := (sc_ef02_squareorial_cuborial_pow_identities n).1
  rw [he, sqPlog_square, pexp_mark]
  exact ⟨(static_vertical_excess hp hr hs (pow_dvd_pow_of_dvd (pexp_mark n ▸ hw) 2) t).1,
    cut_mark primorialRuler (Nat.zero_le n)⟩

theorem factorial_clock {n : ℕ} (hp : Nat.Prime p) (hn : 1 ≤ n)
    (ha : 2 ≤ legendreFactorialDepth n p) (hr : 1 ≤ r) (hs : 2 ≤ eDepthExec r p) (t : ℕ) :
    smallOmega (t*n.factorial+r) < bigOmega (t*n.factorial+r) ∧
    sqFlog (n.factorial^2) = n := by
  have hd : p^2 ∣ n.factorial := by
    simpa using (factorial_power_lock hn hp ha 1 0).mpr (dvd_zero _)
  rw [sqFlog_square,← flexp_eq_factorial]
  exact ⟨by rw [flexp_eq_factorial]; exact (static_vertical_excess hp hr hs hd t).1,
    cut_mark factorialRuler hn⟩

/-- Every permanently repeated source spends one extra unit of the vertical budget. -/
theorem bitmap_backfill (hz : 1 ≤ z) (hk : 2 ≤ k) (hr : 1 ≤ r) {t : ℕ}
    (hm : t*A+r ∈ stretchSurvivors z k) :
    smallOmega (t*A+r) + (forcedSources A r).card < k := by
  obtain ⟨_,_,_,h1,h2⟩ := stretch_bounds hz hk hm
  obtain ⟨h3,h4,_⟩ := bitmap_clock_bounds hr A t
  exact lt_of_le_of_lt ((Nat.add_le_add_left (h3.trans h4) _).trans
    (Nat.add_sub_of_le h1).le) h2

end

end ExactFlickerTheorem.Research.PowerBitmapAndBackfillClock
