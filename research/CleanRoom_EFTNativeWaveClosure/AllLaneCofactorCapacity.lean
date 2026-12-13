module

public import NativeShadowCollisionCapacity
public import PartialRoughCofactorBand
public import LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open ExactFlickerTheorem.PrimePulseGenerator.PrimeWavePulseGeneratorSource
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Rewire2PlacedShadowAndC3HyperbolaBridge

/-- The preceding source bank read on the cofactor axis. -/
def waveCofactorPredecessors (K p U : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (min K (min (p - 1) (Nat.sqrt (U / p))))).filter Nat.Prime

/-- The square contraction for a truncated predecessor bank. The cutoff
`K` belongs to the predecessor, with onset measured on the cofactor. -/
theorem wave_truncated_predecessor_iff {K p u U : ℕ} (hp : p.Prime)
    (hpu : p ≤ u) (hU : p * u ≤ U) :
    (∃ s ∈ waveCofactorPredecessors K p U, s ∣ u) ↔
      ∃ s : ℕ, s.Prime ∧ s ≤ K ∧ s < p ∧ s ∣ p * u := by
  constructor
  · rintro ⟨s, hs, hsu⟩
    obtain ⟨hrange, hsp⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsK, hsl⟩ := le_min_iff.mp (Finset.mem_Icc.mp hrange).2
    exact ⟨s, hsp, hsK, Nat.lt_of_le_pred hp.pos (le_min_iff.mp hsl).1,
      dvd_mul_of_dvd_right hsu p⟩
  · rintro ⟨s, hs, hsK, hsp, hsd⟩
    have hsu : s ∣ u := (hs.dvd_mul.mp hsd).resolve_left (fun h =>
      hsp.ne ((Nat.prime_dvd_prime_iff_eq hs hp).mp h))
    by_cases hsmall : s ≤ Nat.sqrt (U / p)
    · exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hs.two_le, le_min hsK (le_min (Nat.le_sub_one_of_lt hsp) hsmall)⟩, hs⟩, hsu⟩
    · obtain ⟨r, hr, hrl, hru⟩ := (cofactor_square_horizon_first_owner_iff hp hpu hU).mp
        ⟨s, hs, hsp, hsd⟩
      have hrK := (le_min_iff.mp hrl).2.trans ((Nat.le_of_lt (Nat.lt_of_not_ge hsmall)).trans hsK)
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr.two_le, le_min hrK hrl⟩, hr⟩, hru⟩

/-- Clip the quotient before lifting `u` back to its physical address.
The unit phase is read on the same prefix anchor `W` for every source. -/
def waveCofactorCell (W K L U p : ℕ) : Finset ℕ :=
  (Finset.Icc p (U / p)).filter (fun u =>
    L ≤ p * u ∧ Nat.Coprime u W ∧ ∀ s ∈ waveCofactorPredecessors K p U, ¬ s ∣ u)

def waveCofactorSources (W q U : ℕ) : Finset ℕ :=
  (Finset.Icc q (Nat.sqrt U)).filter (fun p => p.Prime ∧ Nat.Coprime p W)

def waveCofactorPairRows (W K L U p : ℕ) : Finset (ℕ × ℕ) :=
  (waveCofactorCell W K L U p).image (fun u => (p, u))

def waveCofactorDebit (W q K L U : ℕ) : ℕ :=
  ∑ p ∈ waveCofactorSources W q U, (waveCofactorCell W K L U p).card

def waveCofactorCarrier (W L U : ℕ) : Finset ℕ :=
  (Finset.Icc L U).filter (fun x => Nat.Coprime x W)

def waveCofactorProjectedRows (W K L U p : ℕ) : Finset ℕ :=
  (waveCofactorPairRows W K L U p).image (fun a => a.1 * a.2)

theorem wave_cofactor_pair_card (W K L U p : ℕ) :
    (waveCofactorPairRows W K L U p).card = (waveCofactorCell W K L U p).card := by
  unfold waveCofactorPairRows
  exact Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)

/-- The incidence on the quotient axis replays at the same placed
Flicker address. The integer pulse at `p` has zero shear remainder. -/
theorem wave_cofactor_mem_of_placed_admissible_source {W K L U p : ℕ}
    (P : PlacedShadowWitness W p)
    (hp : p.Prime) (hL : L ≤ P.x) (hU : P.x ≤ U) (hcop : Nat.Coprime P.x W)
    (hrem : P.ws.rem = 0) (howner : p = P.x.minFac ∨ K < P.x.minFac)
    (honset : p * p ≤ P.x) :
    P.ws.u_cof ∈ waveCofactorCell W K L U p ∧ p * P.ws.u_cof = P.x := by
  have hqr := placedShadow_qr_eq_div_mod P
  have hdvd : p ∣ P.x := Nat.dvd_of_mod_eq_zero (hqr.2.2.2.symm.trans hrem)
  have hx : p * P.ws.u_cof = P.x := by
    rw [hqr.2.2.1]
    exact Nat.mul_div_cancel' hdvd
  have hpu : p ≤ P.ws.u_cof := by
    by_contra h
    exact (Nat.not_le_of_gt (hx ▸ Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge h) hp.pos)) honset
  have hh : P.ws.u_cof ≤ U / p :=
    (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa only [mul_comm P.ws.u_cof p, hx] using hU)
  have huW : Nat.Coprime P.ws.u_cof W := hcop.coprime_dvd_left ⟨p, by rw [mul_comm, hx]⟩
  have hnone : ¬ ∃ s ∈ waveCofactorPredecessors K p U, s ∣ P.ws.u_cof := by
    intro h
    obtain ⟨s, hs, hsK, hsp, hsd⟩ := (wave_truncated_predecessor_iff hp hpu (hx ▸ hU)).mp h
    have hmin := Nat.minFac_le_of_dvd hs.two_le (hx ▸ hsd)
    exact howner.elim (fun e => (Nat.not_lt_of_ge (e.symm ▸ hmin)) hsp)
      (fun hl => (Nat.not_lt_of_ge (hmin.trans hsK)) hl)
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpu, hh⟩, hx.symm ▸ hL, huW,
    fun s hs hsu => hnone ⟨s, hs, hsu⟩⟩, hx⟩

theorem wave_cofactor_mem_of_placed_first_owner {W K L U p : ℕ}
    (P : PlacedShadowWitness W p)
    (hp : p.Prime) (hL : L ≤ P.x) (hU : P.x ≤ U) (hcop : Nat.Coprime P.x W)
    (hrem : P.ws.rem = 0) (howner : P.x.minFac = p) (honset : p * p ≤ P.x) :
    P.ws.u_cof ∈ waveCofactorCell W K L U p ∧ p * P.ws.u_cof = P.x :=
  wave_cofactor_mem_of_placed_admissible_source P hp hL hU hcop hrem (Or.inl howner.symm) honset

/-- A row missed by the truncated predecessor bank must have three
factors past its cutoff. Both the missing first owner and the extra
source occupy one sparse product cell when `(K+1)*(K+1) ≥ H`. -/
theorem wave_cofactor_missed_predecessor {W K L U p u : ℕ}
    (hp : p.Prime) (hu : u ∈ waveCofactorCell W K L U p)
    (hmiss : (p * u).minFac < p) :
    let s := u.minFac
    K < s ∧ s < p ∧ s.Prime ∧ s ∣ u ∧ p * (K + 1) * (K + 1) ≤ p * u := by
  obtain ⟨hspan, _, _, hclear⟩ := Finset.mem_filter.mp hu
  obtain ⟨hpu, hc⟩ := Finset.mem_Icc.mp hspan
  have hU : p * u ≤ U := by
    simpa only [Nat.mul_comm u p] using (Nat.le_div_iff_mul_le hp.pos).mp hc
  have hu2 := hp.two_le.trans hpu
  have hu1 : u ≠ 1 := by intro h; rw [h] at hu2; norm_num at hu2
  have hx2 : 2 ≤ p * u := hp.two_le.trans (Nat.le_mul_of_pos_right p (by nlinarith))
  have hx1 : p * u ≠ 1 := by intro h; rw [h] at hx2; norm_num at hx2
  have lowPrime := Nat.minFac_prime hx1
  have lowDvd := Nat.minFac_dvd (p * u)
  have lowDvdU : (p * u).minFac ∣ u := (lowPrime.dvd_mul.mp lowDvd).resolve_left
    (fun h => hmiss.ne ((Nat.prime_dvd_prime_iff_eq lowPrime hp).mp h))
  have hs : u.minFac.Prime := Nat.minFac_prime hu1
  have hsp := (Nat.minFac_le_of_dvd lowPrime.two_le lowDvdU).trans_lt hmiss
  have hKs : K < u.minFac := by
    by_contra hn
    have hbad := (wave_truncated_predecessor_iff hp hpu hU).mpr
      ⟨u.minFac, hs, Nat.le_of_not_gt hn, hsp, dvd_mul_of_dvd_right (Nat.minFac_dvd u) p⟩
    obtain ⟨s, hm, hd⟩ := hbad
    exact hclear s hm hd
  have hunc : ¬ u.Prime := fun h => Nat.not_lt_of_ge hpu (h.minFac_eq ▸ hsp)
  exact ⟨hKs, hsp, hs, Nat.minFac_dvd u,
    partial_rough_cofactor_band (by nlinarith : 0 < u) hunc hKs le_rfl⟩

/-- A late source pair has at most one hit on a physical block of length
`H` when `H ≤ p*s`. The location is the first reachable product multiple. -/
theorem wave_sparse_pair_first_multiple {L H p s x : ℕ}
    (hL : 1 ≤ L) (hd : 0 < p * s) (hH : H ≤ p * s)
    (hx : L ≤ x ∧ x < L + H) (hdiv : p * s ∣ x) :
    x = p * s * ((L - 1) / (p * s) + 1) := by
  let d := p * s
  let k := (L - 1) / d + 1
  have hpred := Nat.sub_add_cancel hL
  have hkL : L ≤ d * k := by
    have h := Nat.lt_mul_div_succ (L - 1) hd
    change L - 1 < d * k at h
    nlinarith
  obtain ⟨m, hm⟩ := hdiv
  have hkm : k ≤ m := by
    by_contra h
    have hle : m ≤ (L - 1) / d := Nat.le_of_lt_succ (Nat.lt_of_not_ge h)
    have hh := (Nat.le_div_iff_mul_le hd).mp hle
    rw [mul_comm] at hh
    change d * m ≤ L - 1 at hh
    change x = d * m at hm
    nlinarith [hx.1]
  have hmk : m ≤ k := by
    by_contra h
    have hh := Nat.mul_le_mul_left d (Nat.succ_le_of_lt (Nat.lt_of_not_ge h))
    change x = d * m at hm
    change H ≤ d at hH
    nlinarith [hx.2]
  exact hm.trans (congrArg (fun a => d * a) (le_antisymm hmk hkm))

/-- Keep the actual least source of every closed row on the whole
physical carrier. The cover survives any choice of predecessor cutoff. -/
theorem wave_first_owner_in_projection {W q K L U x : ℕ} (hW : 1 ≤ W) (hL : 2 ≤ L)
    (hhead : ∀ p : ℕ, p.Prime → p < q → p ∣ W)
    (hx : x ∈ (waveCofactorCarrier W L U).filter (fun x => ¬ x.Prime)) :
    x.minFac ∈ waveCofactorSources W q U ∧
    x ∈ waveCofactorProjectedRows W K L U x.minFac := by
  obtain ⟨hR, hcomp⟩ := Finset.mem_filter.mp hx
  obtain ⟨hclip, hcop⟩ := Finset.mem_filter.mp hR
  obtain ⟨hlo, hup⟩ := Finset.mem_Icc.mp hclip
  let p := x.minFac
  have hx2 := hL.trans hlo
  have hx1 : 1 ≤ x := (by norm_num : 1 ≤ 2).trans hx2
  have hxn : x ≠ 1 := by intro e; rw [e] at hx2; norm_num at hx2
  have hp : p.Prime := Nat.minFac_prime hxn
  have hd : p ∣ x := Nat.minFac_dvd x
  have hpcop : Nat.Coprime p W := hcop.coprime_dvd_left hd
  have hq : q ≤ p := by
    by_contra h
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd (hhead p hp (Nat.lt_of_not_ge h)))
  have hsq : p * p ≤ x := by
    simpa only [pow_two] using Nat.minFac_sq_le_self (by nlinarith : 0 < x) hcomp
  have hpBank : p ∈ waveCofactorSources W q U :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq, Nat.le_sqrt.mpr (hsq.trans hup)⟩, hp, hpcop⟩
  let P := mkPlacedShadowWitness W p x hW (Nat.one_le_of_lt hp.pos) hx1 0 0
  have hPx : P.x = x := mkPlacedShadowWitness_x W p x hW (Nat.one_le_of_lt hp.pos) hx1 0 0
  have hrem : P.ws.rem = 0 := by
    rw [(placedShadow_qr_eq_div_mod P).2.2.2, hPx]
    exact Nat.mod_eq_zero_of_dvd hd
  obtain ⟨hcell, hprod⟩ := wave_cofactor_mem_of_placed_first_owner P hp
    (hPx ▸ hlo) (hPx ▸ hup) (hPx ▸ hcop) hrem (by rw [hPx]) (hPx ▸ hsq)
  exact ⟨hpBank, Finset.mem_image.mpr
    ⟨(p, P.ws.u_cof), Finset.mem_image.mpr ⟨_, hcell, rfl⟩, hprod.trans hPx⟩⟩

theorem wave_cofactor_covers_composites {W q K L U : ℕ} (hW : 1 ≤ W) (hL : 2 ≤ L)
    (hhead : ∀ p : ℕ, p.Prime → p < q → p ∣ W) :
    ((waveCofactorCarrier W L U).filter (fun x => ¬ x.Prime)) ⊆
      (waveCofactorSources W q U).biUnion (waveCofactorProjectedRows W K L U) := by
  intro x hx
  obtain ⟨hp, hd⟩ := wave_first_owner_in_projection hW hL hhead hx
  exact Finset.mem_biUnion.mpr ⟨x.minFac, hp, hd⟩

/-- Raw retained rows and earlier strikes are read from the complete
Flicker source profile. An address with a screened first owner retains
only that owner. Otherwise all of its proper sources are retained. -/
theorem wave_cofactor_projected_row_iff {W q K L U p x : ℕ} (hW : 1 ≤ W) (hL : 2 ≤ L)
    (hpBank : p ∈ waveCofactorSources W q U) :
    x ∈ waveCofactorProjectedRows W K L U p ↔
      x ∈ waveCofactorCarrier W L U ∧ p ∈ nativeProperShadowSources x ∧
        (p = x.minFac ∨ K < x.minFac) := by
  obtain ⟨_, hp, hpcop⟩ := Finset.mem_filter.mp hpBank
  constructor
  · intro h
    obtain ⟨v, hv, hve⟩ := Finset.mem_image.mp h
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hv
    subst v
    change p * u = x at hve
    subst x
    obtain ⟨huSpan, hl, hucop, hclear⟩ := Finset.mem_filter.mp hu
    obtain ⟨hpu, huu⟩ := Finset.mem_Icc.mp huSpan
    have hup : p * u ≤ U := by
      simpa only [mul_comm u p] using (Nat.le_div_iff_mul_le hp.pos).mp huu
    have hx2 := hL.trans hl
    have hdiv : p ∣ p * u := dvd_mul_right p u
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, hup⟩, hpcop.mul_left hucop⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨
        (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff
          ((by norm_num : 1 ≤ 2).trans hx2)).mpr ⟨hp, hdiv⟩, Nat.mul_le_mul_left p hpu⟩
    · by_cases howner : p = (p * u).minFac
      · exact Or.inl howner
      · right
        by_contra hsmall
        have hx1 : p * u ≠ 1 := by intro h; rw [h] at hx2; norm_num at hx2
        have hmin := Nat.minFac_le_of_dvd hp.two_le hdiv
        have hminlt : (p * u).minFac < p := lt_of_le_of_ne hmin (Ne.symm howner)
        obtain ⟨s, hs, hd⟩ := (wave_truncated_predecessor_iff hp hpu hup).mpr
          ⟨_, Nat.minFac_prime hx1, Nat.le_of_not_gt hsmall, hminlt, Nat.minFac_dvd _⟩
        exact hclear s hs hd
  · rintro ⟨hc, hs, hadm⟩
    obtain ⟨hx, hcop⟩ := Finset.mem_filter.mp hc
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hx
    have hx1 : 1 ≤ x := (by norm_num : 1 ≤ 2).trans (hL.trans hl)
    obtain ⟨hs0, hsq⟩ := Finset.mem_filter.mp hs
    have hd := ((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hx1).mp hs0).2
    let P := mkPlacedShadowWitness W p x hW (Nat.one_le_of_lt hp.pos) hx1 0 0
    have hPx : P.x = x := mkPlacedShadowWitness_x W p x hW (Nat.one_le_of_lt hp.pos) hx1 0 0
    have hrem : P.ws.rem = 0 := by
      rw [(placedShadow_qr_eq_div_mod P).2.2.2, hPx]
      exact Nat.mod_eq_zero_of_dvd hd
    obtain ⟨hcell, hprod⟩ := wave_cofactor_mem_of_placed_admissible_source P hp
      (hPx ▸ hl) (hPx ▸ hu) (hPx ▸ hcop) hrem (hPx ▸ hadm) (hPx ▸ hsq)
    exact Finset.mem_image.mpr ⟨(p, P.ws.u_cof), Finset.mem_image.mpr ⟨_, hcell, rfl⟩, hprod.trans hPx⟩

/-- Disjoint LPF fibres give the composite-cardinality debit directly. -/
theorem wave_cofactor_composite_card_le_debit {W q K L U : ℕ} (hW : 1 ≤ W) (hL : 2 ≤ L)
    (hhead : ∀ p : ℕ, p.Prime → p < q → p ∣ W) :
    ((waveCofactorCarrier W L U).filter (fun x => ¬ x.Prime)).card ≤
      waveCofactorDebit W q K L U := by
  let T := waveCofactorSources W q U
  let D := waveCofactorProjectedRows W K L U
  let F := fun p => (D p).filter (fun x => x.minFac = p)
  have hsub : ((waveCofactorCarrier W L U).filter (fun x => ¬ x.Prime)) ⊆ T.biUnion F := by
    intro x hx
    obtain ⟨hp, hd⟩ := wave_first_owner_in_projection hW hL hhead hx
    exact Finset.mem_biUnion.mpr ⟨x.minFac, hp, Finset.mem_filter.mpr ⟨hd, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (T : Set ℕ) F := by
    intro p _ q' _ hne
    exact Finset.disjoint_left.mpr (fun _ hp hq' => hne
      ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq').2))
  calc
    _ ≤ (T.biUnion F).card := Finset.card_le_card hsub
    _ = ∑ p ∈ T, (F p).card := Finset.card_biUnion hdisj
    _ ≤ waveCofactorDebit W q K L U := by
      apply Finset.sum_le_sum
      intro p _
      exact ((Finset.card_filter_le _ _).trans Finset.card_image_le).trans_eq
        (wave_cofactor_pair_card W K L U p)

/-- The upper bound sums the clipped source cells after predecessor
screening. Its conclusion covers all phases and sources through the
true square frontier, including those outside the old Wave 0. -/
theorem wave_cofactor_capacity_floor {W q K L U : ℕ} (hW : 1 ≤ W) (hL : 2 ≤ L)
    (hhead : ∀ p : ℕ, p.Prime → p < q → p ∣ W) :
    (waveCofactorCarrier W L U).card ≤
      ((waveCofactorCarrier W L U).filter Nat.Prime).card + waveCofactorDebit W q K L U := by
  let C := waveCofactorCarrier W L U
  have hbad := wave_cofactor_composite_card_le_debit (K := K) (U := U) hW hL hhead
  have hsplit := Finset.card_filter_add_card_filter_not (s := C) (p := Nat.Prime)
  exact hsplit.symm.trans_le (Nat.add_le_add_left hbad _)

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
