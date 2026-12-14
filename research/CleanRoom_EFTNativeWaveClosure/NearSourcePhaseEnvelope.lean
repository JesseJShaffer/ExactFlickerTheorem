module

public import AllLaneCofactorCapacity
public import AdaptiveBankWaveShearBridge
public import Goldbach.Research.PairedContinuation.LegendreDoubleLargeCofactorAndFirstStrikeBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open Goldbach.Research.PairedContinuation.LegendreDoubleLargeCofactorAndFirstStrikeBridge
open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge

@[expose] public section

/-- The retained incidence debit on the last part of the source bank. -/
def waveNearSourceDebit (W q K L U Y : ℕ) : ℕ :=
  ∑ p ∈ (waveCofactorSources W q U).filter (fun p => Y < p),
    (waveCofactorCell W K (L + 1) U p).card

/-- The two-axis majorant uses the very same physical product clip as the
source ledger. Its second axis is permitted to contain composite cofactors. -/
def nearSourcePhaseEnvelope (L U Y N : ℕ) (S : Finset ℕ) (lam : Finset ℕ → ℚ) : ℚ :=
  ∑ p ∈ Finset.Ioc Y N, ∑ u ∈ Finset.Ioc (L / p) (U / p),
    divisorEnvelope S lam p * divisorEnvelope S lam u

theorem wave_cofactor_cell_subset_physical_clip {W K L U p : ℕ} (hp : 0 < p) :
    waveCofactorCell W K (L + 1) U p ⊆ Finset.Ioc (L / p) (U / p) := by
  intro u hu
  obtain ⟨hspan, hL, _⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp).mpr
    (by simpa only [mul_comm u p] using Nat.lt_of_succ_le hL), (Finset.mem_Icc.mp hspan).2⟩

/-- Both coordinates of a retained late incidence clear the support.
The cofactor assertion uses the exact clipped `#169` predecessor test. -/
theorem wave_near_source_clears_support {W K L U p u Y : ℕ} (S : Finset ℕ)
    (hS : ∀ s ∈ S, s.Prime ∧ s ≤ K ∧ s ≤ Y) (hp : p.Prime) (hY : Y < p)
    (hu : u ∈ waveCofactorCell W K (L + 1) U p) :
    (∀ s ∈ S, ¬ s ∣ p) ∧ (∀ s ∈ S, ¬ s ∣ u) := by
  obtain ⟨hrange, _, _, hclear⟩ := Finset.mem_filter.mp hu
  obtain ⟨hpu, hU⟩ := Finset.mem_Icc.mp hrange
  have hup : p * u ≤ U := by
    simpa only [mul_comm u p] using (Nat.le_div_iff_mul_le hp.pos).mp hU
  constructor
  · intro s hs hd
    obtain ⟨hs', _, hSY⟩ := hS s hs
    exact (ne_of_lt (hSY.trans_lt hY)) ((Nat.prime_dvd_prime_iff_eq hs' hp).mp hd)
  · intro s hs hd
    obtain ⟨hs', hSK, hSY⟩ := hS s hs
    obtain ⟨r, hr, hru⟩ := (wave_truncated_predecessor_iff (K := K) hp hpu hup).mpr
      ⟨s, hs', hSK, hSY.trans_lt hY, dvd_mul_of_dvd_right hd p⟩
    exact hclear r hr hru

theorem wave_near_source_debit_le_phase_envelope {W q K L U Y N : ℕ}
    (S : Finset ℕ) (lam : Finset ℕ → ℚ) (h0 : lam ∅ = 1)
    (hS : ∀ s ∈ S, s.Prime ∧ s ≤ K ∧ s ≤ Y) (hN : U.sqrt ≤ N) :
    (waveNearSourceDebit W q K L U Y : ℚ) ≤ nearSourcePhaseEnvelope L U Y N S lam := by
  unfold waveNearSourceDebit nearSourcePhaseEnvelope
  rw [Nat.cast_sum]
  let P := (waveCofactorSources W q U).filter (fun p => Y < p)
  have hsub : P ⊆ Finset.Ioc Y N := by
    intro p hp
    obtain ⟨hb, hy⟩ := Finset.mem_filter.mp hp
    have hpu := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
    exact Finset.mem_Ioc.mpr ⟨hy, hpu.trans hN⟩
  have hpos (p u : ℕ) : 0 ≤ divisorEnvelope S lam p * divisorEnvelope S lam u := by
    unfold divisorEnvelope
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    _ ≤ ∑ p ∈ P, ∑ u ∈ Finset.Ioc (L / p) (U / p),
        divisorEnvelope S lam p * divisorEnvelope S lam u := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hb, hy⟩ := Finset.mem_filter.mp hp
      have hpr := (Finset.mem_filter.mp hb).2.1
      calc
        _ = ∑ _u ∈ waveCofactorCell W K (L + 1) U p, (1 : ℚ) := by simp
        _ ≤ ∑ u ∈ waveCofactorCell W K (L + 1) U p,
            divisorEnvelope S lam p * divisorEnvelope S lam u := by
          apply Finset.sum_le_sum
          intro u hu
          have hclear := wave_near_source_clears_support S hS hpr hy hu
          simpa only [ite_eq_left hclear] using two_axis_selberg_domination S lam h0 p u
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (wave_cofactor_cell_subset_physical_clip hpr.pos) (fun u _ _ => hpos p u)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => Finset.sum_nonneg (fun u _ => hpos p u))

/-- Every early-source debit is already a distinct physical removal from
the supply. Cancelling them leaves the common `K`-clear waveform used by
all late cofactors. -/
theorem wave_early_source_cancellation {W q K L U : ℕ} (hW : 1 ≤ W) (hL : 2 ≤ L)
    (hKL : K < L) (hhead : ∀ p : ℕ, p.Prime → p < q → p ∣ W) :
    let R := waveCofactorCarrier W L U
    let I := (waveCofactorSources W q U).filter (fun p => p ≤ K)
    R.card = (R.filter (fun x => K < x.minFac)).card +
      ∑ p ∈ I, (waveCofactorCell W K L U p).card := by
  dsimp only
  let R := waveCofactorCarrier W L U
  let I := (waveCofactorSources W q U).filter (fun p => p ≤ K)
  let D := waveCofactorProjectedRows W K L U
  have howner (p x : ℕ) (hp : p ∈ I) (hx : x ∈ D p) : x ∈ R ∧ p = x.minFac := by
    obtain ⟨hbank, hpK⟩ := Finset.mem_filter.mp hp
    obtain ⟨hr, hs, hchoice⟩ := (wave_cofactor_projected_row_iff hW hL hbank).mp hx
    have h1 : 1 ≤ x := (by norm_num : 1 ≤ 2).trans
      (hL.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1)
    have ⟨hpr, hd⟩ := (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff h1).mp
      (Finset.mem_filter.mp hs).1
    exact ⟨hr, hchoice.resolve_right (Nat.not_lt_of_ge
      ((Nat.minFac_le_of_dvd hpr.two_le hd).trans hpK))⟩
  have hunion : I.biUnion D = R.filter (fun x => x.minFac ≤ K) := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hr, he⟩ := howner p x hp hx
      exact Finset.mem_filter.mpr ⟨hr, he ▸ (Finset.mem_filter.mp hp).2⟩
    · intro hx
      obtain ⟨hr, hsmall⟩ := Finset.mem_filter.mp hx
      have hcomp : ¬ x.Prime := by
        intro hp
        have hxl := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
        exact (Nat.not_le_of_lt (hKL.trans_le hxl)) (hp.minFac_eq ▸ hsmall)
      obtain ⟨hp, hd⟩ := wave_first_owner_in_projection (K := K) hW hL hhead
        (Finset.mem_filter.mpr ⟨hr, hcomp⟩)
      exact Finset.mem_biUnion.mpr ⟨x.minFac, Finset.mem_filter.mpr ⟨hp, hsmall⟩, hd⟩
  have hdisj : Set.PairwiseDisjoint (I : Set ℕ) D := by
    intro p hp s hs hne
    exact Finset.disjoint_left.mpr (fun x hx hy => hne
      ((howner p x hp hx).2.trans (howner s x hs hy).2.symm))
  have hcard : (R.filter (fun x => x.minFac ≤ K)).card =
      ∑ p ∈ I, (waveCofactorCell W K L U p).card := by
    rw [← hunion, Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro p hp
    have hpr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
    change ((waveCofactorPairRows W K L U p).image (fun z => z.1 * z.2)).card = _
    rw [waveCofactorPairRows, Finset.image_image]
    exact Finset.card_image_of_injective _ (fun _ _ he => Nat.eq_of_mul_eq_mul_left hpr.pos he)
  have hsplit := Finset.card_filter_add_card_filter_not (s := R) (p := fun x => x.minFac ≤ K)
  rw [hcard] at hsplit
  simpa only [Nat.not_le, add_comm] using hsplit.symm

/-- Exact lattice count for two factored strike labels after the quotient
shear. The source-coordinate clipping precedes the two physical endpoints. -/
def nearSourceLiftedCount (L U Y N d e : ℕ) : ℕ :=
  ∑ v ∈ Finset.Ioc (Y / d) (N / d), (U / (d * e * v) - L / (d * e * v))

theorem near_source_wave_strike_count {L U Y N d e : ℕ} (hLU : L ≤ U)
    (hd : 0 < d) (he : 0 < e) :
    (∑ p ∈ (Finset.Ioc Y N).filter (fun p => d ∣ p),
      ((Finset.Ioc (L / p) (U / p)).filter (fun u => e ∣ u)).card) =
      nearSourceLiftedCount L U Y N d e := by
  unfold nearSourceLiftedCount
  refine Finset.sum_bij (fun p _ => p / d) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hspan, hdiv⟩ := Finset.mem_filter.mp hp
    obtain ⟨hy, hn⟩ := Finset.mem_Ioc.mp hspan
    exact Finset.mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr
      (by simpa only [Nat.div_mul_cancel hdiv] using hy), Nat.div_le_div_right hn⟩
  · intro p hp r hr h
    have hp' := (Finset.mem_filter.mp hp).2
    have hr' := (Finset.mem_filter.mp hr).2
    rw [← Nat.div_mul_cancel hp', h, Nat.div_mul_cancel hr']
  · intro v hv
    obtain ⟨hy, hn⟩ := Finset.mem_Ioc.mp hv
    refine ⟨v * d, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨(Nat.div_lt_iff_lt_mul hd).mp hy, (Nat.le_div_iff_mul_le hd).mp hn⟩, ?_⟩, ?_⟩
    · exact dvd_mul_left d v
    · exact Nat.mul_div_cancel v hd
  · intro p hp
    obtain ⟨hspan, hdiv⟩ := Finset.mem_filter.mp hp
    have hpos := (Nat.zero_le Y).trans_lt (Finset.mem_Ioc.mp hspan).1
    rw [source_cofactor_strike_count L U p e hLU hpos he]
    have hm : d * e * (p / d) = p * e := by
      calc
        _ = (p / d * d) * e := by ring
        _ = _ := by rw [Nat.div_mul_cancel hdiv]
    rw [hm]

theorem near_source_rational_wave_strike_count {L U Y N d e : ℕ} (hLU : L ≤ U)
    (hd : 0 < d) (he : 0 < e) :
    (∑ p ∈ Finset.Ioc Y N, ∑ u ∈ Finset.Ioc (L / p) (U / p),
      (if d ∣ p then (1 : ℚ) else 0) * (if e ∣ u then 1 else 0)) =
      (nearSourceLiftedCount L U Y N d e : ℚ) := by
  rw [← near_source_wave_strike_count hLU hd he, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.mul_sum, Finset.sum_boole]
  by_cases h : d ∣ p <;> simp [h]

/-- Expand both coordinate envelopes into exact clipped, factored pulse
counts. Each modulus is the product of a union of distinct prime labels. -/
theorem near_source_phase_envelope_expansion (L U Y N : ℕ) (S : Finset ℕ)
    (lam : Finset ℕ → ℚ) (hLU : L ≤ U) (hpr : ∀ p ∈ S, p.Prime) :
    let F := S.powerset ×ˢ S.powerset
    let coef := fun x : Finset ℕ × Finset ℕ => lam x.1 * lam x.2
    let modulus := fun x : Finset ℕ × Finset ℕ => ∏ p ∈ x.1 ∪ x.2, p
    nearSourcePhaseEnvelope L U Y N S lam =
      ∑ a ∈ F, ∑ b ∈ F, coef a * coef b * (nearSourceLiftedCount L U Y N (modulus a) (modulus b) : ℚ) := by
  dsimp only
  let F := S.powerset ×ˢ S.powerset
  let c := fun x : Finset ℕ × Finset ℕ => lam x.1 * lam x.2
  let m := fun x : Finset ℕ × Finset ℕ => ∏ p ∈ x.1 ∪ x.2, p
  let hit := fun x v => if m x ∣ v then (1 : ℚ) else 0
  have henv (v : ℕ) : divisorEnvelope S lam v = ∑ x ∈ F, c x * hit x v := by
    rw [divisorEnvelope, selbergSq_sum_sq_eq_union _ hpr, Finset.sum_product]
  have hump (p u : ℕ) : divisorEnvelope S lam p * divisorEnvelope S lam u =
      ∑ a ∈ F, ∑ b ∈ F, (c a * c b) * (hit a p * hit b u) := by
    rw [henv p, henv u, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have swapU (p : ℕ) :
      (∑ u ∈ Finset.Ioc (L / p) (U / p), ∑ a ∈ F, ∑ b ∈ F,
        (c a * c b) * (hit a p * hit b u)) =
      ∑ a ∈ F, ∑ b ∈ F, ∑ u ∈ Finset.Ioc (L / p) (U / p),
        (c a * c b) * (hit a p * hit b u) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  have hmPos (a : Finset ℕ × Finset ℕ) (ha : a ∈ F) : 0 < m a := by
    apply Finset.prod_pos
    intro p hp
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp ha
    exact (hpr p ((Finset.mem_union.mp hp).elim (fun h => (Finset.mem_powerset.mp h₁) h)
      (fun h => (Finset.mem_powerset.mp h₂) h))).pos
  unfold nearSourcePhaseEnvelope
  simp_rw [hump, swapU]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  have he : (∑ p ∈ Finset.Ioc Y N, ∑ u ∈ Finset.Ioc (L / p) (U / p), hit a p * hit b u) =
      (nearSourceLiftedCount L U Y N (m a) (m b) : ℚ) :=
    near_source_rational_wave_strike_count hLU (hmPos a ha) (hmPos b hb)
  change (∑ p ∈ Finset.Ioc Y N, ∑ u ∈ Finset.Ioc (L / p) (U / p),
    (c a * c b) * (hit a p * hit b u)) =
      c a * c b * (nearSourceLiftedCount L U Y N (m a) (m b) : ℚ)
  rw [← he, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum ..).symm)

/-- A block approximation uses the exact rational reciprocal remainder.
The last term keeps the chosen slope-rationalization error explicit. -/
theorem reciprocal_phase_block_error {z v a r B ε : ℚ}
    (hz : 0 ≤ z) (hv : 0 < v) (hr : 0 ≤ r) (hB : r ≤ B)
    (ha : |a + z / (v * v)| ≤ ε) :
    |z / (v + r) - (z / v + r * a)| ≤ z * B * B / (v * v * v) + B * ε := by
  have hb : 0 ≤ B := hr.trans hB
  have hd : 0 < v * v * v := by positivity
  have hden : v * v * v ≤ v * v * (v + r) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr) (mul_nonneg hv.le hv.le)
  have hnum : z * r * r ≤ z * B * B := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left hB hz) hB hr (mul_nonneg hz hb)
  have hid := reciprocal_offset_remainder z v r hv hr
  have heq : z / (v + r) - (z / v + r * a) =
      z * r * r / (v * v * (v + r)) - r * (a + z / (v * v)) := by
    rw [← hid]
    have hc : z * r / (v * v) = r * (z / (v * v)) := by ring
    rw [hc]
    ring
  rw [heq]
  calc
    _ ≤ |z * r * r / (v * v * (v + r))| + |r * (a + z / (v * v))| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_of_nonneg (by positivity : 0 ≤ z * r * r / (v * v * (v + r))),
        abs_mul, abs_of_nonneg hr]
      exact add_le_add (div_le_div₀ (by positivity) hnum hd hden)
        (mul_le_mul hB ha (abs_nonneg _) hb)

/-- On a single dyadic quotient chart both bounds on the slope increment
come from the same physical denominator. -/
theorem reciprocal_phase_slope_window {Z V v w : ℚ}
    (hZ : 0 ≤ Z) (hV : 0 < V) (hv : V ≤ v) (hvw : v ≤ w) (hw : w ≤ 2 * V) :
    (Z / (8 * V ^ 3)) * (w - v) ≤ Z / (v * v) - Z / (w * w) ∧
      Z / (v * v) - Z / (w * w) ≤ (4 * Z / V ^ 3) * (w - v) := by
  have hv0 := hV.trans_le hv
  have hw0 := hv0.trans_le hvw
  have hD0 : 0 < v * v * w * w := by positivity
  have hv2 : v ≤ 2 * V := hvw.trans hw
  have hwV : V ≤ w := hv.trans hvw
  have hDenMin : V ^ 4 ≤ v * v * w * w := by
    have h₁ := mul_le_mul hv hv hV.le hv0.le
    have h₂ := mul_le_mul hwV hwV hV.le hw0.le
    calc
      _ = (V * V) * (V * V) := by ring
      _ ≤ (v * v) * (w * w) := mul_le_mul h₁ h₂ (by positivity) (by positivity)
      _ = _ := by ring
  have hDenMax : v * v * w * w ≤ 16 * V ^ 4 := by
    have h₁ := mul_le_mul hv2 hv2 hv0.le (by positivity : 0 ≤ 2 * V)
    have h₂ := mul_le_mul hw hw hw0.le (by positivity : 0 ≤ 2 * V)
    calc
      _ = (v * v) * (w * w) := by ring
      _ ≤ (2 * V * (2 * V)) * (2 * V * (2 * V)) :=
        mul_le_mul h₁ h₂ (by positivity) (by positivity)
      _ = _ := by ring
  have hLow : Z / (8 * V ^ 3) ≤ Z * (w + v) / (v * v * w * w) := by
    have ha : Z * (2 * V) ≤ Z * (w + v) :=
      mul_le_mul_of_nonneg_left (by linarith) hZ
    calc
      _ = Z * (2 * V) / (16 * V ^ 4) := by field_simp; ring
      _ ≤ _ := div_le_div₀ (by positivity) ha hD0 hDenMax
  have hHigh : Z * (w + v) / (v * v * w * w) ≤ 4 * Z / V ^ 3 := by
    have ha : Z * (w + v) ≤ Z * (4 * V) :=
      mul_le_mul_of_nonneg_left (by linarith) hZ
    calc
      _ ≤ Z * (4 * V) / (V ^ 4) := div_le_div₀ (by positivity) ha (by positivity) hDenMin
      _ = _ := by field_simp
  rw [reciprocal_slope_drop Z v w hv0 hw0,
    show Z * (w - v) * (w + v) / (v * v * w * w) =
      (Z * (w + v) / (v * v * w * w)) * (w - v) by ring]
  exact ⟨mul_le_mul_of_nonneg_right hLow (sub_nonneg.mpr hvw),
    mul_le_mul_of_nonneg_right hHigh (sub_nonneg.mpr hvw)⟩

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
