module

public import JointPhasePortfolio

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.FlickerWaveform.PrefixCoset_Definition
open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open ExactFlickerTheorem.PrimePulseGenerator.PrimeWavePulseGeneratorSource (prefixSurvivors)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves

private theorem portfolio_source_no_repeat {V a s i j : ℕ} (hs : Nat.Prime s)
    (hnV : ¬ s ∣ V) (hij : i < j) (hgap : j - i < s)
    (hi : s ∣ a + i * V) : ¬ s ∣ a + j * V := by
  have htiles : prefixSurvivors V ⊆ Finset.range V := fun _ hm => (Finset.mem_filter.mp hm).1
  have hcop : Nat.Coprime V s := (hs.coprime_iff_not_dvd.mpr hnV).symm
  have hstep : 1 ≤ j - i := Nat.sub_pos_of_lt hij
  have hhit : s ∣ i * V + a := by simpa only [add_comm] using hi
  have h := (circular_bit_rotation_and_non_repeating_flicker
    (prefixSurvivors V) htiles hcop hs.two_le hstep hgap hhit).2.1
  simpa only [Nat.add_sub_of_le hij.le, add_comm] using h

/-- At most two copies of any predecessor lane are removed by the
promoted prime across a translated segment of at most two macro waves. -/
theorem promoted_portfolio_two_copy_erasures {V a p m : ℕ} (hp : Nat.Prime p)
    (hcop : Nat.Coprime V p) (hm : m ≤ 2 * p) :
    m - 2 ≤ ((Finset.range m).filter (fun i => ¬ p ∣ a + i * V)).card := by
  let B := (Finset.range m).filter (fun i => p ∣ a + i * V)
  have hpV := hp.coprime_iff_not_dvd.mp hcop.symm
  have hinj : Set.InjOn (fun i : ℕ => i / p) (↑B : Set ℕ) := by
    have noRepeat {i k : ℕ} (hi : i ∈ B) (hk : k ∈ B) (hik : i < k) (hdiv : i / p = k / p) : False := by
      have hg : k - i < p := by
        have hdi := Nat.div_add_mod i p
        have hdk := Nat.div_add_mod k p
        rw [hdiv] at hdi
        have hki := Nat.sub_add_cancel hik.le
        linarith [Nat.zero_le (i % p), Nat.mod_lt k hp.pos]
      exact portfolio_source_no_repeat hp hpV hik hg (Finset.mem_filter.mp hi).2
        (Finset.mem_filter.mp hk).2
    intro i hi k hk he
    rcases lt_trichotomy i k with h | rfl | h
    · exact (noRepeat (Finset.mem_coe.mp hi) (Finset.mem_coe.mp hk) h he).elim
    · rfl
    · exact (noRepeat (Finset.mem_coe.mp hk) (Finset.mem_coe.mp hi) h he.symm).elim
  have hsub : B.image (fun i => i / p) ⊆ Finset.range 2 := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr
      ((Finset.mem_range.mp (Finset.mem_filter.mp hi).1).trans_le hm))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range m)
    (p := fun i => p ∣ a + i * V)
  change B.card + _ = _ at hsum
  rw [Finset.card_range] at hsum
  exact Nat.sub_le_iff_le_add.mpr (by linarith)

/-- Every window of `min(q,2p)` predecessor copies in a dead promoted
pair needs a common bank large enough for all its distinct shadows.
The conclusion holds on every predecessor unit lane and every such
window, which together cover the two full promoted waves. -/
theorem promoted_joint_expiry_all_lanes (n j s r : ℕ) (hj : 1 ≤ j)
    (hr : r ∈ (generatedStage n).rawUnitCoset)
    (hs : s + min (genPrimeAt (n + 2)) (2 * genPrimeAt (n + 1)) ≤ 2 * genPrimeAt (n + 1))
    (hdead : let W := (generatedStage (n + 1)).primorial
      (waveIsDead W 0 j ∧ waveIsDead W 0 (j + 1)) ∧
      (waveIsDead W 2 j ∧ waveIsDead W 2 (j + 1))) :
    let V := (generatedStage n).primorial
    let W := (generatedStage (n + 1)).primorial
    let p := genPrimeAt (n + 1)
    let q := genPrimeAt (n + 2)
    let a := V * (p * j + s) + r
    let m := min q (2 * p)
    let C := (Finset.range m).filter (fun i => ¬ p ∣ a + i * V)
    let U := (j + 2) * W + 1
    let bank := (Finset.Icc q U).filter (fun u => u.Prime ∧ u * u ≤ U)
    m - 2 + ∑ i ∈ C, ((nativeProperShadowSources (a + i * V)).card - 1) ≤ bank.card := by
  intro V W p q a m C U bank
  have hV : V = genPrimorial n := (generatedStage_invariant n).2.2.1
  have hW : W = genPrimorial (n + 1) := (generatedStage_invariant (n + 1)).2.2.1
  have hrel : W = p * V := by
    rw [hW, hV, genPrimorial_succ]
  have hV2 : 2 ≤ V := by rw [hV]; exact genPrimorial_two_le n
  have hp : p.Prime := genPrimeAt_prime (n + 1)
  have hq : p < q := genPrimeAt_step_lt (n + 1)
  have hpV : ¬ p ∣ V := by
    intro h
    exact (not_le_of_gt (genPrimeAt_step_lt n))
      (((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 p hp).mp (hV ▸ h))
  have hrV : r < V := by
    rw [(generatedStage_invariant n).2.2.2.1] at hr
    rw [hV]
    exact Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  let x (i : ℕ) := a + i * V
  let S (i : ℕ) := nativeProperShadowSources (x i)
  have haddr (i : ℕ) : x i = V * (p * j + s + i) + r := by
    dsimp [x, a]
    ring
  have hlo (i : ℕ) : j * W ≤ x i := by
    rw [haddr, hrel]
    nlinarith
  have hW2 : 2 ≤ W := by rw [hW]; exact genPrimorial_two_le (n + 1)
  have hx2 (i : ℕ) : 2 ≤ x i := hW2.trans ((Nat.le_mul_of_pos_left W hj).trans (hlo i))
  have hhi {i : ℕ} (hi : i ∈ C) : x i < (j + 2) * W := by
    have hi' : i < m := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have ht : p * j + s + i + 1 ≤ (j + 2) * p := by
      change s + m ≤ 2 * p at hs
      nlinarith
    rw [haddr, hrel]
    nlinarith [Nat.mul_le_mul_left V ht]
  have hlabel {i u : ℕ} (hi : i ∈ C) (hu : u ∈ S i) :
      Nat.Prime u ∧ u ∣ x i ∧ q ≤ u ∧ u * u ≤ x i := by
    obtain ⟨hmem, hsq⟩ := Finset.mem_filter.mp hu
    obtain ⟨huP, huD⟩ := (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff
      (by linarith [hx2 i] : 1 ≤ x i)).mp hmem
    have hpU : p ≤ u := by
      have hmin := native_stage_unit_composite_owner_ge_next n (p * j + s + i) r hr
        (by rw [← haddr]; exact hx2 i)
      rw [← haddr] at hmin
      exact hmin.trans (Nat.minFac_le_of_dvd huP.two_le huD)
    have hpu : p < u := lt_of_le_of_ne hpU fun heq => (Finset.mem_filter.mp hi).2 (heq ▸ huD)
    refine ⟨huP, huD, ?_, hsq⟩
    by_contra! hlt
    exact ((genPrimeAt_and_genPrimorial_spec (n + 1)).2.2.2.2.2 u hpu hlt) huP
  have hdisj : ∀ i ∈ C, ∀ k ∈ C, i ≠ k → Disjoint (S i) (S k) := by
    have noRepeat {i k : ℕ} (hi : i ∈ C) (hk : k ∈ C) (hik : i < k) : Disjoint (S i) (S k) := by
      apply Finset.disjoint_left.mpr
      intro u hui huk
      obtain ⟨huP, huD, huq, _⟩ := hlabel hi hui
      have huV : ¬ u ∣ V := by
        intro hd
        have hcur := (genPrimeAt_and_genPrimorial_spec n).2.2.2.1 u huP |>.mp (hV ▸ hd)
        have hlt := ((genPrimeAt_step_lt n).trans hq).trans_le huq
        exact (not_le_of_gt hlt) hcur
      have hk' := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hgap : k - i < u := (Nat.sub_le k i).trans_lt
        (hk'.trans_le ((min_le_left q (2 * p)).trans huq))
      exact portfolio_source_no_repeat huP huV hik hgap huD (hlabel hk huk).2.1
    intro i hi k hk hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact noRepeat hi hk hlt
    · exact (noRepeat hk hi hlt).symm
  have hsub : C.biUnion S ⊆ bank := by
    intro u hu
    obtain ⟨i, hi, hus⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨huP, _, hqu, hsq⟩ := hlabel hi hus
    have hupper : u * u ≤ U := hsq.trans (by dsimp [U]; linarith [hhi hi])
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqu,
      (Nat.le_mul_of_pos_right u huP.pos).trans hupper⟩, huP, hupper⟩
  have hstrip := (joint_pairs_dead_iff_extended_strip (by linarith : 1 ≤ W)).mp hdead
  have hcount (i : ℕ) (hi : i ∈ C) : 1 ≤ (S i).card := by
    have hnp := hstrip (x i) (Finset.mem_Ico.mpr ⟨hlo i, by linarith [hhi hi]⟩)
    have hmem : (x i).minFac ∈ S i := by
      apply Finset.mem_filter.mpr
      refine ⟨(Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff
        (by linarith [hx2 i] : 1 ≤ x i)).mpr
        ⟨Nat.minFac_prime (by linarith [hx2 i]), Nat.minFac_dvd _⟩, ?_⟩
      simpa only [pow_two] using Nat.minFac_sq_le_self (by linarith [hx2 i] : 0 < x i) hnp
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  have hC : m - 2 ≤ C.card := promoted_portfolio_two_copy_erasures hp
    ((hp.coprime_iff_not_dvd.mpr hpV).symm) (min_le_right q (2 * p))
  calc
    _ ≤ C.card + ∑ i ∈ C, ((S i).card - 1) := Nat.add_le_add_right hC _
    _ = ∑ i ∈ C, (S i).card := by
      rw [show C.card = ∑ _i ∈ C, (1 : ℕ) by simp, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => Nat.add_sub_of_le (hcount i hi)
    _ = (C.biUnion S).card := (Finset.card_biUnion hdisj).symm
    _ ≤ bank.card := Finset.card_le_card hsub

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
