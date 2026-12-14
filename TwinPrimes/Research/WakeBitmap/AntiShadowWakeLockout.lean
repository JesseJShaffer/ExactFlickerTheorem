module

public import TwinPrimes.Research.WakeBitmap.TwinStaticBitmapRails
public import TwinPrimes.TwinWaveFunctions
public import TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge
public import TwinPrimes.Research.TwinBBGKYLinearLimitMod35AndWOrthRepulsionBridge
public import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.TwinWakeAndBitmapRuns

@[expose] public section

open TwinPrimes.TwinWaveFunctions
open TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge
open TwinPrimes.Research.TwinBBGKYLinearLimitMod35AndWOrthRepulsionBridge
open LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
open Finset

variable {q d k u v : ℕ}

theorem same_arm_clock (hp : Nat.Prime q) (h5 : 5 ≤ q) {x : ℕ} (hx : q ∣ x) :
    q ∣ x + 6*d ↔ q ∣ d := by
  have hc : q.Coprime 6 := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    rcases hp.dvd_mul.mp (show q ∣ 2*3 from h) with h2 | h3
    · linarith [Nat.le_of_dvd (by norm_num : 0 < 2) h2]
    · linarith [Nat.le_of_dvd (by norm_num : 0 < 3) h3]
  rw [Nat.dvd_add_right hx]
  exact ⟨hc.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩

/-- A source releases either arm on which it struck and returns at its own period. -/
theorem anti_shadow_wake (S : Finset ℕ) (hs : ∀ q ∈ S, Nat.Prime q ∧ 5 ≤ q)
    (hk : 1 ≤ k) (hd : 0 < d) (hmin : ∀ q ∈ S, d < q) :
    ∀ q ∈ S, (q ∣ TwinMinus k → ¬ q ∣ TwinMinus (k+d)) ∧
      (q ∣ TwinPlus k → ¬ q ∣ TwinPlus (k+d)) := by
  intro q hq
  obtain ⟨hp, h5⟩ := hs q hq
  have hn := Nat.not_dvd_of_pos_of_lt hd (hmin q hq)
  have hl : TwinMinus (k+d) = TwinMinus k + 6*d := by
    unfold TwinMinus
    rw [Nat.mul_add, Nat.add_comm (6*k), Nat.add_sub_assoc (by linarith : 1 ≤ 6*k), Nat.add_comm]
  have hu : TwinPlus (k+d) = TwinPlus k + 6*d := by unfold TwinPlus; ring
  rw [hl, hu]
  exact ⟨fun h h' => hn ((same_arm_clock hp h5 h).mp h'),
    fun h h' => hn ((same_arm_clock hp h5 h).mp h')⟩

/-- At a strike the arm is unique. After one step both rails are released
    (one_step_lockout below), and at step q the same arm is struck again. -/
theorem owner_returns (hp : Nat.Prime q) (h5 : 5 ≤ q) (hk : 1 ≤ k) :
    ¬(q ∣ TwinMinus k ∧ q ∣ TwinPlus k) ∧
    (q ∣ TwinMinus k → q ∣ TwinMinus (k+q)) ∧ (q ∣ TwinPlus k → q ∣ TwinPlus (k+q)) := by
  have hl : TwinMinus (k+q) = TwinMinus k + 6*q := by
    unfold TwinMinus
    rw [Nat.mul_add, Nat.add_comm (6*k), Nat.add_sub_assoc (by linarith : 1 ≤ 6*k),
      Nat.add_comm]
  have hu : TwinPlus (k+q) = TwinPlus k + 6*q := by unfold TwinPlus; ring
  rw [hl,hu]
  refine ⟨fun h => ?_, fun h => (same_arm_clock hp h5 h).mpr (dvd_refl _),
    fun h => (same_arm_clock hp h5 h).mpr (dvd_refl _)⟩
  exact hp.not_dvd_one ((twin_arms_coprime k).gcd_eq_one ▸ Nat.dvd_gcd h.1 h.2)

theorem restoring_drag (S : Finset ℕ) (hs : ∀ q ∈ S, Nat.Prime q ∧ 5 ≤ q)
    (hne : S.Nonempty) : 1 < ∏ q ∈ S, (q : ℚ) / (q - 1 : ℚ) := by
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert q s hn ih =>
    have h : (5 : ℚ) ≤ q := by exact_mod_cast (hs q (mem_insert_self _ _)).2
    have hq : 1 < (q : ℚ) / (q - 1 : ℚ) := (one_lt_div (by linarith)).mpr (by linarith)
    rw [prod_insert hn]
    rcases s.eq_empty_or_nonempty with h0 | h0
    · simpa [h0] using hq
    have hg := ih (fun p h => hs p (mem_insert_of_mem h)) h0
    exact lt_trans hq (lt_mul_of_one_lt_right (by linarith) hg)

/-- Lift the active strike with its quotient digit in the next wave. -/
theorem strike_clock_lift (hp : Nat.Prime q) (h5 : 5 ≤ q) (hk : 1 ≤ k)
    {A : ℕ} (ha : 0 < A) :
    let j := k%q + q*((k/q)%A)
    A*q*((k/q)/A) + j = k ∧ j < A*q ∧
    (WaveObstructsSlot q k ↔ j%q ∈ twinStrikeSet q) := by
  obtain ⟨he,hb⟩ := lifted_quotient_remainder_identity k q A hp.pos ha
  refine ⟨he,hb,?_⟩
  simp only [Nat.add_mul_mod_self_left, Nat.mod_mod, twinStrikeSet,
    mem_insert, mem_singleton]
  exact (twin_arc_spans_exact_laws hp h5).2.2.2.2.2.2.2.2 k hk

theorem short_shift_release (hp : Nat.Prime q) (h5 : 5 ≤ q)
    (hd : 0 < d) (ha : d < twinArcA q) {i : ℕ} (hi : i ∈ twinStrikeSet q) :
    (i+d)%q ∉ twinStrikeSet q := by
  obtain ⟨hl,hu,_,_,_,hqa,hsep,_⟩ := twin_strike_residues_distinct_and_nonadj hp h5
  have hn : ∀ j, j < q → (j+d)%q ≠ j := by
    intro j hj he
    have hm : j+d ≡ j+0 [MOD q] := by
      change (j+d)%q = (j+0)%q
      rw [Nat.add_zero, Nat.mod_eq_of_lt hj, he]
    exact hd.ne' ((Nat.ModEq.add_left_cancel' j hm).eq_of_lt_of_lt (ha.trans hqa) hp.pos)
  simp only [twinStrikeSet, mem_insert, mem_singleton] at hi ⊢
  rcases hi with rfl | rfl
  · exact not_or.mpr ⟨hn _ hl, (hsep d hd ha).1⟩
  · exact not_or.mpr ⟨(hsep d hd ha).2, hn _ hu⟩

theorem one_step_lockout (hp : Nat.Prime q) (h5 : 5 ≤ q) (hk : 1 ≤ k)
    (h : WaveObstructsSlot q k) : ¬ WaveObstructsSlot q (k+1) := by
  have hs := (twin_arc_spans_exact_laws hp h5).2.2.2.2.2.2.2.2
  have ha := (twin_strike_residues_distinct_and_nonadj hp h5).2.2.2.2.1
  have hi : k%q ∈ twinStrikeSet q := by simpa [twinStrikeSet] using (hs k hk).mp h
  have hn := short_shift_release hp h5 (by norm_num : 0 < 1) ha hi
  rw [Nat.mod_add_mod] at hn
  simpa [hs (k+1) (by linarith), twinStrikeSet] using hn

theorem short_merge_cards (hp : Nat.Prime q) (h5 : 5 ≤ q) (hd : 0 < d)
    (ha : d < twinArcA q) :
    (leftMergeStrikeSet q d).card = 2 ∧ (rightMergeStrikeSet q d).card = 2 := by
  obtain ⟨hl,hu,hh,_,_,haq,_⟩ := twin_strike_residues_distinct_and_nonadj hp h5
  have hb : ∀ i ∈ twinStrikeSet q, i < q := by
    simp only [twinStrikeSet, mem_insert, mem_singleton]
    rintro i (rfl | rfl) <;> assumption
  have hc : (twinStrikeSet q).card = 2 := card_pair hh.ne
  let f := fun i => (i+d)%q
  have hf : ∀ s : Finset ℕ, (∀ i ∈ s, i < q) → (s.image f).card = s.card := by
    intro s hs
    apply card_image_of_injOn
    intro i hi j hj he
    exact (Nat.ModEq.add_right_cancel' (n := q) (a := i) (b := j) d he).eq_of_lt_of_lt
      (hs i hi) (hs j hj)
  have hdis : Disjoint ((twinStrikeSet q).image f) (twinStrikeSet q) := by
    apply disjoint_left.mpr
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact short_shift_release hp h5 hd ha hj
  constructor
  · rw [leftMergeStrikeSet, sdiff_eq_self_of_disjoint hdis, hf _ hb, hc]
  have him : (rightMergeStrikeSet q d).image f = twinStrikeSet q := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp hj).2.2
    intro hi
    let j := (i+(q-d))%q
    have he : f j = i := by
      dsimp [f,j]
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel (ha.trans haq).le,
        Nat.add_mod_right, Nat.mod_eq_of_lt (hb i hi)]
    have hn : j ∉ twinStrikeSet q := fun hj =>
      short_shift_release hp h5 hd ha hj (he.symm ▸ hi : f j ∈ twinStrikeSet q)
    exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos), hn,
      show f j ∈ twinStrikeSet q by rw [he]; exact hi⟩, he⟩
  rw [← hf (rightMergeStrikeSet q d) (fun _ h => mem_range.mp (mem_filter.mp h).1), him, hc]

def shortCov (q u v : ℕ) : ℚ :=
  let L := leftMergeStrikeSet q u
  let R := rightMergeStrikeSet q v
  (L ∩ R).card / (q-2 : ℚ) - L.card/(q-2 : ℚ) * (R.card/(q-2 : ℚ))

def threeSlotRatio (q u v : ℕ) : ℚ :=
  let L := leftMergeStrikeSet q u
  let R := rightMergeStrikeSet q v
  ((q:ℚ)-2-(L ∪ R).card)*(q-2 : ℚ) / (((q:ℚ)-2-L.card)*((q:ℚ)-2-R.card))

theorem short_pair_laws (hp : Nat.Prime q) (h5 : 5 ≤ q) (hl : 0 < u) (hr : 0 < v)
    (h : u+v < twinArcA q) :
    shortCov q u v = -(4:ℚ)/(q-2 : ℚ)^2 ∧ shortCov q u v < 0 ∧
    threeSlotRatio q u v = 1-4/(q-4 : ℚ)^2 ∧ threeSlotRatio q u v < 1 := by
  obtain ⟨hd,he⟩ := pointwise_163_mutual_exclusion_disjoint hp h5 hl hr h
  have hL := (short_merge_cards hp h5 hl (by linarith)).1
  have hR := (short_merge_cards hp h5 hr (by linarith)).2
  have hq : (5:ℚ) ≤ q := by exact_mod_cast h5
  have h2 : (0:ℚ) < q-2 := by linarith
  have h4 : (0:ℚ) < q-4 := by linarith
  have hcov : shortCov q u v = -(4:ℚ)/(q-2 : ℚ)^2 := by
    unfold shortCov
    simp only [he, card_empty, hL, hR, Nat.cast_ofNat, Nat.cast_zero, zero_div]
    field_simp
    ring
  have hrat : threeSlotRatio q u v = 1-4/(q-4 : ℚ)^2 := by
    unfold threeSlotRatio
    simp only [card_union_of_disjoint hd, hL, hR, Nat.cast_add, Nat.cast_ofNat]
    rw [show (q:ℚ)-2-2 = q-4 by ring]
    field_simp
    ring
  rw [hcov, hrat]
  exact ⟨rfl, div_neg_of_neg_of_pos (by norm_num) (by positivity), rfl,
    sub_lt_self _ (by positivity)⟩

theorem twin_span_bounds (hp : Nat.Prime q) (h5 : 5 ≤ q) :
    (3*twinArcA q = q+1 ∨ 3*twinArcA q + 1 = q) ∧
    q < 4*twinArcA q ∧ 2*q < 4*twinArcB q ∧
    (17 ≤ q → q+4 ≤ 4*twinArcA q ∧ 2*q+4 ≤ 4*twinArcB q) := by
  obtain ⟨_,he,_,hlt,_,h3,_⟩ := twin_arc_spans_exact_laws hp h5
  have ht : 3*twinArcA q = q+1 ∨ 3*twinArcA q + 1 = q := by
    unfold twinArcA
    have hd := Nat.mod_add_div q 3
    rcases h3 with h | h
    · right
      have heq : q-1 = 3*(q/3) := by linarith [h.1, Nat.sub_add_cancel (by linarith : 1 ≤ q)]
      simp only [h.1, ↓reduceIte, heq, Nat.mul_div_cancel_left _ (by norm_num : 0 < 3)]
      linarith [h.1]
    · left
      have hn : q % 3 ≠ 1 := by linarith [h.1]
      simp only [hn, ↓reduceIte]
      rw [show q+1 = 3*(q/3+1) by linarith [h.1],
        Nat.mul_div_cancel_left _ (by norm_num)]
  refine ⟨ht, ?_, ?_, ?_⟩
  · rcases ht with h | h <;> linarith
  · linarith
  intro h17
  rcases ht with h | h <;> constructor <;> linarith

end

end ExactFlickerTheorem.Research.TwinWakeAndBitmapRuns
