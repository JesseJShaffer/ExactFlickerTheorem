module

public import Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge
public import LimitsAndBounds.CompositeKnowledgeRules

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

open LegendreHeadAlignedPulseAndPhaseFreeWideBridge (headClearPred shellIoc cofactorClearSet)
open Topologies.Domains.ExactExponentDomains_PrimeEx
  (bigOmega primeDivisorSupport mem_primeDivisorSupport_iff eDepthExec eDepthExec_spec)
open LimitsAndBounds.CompositeKnowledgeRules (prod_primePower_eq_self)

@[expose] public section

/-!
# `27-M2a` — Fourth-Root Geode Faces, Rank-Two Species Closure & Unconditional Square Uniqueness
Pure discrete `ℕ` bridge (`LAW-4` / `LAW-5`, `Kurama Tails 2 & 4`), promoting
`research/LegendreLMT/PhaseThreeGeodeFaces.lean` + `PhaseThreeRankTwoSpecies.lean` and closing
Astra's pause handoff:
- Next-prime fourth-root head screen (`fourth_root_next_prime_clear`, `fourth_root_head_depth`) and
  native square-onset proper-source rank classification (`actualProperSources`, ranks `0`–`3`);
- Full rank-two biconditional (`actual_rank_two_iff_repeated_triprime`), exact `Q_rank2 = Q_sq`
  rewrite (`qrank2_eq_qsq`), and the pure-`ℕ` species face identity `3*K + 3*M_1 = 3*M_0 + 2*M_2 + Q_sq`
  on arbitrary carriers and per-quotient shell slices `B_j = (N^2 + 2*N) / j`;
- Clipped shell square-source count (`shell_square_source_count`) and unconditional pure-`ℕ`
  fixed-cofactor square uniqueness for all `t ≥ 1` (`shell_fixed_cofactor_square_unique`).
-/

/-- Actual proper square-onset prime sources read from the native prime-divisor support. -/
def actualProperSources (x : ℕ) : Finset ℕ := (primeDivisorSupport x).filter (fun p => p * p ≤ x)

/-- Repeated triprime species: `x = p ^ 2 * r` with distinct primes `p ≠ r`. -/
def repeatedTriprimePred (x : ℕ) : Prop := ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ x = p * p * r

/-- Constructive bounded-search decidability of `repeatedTriprimePred`. -/
instance decRepeatedTriprimePred (x : ℕ) : Decidable (repeatedTriprimePred x) :=
  decidable_of_iff
    (0 < ((Finset.Icc 2 x).filter (fun p => p.Prime ∧
      0 < ((Finset.Icc 2 x).filter (fun r => r.Prime ∧ p ≠ r ∧ x = p * p * r)).card)).card)
    (by
      simp only [Finset.card_pos, Finset.Nonempty, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨p, _, pp, r, _, pr, hne, hxeq⟩; exact ⟨p, r, pp, pr, hne, hxeq⟩
      · rintro ⟨p, r, pp, pr, hne, hxeq⟩
        exact ⟨p, ⟨pp.two_le, by rw [hxeq, mul_assoc]; exact Nat.le_mul_of_pos_right p (Nat.mul_pos pp.pos pr.pos)⟩,
          pp, r, ⟨pr.two_le, hxeq ▸ Nat.le_mul_of_pos_left r (Nat.mul_pos pp.pos pp.pos)⟩, pr, hne, hxeq⟩)

/-- Proper-source rank flags and pair moment for the fourth-root face identity. -/
def facePrimeFlag (h : ℕ) : ℕ := if h = 0 then 1 else 0
def faceSquareFlag (h : ℕ) : ℕ := if h = 2 then 1 else 0
def facePairMoment (h : ℕ) : ℕ := h * (h - 1) / 2

/-- A prime-free gap between the cleared head `z` and `u` upgrades the screen to `u - 1`. -/
theorem fourth_root_next_prime_clear {x z u : ℕ}
    (clear : headClearPred z x) (zu : z < u)
    (next : ∀ p : ℕ, p.Prime → z < p → p < u → False) :
    headClearPred (u - 1) x := by
  intro p prime bound hit
  by_cases small : p ≤ z
  · exact clear p prime small hit
  · have step : u - 1 + 1 = u := Nat.sub_add_cancel (lt_of_le_of_lt (Nat.zero_le z) zu)
    exact next p prime (lt_of_not_ge small) (by linarith)

/-- Every head-cleared row below the fourth-power frontier `u ^ 4` has `bigOmega x < 4`. -/
theorem fourth_root_head_depth {x B z u : ℕ} (hx : 1 ≤ x) (hB : x ≤ B)
    (zu : z < u) (next : ∀ p : ℕ, p.Prime → z < p → p < u → False)
    (clear : headClearPred z x) (window : B < u ^ 4) : bigOmega x < 4 := by
  have nextClear := fourth_root_next_prime_clear clear zu next
  have upos : 0 < u := lt_of_le_of_lt (Nat.zero_le z) zu
  have lower : u ^ bigOmega x ≤ x := by
    calc u ^ bigOmega x = ∏ q ∈ primeDivisorSupport x, u ^ eDepthExec x q :=
          (Finset.prod_pow_eq_pow_sum _ _ _).symm
      _ ≤ ∏ q ∈ primeDivisorSupport x, q ^ eDepthExec x q := by
          refine Finset.prod_le_prod fun q hq => ?_
          obtain ⟨pr, dvd⟩ := (mem_primeDivisorSupport_iff hx).mp hq
          have hqu : u ≤ q := by by_contra! hlt; exact nextClear q pr (Nat.le_sub_one_of_lt hlt) dvd
          exact Nat.pow_le_pow_left hqu _
      _ = x := prod_primePower_eq_self hx
  exact lt_of_not_ge (fun h =>
    not_lt_of_ge ((Nat.pow_le_pow_right upos h).trans (lower.trans hB)) window)

private theorem first_strike_of_composite {q : ℕ} (hq : 2 ≤ q) (hcomp : ¬ q.Prime) :
    ∃ a : ℕ, a.Prime ∧ a ≤ q.sqrt ∧ a ∣ q :=
  ⟨q.minFac, Nat.minFac_prime (by linarith),
    Nat.le_sqrt.mpr (by simpa only [pow_two] using Nat.minFac_sq_le_self (by linarith) hcomp),
    Nat.minFac_dvd q⟩

private theorem quartic_triprime_proper {u a b c : ℕ}
    (ha : u ≤ a) (hb : u ≤ b) (hc : u ≤ c) (short : a * b * c < u ^ 4) :
    a * a ≤ a * b * c ∧ b * b ≤ a * b * c ∧ c * c ≤ a * b * c := by
  have sAB := Nat.mul_le_mul ha hb; have sAC := Nat.mul_le_mul ha hc; have sBC := Nat.mul_le_mul hb hc
  have aa : a ≤ b * c := by by_contra! h; nlinarith [Nat.mul_le_mul sAB (Nat.le_of_lt (lt_of_le_of_lt sBC h))]
  have bb : b ≤ a * c := by by_contra! h; nlinarith [Nat.mul_le_mul sAB (Nat.le_of_lt (lt_of_le_of_lt sAC h))]
  have cc : c ≤ a * b := by by_contra! h; nlinarith [Nat.mul_le_mul sAB (Nat.le_of_lt (lt_of_le_of_lt sAB h))]
  exact ⟨by nlinarith [Nat.mul_le_mul_left a aa],
    by nlinarith [Nat.mul_le_mul_left b bb], by nlinarith [Nat.mul_le_mul_left c cc]⟩

/-- Membership characterization of `actualProperSources`. -/
theorem mem_actualProperSources_iff {x p : ℕ} (hx : 1 ≤ x) :
    p ∈ actualProperSources x ↔ p.Prime ∧ p * p ≤ x ∧ p ∣ x := by
  rw [actualProperSources, Finset.mem_filter, mem_primeDivisorSupport_iff hx]; tauto

/-- A number `x ≥ 2` has zero proper square-onset prime sources iff `x` is prime. -/
theorem actualProperSources_empty_iff_prime {x : ℕ} (hx : 2 ≤ x) :
    actualProperSources x = ∅ ↔ x.Prime := by
  have h1 : 1 ≤ x := by linarith
  constructor
  · intro empty; by_contra composite
    obtain ⟨p, pr, root, hit⟩ := first_strike_of_composite hx composite
    have proper : p ∈ actualProperSources x :=
      (mem_actualProperSources_iff h1).mpr ⟨pr, Nat.le_sqrt.mp root, hit⟩
    rw [empty] at proper; simp at proper
  · intro prime; ext p; simp only [Finset.notMem_empty, iff_false]; intro hit
    obtain ⟨pp, proper, dvd⟩ := (mem_actualProperSources_iff h1).mp hit
    have eq : p = x := (Nat.prime_dvd_prime_iff_eq pp prime).mp dvd
    subst p; nlinarith [prime.two_le]

private theorem actualProperSources_card_le_bigOmega {x : ℕ} (hx : 1 ≤ x) :
    (actualProperSources x).card ≤ bigOmega x := by
  apply (Finset.card_filter_le _ _).trans
  calc (primeDivisorSupport x).card = ∑ _ ∈ primeDivisorSupport x, (1 : ℕ) := by simp
    _ ≤ bigOmega x := by
        unfold bigOmega; apply Finset.sum_le_sum; intro p hp
        obtain ⟨pr, dvd⟩ := (mem_primeDivisorSupport_iff hx).mp hp
        refine Nat.pos_of_ne_zero (fun zero => (eDepthExec_spec hx pr.two_le).2 ?_)
        simpa only [zero, zero_add, pow_one] using dvd

/-- Every fourth-root head-cleared row has proper-source rank at most `3`. -/
theorem fourth_root_actual_rank_le_three {x B z u : ℕ}
    (hx : 2 ≤ x) (hB : x ≤ B) (zu : z < u)
    (next : ∀ p : ℕ, p.Prime → z < p → p < u → False)
    (clear : headClearPred z x) (window : B < u ^ 4) :
    (actualProperSources x).card ≤ 3 :=
  (actualProperSources_card_le_bigOmega (by linarith)).trans
    (Nat.le_of_lt_succ (fourth_root_head_depth (by linarith) hB zu next clear window))

/-- Every three-prime product below `u ^ 4` with factors `≥ u` has all factors as proper sources. -/
theorem actualProperSources_three_factors {u a b c : ℕ}
    (_hu : 0 < u) (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (ha : u ≤ a) (hb : u ≤ b) (hc : u ≤ c) (short : a * b * c < u ^ 4) :
    actualProperSources (a * b * c) = {a, b, c} := by
  have proper := quartic_triprime_proper ha hb hc short
  have hx : 1 ≤ a * b * c := by nlinarith [pa.two_le, pb.two_le, pc.two_le]
  ext p; constructor
  · intro hit; obtain ⟨pp, _, dvd⟩ := (mem_actualProperSources_iff hx).mp hit
    rcases (Nat.Prime.dvd_mul pp).mp dvd with left | right
    · rcases (Nat.Prime.dvd_mul pp).mp left with l | r
      · simp [(Nat.prime_dvd_prime_iff_eq pp pa).mp l]
      · simp [(Nat.prime_dvd_prime_iff_eq pp pb).mp r]
    · simp [(Nat.prime_dvd_prime_iff_eq pp pc).mp right]
  · intro hit; simp only [Finset.mem_insert, Finset.mem_singleton] at hit
    rcases hit with rfl | rfl | rfl
    · exact (mem_actualProperSources_iff hx).mpr ⟨pa, proper.1, ⟨b * c, by ring⟩⟩
    · exact (mem_actualProperSources_iff hx).mpr ⟨pb, proper.2.1, ⟨a * c, by ring⟩⟩
    · exact (mem_actualProperSources_iff hx).mpr ⟨pc, proper.2.2, ⟨a * b, by ring⟩⟩

/-- Semiprimes and prime squares `p * q` (`p ≤ q`) have the unique proper source `{p}`. -/
theorem actualProperSources_two_factors {p q : ℕ}
    (pp : p.Prime) (pq : q.Prime) (order : p ≤ q) :
    actualProperSources (p * q) = {p} := by
  have hx : 1 ≤ p * q := by nlinarith [pp.two_le, pq.two_le]
  ext r; constructor
  · intro hit; obtain ⟨pr, proper, dvd⟩ := (mem_actualProperSources_iff hx).mp hit
    rcases (Nat.Prime.dvd_mul pr).mp dvd with left | right
    · simp [(Nat.prime_dvd_prime_iff_eq pr pp).mp left]
    · have eq := (Nat.prime_dvd_prime_iff_eq pr pq).mp right; subst r
      have hle : q ≤ p := by nlinarith [Nat.mul_le_mul_right q order, pq.two_le]
      simp [Nat.le_antisymm order hle]
  · intro hit; rw [Finset.mem_singleton.mp hit]
    exact (mem_actualProperSources_iff hx).mpr ⟨pp, Nat.mul_le_mul_left p order, ⟨q, by ring⟩⟩

/-- Prime cubes `p ^ 3` have the unique proper source `{p}`. -/
theorem actualProperSources_prime_cube {p : ℕ} (pp : p.Prime) :
    actualProperSources (p * p * p) = {p} := by
  have hx : 1 ≤ p * p * p := by nlinarith [pp.two_le]
  ext r; constructor
  · intro hit; obtain ⟨pr, _, dvd⟩ := (mem_actualProperSources_iff hx).mp hit
    rcases (Nat.Prime.dvd_mul pr).mp dvd with left | right
    · rcases (Nat.Prime.dvd_mul pr).mp left with l | r
      · simp [(Nat.prime_dvd_prime_iff_eq pr pp).mp l]
      · simp [(Nat.prime_dvd_prime_iff_eq pr pp).mp r]
    · simp [(Nat.prime_dvd_prime_iff_eq pr pp).mp right]
  · intro hit; rw [Finset.mem_singleton.mp hit]
    exact (mem_actualProperSources_iff hx).mpr ⟨pp, by nlinarith [pp.two_le], ⟨p * p, by ring⟩⟩

/-- Distinct squarefree triprimes below `u ^ 4` have exact proper-source rank `3`. -/
theorem actualProperSources_squarefree_triprime_rank {u a b c : ℕ}
    (hu : 0 < u) (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : u ≤ a) (hb : u ≤ b) (hc : u ≤ c) (short : a * b * c < u ^ 4) :
    (actualProperSources (a * b * c)).card = 3 := by
  rw [actualProperSources_three_factors hu pa pb pc ha hb hc short]; simp [hab, hac, hbc]

/-- Rank-two converse: two proper square-onset prime sources below `u ^ 4` force a repeated
    triprime `x = p ^ 2 * r` with distinct primes `p, r ≥ u` (no `u.Prime` assumption needed). -/
theorem actual_rank_two_repeated_triprime {x B z u : ℕ}
    (hx : 2 ≤ x) (hB : x ≤ B) (zu : z < u)
    (next : ∀ p : ℕ, p.Prime → z < p → p < u → False)
    (clear : headClearPred z x) (window : B < u ^ 4)
    (rank : (actualProperSources x).card = 2) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ u ≤ p ∧ u ≤ r ∧ p ≠ r ∧ x = p * p * r := by
  have hu : 0 < u := lt_of_le_of_lt (Nat.zero_le z) zu
  have nextClear := fourth_root_next_prime_clear clear zu next
  obtain ⟨p, r, different, sourceEq⟩ := Finset.card_eq_two.mp rank
  have h1 : 1 ≤ x := by linarith
  obtain ⟨pp, ps, pd⟩ := (mem_actualProperSources_iff (p := p) h1).mp (by rw [sourceEq]; simp)
  obtain ⟨pr, rs, rd⟩ := (mem_actualProperSources_iff (p := r) h1).mp (by rw [sourceEq]; simp)
  have lower (s : ℕ) (sp : s.Prime) (sd : s ∣ x) : u ≤ s := by
    by_contra! below; exact nextClear s sp (Nat.le_sub_one_of_lt below) sd
  have pge := lower p pp pd; have rge := lower r pr rd
  obtain ⟨t, product⟩ := ((Nat.coprime_primes pp pr).mpr different).mul_dvd_of_dvd_of_dvd pd rd
  have tpos : 0 < t := Nat.pos_of_ne_zero (fun zt => by simp [zt] at product; linarith)
  have tne1 : t ≠ 1 := by
    intro one; have xpr : x = p * r := by simpa [one] using product
    rcases lt_or_gt_of_ne different with plt | rlt
    · nlinarith [Nat.mul_le_mul_right r (Nat.succ_le_of_lt plt), rs, pr.two_le]
    · nlinarith [Nat.mul_le_mul_right p (Nat.succ_le_of_lt rlt), ps, pp.two_le]
  have t2 : 2 ≤ t := Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.succ_le_of_lt tpos) (Ne.symm tne1))
  have tbound : t < u * u := by
    by_contra! tooLarge; nlinarith [Nat.mul_le_mul (Nat.mul_le_mul pge rge) tooLarge, product]
  have tdiv : t ∣ x := ⟨p * r, by simpa [mul_comm] using product⟩
  have tprime : t.Prime := by
    by_contra composite
    obtain ⟨s, sp, root, sd⟩ := first_strike_of_composite t2 composite
    have sge := lower s sp (dvd_trans sd tdiv)
    nlinarith [Nat.mul_le_mul sge sge, Nat.le_sqrt.mp root]
  have tge := lower t tprime tdiv
  have short : p * r * t < u ^ 4 := by rw [← product]; exact lt_of_le_of_lt hB window
  have tHit : t ∈ actualProperSources x := by
    rw [product, actualProperSources_three_factors hu pp pr tprime pge rge tge short]; simp
  rw [sourceEq] at tHit; simp only [Finset.mem_insert, Finset.mem_singleton] at tHit
  rcases tHit with rfl | rfl
  · exact ⟨t, r, pp, pr, pge, rge, different, by simpa [mul_assoc, mul_comm, mul_left_comm] using product⟩
  · exact ⟨t, p, pr, pp, rge, pge, Ne.symm different, by simpa [mul_assoc, mul_comm, mul_left_comm] using product⟩

/-- Full rank-two biconditional on a fourth-root head-cleared row: rank `2` iff repeated triprime
    `p ^ 2 * r` with distinct primes `p, r ≥ u > z` (closes Astra's pause handoff). -/
theorem actual_rank_two_iff_repeated_triprime {x B z u : ℕ}
    (hx : 2 ≤ x) (hB : x ≤ B) (zu : z < u)
    (next : ∀ p : ℕ, p.Prime → z < p → p < u → False)
    (clear : headClearPred z x) (window : B < u ^ 4) :
    (actualProperSources x).card = 2 ↔
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ u ≤ p ∧ u ≤ r ∧ p ≠ r ∧ x = p * p * r := by
  constructor
  · exact actual_rank_two_repeated_triprime hx hB zu next clear window
  · rintro ⟨p, r, pp, pr, hp, hr, hne, rfl⟩
    rw [actualProperSources_three_factors (lt_of_le_of_lt (Nat.zero_le z) zu)
      pp pp pr hp hp hr (lt_of_le_of_lt hB window)]
    simp [hne]

private theorem indicator_sum_eq_filter_card {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (C : Finset ℕ) (hiff : ∀ x ∈ C, P x ↔ Q x) :
    (∑ x ∈ C, if P x then (1 : ℕ) else 0) = (C.filter Q).card := by
  calc (∑ x ∈ C, if P x then (1 : ℕ) else 0) = ∑ x ∈ C, (if Q x then (1 : ℕ) else 0) := by
          apply Finset.sum_congr rfl; intro x hx
          by_cases h : Q x
          · rw [ite_eq_left ((hiff x hx).mpr h), ite_eq_left h]
          · rw [ite_eq_right (fun hp => h ((hiff x hx).mp hp)), ite_eq_right h]
    _ = (C.filter Q).card := by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]

/-- Exact finite-sum species rewrite `Q_rank2 = Q_sq` on any fourth-root head-cleared carrier. -/
theorem qrank2_eq_qsq (C : Finset ℕ) (B z u : ℕ) (window : B < u ^ 4) (zu : z < u)
    (next : ∀ p : ℕ, p.Prime → z < p → p < u → False)
    (carrier : ∀ x ∈ C, 2 ≤ x ∧ x ≤ B ∧ headClearPred z x) :
    (∑ x ∈ C, faceSquareFlag (actualProperSources x).card) = (C.filter repeatedTriprimePred).card := by
  refine indicator_sum_eq_filter_card C fun x hx => ?_
  obtain ⟨hx2, hxB, hclr⟩ := carrier x hx
  rw [actual_rank_two_iff_repeated_triprime hx2 hxB zu next hclr window]
  have nextClear := fourth_root_next_prime_clear hclr zu next
  constructor
  · rintro ⟨p, r, pp, pr, _, _, hne, hxeq⟩; exact ⟨p, r, pp, pr, hne, hxeq⟩
  · rintro ⟨p, r, pp, pr, hne, hxeq⟩
    have hp : u ≤ p := by by_contra! b; exact nextClear p pp (Nat.le_sub_one_of_lt b) ⟨p * r, by rw [hxeq]; ring⟩
    have hr : u ≤ r := by by_contra! b; exact nextClear r pr (Nat.le_sub_one_of_lt b) ⟨p * p, by rw [hxeq]; ring⟩
    exact ⟨p, r, pp, pr, hp, hr, hne, hxeq⟩

private theorem fourth_root_face_row (h : ℕ) (cap : h ≤ 3) :
    3 * facePrimeFlag h + 3 * h = 3 + 2 * facePairMoment h + faceSquareFlag h := by
  rcases h with _ | _ | _ | _ | k <;>
    first | linarith | norm_num [facePrimeFlag, faceSquareFlag, facePairMoment]

/-- Pure-`ℕ` exact fourth-root species face identity `3 * K + 3 * M_1 = 3 * M_0 + 2 * M_2 + Q_sq`
    on any head-cleared Finset carrier `C` below `u ^ 4`. -/
theorem fourth_root_face_sum_qsq (C : Finset ℕ) (B z u : ℕ) (window : B < u ^ 4) (zu : z < u)
    (next : ∀ p : ℕ, p.Prime → z < p → p < u → False)
    (carrier : ∀ x ∈ C, 2 ≤ x ∧ x ≤ B ∧ headClearPred z x) :
    3 * (C.filter Nat.Prime).card + 3 * (∑ x ∈ C, (actualProperSources x).card) =
      3 * C.card + 2 * (∑ x ∈ C, facePairMoment (actualProperSources x).card) +
        (C.filter repeatedTriprimePred).card := by
  have point :
      (∑ x ∈ C, (3 * facePrimeFlag (actualProperSources x).card + 3 * (actualProperSources x).card)) =
      (∑ x ∈ C, (3 + 2 * facePairMoment (actualProperSources x).card +
        faceSquareFlag (actualProperSources x).card)) := Finset.sum_congr rfl fun x hx => by
    obtain ⟨hx2, hxB, hclr⟩ := carrier x hx
    exact fourth_root_face_row _ (fourth_root_actual_rank_le_three hx2 hxB zu next hclr window)
  have hK : (∑ x ∈ C, facePrimeFlag (actualProperSources x).card) = (C.filter Nat.Prime).card :=
    indicator_sum_eq_filter_card C fun x hx => by
      rw [Finset.card_eq_zero, actualProperSources_empty_iff_prime (carrier x hx).1]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at point
  rw [hK, qrank2_eq_qsq C B z u window zu next carrier] at point; linarith [point]

private theorem shellTop_eq (N : ℕ) : (N + 1) * (N + 1) - 1 = N * N + 2 * N := by
  rw [show (N + 1) * (N + 1) = N * N + 2 * N + 1 by ring, Nat.add_sub_cancel]

/-- Direct specialization of `3 * K + 3 * M_1 = 3 * M_0 + 2 * M_2 + Q_sq` to the actual
    per-quotient fourth-root shell carrier `cofactorClearSet N z j` with `B_j = (N^2 + 2 * N) / j`. -/
theorem fourth_root_per_quotient_face_sum_qsq (N j z u : ℕ) (hj1 : 1 ≤ j) (hjN : j ≤ N * N)
    (zu : z < u) (next : ∀ p : ℕ, p.Prime → z < p → p < u → False)
    (window : (N * N + 2 * N) / j < u ^ 4) :
    let C := cofactorClearSet N z j
    3 * (C.filter Nat.Prime).card + 3 * (∑ q ∈ C, (actualProperSources q).card) =
      3 * C.card + 2 * (∑ q ∈ C, facePairMoment (actualProperSources q).card) +
        (C.filter repeatedTriprimePred).card := by
  intro C
  refine fourth_root_face_sum_qsq C ((N * N + 2 * N) / j) z u window zu next fun q hq => ?_
  obtain ⟨hIoc, hclr⟩ := Finset.mem_filter.mp hq; obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hIoc
  exact ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.div_pos hjN hj1) hlo),
    by simpa only [shellTop_eq N] using hhi, hclr⟩

/-- Exact clipped square-source count on the physical shell `shellIoc N`. -/
theorem shell_square_source_count (N p : ℕ) (hp : 0 < p) :
    ((shellIoc N).filter (fun m => p * p ∣ m)).card ≤ 2 * N / (p * p) + 1 := by
  rw [show shellIoc N = Finset.Ioc (N * N) (N * N + 2 * N) by unfold shellIoc; rw [shellTop_eq]]
  let d := p * p; have hd : 0 < d := Nat.mul_pos hp hp
  let S := (Finset.Ioc (N * N) (N * N + 2 * N)).filter (fun m => d ∣ m)
  let T := Finset.Ioc ((N * N) / d) ((N * N + 2 * N) / d)
  have inj : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun m => m / d)
    · intro m hm; obtain ⟨place, hit⟩ := Finset.mem_filter.mp hm
      obtain ⟨lo, hi⟩ := Finset.mem_Ioc.mp place; obtain ⟨t, rfl⟩ := hit
      change d * t / d ∈ T; rw [Nat.mul_div_cancel_left _ hd]
      exact Finset.mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr (by simpa only [mul_comm] using lo),
        (Nat.le_div_iff_mul_le hd).mpr (by simpa only [mul_comm] using hi)⟩
    · intro a ha b hb eq; change a / d = b / d at eq
      calc a = d * (a / d) := (Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2).symm
        _ = d * (b / d) := by rw [eq]
        _ = b := Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2
  have qcard : T.card = (N * N + 2 * N) / d - (N * N) / d := by simp only [T, Nat.card_Ioc]
  have ceil := Nat.add_div_le_div_add_div_add_one (N * N) (2 * N) d
  exact inj.trans (by
    rw [qcard]; change (N * N + 2 * N) / d - (N * N) / d ≤ (2 * N) / d + 1
    exact Nat.sub_le_iff_le_add.mpr (by linarith))

private theorem shell_fixed_cofactor_square_lt_false {N t p q : ℕ} (ht : 1 ≤ t)
    (h : p < q) (hp : N ^ 2 < p ^ 2 * t) (hq : q ^ 2 * t ≤ N ^ 2 + 2 * N) : False := by
  have htp : N < t * p := by
    by_contra! small
    nlinarith [Nat.mul_le_mul small ((Nat.le_mul_of_pos_left p ht).trans small)]
  have hsq : (p + 1) ^ 2 ≤ q ^ 2 := by nlinarith [Nat.succ_le_of_lt h]
  nlinarith [Nat.mul_le_mul_right t hsq, htp, hp, hq, ht]

/-- Unconditional pure-`ℕ` fixed-cofactor square uniqueness (`∀ t ≥ 1`): at most one root `p`
    places `p ^ 2 * t` inside `(N ^ 2, N ^ 2 + 2 * N]`. -/
theorem shell_fixed_cofactor_square_unique {N t p q : ℕ} (ht : 1 ≤ t)
    (hp : N ^ 2 < p ^ 2 * t ∧ p ^ 2 * t ≤ N ^ 2 + 2 * N)
    (hq : N ^ 2 < q ^ 2 * t ∧ q ^ 2 * t ≤ N ^ 2 + 2 * N) : p = q := by
  rcases lt_trichotomy p q with hlt | heq | hgt
  · exact False.elim (shell_fixed_cofactor_square_lt_false ht hlt hp.1 hq.2)
  · exact heq
  · exact False.elim (shell_fixed_cofactor_square_lt_false ht hgt hq.1 hp.2)

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
