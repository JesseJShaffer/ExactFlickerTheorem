import Goldbach.Research.MirroredMUR.AllStrikeProfile
import Goldbach.Research.MirroredMUR.InwardContinuance

/-! On the two even rails 4 and 10 modulo 12, one selected residue class
of received prime factors suffices to mark every loss in the aligned quarter. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open ProofPathChecks.SixRailWaveSync (alignedQuarter)
open FlickerFTDMTransmission (frameWinners)
open ForwardBitmapStepping (mem_frameWinners forward_eq_frameWinners shiftedOverlapHits)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (mem_derivedGeneratorFinset_iff_prime IsNextPrimeAboveCutoff)

/-- Upper divisibility pulses in one residue class of the earlier prime table.
The GPF can carry the selected residue even when it lies above the square root. -/
def upperRailMarks (A E a r : ℕ) : Finset ℕ :=
  let b := (E-5).sqrt/2
  (sourceBases A (E-a)).filter fun d => b<d ∧ d≤(E-5)/(b+1) ∧ d%3=r

private theorem opposite_residues {E a p q : ℕ} (rail : E%6=4) (eqn : a+p*q=E)
    (ha : a.Prime) (ha3 : 3<a) (hp : p.Prime) (hp3 : 3<p) (hq : q.Prime) (hq3 : 3<q) :
    (p%3=1 ∧ q%3=2) ∨ (p%3=2 ∧ q%3=1) := by
  have res (d : ℕ) (prime : d.Prime) (large : 3<d) : d%3=1 ∨ d%3=2 := by
    have nz : d%3≠0 := fun h => large.ne
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp (Nat.dvd_of_mod_eq_zero h))
    have h1le : 1 ≤ d % 3 := Nat.pos_of_ne_zero nz
    have hle2 : d % 3 ≤ 2 := Nat.le_of_lt_succ (Nat.mod_lt d (by norm_num : 0 < 3))
    rcases eq_or_lt_of_le h1le with h1 | hgt1
    · exact Or.inl h1.symm
    · have h2le : 2 ≤ d % 3 := Nat.succ_le_of_lt hgt1
      exact Or.inr (le_antisymm hle2 h2le)
  have m : (a+p*q)%3=1 := by
    calc (a + p * q) % 3 = E % 3 := congrArg (· % 3) eqn
      _ = (E % 6) % 3 := (Nat.mod_mod_of_dvd E (⟨2, rfl⟩ : 3 ∣ 6)).symm
      _ = 4 % 3 := congrArg (· % 3) rail
      _ = 1 := by norm_num
  rw [Nat.add_mod,Nat.mul_mod] at m
  rcases res a ha ha3 with al | al <;> rcases res p hp hp3 with pl | pl <;>
    rcases res q hq hq3 with qu | qu <;> simp_all

/-- On each head-cleared row the selected class has no mark on a winner and
exactly one mark on a loss. This identity is independent of ray length. -/
theorem rail_mark_at_row {A W E a r : ℕ} {C : Finset ℕ} (hA : 0<A) (hH : 36≤E-5)
    (fit : ∀ c ∈ C, 5≤c ∧ c<alignedQuarter W E) (rail : E%6=4) (side : r=1 ∨ r=2)
    (ha : a∈headRows A E C) :
    (upperRailMarks A E a r).card + (if a∈frameWinners A E then 1 else 0) = 1 := by
  let b := (E-5).sqrt/2
  have hb : 3≤b := by
    have h6 : 6≤(E-5).sqrt := Nat.le_sqrt.mpr hH
    dsimp [b]
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)
  have cut : 4*alignedQuarter W E ≤ E-5 := by
    simpa only [alignedQuarter,Nat.mul_assoc] using Nat.mul_div_le (E-5) (4*W)
  obtain ⟨h5,inside⟩ := fit a (Finset.mem_sdiff.mp ha).1
  have h5E : 5 ≤ E := Nat.le_of_lt (Nat.lt_of_sub_pos (lt_of_lt_of_le (by norm_num : 0 < 36) hH))
  have hE5 : E - 5 + 5 = E := Nat.sub_add_cancel h5E
  have h4a : 4 * a ≤ E - 5 := by linarith
  have haE : a ≤ E := by linarith
  have hEa : E - a + a = E := Nat.sub_add_cancel haE
  have hEa_le : E - a ≤ E - 5 := by linarith
  have ha_half : a ≤ E / 2 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)
  have hu : 2≤E-a := by linarith
  have cap : (E-5)/(b+1) ≤ (E-5)/2 := Nat.div_le_div_left (by linarith) (by norm_num)
  have readmark (d : ℕ) : d∈upperRailMarks A E a r ↔
      (d.Prime ∧ d∣E-a) ∧ b<d ∧ d≤(E-5)/(b+1) ∧ d%3=r := by
    simp only [upperRailMarks,Finset.mem_filter,mem_sourceBases hu,b]
  by_cases win : a∈frameWinners A E
  · have prime := ((mem_frameWinners hA).mp win).2.2
    have empty : upperRailMarks A E a r = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨⟨pd,div⟩,_,ht,_⟩ := (readmark d).mp hd
      have eqn := (Nat.prime_dvd_prime_iff_eq pd prime).mp div
      have hd2 : d * 2 ≤ E - 5 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp (ht.trans cap)
      linarith
    simp [win,empty]
  obtain ⟨lower,upper⟩ := quarter_row hH fit ha
  rcases upper with prime | ⟨p,q,pp,qp,lo,ord,prod⟩
  · exact (win ((mem_frameWinners hA).mpr ⟨⟨by linarith, ha_half⟩,lower,prime⟩)).elim
  · change b<p at lo
    have split := opposite_residues rail (by linarith : a+p*q=E)
      lower (by linarith) pp (by linarith) qp (by linarith)
    have hi : q≤(E-5)/(b+1) := (Nat.le_div_iff_mul_le (Nat.succ_pos b)).mpr
      (by rw [Nat.mul_comm q]; exact (Nat.mul_le_mul_right q lo).trans (by linarith))
    have marks : upperRailMarks A E a r = ({p,q} : Finset ℕ).filter (fun d => d%3=r) := by
      ext d
      rw [readmark,Finset.mem_filter]
      constructor
      · rintro ⟨⟨prime,div⟩,_,_,res⟩
        rw [prod] at div
        rcases prime.dvd_mul.mp div with first | last
        · exact ⟨Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq prime pp).mp first)),res⟩
        · exact ⟨Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
            ((Nat.prime_dvd_prime_iff_eq prime qp).mp last))),res⟩
      · rintro ⟨mem,res⟩
        rw [prod]
        rcases Finset.mem_insert.mp mem with first | last
        · subst d
          exact ⟨⟨pp,dvd_mul_right p q⟩,lo,ord.trans hi,res⟩
        · have eq := Finset.mem_singleton.mp last
          subst d
          exact ⟨⟨qp,dvd_mul_left q p⟩,lo.trans_le ord,hi,res⟩
    rw [marks,ite_eq_right win]
    rcases side with rfl | rfl <;> rcases split with ⟨pl,qu⟩ | ⟨pl,qu⟩ <;>
      simp [Finset.filter_insert,Finset.filter_singleton,pl,qu]

/-- This holds on any physical selection, so it can be applied at each prefix
of a primorial wave. The cumulative count advances by one at a winning address. -/
theorem rail_mark_balance {A W E r : ℕ} {C : Finset ℕ} (hA : 0<A) (hH : 36≤E-5)
    (fit : ∀ c ∈ C, 5≤c ∧ c<alignedQuarter W E) (rail : E%6=4) (side : r=1 ∨ r=2) :
    let V := headRows A E C
    (V ∩ frameWinners A E).card + ∑ a ∈ V, (upperRailMarks A E a r).card = V.card := by
  intro V
  have hits : V ∩ frameWinners A E = V.filter (fun a => a∈frameWinners A E) := by
    ext a
    simp
  rw [hits,Finset.card_filter,add_comm,← Finset.sum_add_distrib]
  calc
    _ = ∑ _a ∈ V, 1 := Finset.sum_congr rfl (fun _ ha => rail_mark_at_row hA hH fit rail side ha)
    _ = _ := by simp

/-- Observable on a set of admitted physical rows using one class of pulses. -/
def railClearCount (A E r : ℕ) (S : Finset ℕ) : ℕ :=
  S.card - ∑ a ∈ S, (upperRailMarks A E a r).card

/-- A unit increase lands on the actual newly admitted prime pair. This works
in any order, including visiting the physical copies of a wave from outside in. -/
theorem rail_cardinal_step {A W E a r : ℕ} {C S : Finset ℕ} (hA : 0<A) (hH : 36≤E-5)
    (fit : ∀ c ∈ C, 5≤c ∧ c<alignedQuarter W E) (rail : E%6=4) (side : r=1 ∨ r=2)
    (admitted : S ⊆ headRows A E C) (ha : a∈headRows A E C) (fresh : a∉S) :
    railClearCount A E r (insert a S) = railClearCount A E r S +
      (if a∈frameWinners A E then 1 else 0) := by
  have paid : (∑ c ∈ S, (upperRailMarks A E c r).card) ≤ S.card := calc
    _ ≤ ∑ _c ∈ S, 1 := by
      apply Finset.sum_le_sum
      intro c hc
      have := rail_mark_at_row hA hH fit rail side (admitted hc)
      exact this ▸ Nat.le_add_right _ _
    _ = _ := by simp
  have atRow := rail_mark_at_row hA hH fit rail side ha
  have ha1 : (upperRailMarks A E a r).card ≤ 1 := atRow ▸ Nat.le_add_right _ _
  have paid' : (upperRailMarks A E a r).card + ∑ c ∈ S, (upperRailMarks A E c r).card ≤
      S.card + 1 := by linarith
  simp only [railClearCount,Finset.card_insert_of_notMem fresh,Finset.sum_insert fresh]
  linarith [Nat.sub_add_cancel paid, Nat.sub_add_cancel paid']

/-- The colored source pool may use an independent superset U of the actual
head rows. On a short ray, one prime from that pool can pay for at most one loss. -/
theorem rail_operand_bound {A W E x stride N r : ℕ} {C U : Finset ℕ}
    (hA : 0<A) (hH : 36≤E-5) (fit : ∀ c ∈ C, 5≤c ∧ c<alignedQuarter W E)
    (rail : E%6=4) (side : r=1 ∨ r=2) (cover : headRows A E C ⊆ U)
    (ray : ∀ a ∈ C, ∃ j<N, a=x+stride*j) (short : N≤(E-5).sqrt/2+1)
    (wheel : ∀ d ∈ operandPool E ((E-5).sqrt/2) U, d%3=r → stride.Coprime d) :
    let V := headRows A E C
    let D := (operandPool E ((E-5).sqrt/2) U).filter (fun d => d%3=r)
    V.card ≤ (V ∩ frameWinners A E).card + D.card := by
  intro V D
  let marks := fun a => upperRailMarks A E a r
  have cut : 4*alignedQuarter W E ≤ E-5 := by
    simpa only [alignedQuarter,Nat.mul_assoc] using Nat.mul_div_le (E-5) (4*W)
  have h5E : 5 ≤ E := Nat.le_of_lt (Nat.lt_of_sub_pos (lt_of_lt_of_le (by norm_num : 0 < 36) hH))
  have hE5 : E - 5 + 5 = E := Nat.sub_add_cancel h5E
  have inside (a : ℕ) (ha : a∈V) := fit a (Finset.mem_sdiff.mp ha).1
  have info {a d : ℕ} (ha : a∈V) (hd : d∈marks a) :
      d∈D ∧ (E-5).sqrt/2<d ∧ d∣E-a := by
    obtain ⟨_,lt⟩ := inside a ha
    have haE : a ≤ E := by linarith
    have hu : 2 ≤ E - a := by linarith [Nat.sub_add_cancel haE]
    obtain ⟨src,lo,hi,res⟩ := Finset.mem_filter.mp hd
    obtain ⟨prime,div⟩ := (mem_sourceBases hu).mp src
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨mem_derivedGeneratorFinset_iff_prime.mpr ⟨hi,prime⟩,lo,a,cover ha,div⟩,res⟩,lo,div⟩
  have disj : (↑V : Set ℕ).PairwiseDisjoint marks := by
    intro a ha c hc neq
    apply Finset.disjoint_left.mpr
    intro d ad cd
    obtain ⟨dD,lo,da⟩ := info ha ad
    have cop := Finset.mem_filter.mp dD
    have ba := (inside a ha).2
    have bc := (inside c hc).2
    exact neq (same_row_of_shared_factor (wheel d cop.1 cop.2) (short.trans lo)
      (ray a (Finset.mem_sdiff.mp ha).1) (ray c (Finset.mem_sdiff.mp hc).1)
      (by linarith) (by linarith) da (info hc cd).2.2)
  have sub : V.biUnion marks ⊆ D := Finset.biUnion_subset.mpr (fun _ ha _ hd => (info ha hd).1)
  have le := Finset.card_le_card sub
  rw [Finset.card_biUnion disj] at le
  have balance := rail_mark_balance hA hH fit rail side
  change (V ∩ frameWinners A E).card + ∑ a ∈ V, (marks a).card = V.card at balance
  linarith

/-- A strict deficit in either residue class reaches the existing shifted prime
bitmap at a prescribed legal next-prime step. -/
theorem previous_bitmap_hit_of_rail_deficit {A W P Q s x stride N r : ℕ} {C U : Finset ℕ}
    (hA : 0<A) (hP : P.Prime) (h3 : 3≤P) (next : IsNextPrimeAboveCutoff P Q)
    (stop : P+3+2*s≤Q+1) :
    let E := P+3+2*s
    let V := headRows A E C
    let D := operandPool E ((E-5).sqrt/2) U
    36≤E-5 → (∀ c ∈ C, 5≤c ∧ c<alignedQuarter W E) → E%6=4 → (r=1 ∨ r=2) →
    V ⊆ U → (∀ a ∈ C, ∃ j<N, a=x+stride*j) → N≤(E-5).sqrt/2+1 →
    (∀ d ∈ D, d%3=r → stride.Coprime d) → (D.filter (fun d => d%3=r)).card<V.card →
    (shiftedOverlapHits P s).Nonempty := by
  intro E V D large fit rail side cover ray short wheel deficit
  have bound := rail_operand_bound hA large fit rail side cover ray short wheel
  change V.card ≤ (V ∩ frameWinners A E).card + (D.filter (fun d => d%3=r)).card at bound
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by linarith : 0<(V ∩ frameWinners A E).card)
  have win := (Finset.mem_inter.mp ha).2
  change a ∈ frameWinners A (P+3+2*s) at win
  rw [← forward_eq_frameWinners hA hP h3 next stop] at win
  obtain ⟨j,hj,_⟩ := Finset.mem_image.mp win
  exact ⟨j,(Finset.mem_filter.mp hj).1⟩

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
