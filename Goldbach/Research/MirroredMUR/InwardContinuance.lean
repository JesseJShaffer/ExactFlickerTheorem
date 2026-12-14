import Goldbach.Research.MirroredMUR.QuarterWindow
import Goldbach.Research.ProofPathChecks.SemiprimeOwnerMatching

/-! Inward copies at a prescribed even target. On a short ray, two different
mixed losses cannot share either of their received prime factors. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open ProofPathChecks.SixRailWaveSync (alignedQuarter)
open ProofPathChecks.SemiprimeOwnerMatching (received_semiprime)
open FlickerFTDMTransmission (frameWinners pairedRead)
open FTDM_Orthogonal_WaveModulator.BurauGapRepresentation (readTDMBurauState)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (derivedGeneratorFinset mem_derivedGeneratorFinset_iff_prime IsNextPrimeAboveCutoff)
open ForwardBitmapStepping (mem_frameWinners shiftedOverlapHits forward_eq_frameWinners oddSlot)

/-- All physical lower addresses in the last k whole wavelengths before the
quarter cut, clipped at 5. A separate selection can specify any set of phases. -/
def inwardWindow (W E k : ℕ) : Finset ℕ :=
  let cut := alignedQuarter W E
  Finset.Ico (max 5 (cut-W*k)) cut

theorem inwardWindow_fits {W E k a : ℕ} (ha : a ∈ inwardWindow W E k) :
    5 ≤ a ∧ a < alignedQuarter W E := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp ha
  exact ⟨(le_max_left ..).trans hl,hu⟩

theorem inwardWindow_mono {W E k j : ℕ} (hle : k ≤ j) :
    inwardWindow W E k ⊆ inwardWindow W E j := by
  apply Finset.Ico_subset_Ico_left
  exact max_le_max_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_left W hle) _)

abbrev headRows (A E : ℕ) (C : Finset ℕ) : Finset ℕ :=
  TwinGoldbachTransfer.cleared A ((E-5).sqrt/2) C id (fun a => E-a)

/-- Source pool from a physical superset of the head rows. The test uses only
the small prime table, divisibility and the actual mirror coordinate. -/
def operandPool (E b : ℕ) (U : Finset ℕ) : Finset ℕ :=
  (derivedGeneratorFinset ((E-5)/(b+1))).filter fun d =>
    b < d ∧ ∃ a ∈ U, d ∣ E-a

/-- Both ends of the factorization read at the reflected FTDM sample. -/
def upperOperands (A E a : ℕ) : Finset ℕ :=
  let u := (pairedRead A E (readTDMBurauState A a)).2
  {u.lpfDivisor, u.gpfDivisor}

/-- One prime can divide at most one reflected address on a short physical ray. -/
theorem same_row_of_shared_factor {E x stride N d a c : ℕ}
    (cop : stride.Coprime d) (short : N ≤ d)
    (left : ∃ j < N, a=x+stride*j) (right : ∃ j < N, c=x+stride*j)
    (ha : a ≤ E) (hc : c ≤ E) (da : d ∣ E-a) (dc : d ∣ E-c) : a=c := by
  obtain ⟨j,hj,rfl⟩ := left
  obtain ⟨k,hk,rfl⟩ := right
  have phases := ((Nat.modEq_iff_dvd' ha).mpr da).trans ((Nat.modEq_iff_dvd' hc).mpr dc).symm
  have same := Nat.ModEq.cancel_left_of_coprime cop.symm.gcd_eq_one
    (Nat.ModEq.add_left_cancel' x phases)
  rw [same.eq_of_lt_of_lt (hj.trans_le short) (hk.trans_le short)]

/-- Square losses can be excluded either by the target rail or by the selected
lower phases. The latter option applies on all six rails. -/
def excludesUpperSquares (E : ℕ) (V : Finset ℕ) : Prop :=
  ∀ a ∈ V, ∀ p, p.Prime → (E-5).sqrt/2 < p → a+p*p ≠ E

theorem squares_excluded_of_rail {W A E : ℕ} {C : Finset ℕ} (hH : 36 ≤ E-5)
    (fit : ∀ a ∈ C, 5 ≤ a ∧ a < alignedQuarter W E) (rail : E%6=4) :
    excludesUpperSquares E (headRows A E C) := by
  intro a ha p hp hbp
  have h6 : 6 ≤ (E-5).sqrt := Nat.le_sqrt.mpr hH
  have h3 : 3 ≤ (E-5).sqrt/2 := (Nat.le_div_iff_mul_le Nat.zero_lt_two).mpr (by linarith)
  exact no_square_on_four_mod_six (quarter_row hH fit ha).1
    (fit _ (Finset.mem_sdiff.mp ha).1).1 hp (lt_of_le_of_lt h3 hbp) rail

theorem squares_excluded_of_phases {E : ℕ} {V : Finset ℕ} (hH : 36 ≤ E-5)
    (phases : ∀ a ∈ V, a%24 ≠ (E-1)%24) : excludesUpperSquares E V := by
  intro a ha p hp hbp eqn
  have h6 : 6 ≤ (E-5).sqrt := Nat.le_sqrt.mpr hH
  have h3 : 3 ≤ (E-5).sqrt/2 := (Nat.le_div_iff_mul_le Nat.zero_lt_two).mpr (by linarith)
  exact phases a ha (square_phase hp (lt_of_le_of_lt h3 hbp) eqn)

private theorem mixed_read {A W E a : ℕ} {C : Finset ℕ} (hA : 0<A) (hH : 36 ≤ E-5)
    (fit : ∀ c ∈ C, 5 ≤ c ∧ c < alignedQuarter W E)
    (safe : excludesUpperSquares E (headRows A E C)) (ha : a ∈ headRows A E C)
    (miss : a ∉ frameWinners A E) :
    ∃ p q, p.Prime ∧ q.Prime ∧ (E-5).sqrt/2 < p ∧ p < q ∧ E-a=p*q ∧
      upperOperands A E a = {p,q} := by
  have hcut : 4*alignedQuarter W E ≤ E-5 := by
    simpa only [alignedQuarter, Nat.mul_assoc] using Nat.mul_div_le (E-5) (4*W)
  have hcutE : 4*alignedQuarter W E ≤ E := hcut.trans (Nat.sub_le E 5)
  obtain ⟨h5,hc⟩ := fit a (Finset.mem_sdiff.mp ha).1
  have haE : a ≤ E := by linarith
  obtain ⟨lower, upper⟩ := quarter_row hH fit ha
  rcases upper with hp | ⟨p,q,hp,hq,hbp,hpq,prod⟩
  · have haHalf : a ≤ E/2 := (Nat.le_div_iff_mul_le Nat.zero_lt_two).mpr (by linarith)
    exact (miss ((mem_frameWinners hA).mpr ⟨⟨by linarith,haHalf⟩,lower,hp⟩)).elim
  · have ne : p≠q := by
      rintro rfl
      exact safe a ha p hp hbp (by rw [← prod, Nat.add_sub_of_le haE])
    obtain ⟨lf,_,gf,_⟩ := received_semiprime hA haE prod hp hq hpq
    exact ⟨p,q,hp,hq,hbp,lt_of_le_of_ne hpq ne,prod,by simp only [upperOperands,lf,gf]⟩

/-- Each mixed loss spends two different primes. A prime from the supplied
small table can be spent only once anywhere on the selected short ray.
The pool may be built before the lower head is fully screened. -/
theorem short_ray_operand_bound {A W E x stride N : ℕ} {C U : Finset ℕ}
    (hA : 0<A) (hH : 36 ≤ E-5) (fit : ∀ c ∈ C, 5 ≤ c ∧ c < alignedQuarter W E)
    (safe : excludesUpperSquares E (headRows A E C)) (cover : headRows A E C ⊆ U)
    (ray : ∀ a ∈ C, ∃ j < N, a=x+stride*j)
    (short : N ≤ (E-5).sqrt/2+1)
    (wheel : ∀ d ∈ operandPool E ((E-5).sqrt/2) U, stride.Coprime d) :
    2*(headRows A E C).card ≤
      2*((headRows A E C) ∩ frameWinners A E).card + (operandPool E ((E-5).sqrt/2) U).card := by
  let V := headRows A E C
  let B := V \ frameWinners A E
  let b := (E-5).sqrt/2
  let D := operandPool E b U
  let ends := upperOperands A E
  have info (a : ℕ) (ha : a ∈ B) :
      (ends a).card=2 ∧ ∀ d ∈ ends a, d ∈ D ∧ d ∣ E-a := by
    obtain ⟨hv,hm⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨p,q,hp,hq,hbp,hpq,prod,hends⟩ := mixed_read hA hH fit safe hv hm
    change (upperOperands A E a).card=2 ∧ _
    change upperOperands A E a = {p,q} at hends
    have h5 := (fit _ (Finset.mem_sdiff.mp hv).1).1
    have hbound : p*q ≤ E-5 := by rw [← prod]; exact Nat.sub_le_sub_left h5 E
    have hqtop : q ≤ (E-5)/(b+1) := (Nat.le_div_iff_mul_le (Nat.succ_pos b)).mpr
      (by simpa only [Nat.mul_comm q] using (Nat.mul_le_mul_right q hbp).trans hbound)
    have available (d : ℕ) (hd : d.Prime) (lo : b<d) (hi : d≤(E-5)/(b+1)) (div : d ∣ E-a) :
        d ∈ D ∧ d ∣ E-a :=
      ⟨Finset.mem_filter.mpr ⟨mem_derivedGeneratorFinset_iff_prime.mpr ⟨hi,hd⟩,lo,a,cover hv,div⟩,div⟩
    change (upperOperands A E a).card=2 ∧ ∀ d ∈ upperOperands A E a, _
    rw [hends]
    refine ⟨by simp [hpq.ne], ?_⟩
    intro d hd
    rcases Finset.mem_insert.mp hd with he | hd
    · subst d
      exact available _ hp hbp (hpq.le.trans hqtop) (prod ▸ dvd_mul_right p q)
    · have he := Finset.mem_singleton.mp hd
      subst d
      exact available _ hq (hbp.trans hpq) hqtop (prod ▸ dvd_mul_left q p)
  have hcut : 4*alignedQuarter W E ≤ E-5 := by
    simpa only [alignedQuarter, Nat.mul_assoc] using Nat.mul_div_le (E-5) (4*W)
  have hcutE : 4*alignedQuarter W E ≤ E := hcut.trans (Nat.sub_le E 5)
  have inC {a : ℕ} (ha : a ∈ B) : a ∈ C := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha).1).1
  have disj : (↑B : Set ℕ).PairwiseDisjoint ends := by
    intro a ha c hc neq
    apply Finset.disjoint_left.mpr
    intro d da dc
    obtain ⟨hD,haDiv⟩ := (info a ha).2 d da
    have hcDiv := ((info c hc).2 d dc).2
    have hb : b<d := (Finset.mem_filter.mp hD).2.1
    have ba := (fit a (inC ha)).2
    have bc := (fit c (inC hc)).2
    exact neq (same_row_of_shared_factor (wheel d hD) (short.trans hb)
      (ray a (inC ha)) (ray c (inC hc)) (by linarith) (by linarith) haDiv hcDiv)
  have sub : B.biUnion ends ⊆ D := Finset.biUnion_subset.mpr (fun a ha d hd => ((info a ha).2 d hd).1)
  have cap := Finset.card_le_card sub
  rw [Finset.card_biUnion disj, Finset.sum_congr rfl (fun a ha => (info a ha).1)] at cap
  simp only [Finset.sum_const,smul_eq_mul] at cap
  have split := Finset.card_sdiff_add_card_inter V (frameWinners A E)
  change B.card + (V ∩ frameWinners A E).card = V.card at split
  change 2*V.card ≤ 2*(V ∩ frameWinners A E).card + D.card
  linarith

theorem previous_bitmap_hit_of_operand_deficit {A W P Q s x stride N : ℕ} {C U : Finset ℕ}
    (hA : 0<A) (hP : P.Prime) (h3 : 3≤P) (next : IsNextPrimeAboveCutoff P Q)
    (stop : P+3+2*s ≤ Q+1) :
    let E := P+3+2*s
    let V := headRows A E C
    let D := operandPool E ((E-5).sqrt/2) U
    36 ≤ E-5 → (∀ c ∈ C, 5 ≤ c ∧ c < alignedQuarter W E) →
    excludesUpperSquares E V → V ⊆ U → (∀ a ∈ C, ∃ j < N, a=x+stride*j) →
    N ≤ (E-5).sqrt/2+1 → (∀ d ∈ D, stride.Coprime d) → D.card < 2*V.card →
    (shiftedOverlapHits P s).Nonempty := by
  intro E V D large fit safe cover ray short wheel deficit
  have h := short_ray_operand_bound hA large fit safe cover ray short wheel
  change 2*V.card ≤ 2*(V ∩ frameWinners A E).card+D.card at h
  have pos : 0<(V ∩ frameWinners A E).card := by linarith
  obtain ⟨a,ha⟩ := Finset.card_pos.mp pos
  have hw := (Finset.mem_inter.mp ha).2
  change a ∈ frameWinners A (P+3+2*s) at hw
  rw [← forward_eq_frameWinners hA hP h3 next stop] at hw
  obtain ⟨j,hj,_⟩ := Finset.mem_image.mp hw
  exact ⟨j,(Finset.mem_filter.mp hj).1⟩

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
