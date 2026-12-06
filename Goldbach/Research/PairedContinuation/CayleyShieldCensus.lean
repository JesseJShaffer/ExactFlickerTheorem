import Goldbach.Research.ForwardBitmapStepping

/-! The full unordered Goldbach census on the reduced Cayley slopes of one target.
The diagonal is recorded separately. A lower bound on doubly composite physical
rows can certify a prime pair without naming either of its endpoints. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CayleyShieldCensus

open FlickerFTDMTransmission (frameWinners pairedRead pairedRead_at)
open ForwardBitmapStepping (mem_frameWinners)
open FTDM_Orthogonal_WaveModulator.BurauGapRepresentation (readTDMBurauState)
open FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet (decodeFTDMSample_reconstruct_and_rsc_sound)

/-- Lower endpoints of primitive off-diagonal rows. The radius is `M-a`. -/
def primitiveRows (M : ℕ) : Finset ℕ :=
  (Finset.Ico 2 M).filter fun a => (2*M).Coprime a

private def endpoints (M : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (2*M-2)).filter fun a => (2*M).Coprime a

/-- Both endpoints have proper owners. Each physical row contributes once. -/
def bothComposite (M : ℕ) : Finset ℕ :=
  (primitiveRows M).filter fun a => ¬a.Prime ∧ ¬(2*M-a).Prime

/-- On a primitive physical row, each prime dividing the target clears both endpoints. -/
theorem targetDivisorsClear {M a p : ℕ} (ha : a ∈ primitiveRows M)
    (hp : p.Prime) (hd : p ∣ 2*M) : ¬p ∣ a ∧ ¬p ∣ 2*M-a := by
  obtain ⟨hb,hc⟩ := Finset.mem_filter.mp ha
  have hh := (Finset.mem_Ico.mp hb).2
  have clear {n : ℕ} (cop : (2*M).Coprime n) (hn : p ∣ n) : False :=
    hp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd hd hn)
  exact ⟨clear hc,clear ((Nat.coprime_self_sub_right (by linarith)).mpr hc)⟩

/-- The endpoint quotient selects the Cayley sector. Both extremal divisors
and their cofactors come from the same transmitted pair at that physical row. -/
theorem sectorAndFactors {A M a : ℕ} (hA : 0 < A) (ha : 2 ≤ a) (hm : a ≤ M) :
    let j := (readTDMBurauState a (2*M-a)).zExp
    let pair := pairedRead A (2*M) (readTDMBurauState A a)
    (j+1)*a ≤ 2*M ∧ 2*M < (j+2)*a ∧
    pair.1.lpfDivisor * pair.1.lpfCofactor = a ∧
    pair.1.gpfDivisor * pair.1.gpfCofactor = a ∧
    pair.2.lpfDivisor * pair.2.lpfCofactor = 2*M-a ∧
    pair.2.gpfDivisor * pair.2.gpfCofactor = 2*M-a := by
  dsimp only
  have ha2M : a ≤ 2*M := by linarith
  have hsub : 2*M - a + a = 2*M := Nat.sub_add_cancel ha2M
  rw [pairedRead_at hA ha2M]
  have hl := decodeFTDMSample_reconstruct_and_rsc_sound (A := A) hA ha
  have hu := decodeFTDMSample_reconstruct_and_rsc_sound (A := A) hA (show 2 ≤ 2*M-a by linarith)
  have hdiv := Nat.div_add_mod (2*M-a) a
  have hrem := Nat.mod_lt (2*M-a) (by linarith : 0 < a)
  rw [Nat.mul_comm a] at hdiv
  change ((2*M-a)/a+1)*a ≤ 2*M ∧ 2*M < ((2*M-a)/a+2)*a ∧ _
  simp only [Nat.add_mul, Nat.one_mul]
  exact ⟨by linarith [Nat.zero_le ((2*M-a)%a)],by linarith,hl.2.2.1,hl.2.2.2.1,hu.2.2.1,hu.2.2.2.1⟩

/-- Every off-diagonal double-prime sample is primitive, and each primitive
row with two prime endpoints occurs in the complete FTDM winner set. -/
theorem offDiagonalWinners {A : ℕ} (hA : 0 < A) (M : ℕ) :
    (frameWinners A (2*M)).filter (· < M) =
      (primitiveRows M).filter (fun a => a.Prime ∧ (2*M-a).Prime) := by
  ext a
  simp only [Finset.mem_filter, primitiveRows, Finset.mem_Ico, mem_frameWinners hA]
  constructor
  · rintro ⟨⟨⟨ha,_⟩,hp,hu⟩,hlt⟩
    have hcop : a.Coprime (2*M) := hp.coprime_iff_not_dvd.mpr fun hd => by
      have heq := (Nat.prime_dvd_prime_iff_eq hp hu).mp (Nat.dvd_sub hd (dvd_refl a))
      linarith [Nat.sub_add_cancel (show a ≤ 2*M by linarith)]
    exact ⟨⟨⟨ha,hlt⟩,hcop.symm⟩,hp,hu⟩
  · rintro ⟨⟨⟨ha,hlt⟩,_⟩,hp,hu⟩
    exact ⟨⟨⟨ha,by rw [Nat.mul_div_cancel_left M Nat.zero_lt_two]; exact hlt.le⟩,hp,hu⟩,hlt⟩

private theorem endpointFold {M : ℕ} (hM : 2 ≤ M) (P : ℕ → Prop) [DecidablePred P] :
    ((endpoints M).filter P).card =
      ((primitiveRows M).filter P).card + ((primitiveRows M).filter (fun a => P (2*M-a))).card := by
  let S := (endpoints M).filter P
  have hsub2 : 2*M - 2 + 2 = 2*M := Nat.sub_add_cancel (by linarith)
  have hmid : ¬(2*M).Coprime M := by
    intro h
    have h1 : M = 1 := by simpa [Nat.Coprime] using h
    linarith
  have left : S.filter (· < M) = (primitiveRows M).filter P := by
    ext a
    simp only [S, endpoints, primitiveRows, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨⟨⟨ha,_⟩,hc⟩,hp⟩,hlt⟩
      exact ⟨⟨⟨ha,hlt⟩,hc⟩,hp⟩
    · rintro ⟨⟨⟨ha,hlt⟩,hc⟩,hp⟩
      exact ⟨⟨⟨⟨ha,by linarith⟩,hc⟩,hp⟩,hlt⟩
  have right : (S.filter (fun a => ¬a < M)).card =
      ((primitiveRows M).filter (fun a => P (2*M-a))).card := by
    apply Finset.card_bij' (fun a _ => 2*M-a) (fun a _ => 2*M-a)
    · intro a ha
      simp only [S, endpoints, primitiveRows, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at *
      obtain ⟨⟨⟨⟨_,hu⟩,hc⟩,hp⟩,hm⟩ := ha
      have hne : a ≠ M := fun he => hmid (he ▸ hc)
      have hMa : M < a := lt_of_le_of_ne (Nat.le_of_not_lt hm) hne.symm
      have ha2M : a ≤ 2*M := by linarith
      have hsuba : 2*M - a + a = 2*M := Nat.sub_add_cancel ha2M
      exact ⟨⟨⟨by linarith,by linarith⟩,(Nat.coprime_self_sub_right ha2M).mpr hc⟩,
        by rwa [Nat.sub_sub_self ha2M]⟩
    · intro a ha
      simp only [S, endpoints, primitiveRows, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at *
      obtain ⟨⟨⟨hl,hu⟩,hc⟩,hp⟩ := ha
      have ha2M : a ≤ 2*M := by linarith
      have hsuba : 2*M - a + a = 2*M := Nat.sub_add_cancel ha2M
      exact ⟨⟨⟨⟨by linarith,by linarith⟩,(Nat.coprime_self_sub_right ha2M).mpr hc⟩,hp⟩,
        fun hlt => by linarith⟩
    · intro a ha
      have hb := (Finset.mem_Icc.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1).2
      exact Nat.sub_sub_self (hb.trans (Nat.sub_le (2*M) 2))
    · intro a ha
      have hb := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
      exact Nat.sub_sub_self (by linarith)
  rw [← left, ← right]
  exact (Finset.card_filter_add_card_filter_not (s := S) (fun a => a < M)).symm

theorem primitiveRowCount {M : ℕ} (hM : 2 ≤ M) :
    2 * (primitiveRows M).card + 2 = (2*M).totient := by
  let U := (Finset.range (2*M)).filter ((2*M).Coprime ·)
  have hsub1 : 2*M - 1 + 1 = 2*M := Nat.sub_add_cancel (by linarith)
  have hsub2 : 2*M - 2 + 2 = 2*M := Nat.sub_add_cancel (by linarith)
  have one : 1 ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by linarith), by simp⟩
  have last : 2*M-1 ∈ U.erase 1 := by
    apply Finset.mem_erase.mpr
    exact ⟨fun h => by linarith, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by linarith),
      (Nat.coprime_self_sub_right (by linarith)).mpr (by simp)⟩⟩
  have trim : (U.erase 1).erase (2*M-1) = endpoints M := by
    ext a
    simp only [U, endpoints, Finset.mem_erase, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hlast,h1,ha,hc⟩
      have hn : a ≠ 0 := by
        rintro rfl
        simp [Nat.Coprime] at hc
      have h1le : 1 ≤ a := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
      have ha2 : 2 ≤ a := Nat.succ_le_of_lt (lt_of_le_of_ne h1le h1.symm)
      have ha' : a + 1 ≤ 2*M := Nat.succ_le_of_lt ha
      have hle1 : a ≤ 2*M - 1 := by linarith
      have hlt1' : a + 1 ≤ 2*M - 1 := Nat.succ_le_of_lt (lt_of_le_of_ne hle1 hlast)
      have hle2 : a ≤ 2*M - 2 := by linarith
      exact ⟨⟨ha2,hle2⟩,hc⟩
    · rintro ⟨⟨hl,hh⟩,hc⟩
      exact ⟨fun h => by linarith,fun h => by linarith,by linarith,hc⟩
  have h1 := Finset.card_erase_add_one one
  have h2 := Finset.card_erase_add_one last
  rw [trim] at h2
  have hf := endpointFold hM (fun _ => True)
  simp at hf
  change 2*(primitiveRows M).card+2 = U.card
  linarith

private theorem primeEndpointCount {M : ℕ} (hM : 2 ≤ M) :
    ((endpoints M).filter Nat.Prime).card + (2*M).primeFactors.card =
      ((Finset.range (2*M-1)).filter Nat.Prime).card := by
  let P := (Finset.range (2*M-1)).filter Nat.Prime
  have hsub1 : 2*M - 1 + 1 = 2*M := Nat.sub_add_cancel (by linarith)
  have hsub2 : 2*M - 2 + 2 = 2*M := Nat.sub_add_cancel (by linarith)
  have hp : P.filter (fun a => ¬a ∣ 2*M) = (endpoints M).filter Nat.Prime := by
    ext a
    simp only [P, endpoints, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hh,ha⟩,hn⟩
      have hh' : a + 1 ≤ 2*M - 1 := Nat.succ_le_of_lt hh
      exact ⟨⟨⟨ha.two_le,by linarith⟩,(ha.coprime_iff_not_dvd.mpr hn).symm⟩,ha⟩
    · rintro ⟨⟨⟨_,hh⟩,hc⟩,ha⟩
      exact ⟨⟨by linarith,ha⟩,ha.coprime_iff_not_dvd.mp hc.symm⟩
  have hd : P.filter (· ∣ 2*M) = (2*M).primeFactors := by
    ext a
    simp only [P, Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_,ha⟩,h⟩
      exact ⟨ha,h,fun h0 => by linarith⟩
    · rintro ⟨ha,h,_⟩
      have hle : a ≤ M := by
        rcases ha.dvd_mul.mp h with h2 | hM'
        · exact (Nat.le_of_dvd Nat.zero_lt_two h2).trans hM
        · exact Nat.le_of_dvd (by linarith) hM'
      exact ⟨⟨by linarith,ha⟩,h⟩
  rw [← hp, ← hd, Nat.add_comm]
  exact Finset.card_filter_add_card_filter_not (s := P) (· ∣ 2*M)

private theorem fourCells (S : Finset ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] :
    (S.filter (fun a => P a ∧ Q a)).card + S.card =
      (S.filter P).card + (S.filter Q).card + (S.filter (fun a => ¬P a ∧ ¬Q a)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    by_cases hp : P a <;> by_cases hq : Q a <;>
      simp [Finset.filter_insert, hp, hq, ha, Finset.card_insert_of_notMem] <;> linarith

/-- The prime supply is counted independently up to `2*M-2`. Distinct prime
divisors of the target are excluded. Each primitive doubly composite angle
restores one unit of overlap. The prime midpoint remains a separate row. -/
theorem offDiagonalCensus {A M : ℕ} (hA : 0 < A) (hM : 2 ≤ M) :
    ((frameWinners A (2*M)).filter (· < M)).card + (primitiveRows M).card +
      (2*M).primeFactors.card =
    ((Finset.range (2*M-1)).filter Nat.Prime).card + (bothComposite M).card := by
  have hf := endpointFold hM Nat.Prime
  have hp := primeEndpointCount hM
  have cells := fourCells (primitiveRows M) Nat.Prime (fun a => (2*M-a).Prime)
  rw [offDiagonalWinners hA]
  unfold bothComposite
  linarith

/-- The whole FTDM winner set, including the prime midpoint and the seed at four. -/
theorem fullCensus {A M : ℕ} (hA : 0 < A) (hM : 2 ≤ M) :
    (frameWinners A (2*M)).card + (primitiveRows M).card + (2*M).primeFactors.card =
      ((Finset.range (2*M-1)).filter Nat.Prime).card + (bothComposite M).card +
      (if M.Prime then 1 else 0) := by
  have hd : (frameWinners A (2*M)).filter (fun a => ¬a < M) =
      if M.Prime then {M} else ∅ := by
    ext a
    simp only [Finset.mem_filter, mem_frameWinners hA, Nat.mul_div_cancel_left M Nat.zero_lt_two]
    by_cases hp : M.Prime
    · rw [ite_eq_left hp, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨_,hle⟩,_,_⟩,hm⟩
        exact Nat.le_antisymm hle (Nat.le_of_not_lt hm)
      · intro heq
        subst a
        exact ⟨⟨⟨hM,le_rfl⟩,hp,by rw [Nat.two_mul, Nat.add_sub_cancel]; exact hp⟩,Nat.lt_irrefl M⟩
    · simp only [ite_eq_right hp, Finset.notMem_empty, iff_false]
      rintro ⟨⟨⟨_,hle⟩,ha,_⟩,hm⟩
      have heq : a = M := Nat.le_antisymm hle (Nat.le_of_not_lt hm)
      exact hp (heq ▸ ha)
  have splitCount := Finset.card_filter_add_card_filter_not (s := frameWinners A (2*M)) (fun a => a < M)
  rw [hd] at splitCount
  have off := offDiagonalCensus hA hM
  by_cases hp : M.Prime <;> simp [hp] at splitCount ⊢ <;> linarith

/-- One proper divisor per side certifies a doubly composite row. In
particular an LPF on one side and a GPF on the other suffice. -/
theorem placedOwnersSubset {M : ℕ} (T : Finset ℕ) (hT : T ⊆ primitiveRows M)
    (owners : ∀ a ∈ T, ∃ p q : ℕ, 1 < p ∧ p < a ∧ p ∣ a ∧
      1 < q ∧ q < 2*M-a ∧ q ∣ 2*M-a) : T ⊆ bothComposite M := by
  intro a ha
  obtain ⟨p,q,hp,hpa,hpd,hq,hqu,hqd⟩ := owners a ha
  apply Finset.mem_filter.mpr
  exact ⟨hT ha, fun h => (h.eq_one_or_self_of_dvd p hpd).elim (Nat.ne_of_gt hp) (Nat.ne_of_lt hpa),
    fun h => (h.eq_one_or_self_of_dvd q hqd).elim (Nat.ne_of_gt hq) (Nat.ne_of_lt hqu)⟩

/-- Any disjointly counted subset of the physical CC rows is enough when
its credit plus the single-prime supply exceeds the folded carrier charge. -/
theorem winnerOfPlacedOverlap {A M : ℕ} (hA : 0 < A) (hM : 2 ≤ M)
    (T : Finset ℕ) (hT : T ⊆ bothComposite M)
    (h : (primitiveRows M).card + (2*M).primeFactors.card <
      ((Finset.range (2*M-1)).filter Nat.Prime).card + T.card) :
    ((frameWinners A (2*M)).filter (· < M)).Nonempty := by
  have hc := offDiagonalCensus hA hM
  have hle := Finset.card_le_card hT
  exact Finset.card_pos.mp (by linarith)

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CayleyShieldCensus
