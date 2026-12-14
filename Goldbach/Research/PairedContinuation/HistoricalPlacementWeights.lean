import Goldbach.Research.FlickerFTDMTransmission
import Goldbach.Research.PairedContinuation.OverlapCredit
import Operations.OMC.OMC5iBER_Definition

/-! B116 counts triples at a prescribed even target. The short coordinate
`q` may itself be composite. The source label `s` belongs to the reflected
endpoint. Keeping both labels preserves the historical weight on the FTDM. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.HistoricalPlacementWeights

open FTDM_Orthogonal_WaveModulator.BurauGapRepresentation (TDMBurauState readTDMBurauState)
open FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet (decodeFTDMSample)
open Operations.OMC.OMC5iBER_Definition (mkOMCComplementFiberEntry omcActiveObstructionOwners)
open FlickerFTDMTransmission (pairedRead pairedRead_at)

/-- The B116 fiber over short coordinate `q`, with elements `(r,s)`.
The long-cofactor test also excludes a negative signed clip. -/
def placements (E z H q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc (q+1) H) ×ˢ (Finset.Icc (z+1) H)).filter fun (r,s) =>
    z < q ∧ r % 2 = 1 ∧ s.Prime ∧ ¬s ∣ E ∧ s ∣ E-q*r ∧ H < (E-q*r)/s

abbrev weight (E z H q : ℕ) := (placements E z H q).card

theorem mem_placements {E z H q r s : ℕ} :
    (r,s) ∈ placements E z H q ↔
      (q < r ∧ r ≤ H) ∧ (z < s ∧ s ≤ H) ∧ z < q ∧ r % 2 = 1 ∧
        s.Prime ∧ ¬s ∣ E ∧ s ∣ E-q*r ∧ H < (E-q*r)/s := by
  simp only [placements, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  tauto

/-- At fixed q, the FTDM address of qr together with the reflected source s
recovers the historical row. Several such rows may share an endpoint. -/
def addressKey (A q : ℕ) (row : ℕ × ℕ) : TDMBurauState × ℕ :=
  (readTDMBurauState A (q*row.1), row.2)

theorem weight_eq_address_card {q : ℕ} (hq : 0 < q) (A E z H : ℕ) :
    weight E z H q = ((placements E z H q).image (addressKey A q)).card := by
  apply (Finset.card_image_of_injective _ ?_).symm
  rintro ⟨r,s⟩ ⟨t,u⟩ he
  have haddr := congrArg Prod.fst he
  have hs : s = u := congrArg Prod.snd he
  have hvalue := congrArg (fun st : TDMBurauState => A*st.zExp+st.phase) haddr
  change A*((q*r)/A)+(q*r)%A = A*((q*t)/A)+(q*t)%A at hvalue
  rw [Nat.div_add_mod, Nat.div_add_mod] at hvalue
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left hq hvalue) hs

private theorem placed_product {E z H q r s : ℕ} (h : (r,s) ∈ placements E z H q) :
    q*r ≤ E ∧ s*((E-q*r)/s) = E-q*r := by
  obtain ⟨_,_,_,_,_,_,hd,hk⟩ := mem_placements.mp h
  have hpos : 0 < E - q * r :=
    Nat.lt_of_le_of_lt (Nat.zero_le H) (Nat.lt_of_lt_of_le hk (Nat.div_le_self (E - q * r) s))
  exact ⟨Nat.le_of_lt (Nat.lt_of_sub_pos hpos), Nat.mul_div_cancel' hd⟩

/-- A received row carries both full endpoint species records. Its source s
fires at depth one and appears with the actual long quotient and zero phase
in the 5iBER complement entry inside the active square-root owner range. -/
theorem received_placement {A E z H q r s : ℕ} (hA : 0 < A)
    (h : (r,s) ∈ placements E z H q) :
    let k := (E-q*r)/s
    pairedRead A E (readTDMBurauState A (q*r)) =
        (decodeFTDMSample A (q*r), decodeFTDMSample A (s*k)) ∧
      (mkOMCComplementFiberEntry (E-q*r) s).qr = (k,0) ∧
      s ∈ omcActiveObstructionOwners (E-q*r) ∧ PairedFTDMWave.clockPulse A s 1 (E-q*r) = 1 := by
  dsimp only
  obtain ⟨hle,hprod⟩ := placed_product h
  obtain ⟨_,⟨_,hsH⟩,_,_,hs,_,hd,hk⟩ := mem_placements.mp h
  have hzero := Nat.mod_eq_zero_of_dvd hd
  have hsquare : s*s ≤ E-q*r := by
    rw [← hprod]
    exact Nat.mul_le_mul_left s (Nat.le_of_lt (Nat.lt_of_le_of_lt hsH hk))
  refine ⟨by rw [hprod, pairedRead_at hA hle], Prod.ext rfl hzero, ?_, ?_⟩
  · simp only [omcActiveObstructionOwners, Finset.mem_filter, Finset.mem_Icc,
      Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt, Topologies.ModularTopologies.qrEncode,
      beq_iff_eq]
    exact ⟨⟨hs.two_le, Nat.le_sqrt.mpr hsquare⟩, hs, hzero, by nlinarith [hs.two_le]⟩
  · simp [PairedFTDMWave.clockPulse_eq hs.pos, hd]

private theorem odd_add_two_le {a b : ℕ} (hab : a < b) (ha : a % 2 = 1) (hb : b % 2 = 1) :
    a + 2 ≤ b := by
  have h1 : a + 1 ≤ b := Nat.succ_le_of_lt hab
  have hne : a + 1 ≠ b := by
    intro heq
    have h0 : b % 2 = 0 := by
      rw [← heq, Nat.add_mod, ha, Nat.mod_eq_of_lt Nat.one_lt_two]
    exact Nat.one_ne_zero (hb.symm.trans h0)
  exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h1 hne)

/-- For an odd short coordinate at an even target, both the multiplier r and
the reflected quotient must occupy odd slots. This clips the q-axis before
either endpoint is decoded. Any known lower bound on s can be used. -/
theorem odd_placement_clip {E z H q r s s₀ : ℕ} (he : E % 2 = 0) (hq : q % 2 = 1)
    (hs₀ : s₀ ≤ s) (h : (r,s) ∈ placements E z H q) :
    q*(q+2) + s₀*(H+1+H%2) ≤ E := by
  obtain ⟨hle,hprod⟩ := placed_product h
  obtain ⟨⟨hqr,_⟩,_,_,hr,_,_,_,hk⟩ := mem_placements.mp h
  let k := (E-q*r)/s
  change s*k = E-q*r at hprod
  change H < k at hk
  have hodd : (q*r)%2=1 := by simp [Nat.mul_mod, hq, hr]
  have hsum : q*r + s*k = E := by rw [hprod, Nat.add_sub_of_le hle]
  have hkodd : k%2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one k with hz | hk1
    · have hx : (s*k)%2 = 0 := by simp [Nat.mul_mod, hz]
      have h1 : E%2 = 1 := by
        rw [← hsum, Nat.add_mod, hodd, hx, Nat.add_zero, Nat.mod_eq_of_lt Nat.one_lt_two]
      exact False.elim (Nat.zero_ne_one (he.symm.trans h1))
    · exact hk1
  have boundR : q+2 ≤ r := odd_add_two_le hqr hq hr
  have boundK : H+1+H%2 ≤ k := by
    rcases Nat.mod_two_eq_zero_or_one H with hH0 | hH1
    · rw [hH0, Nat.add_zero]
      exact Nat.succ_le_of_lt hk
    · rw [hH1]
      exact odd_add_two_le hk hH1 hkodd
  exact hsum ▸ Nat.add_le_add (Nat.mul_le_mul_left q boundR) (Nat.mul_le_mul hs₀ boundK)

/-- B116 keeps squares and each distinct two-prime factorization in one bin.
`mixedTail` and `higher` are precisely the two unpaid bins. -/
inductive ShortSpecies where
  | prime | square | mixedCredit | mixedTail | higher
  deriving DecidableEq, Repr

def shortSpecies (b q : ℕ) : ShortSpecies :=
  if q.Prime then .prime
  else if q = q.minFac*q.minFac then .square
  else if (q/q.minFac).Prime then
    if q.minFac ≤ b then .mixedCredit else .mixedTail
  else .higher

def roughCoordinates (z H v : ℕ) : Finset ℕ :=
  (Finset.Icc (z+1) H).filter fun q => v < q.minFac

def speciesMass (E z H v b : ℕ) (species : ShortSpecies) : ℕ :=
  ∑ q ∈ roughCoordinates z H v, if shortSpecies b q = species then weight E z H q else 0

theorem mem_rough {z H v q : ℕ} :
    q ∈ roughCoordinates z H v ↔ (z+1 ≤ q ∧ q ≤ H) ∧ v < q.minFac := by
  simp only [roughCoordinates,Finset.mem_filter,Finset.mem_Icc]

theorem species_mass_on_support {E z H v b : ℕ} {T : Finset ℕ} {sp : ShortSpecies}
    (incl : T ⊆ roughCoordinates z H v)
    (cover : ∀ q, v < q.minFac → shortSpecies b q = sp →
      (placements E z H q).Nonempty → q ∈ T) :
    speciesMass E z H v b sp = ∑ q ∈ T, if shortSpecies b q = sp then weight E z H q else 0 := by
  symm
  apply Finset.sum_subset incl
  intro q hq hnot
  by_cases hh : shortSpecies b q = sp
  · rw [ite_eq_left hh]
    by_contra hn
    exact hnot (cover q (mem_rough.mp hq).2 hh (Finset.card_pos.mp (Nat.pos_of_ne_zero hn)))
  · exact ite_eq_right hh

theorem weight_partition (E z H v b : ℕ) :
    (∑ q ∈ roughCoordinates z H v, weight E z H q) =
      speciesMass E z H v b .prime + speciesMass E z H v b .square +
      speciesMass E z H v b .mixedCredit + speciesMass E z H v b .mixedTail +
      speciesMass E z H v b .higher := by
  simp only [speciesMass, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  cases shortSpecies b q <;> simp

private theorem prime_of_semiprime_factor {q r u v : ℕ}
    (hq : 1 < q) (hr : 1 < r) (hu : u.Prime) (hv : v.Prime) (h : q*r = u*v) :
    q.Prime := by
  have hd : u ∣ q*r := h ▸ dvd_mul_right u v
  rcases hu.dvd_mul.mp hd with ⟨a,ha⟩ | ⟨a,ha⟩
  · have he := h
    rw [ha, Nat.mul_assoc] at he
    have hav := Nat.eq_of_mul_eq_mul_left hu.pos he
    have hrv : r ∣ v := hav ▸ dvd_mul_left r a
    obtain rfl := ((Nat.dvd_prime hv).mp hrv).resolve_left (Nat.ne_of_gt hr)
    have hqu : q = u := Nat.eq_of_mul_eq_mul_right (Nat.lt_trans Nat.zero_lt_one hr) h
    exact hqu ▸ hu
  · rw [ha, Nat.mul_left_comm] at h
    have hav := Nat.eq_of_mul_eq_mul_left hu.pos h
    have hqv : q ∣ v := hav ▸ dvd_mul_right q a
    exact (((Nat.dvd_prime hv).mp hqv).resolve_left (Nat.ne_of_gt hq)) ▸ hv

private theorem sub_two_mul_le {M x : ℕ} (h : M ≤ x) : 2 * M - x ≤ x :=
  Nat.sub_le_iff_le_add.mpr (by rw [Nat.two_mul]; exact Nat.add_le_add h h)

/-- If qr is already beyond the midpoint and q is composite, its physical
upper endpoint cannot enter TrackBC's catalog of upper semiprimes. -/
theorem no_curved_upper_semiprime {M z H q r s : ℕ} (hq : 1 < q) (hc : ¬q.Prime)
    (hm : M ≤ q*q) (h : (r,s) ∈ placements (2*M) z H q) :
    M < q*r ∧ ¬∃ u v : ℕ, u.Prime ∧ v.Prime ∧ max (q*r) (2*M-q*r) = u*v := by
  have hr := (mem_placements.mp h).1.1
  have hhigh := hm.trans_lt (Nat.mul_lt_mul_of_pos_left hr (Nat.lt_trans Nat.zero_lt_one hq))
  refine ⟨hhigh, ?_⟩
  rintro ⟨u,v,hu,hv,hprod⟩
  rw [max_eq_left (sub_two_mul_le (Nat.le_of_lt hhigh))] at hprod
  exact hc (prime_of_semiprime_factor hq (Nat.lt_trans hq hr) hu hv hprod)

/-- For a composite short coordinate, joining a B116 row to an upper
semiprime catalog forces qr onto the lower arm. Its first owner is already
at most sqrt(H). A lower screen reaching this bound removes the entire join. -/
theorem curved_join_forces_lower_owner {M z H q r s : ℕ} (hq : 1 < q) (hc : ¬q.Prime)
    (h : (r,s) ∈ placements (2*M) z H q)
    (hupper : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ max (q*r) (2*M-q*r) = u*v) :
    q*r < M ∧ (q*r).minFac ≤ H.sqrt := by
  obtain ⟨u,v,hu,hv,hfactor⟩ := hupper
  obtain ⟨hr,hrH⟩ := (mem_placements.mp h).1
  have hside : q*r < M := by
    by_contra! hside
    rw [max_eq_left (sub_two_mul_le hside)] at hfactor
    exact hc (prime_of_semiprime_factor hq (Nat.lt_trans hq hr) hu hv hfactor)
  have hd : q.minFac ∣ q*r := (Nat.minFac_dvd q).trans (dvd_mul_right q r)
  have hsmall := Nat.minFac_le_of_dvd (Nat.minFac_prime (Nat.ne_of_gt hq)).two_le hd
  have hsquare := Nat.minFac_sq_le_self (Nat.lt_trans Nat.zero_lt_one hq) hc
  exact ⟨hside, hsmall.trans (Nat.le_sqrt.mpr (by nlinarith only [hsquare, hr, hrH]))⟩

/-- Physical lower endpoint of a B116 row after midpoint reflection. -/
def foldedAddress (E q : ℕ) (row : ℕ × ℕ) := min (q*row.1) (E-q*row.1)

/-- Physical lower addresses reached on a chosen tile by either orientation.
The union and image spend a folded address once across all q,r,s. -/
def foldedCredit (E z H : ℕ) (Q C : Finset ℕ) : Finset ℕ :=
  C ∩ Q.biUnion fun q => (placements E z H q).image (foldedAddress E q)

theorem folded_full_tile {E z H : ℕ} (hz : 1 ≤ z) (Q : Finset ℕ) :
    foldedCredit E z H Q (Finset.Icc 2 (E/2)) =
      Q.biUnion fun q => (placements E z H q).image (foldedAddress E q) := by
  apply Finset.inter_eq_right.mpr
  intro n hn
  obtain ⟨q,_,hh⟩ := Finset.mem_biUnion.mp hn
  obtain ⟨⟨r,s⟩,h,rfl⟩ := Finset.mem_image.mp hh
  obtain ⟨⟨hr,_⟩,_,hq,_,hs,_,_,hk⟩ := mem_placements.mp h
  obtain ⟨hle,hprod⟩ := placed_product h
  have hmin : 2 ≤ q*r :=
    Nat.le_trans (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hz hq))
      (Nat.le_mul_of_pos_right q (Nat.lt_of_le_of_lt (Nat.zero_le q) hr))
  have hother : 2 ≤ E-q*r := by
    rw [← hprod]
    exact hs.two_le.trans (Nat.le_mul_of_pos_right s (Nat.lt_of_le_of_lt (Nat.zero_le H) hk))
  apply Finset.mem_Icc.mpr
  change 2 ≤ min (q*r) (E-q*r) ∧ min (q*r) (E-q*r) ≤ E/2
  refine ⟨le_min hmin hother, (Nat.le_div_iff_mul_le Nat.zero_lt_two).mpr ?_⟩
  have h2 : min (q*r) (E-q*r) + min (q*r) (E-q*r) ≤ q*r + (E-q*r) :=
    Nat.add_le_add (min_le_left _ _) (min_le_right _ _)
  rw [Nat.add_sub_of_le hle] at h2
  rw [Nat.mul_comm (min (q*r) (E-q*r)) 2, Nat.two_mul]
  exact h2

theorem folded_credit_subset {E z H : ℕ} (hz : 1 ≤ z) (Q C : Finset ℕ) :
    foldedCredit E z H Q C ⊆ lowerCharges C ∩ upperCharges E C := by
  intro x hx
  obtain ⟨hxC,hx⟩ := Finset.mem_inter.mp hx
  obtain ⟨q,_,hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨⟨r,s⟩,hrow,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hle,hprod⟩ := placed_product hrow
  obtain ⟨⟨hr,_⟩,⟨_,hsH⟩,hq,_,hs,_,_,hk⟩ := mem_placements.mp hrow
  have hq1 : 1 < q := Nat.lt_of_le_of_lt hz hq
  have low : ¬(q*r).Prime :=
    Nat.not_prime_mul (Nat.ne_of_gt hq1) (Nat.ne_of_gt (Nat.lt_trans hq1 hr))
  have high : ¬(E-q*r).Prime := by
    rw [← hprod]
    exact Nat.not_prime_mul hs.ne_one
      (Nat.ne_of_gt (Nat.lt_trans (Nat.lt_of_lt_of_le Nat.one_lt_two (hs.two_le.trans hsH)) hk))
  change min (q*r) (E-q*r) ∈ C at hxC
  change min (q*r) (E-q*r) ∈ lowerCharges C ∩ upperCharges E C
  by_cases side : q*r ≤ E-q*r
  · rw [min_eq_left side] at hxC ⊢
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hxC,low⟩, Finset.mem_filter.mpr ⟨hxC,high⟩⟩
  · rw [min_eq_right (Nat.le_of_not_ge side)] at hxC ⊢
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hxC,high⟩,
      Finset.mem_filter.mpr ⟨hxC, by rwa [Nat.sub_sub_self hle]⟩⟩

/-- The deduplicated physical B116 credit can enter the existing paired
FTDM cardinality backbone at any target and wavelength. -/
theorem goldbach_of_folded_credit {A E z H : ℕ} (hA : 0 < A) (hz : 1 ≤ z)
    (Q C : Finset ℕ) (hwin : C ⊆ Finset.Icc 2 (E/2))
    (hbudget : (lowerCharges C).card + (upperCharges E C).card <
      C.card + (foldedCredit E z H Q C).card) :
    (C ∩ FlickerFTDMTransmission.frameWinners A E).Nonempty ∧
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair E) := by
  have hbalance := tile_balance hA C hwin
  have hcredit := Finset.card_le_card (folded_credit_subset (E := E) (H := H) hz Q C)
  have hcard : 0 < (C ∩ FlickerFTDMTransmission.frameWinners A E).card := by
    have h1 : (lowerCharges C).card + (upperCharges E C).card <
        (C ∩ FlickerFTDMTransmission.frameWinners A E).card +
          ((lowerCharges C).card + (upperCharges E C).card) := by
      rw [← Nat.add_assoc, hbalance]
      exact Nat.lt_of_lt_of_le hbudget (Nat.add_le_add_left hcredit C.card)
    exact Nat.pos_of_ne_zero fun h0 => by
      rw [h0, Nat.zero_add] at h1
      exact Nat.lt_irrefl _ h1
  have hn : (C ∩ FlickerFTDMTransmission.frameWinners A E).Nonempty :=
    Finset.card_pos.mp hcard
  exact ⟨hn, (FlickerFTDMTransmission.frameWinners_nonempty_iff_goldbach hA E).mp
    (hn.mono Finset.inter_subset_right)⟩

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.HistoricalPlacementWeights
