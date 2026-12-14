import Goldbach.Research.MURTargetSums
import Goldbach.Research.ProofPathChecks.PrimorialBisection
import Goldbach.Research.SquareTailCoverage

/-! Physical endpoint moments on compatible copies, the two possible target
sums, and the primorial-aligned choice of windows for a prescribed target. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.ProgressionTargetMoments

open Goldbach.Research.MURTargetSums (sumRows)
open Goldbach.Research.FlickerFTDMTransmission (frameWinners)
open Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)
open Goldbach.Research.ProofPathChecks.PrimorialBisection
  (familyTarget childEnd lowerChild aligned_cut_bounds)

def lowerSlot (D b : ℕ) (L : Finset ℕ) := L.filter (fun a => a % D = b)

def upperSlot (D c b : ℕ) (U : Finset ℕ) := U.filter (fun g => (b+g)%D = c%D)

/-- The independent upper table selects the slot emitted by the paired FTDM at the original target. -/
theorem upperSlot_at_paired_read {D E a g : ℕ} (hD : 0<D) (ha : a≤E) (U : Finset ℕ) :
    g ∈ upperSlot D E (a%D) U ↔ g ∈ U ∧ g%D =
      (Goldbach.Research.FlickerFTDMTransmission.pairedRead D E
        (FTDM_Orthogonal_WaveModulator.BurauGapRepresentation.readTDMBurauState D a)).2.waveSlot := by
  rw [Goldbach.Research.FlickerFTDMTransmission.pairedRead_at hD ha]
  change g ∈ U.filter (fun n => (a%D+n)%D = E%D) ↔ g ∈ U ∧ g%D = (E-a)%D
  rw [Finset.mem_filter, Nat.mod_add_mod]
  refine and_congr_right fun _ => ?_
  change a+g ≡ E [MOD D] ↔ g ≡ E-a [MOD D]
  have hsum : a+(E-a)=E := Nat.add_sub_of_le ha
  constructor
  · intro h
    apply Nat.ModEq.add_left_cancel' a
    rwa [hsum]
  · intro h
    simpa only [hsum] using h.add_left a

def phaseRows (D c : ℕ) (L U : Finset ℕ) :=
  (L ×ˢ U).filter (fun v => (v.1+v.2)%D = c%D)

def phaseMass (D c : ℕ) (L U : Finset ℕ) :=
  ∑ b ∈ Finset.range D, (lowerSlot D b L).card * (upperSlot D c b U).card

def firstMoment (D c : ℕ) (L U : Finset ℕ) :=
  ∑ b ∈ Finset.range D,
    ((∑ a ∈ lowerSlot D b L, a) * (upperSlot D c b U).card +
      (lowerSlot D b L).card * (∑ g ∈ upperSlot D c b U, g))

private theorem phase_fiber (D c b : ℕ) (L U : Finset ℕ) :
    (phaseRows D c L U).filter (fun v => v.1%D = b) =
      lowerSlot D b L ×ˢ upperSlot D c b U := by
  ext ⟨a,g⟩
  simp only [phaseRows, lowerSlot, upperSlot, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨ha,hg⟩,hm⟩,rfl⟩
    exact ⟨⟨ha,rfl⟩, hg, by simpa only [Nat.mod_add_mod] using hm⟩
  · rintro ⟨⟨ha,rfl⟩,hg,hm⟩
    exact ⟨⟨⟨ha,hg⟩, by simpa only [Nat.mod_add_mod] using hm⟩,rfl⟩

private theorem product_moment (L U : Finset ℕ) :
    (∑ v ∈ L ×ˢ U, (v.1+v.2)) = (∑ a ∈ L, a)*U.card + L.card*(∑ g ∈ U, g) := by
  rw [Finset.sum_product]
  have inner (a : ℕ) : (∑ g ∈ U, (a+g)) = U.card*a + ∑ g ∈ U, g := by
    calc
      _ = (∑ _g ∈ U, a) + ∑ g ∈ U, g := Finset.sum_add_distrib
      _ = _ := by simp
  simp_rw [inner]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const]
  simp [Nat.mul_comm]

/-- Count and first physical address moment from separate lower and upper tables. -/
theorem endpoint_moments {D : ℕ} (hD : 0 < D) (c : ℕ) (L U : Finset ℕ) :
    phaseMass D c L U = (phaseRows D c L U).card ∧
    firstMoment D c L U = ∑ v ∈ phaseRows D c L U, (v.1+v.2) := by
  have hm : ∀ v ∈ phaseRows D c L U, v.1%D ∈ Finset.range D :=
    fun v _ => Finset.mem_range.mpr (Nat.mod_lt v.1 hD)
  constructor
  · have h := Finset.card_eq_sum_card_fiberwise (f := fun v : ℕ × ℕ => v.1%D) hm
    simpa only [phaseMass, phase_fiber, Finset.card_product] using h.symm
  · have h := Finset.sum_fiberwise_of_maps_to hm (fun v : ℕ × ℕ => v.1+v.2)
    simpa only [firstMoment, phase_fiber, product_moment] using h

private theorem fiber_at_sum {D c e : ℕ} (he : e%D = c%D) (L U : Finset ℕ) :
    (phaseRows D c L U).filter (fun v => v.1+v.2 = e) = sumRows L U e := by
  ext v
  simp only [phaseRows, sumRows, Finset.mem_filter]
  constructor
  · exact fun ⟨⟨hab,_⟩,hs⟩ => ⟨hab,hs⟩
  · exact fun ⟨hab,hs⟩ => ⟨⟨hab, hs ▸ he⟩,hs⟩

/-- The sum over the actual targets in a fixed continuation class has a one-sided product formula. -/
theorem sum_target_rows_eq_mass {D c : ℕ} (hD : 0<D) (L U S : Finset ℕ)
    (hclass : ∀ e ∈ S, e%D=c%D)
    (hcover : ∀ a ∈ L, ∀ g ∈ U, (a+g)%D=c%D → a+g ∈ S) :
    (∑ e ∈ S, (sumRows L U e).card) = phaseMass D c L U := by
  have hmap (v : ℕ × ℕ) (hv : v ∈ phaseRows D c L U) : v.1+v.2 ∈ S := by
    obtain ⟨hab,he⟩ := Finset.mem_filter.mp hv
    exact hcover _ (Finset.mem_product.mp hab).1 _ (Finset.mem_product.mp hab).2 he
  rw [(endpoint_moments hD c L U).1, Finset.card_eq_sum_card_fiberwise hmap]
  exact Finset.sum_congr rfl fun e he => congrArg Finset.card (fiber_at_sum (hclass e he) L U).symm

theorem target_above_block_average {D c K : ℕ} (hD : 0<D) (L U S : Finset ℕ)
    (hclass : ∀ e ∈ S, e%D=c%D)
    (hcover : ∀ a ∈ L, ∀ g ∈ U, (a+g)%D=c%D → a+g ∈ S)
    (hmass : S.card*K < phaseMass D c L U) :
    ∃ e ∈ S, K < (sumRows L U e).card := by
  by_contra! h
  have hh := Finset.sum_le_sum h
  rw [sum_target_rows_eq_mass hD L U S hclass hcover, Finset.sum_const, smul_eq_mul] at hh
  exact Nat.not_lt_of_ge hh hmass

/-- With two possible sums, the two one-sided moments determine each physical coefficient. -/
theorem two_target_moments {D c e : ℕ} (hD : 0 < D) (he : e%D = c%D)
    (L U : Finset ℕ)
    (hspan : ∀ v ∈ phaseRows D c L U, v.1+v.2=e ∨ v.1+v.2=e+D) :
    let lo := (sumRows L U e).card
    let hi := (sumRows L U (e+D)).card
    phaseMass D c L U = lo+hi ∧
    firstMoment D c L U = e*phaseMass D c L U + D*hi ∧
    firstMoment D c L U + D*lo = (e+D)*phaseMass D c L U := by
  dsimp only
  let P := phaseRows D c L U
  let s := fun v : ℕ × ℕ => v.1+v.2
  have h0 : P.filter (fun v => s v=e) = sumRows L U e := fiber_at_sum he L U
  have h1 : P.filter (fun v => ¬s v=e) = sumRows L U (e+D) := by
    rw [← fiber_at_sum (D := D) (c := c) (by simpa using he : (e+D)%D = c%D)]
    exact Finset.filter_congr fun v hv => by
      dsimp only [s]
      rcases hspan v hv with h | h
      · rw [h]
        exact ⟨fun hne => absurd rfl hne, fun heq _ => by linarith⟩
      · rw [h]
        exact ⟨fun _ => rfl, fun _ heq => by linarith⟩
  have ⟨hm, ht⟩ := endpoint_moments hD c L U
  have hcard := Finset.card_filter_add_card_filter_not (s := P) (fun v => s v=e)
  rw [h0,h1] at hcard
  have hmass := hm.trans hcard.symm
  have constant (n : ℕ) :
      (∑ v ∈ sumRows L U n, s v) = n*(sumRows L U n).card := by
    calc
      _ = ∑ _v ∈ sumRows L U n, n := Finset.sum_congr rfl fun _ h => (Finset.mem_filter.mp h).2
      _ = _ := by simp [Nat.mul_comm]
  have hsum := Finset.sum_filter_add_sum_filter_not P (fun v => s v=e) s
  rw [h0,h1,constant,constant] at hsum
  change firstMoment D c L U = ∑ v ∈ P, s v at ht
  rw [← hsum] at ht
  refine ⟨hmass, ?_, ?_⟩ <;> rw [hmass,ht] <;> ring

private theorem window_sums {X c : ℕ} (hX : 0 < X) (hc : c<X)
    {L U : Finset ℕ} (hl : L ⊆ Finset.Ico X (2*X)) (hu : U ⊆ Finset.Ico (8*X) (9*X))
    (v : ℕ × ℕ) (hv : v ∈ phaseRows X c L U) :
    v.1+v.2=9*X+c ∨ v.1+v.2=9*X+c+X := by
  obtain ⟨hpair,hm⟩ := Finset.mem_filter.mp hv
  obtain ⟨ha,hg⟩ := Finset.mem_product.mp hpair
  obtain ⟨ha1,ha2⟩ := Finset.mem_Ico.mp (hl ha)
  obtain ⟨hg1,hg2⟩ := Finset.mem_Ico.mp (hu hg)
  let n := v.1+v.2
  have hlo : 9 ≤ n/X := (Nat.le_div_iff_mul_le hX).mpr (by dsimp only [n]; linarith)
  have hhi : n/X < 11 := (Nat.div_lt_iff_lt_mul hX).mpr (by dsimp only [n]; linarith)
  have hr : n%X = c := hm.trans (Nat.mod_eq_of_lt hc)
  have h := Nat.mod_add_div n X
  rw [hr] at h
  rcases eq_or_lt_of_le hlo with hh | hlt
  · rw [← hh] at h
    left
    change n = 9*X+c
    rw [← h]; ring
  · have hh : n/X = 10 := le_antisymm (Nat.le_of_lt_succ hhi) (Nat.succ_le_of_lt hlt)
    rw [hh] at h
    right
    change n = 9*X+c+X
    rw [← h]; ring

theorem window_moments {X c : ℕ} (hX : 0<X) (hc : c<X) (L U : Finset ℕ)
    (hl : L ⊆ Finset.Ico X (2*X)) (hu : U ⊆ Finset.Ico (8*X) (9*X)) :
    let e := 9*X+c
    let M := phaseMass X c L U
    let T := firstMoment X c L U
    T = e*M + X*(sumRows L U (10*X+c)).card ∧
      T + X*(sumRows L U e).card = (10*X+c)*M := by
  have h := two_target_moments (e := 9*X+c) hX (by simp) L U (window_sums hX hc hl hu)
  simpa only [show 9*X+c+X = 10*X+c by ring] using h.2

open FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet (FTDMCodedSample)
open Goldbach.Research.FlickerFTDMTransmission (receive transmit timingTracks timingTracks_eq)

/-- Select from the full received samples using any decidable species, owner or timing filter. -/
def receivedWindow (A lo hi : ℕ) (select : FTDMCodedSample A → Bool) :=
  (Finset.Ico lo hi).filter fun n => select (receive A (transmit A (n/A) (n%A))) = true

theorem received_window_moments {A X c : ℕ} (hX : 0<X) (hc : c<X)
    (low high : FTDMCodedSample A → Bool) :
    let L := receivedWindow A X (2*X) low
    let U := receivedWindow A (8*X) (9*X) high
    let M := phaseMass X c L U
    let T := firstMoment X c L U
    T = (9*X+c)*M + X*(sumRows L U (10*X+c)).card ∧
      T + X*(sumRows L U (9*X+c)).card = (10*X+c)*M :=
  window_moments hX hc _ _ (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Project ordered pairs to distinct FTDM addresses on any specified lower selection. -/
theorem sum_rows_le_frame {A E : ℕ} (hA : 0<A) (L U R : Finset ℕ)
    (hl : ∀ a ∈ L, a.Prime) (hu : ∀ g ∈ U, g.Prime)
    (hpos : ∀ a ∈ L, ∀ g ∈ U, a+g=E → a≤g ∧ a∈R) :
    (sumRows L U E).card ≤ (frameWinners A E ∩ R).card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro v hv
    obtain ⟨hab,hs⟩ := Finset.mem_filter.mp hv
    obtain ⟨ha,hg⟩ := Finset.mem_product.mp hab
    obtain ⟨hle,hR⟩ := hpos _ ha _ hg hs
    have hp := hl _ ha
    exact Finset.mem_inter.mpr ⟨(mem_frameWinners hA).mpr
      ⟨⟨hp.two_le, (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)⟩, hp,
        (by simpa only [show E-v.1=v.2 by rw [← hs, Nat.add_sub_cancel_left]] using hu _ hg)⟩, hR⟩
  · rintro ⟨a,g⟩ h ⟨b,j⟩ h' hab
    have hs := (Finset.mem_filter.mp h).2
    have ht := (Finset.mem_filter.mp h').2
    change a+g=E at hs
    change b+j=E at ht
    change a=b at hab
    exact Prod.ext hab (Nat.add_left_cancel (by rw [← hab] at ht; exact hs.trans ht.symm))

/-- For every member of the selected progression, these pairs live inside the primorial child. -/
theorem window_rows_le_family_child {A X t : ℕ} (hA : 0<A) (hx : 4*510510 < X)
    (L U : Finset ℕ) (hl : ∀ a ∈ L, X≤a ∧ a<2*X ∧ a.Prime)
    (hu : ∀ g ∈ U, 8*X≤g ∧ g<9*X ∧ g.Prime) :
    (sumRows L U (familyTarget t)).card ≤ (frameWinners A (familyTarget t) ∩ lowerChild t).card := by
  apply sum_rows_le_frame hA L U _ (fun a ha => (hl a ha).2.2) (fun g hg => (hu g hg).2.2)
  intro a ha g hg hs
  obtain ⟨hal,hah,hp⟩ := hl _ ha
  obtain ⟨hgl,_,hq⟩ := hu _ hg
  have hcut := (aligned_cut_bounds t).1
  have hca : a < childEnd t := by
    have h1 : 4 * childEnd t = 4 * 510510 * (familyTarget t / (4 * 510510)) := by
      rw [hcut, Nat.div_div_eq_div_mul]; ring
    have h2 := Nat.div_add_mod (familyTarget t) (4 * 510510)
    have h3 := Nat.mod_lt (familyTarget t) (by norm_num : 0 < 4 * 510510)
    rw [← h1] at h2
    linarith
  have pmod {p : ℕ} (h : p.Prime) (hh : 3<p) : p%6=1 ∨ p%6=5 := by
    have ho := h.eq_two_or_odd.resolve_left (fun he => by linarith : p≠2)
    have h3 : ¬3 ∣ p := fun h3 => (fun he => by linarith : p≠3) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three h).mp h3).symm
    have hm2 : (p % 6) % 2 = 1 := (Nat.mod_mod_of_dvd p ⟨3, rfl⟩).trans ho
    have hm3 : (p % 6) % 3 ≠ 0 := fun hz => h3 (Nat.dvd_of_mod_eq_zero ((Nat.mod_mod_of_dvd p ⟨2, rfl⟩).symm.trans hz))
    have hlt6 := Nat.mod_lt p (by norm_num : 0 < 6)
    generalize hr : p % 6 = r at hlt6 hm2 hm3
    interval_cases r <;> simp_all
  have hrail : familyTarget t % 6 = 2 := by
    unfold familyTarget
    rw [show 7292 + 37777740 * t = 6 * (1215 + 6296290 * t) + 2 by ring, Nat.mul_add_mod]
  have ha6 := pmod hp (by linarith)
  have hg6 := pmod hq (by linarith)
  have hsum6 : (a % 6 + g % 6) % 6 = 2 := by rw [← Nat.add_mod, hs, hrail]
  have ha1 : a % 6 = 1 := by
    rcases ha6 with h | h <;> rcases hg6 with hg | hg <;> rw [h, hg] at hsum6 <;>
      first | exact h | norm_num at hsum6
  exact ⟨by linarith, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by linarith,hca⟩,ha1⟩⟩

open SquareTailCoverage (primeMask primeMask_bit)
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover (ResidualMidpoint)

/-- Both windows retain every address whose square-root prime mask fires, including prime selves. -/
def primeWindow (lo hi : ℕ) : Finset ℕ :=
  (Finset.Ico lo hi).filter (fun n => (primeMask (hi-1)).testBit n = true)

theorem mem_primeWindow {lo hi n : ℕ} :
    n ∈ primeWindow lo hi ↔ lo≤n ∧ n<hi ∧ n.Prime := by
  simp only [primeWindow, Finset.mem_filter, Finset.mem_Ico, primeMask_bit]
  constructor
  · exact fun ⟨⟨hl,hh⟩,_,hp⟩ => ⟨hl,hh,hp⟩
  · exact fun ⟨hl,hh,hp⟩ => ⟨⟨hl,hh⟩,Nat.le_sub_one_of_lt hh,hp⟩

theorem primeWindow_eq_received_track (A lo hi : ℕ) (hl : 1≤lo)
    (ps : ExactSpecies.PseudoExactSpeciesDefinitions.PseudoSpecies9) :
    primeWindow lo hi = (timingTracks A (Finset.Ico lo hi) ps).1 := by
  rw [timingTracks_eq _ (fun _ h => hl.trans (Finset.mem_Ico.mp h).1)]
  ext n
  simp only [mem_primeWindow, Finset.mem_filter, Finset.mem_Ico, and_assoc]

private theorem factor_blocks_translate {d n : ℕ} (hd : 2≤d) (hn : d<n) (h : d∣n) :
    ¬n.Prime := fun hp => by
  rcases hp.eq_one_or_self_of_dvd d h with he|he <;> linarith

/-- A fixed low-sum width c can be completely covered by inherited sources at unbounded X. -/
theorem empty_edge_coefficient {X c : ℕ} (hc : 3≤c) (hx : c<X)
    (hd : ∀ d, 2≤d → d≤c → d∣X) :
    sumRows (primeWindow X (2*X)) (primeWindow (8*X) (9*X)) (9*X+c) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hab,hs⟩ := Finset.mem_filter.mp hv
  obtain ⟨ha,hg⟩ := Finset.mem_product.mp hab
  obtain ⟨hal,_,hp⟩ := mem_primeWindow.mp ha
  obtain ⟨hgl,_,hq⟩ := mem_primeWindow.mp hg
  let i := v.1-X
  let j := v.2-8*X
  have ha' : v.1=X+i := (Nat.add_sub_of_le hal).symm
  have hg' : v.2=8*X+j := (Nat.add_sub_of_le hgl).symm
  have hij : i+j=c := Nat.add_left_cancel (show 9*X+(i+j)=9*X+c by
    rw [ha', hg'] at hs
    calc 9*X+(i+j) = X+i+(8*X+j) := by ring
      _ = 9*X+c := hs)
  by_cases hi : (2 ≤ i)
  · have hdiv : i ∣ v.1 := by rw [ha']; exact dvd_add (hd i hi (by linarith)) (dvd_refl i)
    exact factor_blocks_translate hi (by linarith : i<v.1) hdiv hp
  · have hj : 2 ≤ j := by linarith [Nat.le_of_lt_succ (Nat.lt_of_not_ge hi)]
    have hdiv : j ∣ v.2 := by rw [hg']; exact dvd_add (dvd_mul_of_dvd_right (hd j hj (by linarith)) 8) (dvd_refl j)
    exact factor_blocks_translate hj (by linarith : j<v.2)
      hdiv hq

theorem empty_edge_on_family {k : ℕ} (hk : 0<k) (hd : Nat.factorial 7292 ∣ k) :
    let X := 37777740*k
    sumRows (primeWindow X (2*X)) (primeWindow (8*X) (9*X)) (familyTarget (9*k)) = ∅ := by
  intro X
  have he : familyTarget (9*k)=9*X+7292 := by unfold familyTarget X; ring
  rw [he]
  apply empty_edge_coefficient (by norm_num) (by dsimp only [X]; linarith [Nat.succ_le_of_lt hk])
  intro d h2 hle
  exact (Nat.dvd_factorial (by linarith) hle).trans (hd.trans (dvd_mul_left k 37777740))

def centeredWidth (W E : ℕ) := W*(E/(10*W))

/-- The upper coefficient uses precisely the lower slots with a borrow.
Its available interval grows when the primorial width W is held fixed. -/
theorem centered_window_geometry {W E : ℕ} (hW : 0<W) (hE : 200*W≤E) :
    let X := centeredWidth W E
    let c := E-10*X
    0<X ∧ 2*c<X ∧ E=10*X+c ∧
      ∀ s<X, (E-(X+s) ∈ Finset.Ico (8*X) (9*X) ↔ c<s) := by
  intro X c
  have hd : 0<10*W := by linarith
  have hx : 10*X=10*W*(E/(10*W)) := by dsimp [X,centeredWidth]; ring
  have hr := Nat.mod_lt E hd
  have htotal := Nat.mod_add_div E (10*W)
  have hq : 20 ≤ E/(10*W) := (Nat.le_div_iff_mul_le hd).mpr (by linarith)
  have hl := Nat.mul_le_mul_left W hq
  change W*20 ≤ X at hl
  rw [← hx] at htotal
  have hc_eq : c = E % (10*W) :=
    (congrArg (· - 10*X) htotal.symm).trans (Nat.add_sub_cancel _ _)
  have hE_eq : E = 10*X+c :=
    htotal.symm.trans (by rw [hc_eq]; exact Nat.add_comm _ _)
  refine ⟨by linarith, by linarith, hE_eq, ?_⟩
  intro s hs
  rw [Finset.mem_Ico]
  have hle : X+s ≤ E := by linarith
  have hsub := Nat.sub_add_cancel hle
  constructor
  · rintro ⟨_, hhi⟩
    linarith
  · intro hcs
    exact ⟨by linarith, by linarith⟩

/-- Interior endpoint windows for a block lie in the recentered windows at their own sum. -/
theorem interior_pair_in_centered_windows {W X a g : ℕ} (hW : 0<W)
    (ha : X+10*W≤a) (ha' : a+10*W≤2*X) (hg : 8*X≤g) (hg' : g<9*X) :
    let Y := centeredWidth W (a+g)
    a ∈ Finset.Ico Y (2*Y) ∧ g ∈ Finset.Ico (8*Y) (9*Y) := by
  intro Y
  have hy : 10*Y=10*W*((a+g)/(10*W)) := by dsimp [Y,centeredWidth]; ring
  have hr := Nat.mod_lt (a+g) (show 0<10*W by linarith)
  have htot := Nat.mod_add_div (a+g) (10*W)
  rw [← hy] at htot
  have h0 := Nat.zero_le ((a+g)%(10*W))
  simp only [Finset.mem_Ico]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- A strict first-moment excess certifies the supplied target from its two independent windows. -/
def centeredMargin (W E : ℕ) : Prop :=
  let X := centeredWidth W E
  let c := E-10*X
  let L := primeWindow X (2*X)
  let U := primeWindow (8*X) (9*X)
  (9*X+c)*phaseMass X c L U < firstMoment X c L U

theorem centered_margin_iff_window_pair {W E : ℕ} (hW : 0<W) (hE : 200*W≤E) :
    let X := centeredWidth W E
    centeredMargin W E ↔ (sumRows (primeWindow X (2*X)) (primeWindow (8*X) (9*X)) E).Nonempty := by
  intro X
  let c := E-10*X
  let L := primeWindow X (2*X)
  let U := primeWindow (8*X) (9*X)
  obtain ⟨hx,hc,he,_⟩ := centered_window_geometry hW hE
  change E=10*X+c at he
  have h := (window_moments (X := X) (c := c) hx (by dsimp only [c,X]; linarith) L U
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)).1
  rw [← he] at h
  change (9*X+c)*phaseMass X c L U < firstMoment X c L U ↔ _
  rw [h, ← Finset.card_pos]
  change _ ↔ 0 < (sumRows L U E).card
  constructor
  · intro hpos
    by_contra! hz
    have hzero : (sumRows L U E).card=0 := Nat.eq_zero_of_le_zero hz
    simp [hzero] at hpos
  · intro hpos
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (show 0<X from hx) hpos)

theorem goldbach_of_centered_margin {W E : ℕ} (hW : 0<W) (hE : 200*W≤E)
    (hm : centeredMargin W E) : Nonempty (GoldbachPrimePair E) := by
  obtain ⟨⟨a,g⟩,hh⟩ := (centered_margin_iff_window_pair hW hE).mp hm
  obtain ⟨hab,hs⟩ := Finset.mem_filter.mp hh
  obtain ⟨_,hah,hp⟩ := mem_primeWindow.mp (Finset.mem_product.mp hab).1
  obtain ⟨hgl,_,hq⟩ := mem_primeWindow.mp (Finset.mem_product.mp hab).2
  exact ⟨⟨a,g,hp,hq,by linarith,hs⟩⟩

/-- Target-specific MUR input to the verified prefix and the original all-even capstone. -/
theorem binary_goldbach_of_centered_margins
    (h : ∀ M, 2097152<M → ResidualMidpoint M →
      ∃ W, 0<W ∧ 200*W≤2*M ∧ centeredMargin W (2*M)) :
    ∀ E : ℕ, 4≤E → E%2=0 → Nonempty (GoldbachPrimePair E) := by
  apply SquareTailCoverage.binary_goldbach_from_activation_above_2097152
  intro M hM hres
  obtain ⟨W,hW,hsize,hm⟩ := h M hM hres
  exact (WaveActivation.midpointWaveActivation_iff_goldbachPrimePair (by linarith)).mpr
    (goldbach_of_centered_margin hW hsize hm)

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.ProgressionTargetMoments
