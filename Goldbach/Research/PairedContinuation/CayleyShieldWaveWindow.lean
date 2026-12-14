import Goldbach.Research.PairedContinuation.CayleyShieldPromotion
import Goldbach.Research.ProofPathChecks.SixRailWaveSync
import Goldbach.Research.TwinGoldbachTransfer
import LegendreClosure.Gate1WPhaseTemplates
import Mathlib.Data.Nat.Periodic

/-! A full endpoint wavelength and the corresponding double-wavelength target stride. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CayleyShieldWaveWindow

open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (primorialUpTo primorialUpTo_pos derivedGeneratorFinset prime_dvd_primorialUpTo_iff
   mem_derivedGeneratorFinset_iff_prime)
open LegendreClosure.Gate1WPhaseTemplates
  (wAdmissiblePhases unitCarrier wAdmissiblePhases_card_squarefree_prod)
open TwinGoldbachTransfer (cleared sourceHits tail_survivors_eq)
open FlickerFTDMTransmission (frameWinners)
open ForwardBitmapStepping (mem_frameWinners)

/-- Greatest prime p for which the physical half [1,M] holds a full p# wave. -/
def fittingCutoff (M : ℕ) : ℕ :=
  Nat.findGreatest (fun p => p.Prime ∧ primorialUpTo p ≤ M) M

theorem fittingCutoff_spec {M : ℕ} (hM : 2 ≤ M) :
    (fittingCutoff M).Prime ∧ primorialUpTo (fittingCutoff M) ≤ M ∧
    ∀ p, p.Prime → primorialUpTo p ≤ M → p ≤ fittingCutoff M := by
  have two : primorialUpTo 2 = 2 := rfl
  have initial : Nat.Prime 2 ∧ primorialUpTo 2 ≤ M := ⟨Nat.prime_two,two ▸ hM⟩
  obtain ⟨hp,hfit⟩ := Nat.findGreatest_spec (P := fun p : ℕ => p.Prime ∧ primorialUpTo p ≤ M) hM initial
  refine ⟨hp,hfit,?_⟩
  intro p hpp hW
  have hd := (prime_dvd_primorialUpTo_iff hpp).mpr (le_refl p)
  exact Nat.le_findGreatest ((Nat.le_of_dvd (primorialUpTo_pos p) hd).trans hW) ⟨hpp,hW⟩

def rawWindow (W E L : ℕ) : Finset ℕ :=
  (Finset.Ico L (L+W)).filter fun a => a.Coprime W ∧ (E-a).Coprime W

private theorem oppositeDvd {x y d : ℕ} (h : d ∣ x+y) : d ∣ x ↔ d ∣ y :=
  ⟨fun hx => (Nat.dvd_add_right hx).mp h,fun hy => (Nat.dvd_add_left hy).mp h⟩

private theorem oppositeCoprime {x y W : ℕ} (h : W ∣ x+y) : x.Coprime W ↔ y.Coprime W := by
  rw [← not_iff_not, Nat.Prime.not_coprime_iff_dvd, Nat.Prime.not_coprime_iff_dvd]
  constructor
  · rintro ⟨p,hp,hx,hw⟩
    exact ⟨p,hp,(oppositeDvd (hw.trans h)).mp hx,hw⟩
  · rintro ⟨p,hp,hy,hw⟩
    exact ⟨p,hp,(oppositeDvd (hw.trans h)).mpr hy,hw⟩

/-- Gate 1's prime-product count on an actual reflected interval, at any
starting phase for which the upper subtraction is physical. -/
theorem fullWaveCount (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (E L : ℕ)
    (hclip : L+(∏ p ∈ P, p) ≤ E+1) :
    (rawWindow (∏ p ∈ P, p) E L).card =
      ∏ p ∈ P, (if p ∣ E then p-1 else p-2) := by
  let W := ∏ p ∈ P, p
  let g := E*(W-1)
  have hpos : 0 < W := Finset.prod_pos fun p h => (hp p h).pos
  have hsum : g+E = E*W := by
    calc g+E = E*((W-1)+1) := by dsimp [g]; ring
         _ = E*W := by rw [Nat.sub_add_cancel hpos]
  have per : Function.Periodic (fun a : ℕ => a.Coprime W ∧ (a+g).Coprime W) W := by
    intro a
    dsimp only
    rw [Nat.add_right_comm a W g, Nat.coprime_add_self_left, Nat.coprime_add_self_left]
  have carrier : rawWindow W E L = (Finset.Ico L (L+W)).filter
      (fun a => a.Coprime W ∧ (a+g).Coprime W) := by
    apply Finset.filter_congr
    intro a ha
    have hh := (Finset.mem_Ico.mp ha).2
    change L+W ≤ E+1 at hclip
    have haE : a ≤ E := Nat.le_of_lt_succ (lt_of_lt_of_le hh hclip)
    have eqn : (E-a)+(a+g)=E*W := by
      rw [← Nat.add_assoc (E-a) a g, Nat.sub_add_cancel haE, Nat.add_comm E g, hsum]
    exact and_congr_right' (oppositeCoprime (eqn ▸ dvd_mul_left W E))
  have phases : (Finset.range W).filter (fun a => a.Coprime W ∧ (a+g).Coprime W) =
      wAdmissiblePhases W g := by ext a; simp [wAdmissiblePhases,unitCarrier,and_assoc]
  change (rawWindow W E L).card = _
  rw [carrier, Nat.filter_Ico_card_eq_of_periodic L W _ per, Nat.count_eq_card_filter_range, phases,
    wAdmissiblePhases_card_squarefree_prod P hp g]
  apply Finset.prod_congr rfl
  intro p h
  have hw : p ∣ W := Finset.dvd_prod_of_mem id h
  simp only [oppositeDvd (hsum ▸ hw.trans (dvd_mul_left W E))]

/-- Any k complete consecutive wavelengths have exactly k times the raw
population at this target. Each endpoint still uses the same anchor W. -/
theorem fullWavesCount (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (E L k : ℕ)
    (hclip : L+k*(∏ p ∈ P, p) ≤ E+1) :
    let W := ∏ p ∈ P, p
    ((Finset.Ico L (L+k*W)).filter (fun a => a.Coprime W ∧ (E-a).Coprime W)).card =
      k * ∏ p ∈ P, (if p ∣ E then p-1 else p-2) := by
  let W := ∏ p ∈ P, p
  dsimp only
  induction k with
  | zero => simp
  | succ k ih =>
    change L+(k+1)*W ≤ E+1 at hclip
    change ((Finset.Ico L (L+(k+1)*W)).filter _).card = (k+1)*_
    rw [Nat.succ_mul, ← Nat.add_assoc] at hclip ⊢
    rw [← Finset.Ico_union_Ico_eq_Ico (b := L+k*W)
          (Nat.le_add_right L (k*W)) (Nat.le_add_right (L+k*W) W),
        Finset.filter_union, Finset.card_union_of_disjoint
          (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _))]
    have hfirst := ih ((Nat.le_add_right (L+k*W) W).trans hclip)
    have hlast := fullWaveCount P hp E (L+k*W) hclip
    rw [hfirst, Nat.succ_mul]
    exact congrArg (_ + ·) hlast

/-- A complete raw wave of an even target always has a positive population. -/
theorem fullWaveNonempty (z M L : ℕ) (hclip : L+primorialUpTo z ≤ 2*M+1) :
    (rawWindow (primorialUpTo z) (2*M) L).Nonempty := by
  apply Finset.card_pos.mp
  rw [primorialUpTo, fullWaveCount _ (fun p hp => (mem_derivedGeneratorFinset_iff_prime.mp hp).2)
    (2*M) L hclip]
  apply Finset.prod_pos
  intro p hp
  have hpp := (mem_derivedGeneratorFinset_iff_prime.mp hp).2
  split_ifs with hd
  · exact Nat.sub_pos_of_lt hpp.one_lt
  · have hne : p ≠ 2 := fun he => hd (he ▸ dvd_mul_right 2 M)
    exact Nat.sub_pos_of_lt (lt_of_le_of_ne hpp.two_le hne.symm)

/-- At fixed radius, increasing the midpoint by k waves advances the target
by 2k waves. Both translated endpoint masks are retained past the prefix seeds. -/
theorem doubledWaveTransport {M r z : ℕ} (hr : r ≤ M) (hl : 2 ≤ M-r) (hz : z < M-r)
    (k : ℕ) :
    let W := primorialUpTo z
    2*(M+k*W) = 2*M+k*(2*W) ∧
    (earlierOwnersClear W (z+1) ((M+k*W)-r) ↔ earlierOwnersClear W (z+1) (M-r)) ∧
    (earlierOwnersClear W (z+1) (M+k*W+r) ↔ earlierOwnersClear W (z+1) (M+r)) := by
  dsimp only
  have hm : M-r ≤ 2*M/2 := by
    rw [Nat.mul_div_cancel_left M Nat.zero_lt_two]
    exact Nat.sub_le M r
  have replay := CayleyShieldCensus.reflectedCosetReplay (E := 2*M) hl hm hz k k
  dsimp only at replay
  rw [Nat.add_mul] at replay
  have upper : 2*M+(k*primorialUpTo z+k*primorialUpTo z)-(M-r+k*primorialUpTo z) =
      M+k*primorialUpTo z+r := by
    apply Nat.sub_eq_of_eq_add
    calc 2*M+(k*primorialUpTo z+k*primorialUpTo z)
        = M+(M-r+r)+(k*primorialUpTo z+k*primorialUpTo z) := by
            rw [Nat.sub_add_cancel hr, Nat.two_mul M]
      _ = M+k*primorialUpTo z+r+(M-r+k*primorialUpTo z) := by ring
  have hsub : 2*M-(M-r) = M+r := by
    apply Nat.sub_eq_of_eq_add
    calc 2*M = M+(M-r+r) := by rw [Nat.sub_add_cancel hr, Nat.two_mul M]
         _ = M+r+(M-r) := by ring
  rw [upper, hsub,
    show M-r+k*primorialUpTo z = M+k*primorialUpTo z-r from (Nat.sub_add_comm hr).symm] at replay
  exact ⟨by ring,replay⟩

/-- As the target moves by 2W at fixed r, the incoming source strikes the
two midpoint phases kW = -M ± r. -/
theorem centeredStrikes {M r : ℕ} (hr : r ≤ M) (q W k : ℕ) :
    (q ∣ M+k*W-r ∨ q ∣ M+k*W+r) ↔
      (k : ZMod q)*W = -(M : ZMod q)+r ∨ (k : ZMod q)*W = -(M : ZMod q)-r := by
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  push_cast [Nat.cast_sub (hr.trans (Nat.le_add_right M (k*W)))]
  constructor <;> rintro (h | h)
  · left; linear_combination h
  · right; linear_combination h
  · left; linear_combination h
  · right; linear_combination h

/-- Use every physical radius in the chosen wave. Clip the lower endpoint at
two, restore prime seeds through the proper pulse convention, and test the
remaining owners through the square root of the largest endpoint on this tile. -/
theorem centeredWindowWinners {W M : ℕ} (hW : 0 < W) (z waves : ℕ) :
    let L := max 2 (M+1-waves*W)
    let R := Finset.Ico L (M+1)
    let H := 2*M-L
    let V := cleared W z R id (fun a => 2*M-a)
    V \ (derivedGeneratorFinset H.sqrt \ derivedGeneratorFinset z).biUnion
      (sourceHits W V id (fun a => 2*M-a)) = R ∩ frameWinners W (2*M) := by
  dsimp only
  rw [tail_survivors_eq]
  · ext a
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_Ico, mem_frameWinners hW, id_eq]
    constructor
    · rintro ⟨hb,hp,hq⟩
      exact ⟨hb,⟨(le_max_left _ _).trans hb.1,
        by rw [Nat.mul_div_cancel_left M Nat.zero_lt_two]; exact Nat.le_of_lt_succ hb.2⟩,hp,hq⟩
    · rintro ⟨hb,_,hp,hq⟩
      exact ⟨hb,hp,hq⟩
  · intro a ha
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp ha
    simp only [id_eq]
    have h2a : 2 ≤ a := (le_max_left _ _).trans hl
    have haM : a ≤ M := Nat.le_of_lt_succ hu
    have haU : a ≤ 2*M-a :=
      Nat.le_sub_of_add_le (by rw [Nat.two_mul M]; exact Nat.add_le_add haM haM)
    have hU : 2*M-a ≤ 2*M-max 2 (M+1-waves*W) := Nat.sub_le_sub_left hl (2*M)
    exact ⟨⟨h2a, haU.trans hU⟩, ⟨h2a.trans haU, hU⟩⟩

/-- A pointwise two-wavelength criterion on the largest fitting primorial.
The tail counts distinct physical rows struck on either endpoint. -/
theorem twoWaveCriterion (M : ℕ) :
    let z := fittingCutoff M
    let W := primorialUpTo z
    let L := max 2 (M+1-2*W)
    let R := Finset.Ico L (M+1)
    let V := cleared W z R id (fun a => 2*M-a)
    let D := derivedGeneratorFinset (2*M-L).sqrt \ derivedGeneratorFinset z
    (R ∩ frameWinners W (2*M)).Nonempty ↔
      (D.biUnion (sourceHits W V id (fun a => 2*M-a))).card < V.card := by
  intro z W L R V D
  have sub : D.biUnion (sourceHits W V id (fun a => 2*M-a)) ⊆ V := by
    intro a ha
    obtain ⟨q,_,hh⟩ := Finset.mem_biUnion.mp ha
    exact (Finset.mem_filter.mp hh).1
  rw [← centeredWindowWinners (M := M) (primorialUpTo_pos z) z 2, ← Finset.card_pos,
      Finset.card_sdiff_of_subset sub, Nat.sub_pos_iff_lt]

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CayleyShieldWaveWindow
