import ContactScale
import ContactOwnerSplit
import ContactStackScale
import ContactFrameUnion
import ReciprocalPhaseDepth
import ExactSpecies.RSC_canonicalDefinitions
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open ExactSpecies.RSC_canonicalDefinitions

def contactRegisters (N : ℕ) := (contactWindow N).image indexedRSC5Of

def contactSpecies (N : ℕ) (I : IndexedRSC5Tuple) :=
  (contactWindow N).filter (fun x => indexedRSC5Of x = I)

def speciesExposure (N k : ℕ) :=
  frameExposure (contactRegisters N) (contactSpecies N) (phaseHead N) (contactTop N)
    (stackWidth N k) (stackDepth N k)

variable {N x k : ℕ} {I : IndexedRSC5Tuple}

/-- The two derived fields are reconstructed after pricing the independent five. -/
theorem contact_register_card (hl : 4000000000 ≤ Nat.log 2 N) :
    (contactRegisters N).card ≤ 1894^5 := by
  generalize hd : (1894:ℕ) = d
  let R := range d
  let Z := R ×ˢ R ×ˢ R ×ˢ R ×ˢ R
  let f : ℕ × ℕ × ℕ × ℕ × ℕ → IndexedRSC5Tuple :=
    fun (a,j,c,s,B) => ⟨a,j,j-s,c,c-s,s,B⟩
  have hs : contactRegisters N ⊆ Z.image f := by
    refine image_subset_iff.mpr ?_
    intro x hx
    unfold contactWindow rootWindow at hx
    rw [mem_filter] at hx
    have hu := phase_bank_depth hl hx.1 hx.2.1
    rw [hd] at hu
    have hp : 1 ≤ x := Nat.le_of_succ_le (shell_bounds hx.1).1
    have hw := (clock_bounds hp).trans_lt hu
    let I := indexedRSC5Of x
    have hh := indexedRSC5_omega_and_bigOmega_conservation hp
    have hj := hh.1
    have hc := hh.2.1
    have hj0 := hh.2.2.1
    have hc0 := hh.2.2.2.1
    rw [←hh.2.2.2.2.1] at hw
    rw [←hh.2.2.2.2.2.2] at hu
    have he : I.j0 + I.s = I.j := by rw [hj0,Nat.sub_add_cancel hj]
    refine mem_image.mpr ⟨(I.k,I.j,I.ell,I.s,I.B),?_,?_⟩
    · simp only [Z,R,mem_product,mem_range]
      unfold I at he ⊢
      exact ⟨by linarith only [hw],by linarith only [he,hc,hw],by linarith only [hw],
        by linarith only [hc,hw],by linarith only [hu]⟩
    · change IndexedRSC5Tuple.mk I.k I.j (I.j-I.s) I.ell (I.ell-I.s) I.s I.B = I
      rw [←hj0,←hc0]
  refine (card_le_card hs).trans (card_image_le.trans_eq ?_)
  simp only [Z,R,card_product,card_range]
  ring

theorem contact_species_fit (hl : 4000000000 ≤ Nat.log 2 N) (h : stackFits N k) :
    (contactRegisters N).card ≤ stackFrames N k := by
  have he : 64 ≤ stackIndex N k / 2 :=
    (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (prior_frame_room hl h).1
  exact (contact_register_card hl).trans ((show (1894:ℕ)^5 ≤ 2^64 by norm_num).trans
    (Nat.pow_le_pow_right (by norm_num) he))

theorem contact_species_pure (hx : x ∈ contactSpecies N I) (d : ℕ) :
    IsPurePk d x ↔ I.k = d ∧ I.j = 0 ∧ I.ell = 0 := by
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  have hp := Nat.le_of_succ_le (shell_bounds (mem_filter.mp hx).1).1
  subst I
  exact ⟨fun h => h.2,fun h => ⟨hp,h⟩⟩

theorem contact_species_union (N : ℕ) :
    (contactRegisters N).biUnion (contactSpecies N) = contactWindow N := by
  ext x
  constructor
  · intro hx
    obtain ⟨_,_,he⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp he).1
  · intro hx
    exact mem_biUnion.mpr ⟨indexedRSC5Of x,mem_image_of_mem _ hx,mem_filter.mpr ⟨hx,rfl⟩⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
