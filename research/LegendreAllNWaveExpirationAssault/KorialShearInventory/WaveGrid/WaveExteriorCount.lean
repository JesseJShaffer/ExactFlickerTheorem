import WaveExterior
import WaveRadii
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open CubicRSCTrapezoidGrammar
variable {F : Finset ℕ} {y z R x U : ℕ}

def waveSupply (F : Finset ℕ) (z : ℕ) := F.filter (isZRough z)

def waveExterior (F : Finset ℕ) (z y R : ℕ) :=
  F.filter fun x => ∃ d ∈ Ioc z x.sqrt, exteriorDigit z y R x d

theorem waveExterior_mem : x ∈ waveExterior F z y R ↔
    x ∈ F ∧ ∃ d, exteriorDigit z y R x d := by
  rw [waveExterior,mem_filter]
  refine and_congr_right fun _ => ⟨fun ⟨d,_,hd⟩ => ⟨d,hd⟩,fun ⟨d,hd⟩ => ⟨d,?_,hd⟩⟩
  exact mem_Ioc.mpr ⟨hd.1,Nat.le_sqrt.mpr ((Nat.mul_le_mul_left d hd.2.1).trans_eq
    (Nat.mul_div_cancel' hd.2.2.1))⟩

theorem waveExterior_columns (hz : 1 ≤ z) (hu : U < (z+1)^3) (ht : ∀ x ∈ F, x ≤ U) :
    (waveExterior F z y R).card =
      ∑ d ∈ Ioc z U.sqrt, (F.filter fun x => exteriorDigit z y R x d).card := by
  let A := fun d => F.filter fun x => exteriorDigit z y R x d
  have he : waveExterior F z y R = (Ioc z U.sqrt).biUnion A := by
    ext x
    rw [waveExterior_mem,mem_biUnion]
    constructor
    · rintro ⟨hx,d,hd⟩
      have hs := (Nat.mul_le_mul_left d hd.2.1).trans_eq (Nat.mul_div_cancel' hd.2.2.1)
      exact ⟨d,mem_Ioc.mpr ⟨hd.1,Nat.le_sqrt.mpr (hs.trans (ht _ hx))⟩,mem_filter.mpr ⟨hx,hd⟩⟩
    · rintro ⟨d,_,h⟩
      exact ⟨(mem_filter.mp h).1,d,(mem_filter.mp h).2⟩
  rw [he,card_biUnion]
  intro d _ e _ hne
  apply disjoint_left.mpr
  intro x hd he'
  obtain ⟨hf,h⟩ := mem_filter.mp hd
  exact hne (exterior_unique hz ((ht _ hf).trans_lt hu) h (mem_filter.mp he').2)

theorem waveExterior_balance (hz : 1 ≤ z) (hy : y ≤ z) (hl : ∀ x ∈ F, z < x) :
    (waveExterior F z y R).card + (F.filter Nat.Prime).card =
      (waveSupply F z).card + (waveExterior F z y R \ waveSupply F z).card := by
  let E := waveExterior F z y R
  let P := F.filter Nat.Prime
  have hd : Disjoint E P := by
    refine disjoint_left.mpr fun x he hp => ?_
    obtain ⟨_,d,h⟩ := waveExterior_mem.mp he
    exact exterior_misses_prime hz h (mem_filter.mp hp).2
  have hb : waveSupply F z ⊆ E ∪ P := by
    intro x hx
    obtain ⟨hf,hs⟩ := mem_filter.mp hx
    by_cases hp : x.Prime
    · exact mem_union_right _ (mem_filter.mpr ⟨hf,hp⟩)
    exact mem_union_left _ (waveExterior_mem.mpr ⟨hf,_,exterior_covered hy
      (hz.trans_lt (hl x hf)) hs hp⟩)
  have he : (E ∪ P) \ waveSupply F z = E \ waveSupply F z := by
    ext x
    rw [mem_sdiff,mem_sdiff,mem_union]
    refine ⟨fun ⟨h,hs⟩ => ⟨h.resolve_right fun hp => hs ?_,hs⟩,
      fun ⟨h,hs⟩ => ⟨Or.inl h,hs⟩⟩
    obtain ⟨hf,pp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hf,(waveGate_prime (R := 0) pp (hl _ hf)).1⟩
  rw [← card_union_of_disjoint hd,← he,add_comm (waveSupply F z).card,card_sdiff_add_card_eq_card hb]

theorem waveExterior_no_extra (hz : 1 ≤ z) (hy : 2 ≤ y) (hu : U < (z+1)^3)
    (ht : ∀ x ∈ F, x ≤ U) (hc : U.sqrt < (y+1)^3)
    (hr : U.sqrt ≤ (y+1)*(y+1+2*R)) :
    waveExterior F z y R ⊆ waveSupply F z := by
  intro x hx
  obtain ⟨hf,d,h⟩ := waveExterior_mem.mp hx
  have hs : d ≤ U.sqrt := Nat.le_sqrt.mpr
    (((Nat.mul_le_mul_left d h.2.1).trans_eq (Nat.mul_div_cancel' h.2.2.1)).trans (ht _ hf))
  refine mem_filter.mpr ⟨hf,(exterior_small_prime hz h ((ht _ hf).trans_lt hu)).mpr ?_⟩
  exact of_not_not fun hn => (waveGate_wall (hz.trans_lt h.1) hn hy
    (hs.trans_lt hc) h.2.2.2.1).not_ge (hs.trans hr)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
