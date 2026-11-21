import Goldbach.Research.ProofPathChecks.ProgressionTargetMoments

/-! The competing sum has a bounded primorial residue window at every centered target.
At W = 3# the six constants depend only on the target rail. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.CenteredCompetingCap

open Goldbach.Research.ProofPathChecks.ProgressionTargetMoments
open Goldbach.Research.MURTargetSums (sumRows)
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover (ResidualMidpoint)

def edgeSlots (W c : ℕ) := (Finset.range (c+1)).filter fun s =>
  s.Coprime W ∧ (c-s).Coprime W

/-- Each low-sum pair injects into an offset for which both primorial residues are units. -/
theorem competing_count_le_unit_slots {W X c : ℕ} (hW : 0<W) (hX : W<X) (hd : W∣X) :
    (sumRows (primeWindow X (2*X)) (primeWindow (8*X) (9*X)) (9*X+c)).card ≤
      (edgeSlots W c).card := by
  have cop {n : ℕ} (hp : n.Prime) (hn : W<n) : n.Coprime W :=
    hp.coprime_iff_not_dvd.mpr (fun h => (not_le.mpr hn) (Nat.le_of_dvd hW h))
  apply Finset.card_le_card_of_injOn (fun v : ℕ × ℕ => v.1-X)
  · intro v hv
    obtain ⟨hab,hs⟩ := Finset.mem_filter.mp hv
    obtain ⟨ha,hg⟩ := Finset.mem_product.mp hab
    obtain ⟨hal,_,hp⟩ := mem_primeWindow.mp ha
    obtain ⟨hgl,_,hq⟩ := mem_primeWindow.mp hg
    let s := v.1-X
    have hb : v.1=X+s := by dsimp [s]; omega
    have ht : v.2=8*X+(c-s) := by omega
    have hlc := cop hp (by omega : W<v.1)
    have huc := cop hq (by omega : W<v.2)
    rw [hb] at hlc
    rw [ht] at huc
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (show s<c+1 by omega),
      (Nat.add_coprime_iff_right hd).mp hlc,
      (Nat.add_coprime_iff_right (dvd_mul_of_dvd_right hd 8)).mp huc⟩
  · rintro ⟨a,g⟩ h ⟨b,j⟩ h' hsame
    obtain ⟨hab,hs⟩ := Finset.mem_filter.mp h
    obtain ⟨hbj,ht⟩ := Finset.mem_filter.mp h'
    have ha := (mem_primeWindow.mp (Finset.mem_product.mp hab).1).1
    have hb := (mem_primeWindow.mp (Finset.mem_product.mp hbj).1).1
    change X≤a at ha
    change X≤b at hb
    change a-X=b-X at hsame
    change a+g=9*X+c at hs
    change b+j=9*X+c at ht
    exact Prod.ext (by omega) (by omega)

def centeredMass (W E : ℕ) :=
  let X := centeredWidth W E
  phaseMass X (E-10*X) (primeWindow X (2*X)) (primeWindow (8*X) (9*X))

theorem centered_margin_of_unit_cap {W E : ℕ} (hW : 0<W) (he : 200*W≤E)
    (hs : (edgeSlots W (E-10*centeredWidth W E)).card < centeredMass W E) :
    centeredMargin W E := by
  let X := centeredWidth W E
  let c := E-10*X
  let L := primeWindow X (2*X)
  let U := primeWindow (8*X) (9*X)
  obtain ⟨hx,hc,_,_⟩ := centered_window_geometry hW he
  have hdiv : W∣X := dvd_mul_right W _
  have hq : 20 ≤ E/(10*W) := (Nat.le_div_iff_mul_le (by omega : 0<10*W)).mpr (by omega)
  have hw := Nat.mul_le_mul_left W hq
  change W*20≤X at hw
  have hcap := competing_count_le_unit_slots (c := c) hW (by omega : W<X) hdiv
  have hlow : (sumRows L U (9*X+c)).card < phaseMass X c L U := hcap.trans_lt hs
  have hm := (window_moments (X := X) (c := c) hx (by dsimp only [X,c]; omega) L U
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)).2
  change (9*X+c)*phaseMass X c L U < firstMoment X c L U
  have hlt := Nat.mul_lt_mul_of_pos_left hlow (show 0<X from hx)
  rw [show 10*X+c=(9*X+c)+X by omega, Nat.add_mul] at hm
  omega

def railCap6 (E : ℕ) : ℕ :=
  match E%12 with
  | 0 => 16
  | 2 => 9
  | 4 => 8
  | 6 => 18
  | 8 => 10
  | 10 => 9
  | _ => 0

private theorem finite_rail_cap :
    ∀ i : Fin 60, i.val%2=0 → (edgeSlots 6 i.val).card ≤ railCap6 i.val := by decide +kernel

theorem centered_six_rail_cap {E : ℕ} (he : E%2=0) :
    (edgeSlots 6 (E-10*centeredWidth 6 E)).card ≤ railCap6 E := by
  let c := E-10*centeredWidth 6 E
  have hr : c = E%60 := by dsimp [c,centeredWidth]; omega
  have hc : c<60 := hr ▸ Nat.mod_lt E (by decide)
  have hrail : c%12=E%12 := by omega
  change (edgeSlots 6 c).card ≤ railCap6 E
  have h := finite_rail_cap ⟨c,hc⟩ (by dsimp; omega)
  change (edgeSlots 6 c).card ≤ railCap6 c at h
  simpa only [railCap6, hrail] using h

open Goldbach.OtherLocalLawsAndLimits (isPrimeSqrtExec isPrimeSqrtExec_eq_true_iff_prime)

private theorem empty_center_scan :
    (List.range 99).all (fun j => !(isPrimeSqrtExec (213+j) && isPrimeSqrtExec (1616-(213+j)))) =
      true := rfl

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 8192 in
/-- The 3-seed settles an actual target where the centered prime windows are empty. -/
theorem centered_miss_and_seed_at_1616 :
    ¬centeredMargin 6 1616 ∧ ∃ G : GoldbachPrimePair 1616, G.p₁=3 ∧ G.p₂=1613 := by
  constructor
  · intro hm
    obtain ⟨⟨a,g⟩,hh⟩ := (centered_margin_iff_window_pair (by decide : 0<6)
      (by decide : 200*6≤1616)).mp hm
    obtain ⟨hab,hs⟩ := Finset.mem_filter.mp hh
    obtain ⟨ha,hg⟩ := Finset.mem_product.mp hab
    obtain ⟨_,ha',hp⟩ := mem_primeWindow.mp ha
    obtain ⟨_,hg',hq⟩ := mem_primeWindow.mp hg
    change a<312 at ha'
    change g<1404 at hg'
    change a+g=1616 at hs
    have h := List.all_eq_true.mp empty_center_scan (a-213) (List.mem_range.mpr (by omega))
    rw [show 213+(a-213)=a by omega, show 1616-a=g by omega,
      (isPrimeSqrtExec_eq_true_iff_prime _).mpr hp, (isPrimeSqrtExec_eq_true_iff_prime _).mpr hq] at h
    contradiction
  · exact ⟨⟨3,1613,Nat.prime_three,(isPrimeSqrtExec_eq_true_iff_prime _).mp rfl,by decide,rfl⟩,rfl,rfl⟩

/-- An absolute rail-specific bound on the competing coefficient suffices at every residual E. -/
theorem binary_goldbach_of_six_rail_mass
    (h : ∀ M, 2097152<M → ResidualMidpoint M → railCap6 (2*M) < centeredMass 6 (2*M)) :
    ∀ E : ℕ, 4≤E → E%2=0 → Nonempty (GoldbachPrimePair E) := by
  apply binary_goldbach_of_centered_margins
  intro M hM hres
  have he : 200*6≤2*M := by omega
  exact ⟨6,by decide,he,centered_margin_of_unit_cap (by decide) he
    ((centered_six_rail_cap (E := 2*M) (by omega)).trans_lt (h M hM hres))⟩

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.CenteredCompetingCap
