import Goldbach.Research.PairedContinuation.SemiprimeWitnessReturn

/-! Cross the two middle FTDM frames at their physical summand addresses.
Positive arm shifts let both middle frames precede the prescribed target. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessReturn

open FlickerFTDMTransmission (frameWinners frameWinners_nonempty_iff_goldbach)
open ForwardBitmapStepping (mem_frameWinners)
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)

/-- The old frames H+j and H+i certify, respectively, the unshifted
address x and the shifted address x+i. Donors include both orientations. -/
def crossingRows (A H i j : ℕ) : Finset ℕ :=
  (donors A (H+j)).filter fun x => x+i ∈ donors A (H+i)

theorem mem_crossingRows {A H i j x : ℕ} (hA : 0 < A) :
    x ∈ crossingRows A H i j ↔
      x ≤ H ∧ x.Prime ∧ (H-x).Prime ∧ (x+i).Prime ∧ (H-x+j).Prime := by
  simp only [crossingRows, Finset.mem_filter, mem_donors hA,
    show H+i-(x+i)=H-x by omega]
  constructor
  · rintro ⟨⟨_,xp,yp⟩,le,xi,y⟩
    have hx : x ≤ H := by omega
    exact ⟨hx,xp,y,xi,(show H+j-x=H-x+j by omega) ▸ yp⟩
  · rintro ⟨hx,xp,yp,xi,yj⟩
    exact ⟨⟨by omega,xp,(show H-x+j=H+j-x by omega) ▸ yj⟩,by omega,xi,yp⟩

/-- Both diagonals describe exactly the same physical rows. -/
theorem crossingRows_eq_opposite {A H i j : ℕ} (hA : 0 < A) :
    crossingRows A H i j = (donors A H).filter fun x => x+i ∈ donors A (H+i+j) := by
  ext x
  simp only [mem_crossingRows hA, Finset.mem_filter, mem_donors hA]
  constructor
  · rintro ⟨hx,xp,yp,xi,yj⟩
    exact ⟨⟨hx,xp,yp⟩,by omega,xi,(show H-x+j=H+i+j-(x+i) by omega) ▸ yj⟩
  · rintro ⟨⟨hx,xp,yp⟩,_,xi,yj⟩
    exact ⟨hx,xp,yp,xi,(show H+i+j-(x+i)=H-x+j by omega) ▸ yj⟩

/-- Pool distinct output summands from all selected arm shifts. The computed
set only queries the two middle frames. The guard clips at the natural origin. -/
def reconstructedDonors (A E : ℕ) (I J : Finset ℕ) : Finset ℕ :=
  I.biUnion fun i => (J.filter (fun j => i+j ≤ E)).biUnion fun j =>
    (crossingRows A (E-i-j) i j).image (·+i)

/-- Exact coverage for each ordered target summand. Each arm needs its own
earlier prime at a permitted shift. Their shifts may differ. -/
theorem mem_reconstructedDonors {A E p : ℕ} {I J : Finset ℕ} (hA : 0 < A) :
    p ∈ reconstructedDonors A E I J ↔ p ∈ donors A E ∧
      (∃ i ∈ I, i ≤ p ∧ (p-i).Prime) ∧ (∃ j ∈ J, j ≤ E-p ∧ (E-p-j).Prime) := by
  simp only [reconstructedDonors, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_image, mem_crossingRows hA, mem_donors hA]
  constructor
  · rintro ⟨i,hi,j,⟨hj,fit⟩,x,⟨hx,xp,yp,xi,yj⟩,rfl⟩
    exact ⟨⟨by omega,xi,(show E-i-j-x+j=E-(x+i) by omega) ▸ yj⟩,
      ⟨i,hi,by omega,by simpa using xp⟩,
      ⟨j,hj,by omega,(show E-i-j-x=E-(x+i)-j by omega) ▸ yp⟩⟩
  · rintro ⟨⟨hp,pp,qp⟩,⟨i,hi,ip,xp⟩,j,hj,jq,yp⟩
    have back : p-i+i=p := by omega
    exact ⟨i,hi,j,⟨hj,by omega⟩,p-i,⟨by omega,xp,
      (show E-p-j=E-i-j-(p-i) by omega) ▸ yp,back.symm ▸ pp,
      (show E-p=E-i-j-(p-i)+j by omega) ▸ qp⟩,back⟩

/-- Collect the prime summands that occur at the specified earlier targets. -/
def predecessorBank (A E : ℕ) (D : Finset ℕ) : Finset ℕ :=
  D.biUnion fun d => donors A (E-d)

theorem mem_predecessorBank {A E p : ℕ} {D : Finset ℕ} (hA : 0 < A) :
    p ∈ predecessorBank A E D ↔ p ≤ E ∧ p.Prime ∧
      ∃ d ∈ D, d ≤ E-p ∧ (E-p-d).Prime := by
  simp only [predecessorBank, Finset.mem_biUnion, mem_donors hA]
  constructor
  · rintro ⟨d,hd,inside,pp,other⟩
    have p₂ := pp.two_le
    exact ⟨by omega,pp,d,hd,by omega,(show E-d-p=E-p-d by omega) ▸ other⟩
  · rintro ⟨pe,pp,d,hd,inside,other⟩
    exact ⟨d,hd,by omega,pp,(show E-p-d=E-d-p by omega) ▸ other⟩

/-- A single physical reflection folds all old frames. On equal shift sets,
this is one AND of the accumulated bitmap with its reflection about E/2. -/
theorem reconstructedDonors_eq_fold {A E : ℕ} (I J : Finset ℕ) (hA : 0 < A) :
    reconstructedDonors A E I J =
      (predecessorBank A E J) ∩ ((predecessorBank A E I).image (E-·)) := by
  ext p
  simp only [mem_reconstructedDonors hA, mem_donors hA, Finset.mem_inter,
    Finset.mem_image, mem_predecessorBank hA]
  constructor
  · rintro ⟨⟨pe,pp,qp⟩,pi,qj⟩
    have back : E-(E-p)=p := by omega
    exact ⟨⟨pe,pp,qj⟩,E-p,⟨by omega,qp,back.symm ▸ pi⟩,back⟩
  · rintro ⟨⟨pe,pp,qj⟩,q,⟨qe,qp,pi⟩,rfl⟩
    have back : E-(E-q)=q := by omega
    exact ⟨⟨pe,pp,back.symm ▸ qp⟩,pi,qj⟩

/-- Reconstruct the full target projection whenever every surviving pair has
an in-range predecessor on each arm. This includes the diagonal. -/
theorem reconstructedDonors_eq_of_predecessors {A E : ℕ} {I J : Finset ℕ} (hA : 0 < A)
    (predecessors : ∀ p ∈ donors A E, (∃ i ∈ I, i ≤ p ∧ (p-i).Prime) ∧
      (∃ j ∈ J, j ≤ E-p ∧ (E-p-j).Prime)) :
    reconstructedDonors A E I J = donors A E := by
  ext p
  rw [mem_reconstructedDonors hA]
  exact ⟨And.left, fun hp => ⟨hp,predecessors p hp⟩⟩

theorem goldbach_of_reconstructedDonors {A E : ℕ} {I J : Finset ℕ} (hA : 0 < A)
    (found : (reconstructedDonors A E I J).Nonempty) : Nonempty (GoldbachPrimePair E) := by
  obtain ⟨p,hp⟩ := found
  have hd := (mem_reconstructedDonors hA).mp hp |>.1
  apply (frameWinners_nonempty_iff_goldbach hA E).mp
  rcases Finset.mem_union.mp hd with win|other
  · exact ⟨p,win⟩
  · obtain ⟨x,win,_⟩ := Finset.mem_image.mp other
    exact ⟨x,win⟩

/-- Coincident donor translations recover two target projections symmetric
about F, one on each side, using only prime addresses certified at F. -/
theorem donor_difference_same_frame {A F x y : ℕ} (hA : 0 < A)
    (hx : x ∈ donors A F) (hy : y ∈ donors A F) (xy : x ≤ y) :
    y ∈ donors A (F+(y-x)) ∧ x ∈ donors A (F-(y-x)) := by
  obtain ⟨xf,xp,otherX⟩ := (mem_donors hA).mp hx
  obtain ⟨yf,yp,otherY⟩ := (mem_donors hA).mp hy
  exact ⟨(mem_donors hA).mpr ⟨by omega,yp,(show F-x=F+(y-x)-y by omega) ▸ otherX⟩,
    (mem_donors hA).mpr ⟨by omega,xp,(show F-y=F-(y-x)-x by omega) ▸ otherY⟩⟩

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessReturn
