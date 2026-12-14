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
  simp only [crossingRows, Finset.mem_filter, mem_donors hA, Nat.add_sub_add_right H i x]
  constructor
  · rintro ⟨⟨_,xp,yp⟩,le,xi,y⟩
    have hx : x ≤ H := Nat.le_of_add_le_add_right le
    exact ⟨hx,xp,y,xi,(show H+j-x=H-x+j from Nat.sub_add_comm hx) ▸ yp⟩
  · rintro ⟨hx,xp,yp,xi,yj⟩
    exact ⟨⟨hx.trans (Nat.le_add_right H j),xp,
      (show H-x+j=H+j-x from (Nat.sub_add_comm hx).symm) ▸ yj⟩,
      Nat.add_le_add_right hx i,xi,yp⟩

/-- Both diagonals describe exactly the same physical rows. -/
theorem crossingRows_eq_opposite {A H i j : ℕ} (hA : 0 < A) :
    crossingRows A H i j = (donors A H).filter fun x => x+i ∈ donors A (H+i+j) := by
  ext x
  simp only [mem_crossingRows hA, Finset.mem_filter, mem_donors hA]
  have hsub (hx : x ≤ H) : H + i + j - (x + i) = H - x + j := by
    rw [Nat.sub_add_comm (Nat.add_le_add_right hx i), Nat.add_sub_add_right H i x]
  constructor
  · rintro ⟨hx,xp,yp,xi,yj⟩
    exact ⟨⟨hx,xp,yp⟩,(Nat.add_le_add_right hx i).trans (Nat.le_add_right (H+i) j),xi,
      (hsub hx).symm ▸ yj⟩
  · rintro ⟨⟨hx,xp,yp⟩,_,xi,yj⟩
    exact ⟨hx,xp,yp,xi,hsub hx ▸ yj⟩

private theorem sub_sub_sub_comm (E i j x : ℕ) : E - i - j - x = E - (x + i) - j := by
  rw [Nat.sub_right_comm (E - i) j x, Nat.sub_sub E i x, Nat.add_comm i x]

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
    have hsum : x + i + j ≤ E := by
      rw [Nat.add_assoc]
      rw [Nat.sub_sub E i j] at hx
      exact Nat.add_le_of_le_sub fit hx
    have hxi : x + i ≤ E := (Nat.le_add_right (x + i) j).trans hsum
    have hjle : j ≤ E - (x + i) := Nat.le_sub_of_add_le' hsum
    have hsub : E - i - j - x = E - (x + i) - j := sub_sub_sub_comm E i j x
    have hsub' : E - i - j - x + j = E - (x + i) := by
      rw [hsub, Nat.sub_add_cancel hjle]
    exact ⟨⟨hxi,xi,hsub' ▸ yj⟩,
      ⟨i,hi,Nat.le_add_left i x,by simpa using xp⟩,
      ⟨j,hj,hjle,hsub ▸ yp⟩⟩
  · rintro ⟨⟨hp,pp,qp⟩,⟨i,hi,ip,xp⟩,j,hj,jq,yp⟩
    have back : p-i+i=p := Nat.sub_add_cancel ip
    have hpj : p + j ≤ E := by
      rw [Nat.add_comm]
      exact Nat.add_le_of_le_sub hp jq
    have hij : i + j ≤ E := (Nat.add_le_add_right ip j).trans hpj
    have hpi : p - i ≤ E - i - j := by
      rw [Nat.sub_sub E i j]
      apply Nat.le_sub_of_add_le
      rw [← Nat.add_assoc, back]
      exact hpj
    have hsub : E - p - j = E - i - j - (p - i) := by
      rw [sub_sub_sub_comm E i j (p - i), back]
    have hsub' : E - p = E - i - j - (p - i) + j := by
      rw [← hsub, Nat.sub_add_cancel jq]
    exact ⟨i,hi,j,⟨hj,hij⟩,p-i,
      ⟨hpi,xp,hsub ▸ yp,back.symm ▸ pp,hsub' ▸ qp⟩,back⟩

/-- Collect the prime summands that occur at the specified earlier targets. -/
def predecessorBank (A E : ℕ) (D : Finset ℕ) : Finset ℕ :=
  D.biUnion fun d => donors A (E-d)

theorem mem_predecessorBank {A E p : ℕ} {D : Finset ℕ} (hA : 0 < A) :
    p ∈ predecessorBank A E D ↔ p ≤ E ∧ p.Prime ∧
      ∃ d ∈ D, d ≤ E-p ∧ (E-p-d).Prime := by
  simp only [predecessorBank, Finset.mem_biUnion, mem_donors hA]
  constructor
  · rintro ⟨d,hd,inside,pp,other⟩
    have hdE : d ≤ E := Nat.le_of_lt (Nat.lt_of_sub_pos (Nat.lt_of_lt_of_le pp.pos inside))
    have hpd : p + d ≤ E := Nat.add_le_of_le_sub hdE inside
    exact ⟨(Nat.le_add_right p d).trans hpd,pp,d,hd,Nat.le_sub_of_add_le' hpd,
      Nat.sub_right_comm E d p ▸ other⟩
  · rintro ⟨pe,pp,d,hd,inside,other⟩
    have hdp : d + p ≤ E := Nat.add_le_of_le_sub pe inside
    exact ⟨d,hd,Nat.le_sub_of_add_le' hdp,pp,Nat.sub_right_comm E p d ▸ other⟩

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
    have back : E-(E-p)=p := Nat.sub_sub_self pe
    exact ⟨⟨pe,pp,qj⟩,E-p,⟨Nat.sub_le E p,qp,back.symm ▸ pi⟩,back⟩
  · rintro ⟨⟨pe,pp,qj⟩,q,⟨qe,qp,pi⟩,rfl⟩
    have back : E-(E-q)=q := Nat.sub_sub_self qe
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
  have h1 : F - x = F + (y - x) - y := by
    have hsum : F + (y - x) = F - x + y := by
      calc F + (y - x) = (F - x + x) + (y - x) := by rw [Nat.sub_add_cancel xf]
        _ = F - x + (x + (y - x)) := Nat.add_assoc (F - x) x (y - x)
        _ = F - x + y := by rw [Nat.add_sub_of_le xy]
    rw [hsum, Nat.add_sub_cancel]
  have h2 : F - y = F - (y - x) - x := by
    rw [Nat.sub_sub F (y - x) x, Nat.sub_add_cancel xy]
  have hle : x ≤ F - (y - x) :=
    Nat.le_sub_of_add_le (by rw [Nat.add_sub_of_le xy]; exact yf)
  exact ⟨(mem_donors hA).mpr ⟨yf.trans (Nat.le_add_right F (y-x)), yp, h1 ▸ otherX⟩,
    (mem_donors hA).mpr ⟨hle, xp, h2 ▸ otherY⟩⟩

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessReturn
