import Goldbach.Research.MirroredMUR.MovingDonorWindow
import Goldbach.Research.MirroredMUR.Stage23DonorWindow
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Dirichlet-backed unbounded copy recurrence for `MovingDonorWindow` and
`Stage23DonorWindow` (quarantined in `GoldbachAnalyticLegacy`). -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.AnalyticLegacy.MovingDonorDirichletBridge

open Goldbach.Research
open Goldbach.Research.MirroredMUR
open Goldbach.Research.FlickerFTDMTransmission (frameWinners)
open Goldbach.Research.PairedContinuation.PrimorialWaveSteps (boundary_winner)

/-- A donor cleared by the additional prime recurs on arbitrarily large
physical copies of that multiplier phase. One such copy carries all the
lower primes c+d for this donor simultaneously. -/
theorem donor_recurrence {W q j d : ℕ} (hW : 0<W) (qp : q.Prime) (hd : d≤W)
    (unit : d.Coprime W) (clear : ¬q∣W*(j+q)-d) (limit : ℕ) :
    ∃ k>limit, k%q=j%q ∧ d≤W*k ∧ (W*k-d).Prime ∧
      ∀ A, 0<A → ∀ c, (c+d).Prime → min (W*k-d) (c+d)∈frameWinners A (W*k+c) := by
  let base := W*(j+q)
  have qw := qp.pos
  have span : W≤base := by
    change W≤W*(j+q)
    simpa only [Nat.mul_one] using
      Nat.mul_le_mul_left W (show 1≤j+q from Nat.le_trans (Nat.succ_le_of_lt qw) (Nat.le_add_left q j))
  have db := hd.trans span
  have cw : (base-d).Coprime W := by
    apply Nat.coprime_of_dvd
    intro p prime dh dw
    have dbig : p∣base := dw.trans (dvd_mul_right W (j+q))
    have dd : p∣d := (Nat.dvd_add_right dh).mp (by simpa only [Nat.sub_add_cancel db] using dbig)
    have common := Nat.dvd_gcd dd dw
    rw [unit.gcd_eq_one] at common
    exact prime.not_dvd_one common
  have both := cw.mul_right ((qp.coprime_iff_not_dvd.mpr clear).symm)
  have pos := Nat.mul_pos hW qw
  obtain ⟨u,above,prime,phase⟩ := Nat.forall_exists_prime_gt_and_modEq (base+W*limit) pos.ne' both
  have hbu : base-d≤u :=
    ((Nat.sub_le base d).trans (Nat.le_add_right base (W*limit))).trans (Nat.le_of_lt above)
  obtain ⟨t,eqn⟩ := (Nat.modEq_iff_dvd' hbu).mp phase.symm
  let k := (j+q)+q*t
  have placed : W*k=u+d := by
    change W*((j+q)+q*t)=u+d
    rw [Nat.mul_add,← Nat.mul_assoc]
    change base+W*q*t=u+d
    calc
      base+W*q*t = (base-d+d)+(u-(base-d)) := by
        rw [Nat.sub_add_cancel db,eqn]
      _ = (u-(base-d)+(base-d))+d := by
        rw [Nat.add_right_comm (base-d) d (u-(base-d)),Nat.add_comm (base-d) (u-(base-d))]
      _ = u+d := by
        rw [Nat.sub_add_cancel hbu]
  have big : limit<k := by
    by_contra! bad
    have bound := Nat.mul_le_mul_left W bad
    have hlt : W*limit<W*k :=
      calc
        W*limit ≤ base+W*limit := Nat.le_add_left (W*limit) base
        _ < u := above
        _ ≤ u+d := Nat.le_add_right u d
        _ = W*k := placed.symm
    exact Nat.not_le_of_gt hlt bound
  have index : k%q=j%q := by simp [k,Nat.add_mul_mod_self_left]
  have ueq : W*k-d=u := by rw [placed,Nat.add_sub_cancel]
  have phys : d≤W*k := by rw [placed]; exact Nat.le_add_left d u
  refine ⟨k,big,index,phys,ueq ▸ prime,?_⟩
  intro A hA c lower
  exact (boundary_winner hA phys (ueq ▸ prime)).mpr lower

/-- At least one of two distinct distance residues clears the new source
on each specified copy phase. The ensuing large copies are actual primes. -/
theorem two_distance_continuance {W q c d e : ℕ} (hW : 0<W) (qp : q.Prime)
    (hd : d≤W) (he : e≤W) (ud : d.Coprime W) (ue : e.Coprime W)
    (pd : (c+d).Prime) (pe : (c+e).Prime) (different : d%q≠e%q) (j limit : ℕ) :
    ∃ k>limit, k%q=j%q ∧ ∃ t∈({d,e} : Finset ℕ), t≤W*k ∧ (W*k-t).Prime ∧
      ∀ A, 0<A → min (W*k-t) (c+t)∈frameWinners A (W*k+c) := by
  let base := W*(j+q)
  have span : W≤base := by
    change W≤W*(j+q)
    simpa only [Nat.mul_one] using
      Nat.mul_le_mul_left W (show 1≤j+q from Nat.le_trans (Nat.succ_le_of_lt qp.pos) (Nat.le_add_left q j))
  have win (t : ℕ) (member : t∈({d,e} : Finset ℕ)) (le : t≤W) (unit : t.Coprime W)
      (low : (c+t).Prime) (clear : ¬q∣base-t) :
      ∃ k>limit, k%q=j%q ∧ ∃ t∈({d,e} : Finset ℕ), t≤W*k ∧ (W*k-t).Prime ∧
        ∀ A, 0<A → min (W*k-t) (c+t)∈frameWinners A (W*k+c) := by
    obtain ⟨k,big,index,physical,prime,all⟩ := donor_recurrence hW qp le unit clear limit
    exact ⟨k,big,index,t,member,physical,prime,fun A hA => all A hA c low⟩
  by_cases hit : q∣base-d
  · apply win e (by simp) he ue pe
    intro both
    exact different (((Nat.modEq_iff_dvd' (hd.trans span)).mpr hit).trans
      ((Nat.modEq_iff_dvd' (he.trans span)).mpr both).symm)
  · exact win d (by simp) hd ud pd hit

/-- Each prescribed offset recurs with a member of the original donor bank,
at arbitrarily large boundary copies of every incoming multiplier class. -/
theorem stage23_each_incoming_phase {c : ℕ} (even : c%2=0) (hi : c≤420) (j limit : ℕ) :
    ∃ k>limit, k%29=j%29 ∧ ∃ t∈stage23DonorDistances, t≤223092870*k ∧ (223092870*k-t).Prime ∧
      ∀ A, 0<A → min (223092870*k-t) (c+t)∈frameWinners A (223092870*k+c) := by
  obtain ⟨d,hd,e,he,pd,pe,diff⟩ := two_distances even hi
  obtain ⟨dl,ud⟩ := distance_limits hd
  obtain ⟨el,ue⟩ := distance_limits he
  have hdW : d≤223092870 := Nat.le_trans dl (by norm_num)
  have heW : e≤223092870 := Nat.le_trans el (by norm_num)
  obtain ⟨k,big,index,t,mem,phys,prime,hit⟩ := two_distance_continuance (by norm_num)
    nextSource.1 hdW heW ud ue pd pe diff j limit
  refine ⟨k,big,index,t,?_,phys,prime,hit⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl | rfl
  · exact hd
  · exact he

/-- A single new physical copy and a single donor serve at least 75 offsets
simultaneously, arbitrarily far out on any specified multiplier phase. -/
theorem stage23_simultaneous_offsets (j limit : ℕ) :
    ∃ k>limit, k%29=j%29 ∧ ∃ d∈({43,61} : Finset ℕ), (223092870*k-d).Prime ∧
      ∃ S ⊆ Finset.range 211, 75≤S.card ∧ ∀ i∈S, ∀ A, 0<A →
        min (223092870*k-d) (2*i+d)∈frameWinners A (223092870*k+2*i) := by
  let base := 223092870*(j+29)
  have atLeast : 223092870≤base := by
    change 223092870≤223092870*(j+29)
    simpa only [Nat.mul_one] using
      Nat.mul_le_mul_left 223092870 (show 1≤j+29 from Nat.le_trans (by norm_num : 1≤29) (Nat.le_add_left 29 j))
  have live : ∃ d∈({43,61} : Finset ℕ), ¬29∣base-d := by
    by_cases strike : 29∣base-43
    · refine ⟨61,by simp,fun other => ?_⟩
      have clash := ((Nat.modEq_iff_dvd' (Nat.le_trans (by norm_num : 43≤223092870) atLeast)).mpr strike).trans
        ((Nat.modEq_iff_dvd' (Nat.le_trans (by norm_num : 61≤223092870) atLeast)).mpr other).symm
      have different : ¬Nat.ModEq 29 43 61 := by change 43%29≠61%29; norm_num
      exact different clash
    · exact ⟨43,by simp,strike⟩
  obtain ⟨d,member,clear⟩ := live
  have options : d=43 ∨ d=61 := by simpa only [Finset.mem_insert,Finset.mem_singleton] using member
  have bank : d∈stage23DonorDistances := by rcases options with rfl | rfl <;> simp [stage23DonorDistances]
  have size : 75≤(supportedIndices d).card := by
    rcases options with rfl | rfl
    · exact Nat.le_trans (by norm_num : 75≤77) (le_of_eq shared_counts.1.symm)
    · exact le_of_eq shared_counts.2.symm
  obtain ⟨dl,unit⟩ := distance_limits bank
  have hdW : d≤223092870 := Nat.le_trans dl (by norm_num)
  obtain ⟨k,big,index,_,upper,hits⟩ := donor_recurrence (by norm_num) nextSource.1 hdW unit clear limit
  exact ⟨k,big,index,d,member,upper,supportedIndices d,Finset.filter_subset ..,size,
    fun i hi A pos => hits A pos (2*i) (lower_prime (Finset.mem_filter.mp hi).2)⟩

end ExactFlickerTheorem.Goldbach.AnalyticLegacy.MovingDonorDirichletBridge
