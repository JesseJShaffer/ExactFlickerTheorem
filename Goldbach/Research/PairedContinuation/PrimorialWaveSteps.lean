import Goldbach.Research.ForwardBitmapStepping
import Goldbach.Research.ProofPathChecks.SixRailWaveSync

/-! Prime resets and physical primorial copies give two coordinates for the same target.
The copy includes any step entering from its left. A prime retained at the boundary
reads its lower complement at the phase inside the copy plus its distance to the boundary. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PrimorialWaveSteps

open PrimePulseGenerator.FactorialPrimorialGeneratorSource
open FlickerWaveform.Evolution.PnPlusOneFlickerEvolution (PnPlusOneEvolutionStep)
open Goldbach.Research.FlickerFTDMTransmission (frameWinners)
open Goldbach.Research.ForwardBitmapStepping
  (unique_step mem_frameWinners forward_eq_frameWinners shiftedOverlapHits oddSlot)
open Goldbach.Research.ProofPathChecks.SixRailWaveSync (rail_from_wave_address)

def anchor (E : ℕ) := Nat.findGreatest Nat.Prime (E-3)

def primesBetween (L U : ℕ) := (Finset.Ico L U).filter Nat.Prime

def targets (L U : ℕ) := (Finset.Ico L U).filter fun E => E%2 = 0

/-- The physical targets won by their own anchor and its prime offset. -/
def directTargets (L U : ℕ) := (targets L U).filter fun E => (E-anchor E).Prime

private theorem anchor_in_step {P Q E : ℕ} (hp : P.Prime) (hq : IsNextPrimeAboveCutoff P Q)
    (hl : P+3 ≤ E) (hu : E ≤ Q+1) : anchor E = P := by
  have hle : P ≤ E-3 := by omega
  have hprime : (anchor E).Prime := Nat.findGreatest_spec hle hp
  have hmax : anchor E ≤ E-3 := Nat.findGreatest_le _
  have hlower : P ≤ anchor E := Nat.le_findGreatest hle hp
  apply le_antisymm _ hlower
  by_contra! h
  exact hq.2.2 _ h (by omega) hprime

theorem anchor_step {E : ℕ} (h : 6 ≤ E) (he : E%2 = 0) :
    (anchor E).Prime ∧ 3 ≤ anchor E ∧
    ∃ Q s, IsNextPrimeAboveCutoff (anchor E) Q ∧ E = anchor E+3+2*s ∧ E ≤ Q+1 := by
  obtain ⟨P, ⟨hp,h3,Q,s,hq,hs,hu⟩,_⟩ := unique_step h he
  rw [anchor_in_step hp hq (by omega) hu]
  exact ⟨hp,h3,Q,s,hq,hs,hu⟩

/-- At the promoted stage W*q, the old copy, physical phase, six-rail address
and full FTDM winner set all belong to this very same prime step. -/
theorem stage_copy_step (stage : PnPlusOneEvolutionStep) {E : ℕ}
    (hw : stage.W_n % 12 = 6) (hl : stage.W_n ≤ E) (hu : E < stage.W_n*stage.p_next)
    (he : E%2 = 0) :
    let W := stage.W_n
    let j := E/W
    let i := E%W
    1 ≤ j ∧ j < stage.p_next ∧ i < W ∧ E = W*j+i ∧
    E%12 = (6*(j%2)+i)%12 ∧ ∃ Q s, IsNextPrimeAboveCutoff (anchor E) Q ∧
      E = anchor E+3+2*s ∧ E ≤ Q+1 ∧ frameWinners W E =
        ((shiftedOverlapHits (anchor E) s).filter
          (fun k => oddSlot (s+k) ≤ anchor E-2*k)).image (fun k => oddSlot (s+k)) := by
  dsimp only
  have hW : 0 < stage.W_n := (by decide : 0 < 2).trans_le stage.hW_pos
  have hE : 6 ≤ E := by omega
  have hdiv := Nat.div_add_mod E stage.W_n
  obtain ⟨hp,h3,Q,s,hq,hs,hend⟩ := anchor_step hE he
  refine ⟨(Nat.le_div_iff_mul_le hW).mpr (by simpa using hl),
    (Nat.div_lt_iff_lt_mul hW).mpr (by simpa only [Nat.mul_comm] using hu),
    Nat.mod_lt _ hW, hdiv.symm, ?_, Q,s,hq,hs,hend,?_⟩
  · calc
      E%12 = (stage.W_n*(E/stage.W_n)+E%stage.W_n)%12 := congrArg (·%12) hdiv.symm
      _ = _ := rail_from_wave_address hw _ _
  · exact (congrArg (frameWinners stage.W_n) hs).trans
      (forward_eq_frameWinners hW hp h3 hq (by omega)).symm

/-- A clipped step contributes exactly the prime offsets in this half-open
interval. Its anchor may lie before L. -/
def offsets (L U P Q : ℕ) := primesBetween (max 3 (L-P)) (min (Q+2-P) (U-P))

theorem direct_fiber {L U P Q : ℕ} (hp : P.Prime) (h3 : 3 ≤ P)
    (hq : IsNextPrimeAboveCutoff P Q) :
    (directTargets L U).filter (fun E => anchor E = P) =
      (offsets L U P Q).image (fun c => P+c) := by
  ext E
  simp only [directTargets, targets, offsets, primesBetween, Finset.mem_filter,
    Finset.mem_Ico, Finset.mem_image, max_le_iff, lt_min_iff]
  constructor
  · rintro ⟨⟨⟨⟨hl,hu⟩,he⟩,hc⟩,ha⟩
    have hbound : P ≤ E-3 := ha ▸ (Nat.findGreatest_le _ : anchor E ≤ E-3)
    have h6 : 6 ≤ E := by omega
    have hstop : E ≤ Q+1 := by
      have hlt := hq.2.1
      have hqo := hq.1.eq_two_or_odd.resolve_left (by omega)
      by_contra! h
      have := Nat.le_findGreatest (by omega : Q ≤ E-3) hq.1
      change Q ≤ anchor E at this
      omega
    rw [ha] at hc
    exact ⟨E-P,⟨⟨⟨by omega,by omega⟩,by omega,by omega⟩,hc⟩,by omega⟩
  · rintro ⟨c,⟨⟨⟨hc3,hl⟩,hstop,hu⟩,hc⟩,rfl⟩
    have hpo := hp.eq_two_or_odd.resolve_left (by omega)
    have hco := hc.eq_two_or_odd.resolve_left (by omega)
    have ha := anchor_in_step hp hq (E := P+c) (by omega) (by omega)
    exact ⟨⟨⟨⟨by omega,by omega⟩,by omega⟩,by simpa [ha] using hc⟩,ha⟩

/-- Disjoint prime offsets, with both ends of each step clipped to the wave.
The chosen successor is needed only on the finite set of actual anchors. -/
theorem direct_count {L U : ℕ} (hL : 6 ≤ L) (next : ℕ → ℕ)
    (hn : ∀ p ∈ (targets L U).image anchor, IsNextPrimeAboveCutoff p (next p)) :
    (directTargets L U).card =
      ∑ p ∈ (targets L U).image anchor, (offsets L U p (next p)).card := by
  have maps : (↑(directTargets L U) : Set ℕ).MapsTo anchor ((targets L U).image anchor) :=
    fun _ h => Finset.mem_image_of_mem _ (Finset.mem_filter.mp h).1
  rw [Finset.card_eq_sum_card_fiberwise maps]
  apply Finset.sum_congr rfl
  intro p h
  obtain ⟨E, ht, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hI,he⟩ := Finset.mem_filter.mp ht
  obtain ⟨hp,h3,_⟩ := anchor_step (hL.trans (Finset.mem_Ico.mp hI).1) he
  rw [direct_fiber hp h3 (hn _ h)]
  exact Finset.card_image_of_injective _ (fun _ _ heq => Nat.add_left_cancel heq)

theorem direct_winner {W E : ℕ} (hW : 0 < W) (hE : 6 ≤ E) (he : E%2 = 0)
    (hc : (E-anchor E).Prime) : E-anchor E ∈ frameWinners W E := by
  obtain ⟨hp,h3,Q,s,hq,hs,hstop⟩ := anchor_step hE he
  have hl : E-anchor E ≤ anchor E := by
    by_contra! h
    exact hq.2.2 _ h (by omega) hc
  exact (mem_frameWinners hW).mpr ⟨⟨hc.two_le,by omega⟩,hc,
    (Nat.sub_sub_self (by omega : anchor E ≤ E)).symm ▸ hp⟩

private theorem primes_split {L m U : ℕ} (h₁ : L ≤ m) (h₂ : m ≤ U) :
    (primesBetween L m).card + (primesBetween m U).card = (primesBetween L U).card := by
  have hd : Disjoint (primesBetween L m) (primesBetween m U) := by
    apply Finset.disjoint_left.mpr
    intro n ha hb
    simp only [primesBetween, Finset.mem_filter, Finset.mem_Ico] at ha hb
    omega
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext n
  simp only [primesBetween, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
  grind

private theorem boundary_primes {B : ℕ} (hB : 12 ≤ B) (h6 : 6 ∣ B) :
    (primesBetween (B-3) B).card = if (B-1).Prime then 1 else 0 := by
  have onlyLast (n : ℕ) (hn : n ∈ primesBetween (B-3) B) : n = B-1 := by
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hn
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
    have ho := hp.eq_two_or_odd.resolve_left (by omega)
    have hne : ¬3 ∣ n := fun h => (by omega : 3 ≠ n)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h)
    obtain h | h | h : n = B-3 ∨ n = B-2 ∨ n = B-1 := by omega
    · exact False.elim (hne (by omega))
    · omega
    · exact h
  split <;> rename_i h
  · have heq : primesBetween (B-3) B = {B-1} := by
      ext n
      rw [Finset.mem_singleton]
      exact ⟨onlyLast n, fun he => he ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,h⟩⟩
    simp [heq]
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    exact h (onlyLast n hn ▸ (Finset.mem_filter.mp hn).2)

/-- Comparing P+3 resets to primes physically inside the wave leaves one
possible prime at each boundary. The correction telescopes across adjacent waves. -/
theorem reset_count {B W : ℕ} (hB : 12 ≤ B) (hW : 6 ≤ W) (hb : 6 ∣ B) (hw : 6 ∣ W) :
    (primesBetween (B-3) (B+W-3)).card + (if (B+W-1).Prime then 1 else 0) =
      (primesBetween B (B+W)).card + (if (B-1).Prime then 1 else 0) := by
  rw [← boundary_primes hB hb, ← boundary_primes (by omega : 12 ≤ B+W) (dvd_add hb hw)]
  have h₁ := primes_split (L := B-3) (m := B) (U := B+W-3) (by omega) (by omega)
  have h₂ := primes_split (L := B) (m := B+W-3) (U := B+W) (by omega) (by omega)
  omega

theorem reset_avoids_threeven {P : ℕ} (hp : P.Prime) (hP : 3 < P) : ¬3 ∣ P+3 := by
  intro hd
  exact hP.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (by omega))

/-- Every native boundary beyond six enters a step already in progress. -/
theorem positive_boundary_shift {B s : ℕ} (hB : 12 ≤ B) (hd : 6 ∣ B)
    (hs : B = anchor B+3+2*s) : 0 < s := by
  obtain ⟨hp,_,_⟩ := anchor_step (by omega : 6 ≤ B) (by omega)
  by_contra! hz
  exact reset_avoids_threeven hp (by omega) (by omega)

/-- At phase i the sources dividing both W and i divide B+i. Failure
of the anchor on that phase forces a composite offset of at least z²
and a prime gap of at least z²-1. Ordinary prime seeds are allowed. -/
theorem missing_phase_gap {W B i P Q z : ℕ} (hb : W ∣ B) (hp : P.Prime)
    (hq : IsNextPrimeAboveCutoff P Q) (hl : P+3 ≤ B+i) (hu : B+i ≤ Q+1) (hz : z ≤ P)
    (head : ∀ r < z, r.Prime → r ∣ W ∧ r ∣ i)
    (miss : ¬(B+i-P).Prime) : z^2 ≤ B+i-P ∧ z^2-1 ≤ Q-P := by
  let c := B+i-P
  have hc : 3 ≤ c := by dsimp [c]; omega
  have hpmin := Nat.minFac_prime (by omega : c ≠ 1)
  have hrough : z ≤ c.minFac := by
    by_contra! h
    obtain ⟨hw,hi⟩ := head _ h hpmin
    have he := dvd_add (hw.trans hb) hi
    have hpdiv : c.minFac ∣ P := by
      have hh := Nat.dvd_sub he (Nat.minFac_dvd c)
      rwa [show B+i-c=P by dsimp [c]; omega] at hh
    have := (Nat.prime_dvd_prime_iff_eq hpmin hp).mp hpdiv
    omega
  have hsq := (Nat.pow_le_pow_left hrough 2).trans
    (Nat.minFac_sq_le_self (by omega : 0 < c) miss)
  have hlt := hq.2.1
  exact ⟨hsq,by dsimp [c] at hsq; omega⟩

/-- On the two Threeven rails the prime translate by five is inside the
prime's own step. The intermediate candidate P+2 has owner three. -/
theorem threeven_five {W P Q : ℕ} (hW : 0 < W) (hp : P.Prime) (hP : 5 ≤ P)
    (hq : IsNextPrimeAboveCutoff P Q) (he : 3 ∣ P+5) :
    3 ∣ P+2 ∧ P+5 ≤ Q+1 ∧ anchor (P+5) = P ∧ 5 ∈ frameWinners W (P+5) := by
  have hd : 3 ∣ P+2 := by omega
  have hpo := hp.eq_two_or_odd.resolve_left (by omega)
  have hlt := hq.2.1
  have hqo := hq.1.eq_two_or_odd.resolve_left (by omega)
  have hnot : ¬3 ∣ Q := fun h => (by omega : 3 ≠ Q)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq.1).mp h)
  have hstop : P+5 ≤ Q+1 := by omega
  exact ⟨hd,hstop,anchor_in_step hp hq (by omega) hstop,
    (mem_frameWinners hW).mpr ⟨⟨by decide,by omega⟩,by decide,by simpa using hp⟩⟩

/-- Retain the upper prime B-d at a physical boundary. The lower read is i+d,
including when it crosses another primorial boundary or becomes the larger prime. -/
theorem boundary_winner {W B d i : ℕ} (hW : 0 < W) (hd : d ≤ B) (hg : (B-d).Prime) :
    min (B-d) (i+d) ∈ frameWinners W (B+i) ↔ (i+d).Prime := by
  rw [mem_frameWinners hW]
  rcases le_total (B-d) (i+d) with h | h
  · rw [min_eq_left h, show B+i-(B-d) = i+d by omega]
    have := hg.two_le
    exact ⟨fun hr => hr.2.2, fun hp => ⟨⟨by omega,by omega⟩,hg,hp⟩⟩
  · rw [min_eq_right h, show B+i-(i+d) = B-d by omega]
    exact ⟨fun hr => hr.2.1,fun hp => ⟨⟨hp.two_le,by omega⟩,hp,hg⟩⟩

/-- Targets left to the other paired rows after testing the actual anchor,
midpoint and a bank of prime donors held at distances d from the boundary. -/
def residualTargets (B W : ℕ) (bank : Finset ℕ) :=
  (targets B (B+W)).filter fun E =>
    ¬(E-anchor E).Prime ∧ ¬(E/2).Prime ∧ ∀ d ∈ bank, ¬(E-B+d).Prime

theorem wave_coverage_iff {W B : ℕ} (hW : 0 < W) (hB : 6 ≤ B) (bank : Finset ℕ)
    (valid : ∀ d ∈ bank, d ≤ B ∧ (B-d).Prime) :
    (∀ E ∈ targets B (B+W), (frameWinners W E).Nonempty) ↔
    (∀ E ∈ residualTargets B W bank, (frameWinners W E).Nonempty) := by
  constructor
  · exact fun h E he => h E (Finset.mem_filter.mp he).1
  · intro h E ht
    obtain ⟨hI,he⟩ := Finset.mem_filter.mp ht
    have hlo := (Finset.mem_Ico.mp hI).1
    by_cases direct : (E-anchor E).Prime
    · exact ⟨_,direct_winner hW (hB.trans hlo) he direct⟩
    by_cases mid : (E/2).Prime
    · exact ⟨_,(mem_frameWinners hW).mpr ⟨⟨mid.two_le,le_rfl⟩,mid,by rwa [show E-E/2=E/2 by omega]⟩⟩
    by_cases fresh : ∃ d ∈ bank, (E-B+d).Prime
    · obtain ⟨d,hd,hp⟩ := fresh
      obtain ⟨hle,hg⟩ := valid _ hd
      have win := (boundary_winner (i := E-B) hW hle hg).mpr hp
      rw [Nat.add_sub_of_le hlo] at win
      exact ⟨_,win⟩
    · exact h E (Finset.mem_filter.mpr ⟨ht,direct,mid,fun d hd hp => fresh ⟨d,hd,hp⟩⟩)

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PrimorialWaveSteps
