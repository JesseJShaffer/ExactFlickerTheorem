import Goldbach.Research.ProofPathChecks.FactorTransferClocks

/-! Follow one factor of a fixed semiprime product at the same physical target
through any list of source promotions. Record both the input and the reflected
complement, including the prime's own seed before square onset. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.CoherentTransferStages

open Goldbach.Research.ProofPathChecks.SemiprimeOwnerMatching
  (squareStrikes mem_squareStrikes prime_squareStrikes)
open Goldbach.Research.ProofPathChecks.RoughOwnerCapacity (Row)
open Goldbach.Research.ProofPathChecks.SemiprimeFactorTransfers (transfer_iff)
open Goldbach.Research.SquareTailCoverage (sources mem_sources)
open Goldbach.Research.FlickerFTDMTransmission (flickerBand frameWinners next_coset_band recover_threshold)
open FlickerWaveform.PrimeFlicker_Definitions (wavesetDepthPulse_eq_dvd_indicator)
open FlickerWaveform.Evolution.PnPlusOneFlickerEvolution (PnPlusOneEvolutionStep uniqueStruckCopyIndex)

/-- A stage may contain one source, a primorial prefix, or its entire residual tail. -/
def live (E q r : ℕ) (P : Finset ℕ) : Finset ℕ :=
  ({q,r} : Finset ℕ).filter fun x => Disjoint P (squareStrikes (E-q*r) ∪ squareStrikes (E-x))

theorem mem_live {E q r x : ℕ} {P : Finset ℕ} :
    x∈live E q r P ↔ (x=q ∨ x=r) ∧
      ∀ p∈P, p∉squareStrikes (E-q*r) ∧ p∉squareStrikes (E-x) := by
  simp only [live,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,Finset.disjoint_left,
    Finset.mem_union,not_or]

theorem live_union (E q r : ℕ) (P Q : Finset ℕ) :
    live E q r (P∪Q) = live E q r P ∩ live E q r Q := by
  ext x
  simp only [mem_live,Finset.mem_inter,Finset.mem_union]
  constructor
  · rintro ⟨hx, hPQ⟩
    exact ⟨⟨hx, fun p hp => hPQ p (Or.inl hp)⟩, ⟨hx, fun p hp => hPQ p (Or.inr hp)⟩⟩
  · rintro ⟨⟨hx, hP⟩, ⟨_, hQ⟩⟩
    exact ⟨hx, fun p hp => hp.elim (hP p) (hQ p)⟩

theorem live_stages (E q r x : ℕ) (stages : List (Finset ℕ)) :
    x∈live E q r (stages.foldr (· ∪ ·) ∅) ↔
      (x=q ∨ x=r) ∧ ∀ P∈stages, x∈live E q r P := by
  induction stages with
  | nil => simp [mem_live]
  | cons P rest ih =>
    simp only [List.foldr_cons,live_union,Finset.mem_inter,ih,List.mem_cons]
    constructor
    · rintro ⟨hP, hx, hrest⟩
      exact ⟨hx, fun Q hQ => hQ.elim (fun h => h ▸ hP) (hrest Q)⟩
    · rintro ⟨hx, hall⟩
      exact ⟨hall P (Or.inl rfl), hx, fun Q hQ => hall Q (Or.inr hQ)⟩

/-- The receiver can read each source at its own width and absolute address. -/
theorem strike_iff_received {n p : ℕ} (hp : p.Prime) (W : ℕ) :
    p∈squareStrikes n ↔ p^2≤n ∧ flickerBand W (n/W) (n%W) p 0=(p:ℤ)-1 := by
  rw [mem_squareStrikes]
  simp only [hp,true_and,flickerBand,wavesetDepthPulse_eq_dvd_indicator hp.pos,
    Nat.div_add_mod,pow_zero,one_dvd,ite_true]
  by_cases hd : p∣n
  · simp [hd]
  · have positive : 0<(p:ℤ) := by exact_mod_cast hp.pos
    simp [hd]
    intro _ h
    linarith

theorem incoming_strike (s : PnPlusOneEvolutionStep) (n : ℕ) :
    s.p_next∈squareStrikes n ↔ s.p_next^2≤n ∧
      (n/s.W_n)%s.p_next=uniqueStruckCopyIndex s.W_n s.p_next (n%s.W_n) := by
  rw [strike_iff_received s.hp_next s.W_n,next_coset_band]
  split
  · simp_all
  · have positive : 0<(s.p_next:ℤ) := by exact_mod_cast s.hp_next.pos
    simp_all
    intro _ h
    linarith

/-- Full signed-band reconstruction of the prime-power threshold at this address. -/
theorem absent_power_iff {p : ℕ} (hp : p.Prime) (W n k : ℕ) :
    ¬p^k∣n ↔ 1 + ∑ i∈Finset.range k, (p:ℤ)^i*flickerBand W (n/W) (n%W) p i=0 := by
  rw [recover_threshold hp.pos,wavesetDepthPulse_eq_dvd_indicator hp.pos,Nat.div_add_mod]
  by_cases hd : p^k∣n <;> simp [hd,Nat.ne_of_gt hp.pos]

private theorem source_of_strike {n E p : ℕ} (hn : n≤E) (hp : p∈squareStrikes n) :
    p∈(sources E.sqrt).toFinset := by
  obtain ⟨hpr,hs,_⟩ := mem_squareStrikes.mp hp
  exact List.mem_toFinset.mpr (mem_sources.mpr ⟨Nat.le_sqrt.mpr (by simpa [sq] using hs.trans hn),hpr⟩)

theorem full_transfer {E Z a q r x A : ℕ} (hA : 0<A) (h : Row E Z a q r) (hx : x=q ∨ x=r) :
    x∈live E q r (sources E.sqrt).toFinset ↔ x∈frameWinners A E := by
  rw [transfer_iff hA h hx,mem_live]
  have ha : E-q*r=a := by rw [← h.target, Nat.add_sub_cancel]
  simp only [ha,prime_squareStrikes h.input,Finset.notMem_empty,true_and,hx]
  constructor
  · intro hs
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact (hs p (source_of_strike (Nat.sub_le E x) hp)).2 hp
  · intro hs p _
    simp [hs]

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.CoherentTransferStages
