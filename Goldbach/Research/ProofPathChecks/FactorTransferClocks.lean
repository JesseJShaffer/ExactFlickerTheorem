import Goldbach.Research.ProofPathChecks.SemiprimeFactorTransfers

/-! The three native P(n+1) clocks of one fixed semiprime product.
All varying endpoints advance by the same physical primorial step. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.FactorTransferClocks

open FlickerWaveform.Evolution.PnPlusOneFlickerEvolution (PnPlusOneEvolutionStep uniqueStruckCopyIndex)
open FlickerWaveform.PrimeFlicker_Definitions
  (clockPhaseNat_lt_period clockPeriod wavesetDepthPulse_eq_dvd_indicator)
open Goldbach.Research.FlickerFTDMTransmission (flickerBand next_coset_band)
open Goldbach.Research.PairedFTDMWave (pn1_clock_continuation)

abbrev root (s : PnPlusOneEvolutionStep) (a : ℕ) :=
  uniqueStruckCopyIndex s.W_n s.p_next a

private theorem root_lt (s : PnPlusOneEvolutionStep) (a : ℕ) : root s a<s.p_next := by
  have hc := (s.hp_next.coprime_iff_not_dvd.mpr s.h_not_dvd).symm
  simpa [root,uniqueStruckCopyIndex,clockPeriod,hc.gcd_eq_one]
    using clockPhaseNat_lt_period (A := s.W_n) (a : ℤ) s.hp_next.pos

private theorem at_root (s : PnPlusOneEvolutionStep) (a j : ℕ) (hj : j<s.p_next) :
    s.p_next∣s.W_n*j+a ↔ j=root s a := by
  have h := (pn1_clock_continuation s a j).1
  rw [Nat.mod_eq_of_lt hj,wavesetDepthPulse_eq_dvd_indicator s.hp_next.pos,pow_one] at h
  simpa using h

theorem root_offset (s : PnPlusOneEvolutionStep) (a d : ℕ) :
    root s a=root s (a+d) ↔ s.p_next∣d := by
  let j := root s a
  have hj : j<s.p_next := root_lt s a
  have hit := (at_root s a j hj).mpr rfl
  rw [← at_root s (a+d) j hj,← Nat.add_assoc,Nat.dvd_add_right hit]

/-- For E=a+qr the three moving endpoints are a, E-q and E-r.
The fixed prime factors q and r are received at their original coordinates. -/
def roots (s : PnPlusOneEvolutionStep) (a q r : ℕ) : Finset ℕ :=
  {root s a, root s (a+q*(r-1)), root s (a+r*(q-1))}

def clearCopies (s : PnPlusOneEvolutionStep) (a q r : ℕ) : Finset ℕ :=
  Finset.range s.p_next \ roots s a q r

theorem endpoints {E a q r : ℕ} (hq : 0<q) (hr : 0<r) (he : a+q*r=E) (W j : ℕ) :
    (E+W*j)-q=W*j+(a+q*(r-1)) ∧ (E+W*j)-r=W*j+(a+r*(q-1)) := by
  have h1 : q*(r-1)+q=q*r := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hr]
  have h2 : r*(q-1)+r=q*r := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hq,Nat.mul_comm]
  omega

theorem coincident_clocks (s : PnPlusOneEvolutionStep) {a q r : ℕ} (hq : 0<q) (hqr : q≤r) :
    (root s a=root s (a+q*(r-1)) ↔ s.p_next∣q ∨ s.p_next∣r-1) ∧
    (root s a=root s (a+r*(q-1)) ↔ s.p_next∣r ∨ s.p_next∣q-1) ∧
    (root s (a+r*(q-1))=root s (a+q*(r-1)) ↔ s.p_next∣r-q) := by
  have he := endpoints (q := q) (r := r) (a := a) hq (by omega) rfl 0 0
  simp only [zero_mul,Nat.add_zero,Nat.zero_add] at he
  have hprod : r≤q*r := by simpa using Nat.mul_le_mul_right r hq
  have hdiff : a+r*(q-1)+(r-q)=a+q*(r-1) := by omega
  exact ⟨(root_offset ..).trans s.hp_next.dvd_mul,(root_offset ..).trans s.hp_next.dvd_mul,
    hdiff ▸ root_offset s (a+r*(q-1)) (r-q)⟩

private theorem clear_band (s : PnPlusOneEvolutionStep) {j : ℕ} (hj : j<s.p_next) (n : ℕ) :
    flickerBand s.W_n j n s.p_next 0 = -1 ↔ j≠root s n := by
  rw [next_coset_band,Nat.mod_eq_of_lt hj]
  have hp := s.hp_next.pos
  by_cases h : j=root s n
  · simp only [root] at h
    simp [root,h]
    omega
  · simp only [root] at h
    simp [root,h]

theorem mem_clearCopies (s : PnPlusOneEvolutionStep) {j a q r : ℕ} :
    j ∈ clearCopies s a q r ↔ j<s.p_next ∧
    flickerBand s.W_n j a s.p_next 0 = -1 ∧
    flickerBand s.W_n j (a+q*(r-1)) s.p_next 0 = -1 ∧
    flickerBand s.W_n j (a+r*(q-1)) s.p_next 0 = -1 := by
  simp only [clearCopies,Finset.mem_sdiff,Finset.mem_range,roots,Finset.mem_insert,Finset.mem_singleton]
  by_cases hj : j<s.p_next
  · simp only [hj,true_and,clear_band s hj]
    tauto
  · simp [hj]

theorem count_clearCopies (s : PnPlusOneEvolutionStep) (a q r : ℕ) :
    (clearCopies s a q r).card = s.p_next-(roots s a q r).card ∧
    s.p_next-3 ≤ (clearCopies s a q r).card := by
  have hs : roots s a q r ⊆ Finset.range s.p_next := by
    intro j hj
    simp only [roots,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl <;> exact Finset.mem_range.mpr (root_lt s _)
  have eq : (clearCopies s a q r).card=s.p_next-(roots s a q r).card := by
    rw [clearCopies,Finset.card_sdiff_of_subset hs,Finset.card_range]
  have h3 : (roots s a q r).card≤3 := Finset.card_le_three
  exact ⟨eq,by omega⟩

/-- Any four child indices inside this next-prime period contain a simultaneous
clearance on its incoming band. The clip may start inside the period. -/
theorem four_child_clip (s : PnPlusOneEvolutionStep) {a q r j : ℕ} (hj : j+4≤s.p_next) :
    ∃ k ∈ Finset.Ico j (j+4), k ∈ clearCopies s a q r := by
  by_contra! miss
  have sub : Finset.Ico j (j+4) ⊆ roots s a q r := by
    intro k hk
    by_contra hn
    exact miss k hk (Finset.mem_sdiff.mpr
      ⟨Finset.mem_range.mpr ((Finset.mem_Ico.mp hk).2.trans_le hj),hn⟩)
  have h := (Finset.card_le_card sub).trans (show (roots s a q r).card≤3 from Finset.card_le_three)
  rw [Nat.card_Ico] at h
  omega

/-- With both transferred branches available on the previous head, an incoming
source kills the seed if it hits a, or if it hits both transferred complements. -/
def branchMiss (s : PnPlusOneEvolutionStep) (a q r : ℕ) : Finset ℕ :=
  {root s a} ∪ ({root s (a+q*(r-1))} ∩ {root s (a+r*(q-1))})

theorem surviving_branch (s : PnPlusOneEvolutionStep) {a q r j : ℕ} (hj : j<s.p_next) :
    j∉branchMiss s a q r ↔ flickerBand s.W_n j a s.p_next 0 = -1 ∧
      (flickerBand s.W_n j (a+q*(r-1)) s.p_next 0 = -1 ∨
       flickerBand s.W_n j (a+r*(q-1)) s.p_next 0 = -1) := by
  simp only [branchMiss,Finset.mem_union,Finset.mem_inter,Finset.mem_singleton,clear_band s hj]
  tauto

theorem nonsimultaneous_miss (s : PnPlusOneEvolutionStep) {a q r : ℕ} (hq : 0<q) (hqr : q≤r)
    (hd : ¬s.p_next∣r-q) : branchMiss s a q r={root s a} := by
  have hn := mt (coincident_clocks (a := a) s hq hqr).2.2.mp hd
  ext j
  simp only [branchMiss,Finset.mem_union,Finset.mem_inter,Finset.mem_singleton]
  constructor
  · rintro (rfl | ⟨h1, h2⟩)
    · rfl
    · exact False.elim (hn (h2.symm.trans h1))
  · exact Or.inl

theorem branch_loss_count (s : PnPlusOneEvolutionStep) {a q r : ℕ} (hq : 0<q) (hqr : q≤r) :
    (branchMiss s a q r).card =
      if s.p_next∣r-q ∧ ¬s.p_next∣q*(r-1) then 2 else 1 := by
  by_cases hd : s.p_next∣r-q
  · have he := (coincident_clocks (a := a) s hq hqr).2.2.mpr hd
    rw [branchMiss,he,Finset.inter_self]
    by_cases hc : s.p_next∣q*(r-1)
    · have hroot := (root_offset s a (q*(r-1))).mpr hc
      simp [hd,hc,hroot]
    · have hn := mt (root_offset s a (q*(r-1))).mp hc
      simp [hd,hc,hn]
  · simp [hd,nonsimultaneous_miss s hq hqr hd]

/-- Two product rows can cover every child of this incoming source. The seed
phases differ and the two transferred choices inside each seed cannot collide. -/
theorem two_rows_cover_children (s : PnPlusOneEvolutionStep) {a b q r u v : ℕ}
    (ha : a≤b) (hab : ¬s.p_next∣b-a)
    (hq : 0<q) (hqr : q≤r) (hd : ¬s.p_next∣r-q)
    (hu : 0<u) (huv : u≤v) (ht : ¬s.p_next∣v-u) (j : ℕ) :
    j%s.p_next∉branchMiss s a q r ∨ j%s.p_next∉branchMiss s b u v := by
  have hn := mt (root_offset s a (b-a)).mp hab
  rw [Nat.add_sub_of_le ha] at hn
  simp only [nonsimultaneous_miss s hq hqr hd,nonsimultaneous_miss s hu huv ht,Finset.mem_singleton]
  by_cases h : j % s.p_next = root s a
  · exact Or.inr (fun hb => hn (h.symm.trans hb))
  · exact Or.inl h

open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (primorialUpTo primorialUpTo_pos prime_dvd_primorialUpTo_iff)
open Goldbach.Research.ProofPathChecks.SemiprimeOwnerMatching (squareStrikes mem_squareStrikes)
open Goldbach.Research.FlickerFTDMTransmission (frameWinners)
open Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)

/-- In the cell based at b+j*W*N#, each reflected input x≤H receives the
actual prime source minFac(b+c-x) if the chosen offsets lie below N.
The same source persists at every later return of this stride. -/
theorem fixed_input_strike {b c H N W j x : ℕ} (hbase : H+2≤b) (hcut : b+c≤N)
    (hx : x≤H) (hW : 0<W) (hj : N^2≤j) :
    (b+c-x).minFac ∈ squareStrikes (b+j*(W*primorialUpTo N)+c-x) := by
  let u := b+c-x
  let p := u.minFac
  have hu : 2≤u := by dsimp [u]; omega
  have huN : u≤N := by dsimp [u]; omega
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN := (Nat.minFac_le (show 0<u by omega)).trans huN
  have hw := ((prime_dvd_primorialUpTo_iff hp).mpr hpN).trans (dvd_mul_left _ W)
  have hjw := hw.trans (dvd_mul_left _ j)
  have hp2 : p^2≤N^2 := Nat.pow_le_pow_left hpN 2
  have hj' : j≤j*(W*primorialUpTo N) := by
    simpa using Nat.mul_le_mul_left j (Nat.mul_pos hW (primorialUpTo_pos N))
  have eq : b+j*(W*primorialUpTo N)+c-x=j*(W*primorialUpTo N)+u := by dsimp [u]; omega
  change p ∈ squareStrikes (b+j*(W*primorialUpTo N)+c-x)
  rw [eq,mem_squareStrikes]
  exact ⟨hp,hp2.trans (hj.trans (hj'.trans (Nat.le_add_right _ _))),dvd_add hjw (Nat.minFac_dvd u)⟩

theorem fixed_input_miss {A b c H N W j x : ℕ} (hA : 0<A) (hbase : H+2≤b) (hcut : b+c≤N)
    (hx : x≤H) (hW : 0<W) (hj : N^2≤j) :
    x ∉ frameWinners A (b+j*(W*primorialUpTo N)+c) := by
  intro hw
  have hprime := ((mem_frameWinners hA).mp hw).2.2
  have strike := fixed_input_strike hbase hcut hx hW hj
  rw [Goldbach.Research.ProofPathChecks.SemiprimeOwnerMatching.prime_squareStrikes hprime] at strike
  exact Finset.notMem_empty _ strike

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.FactorTransferClocks
