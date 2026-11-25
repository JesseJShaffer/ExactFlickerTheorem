import Goldbach.Research.MirroredMUR.BitmapRemainder
import Goldbach.Research.PairedContinuation.PrimorialWaveSteps
import Goldbach.Research.OffsetTimingReciprocalWave
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! At a boundary B the incoming donor B-d is already known. Its small
companion at target B+c is c+d. A second available distance can protect the
same target phase when the next prime clock strikes the first distance. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (primorialUpTo derivedGeneratorFinset IsNextPrimeAboveCutoff prime_dvd_primorialUpTo_iff
   mem_derivedGeneratorFinset_iff_prime)
open PairedContinuation.PrimorialWaveSteps (boundary_winner)
open FlickerFTDMTransmission (frameWinners frameWinners_nonempty_iff_goldbach)
open ForwardBitmapStepping (shiftedOverlapHits)
open FlickerWaveform.Evolution.PnPlusOneFlickerEvolution (PnPlusOneEvolutionStep uniqueStruckCopyIndex)
open FlickerWaveform.PrimeFlicker_Definitions (wavesetDepthPulse_eq_dvd_indicator)

/-- In any order of physical addresses, a cardinal crossing occurs exactly
when the new row has no proper arm/source label. This includes the midpoint. -/
theorem all_strike_cardinal_step {A E a : ℕ} (S : Finset ℕ) (hA : 0<A)
    (lo : 2≤a) (hi : a≤E/2) (fresh : a∉S) :
    (insert a S ∩ frameWinners A E).card = (S ∩ frameWinners A E).card +
      (if properLabels A E a=∅ then 1 else 0) := by
  have win : a∈frameWinners A E ↔ properLabels A E a=∅ := by
    simp [ForwardBitmapStepping.mem_frameWinners hA,lo,hi,properLabels,properSources_empty_iff lo,
      properSources_empty_iff (by omega : 2≤E-a)]
  by_cases hit : a∈frameWinners A E
  · simp [win.mp hit,Finset.insert_inter_of_mem hit,
      Finset.card_insert_of_notMem (fun h => fresh (Finset.mem_inter.mp h).1)]
  · simp [mt win.mpr hit,Finset.insert_inter_of_notMem hit]

private theorem minFac_after_head {z q n : ℕ} (next : IsNextPrimeAboveCutoff z q)
    (hn : 2≤n) (unit : n.Coprime (primorialUpTo z)) : q≤n.minFac := by
  have src := Nat.minFac_prime (by omega : n≠1)
  by_contra! before
  have head : n.minFac≤z := by by_contra! above; exact next.2.2 _ above before src
  have common := Nat.dvd_gcd (Nat.minFac_dvd n) ((prime_dvd_primorialUpTo_iff src).mpr head)
  rw [unit.gcd_eq_one] at common
  exact src.not_dvd_one common

/-- A complete proper-source test below the *next* source square. A prime
seed among the selected clocks still counts as a prime. -/
theorem companion_before_next_square {z q n : ℕ} (next : IsNextPrimeAboveCutoff z q)
    (hn : 2≤n) (small : n<q^2) :
    n.Prime ↔ n∈derivedGeneratorFinset z ∨ n.Coprime (primorialUpTo z) := by
  constructor
  · intro prime
    by_cases seed : n≤z
    · exact Or.inl (mem_derivedGeneratorFinset_iff_prime.mpr ⟨seed,prime⟩)
    · exact Or.inr (prime.coprime_iff_not_dvd.mpr (mt (prime_dvd_primorialUpTo_iff prime).mp seed))
  · rintro (seed | unit)
    · exact (mem_derivedGeneratorFinset_iff_prime.mp seed).2
    · by_contra composite
      have onset := Nat.minFac_sq_le_self (by omega : 0<n) composite
      exact small.not_ge ((Nat.pow_le_pow_left (minFac_after_head next hn unit) 2).trans onset)

/-- On the next square band, every old-head-clear losing companion has
LPF q. Its GPF t is prime and determines its exact square or mixed product. -/
theorem promoted_square_owner {z q r n : ℕ} (next : IsNextPrimeAboveCutoff z q)
    (after : IsNextPrimeAboveCutoff q r) (four : 4≤q) (old : n.Coprime (primorialUpTo z))
    (born : q^2≤n) (small : n<r^2) (composite : ¬n.Prime) :
    n.minFac=q ∧ ∃ t, t.Prime ∧ q≤t ∧ n=q*t ∧ LimitsAndBounds.GPFownershipRules.gpfOf n=t := by
  have two : 2≤n := by nlinarith
  have rough := minFac_after_head next two old
  have onset := Nat.minFac_sq_le_self (by omega : 0<n) composite
  have low : n.minFac<r := by
    by_contra! late
    exact small.not_ge ((Nat.pow_le_pow_left late 2).trans onset)
  have src := Nat.minFac_prime (by omega : n≠1)
  have owner : n.minFac=q := by
    by_contra ne
    exact after.2.2 _ (by omega) low src
  obtain ⟨p,pp,above,bound⟩ := Nat.exists_prime_lt_and_le_two_mul q (by omega)
  have rle : r≤p := by by_contra! h; exact after.2.2 _ above h pp
  have cube : n<q^3 := calc
    n < r^2 := small
    _ ≤ (2*q)^2 := Nat.pow_le_pow_left (rle.trans bound) 2
    _ ≤ q^3 := by nlinarith [Nat.mul_le_mul_right (q^2) four]
  have index : q-1+1=q := by omega
  obtain ⟨u,t,_,pt,_,le,prod,lpf⟩ := OffsetTimingReciprocalWave.subcubic_semiprime_factorization
    (z := q-1) two (by omega) le_rfl (by rwa [index]) composite
  have idu : u=q := lpf.symm.trans owner
  rw [idu] at le prod
  refine ⟨owner,t,pt,le,prod,?_⟩
  rw [prod]
  exact (LimitsAndBounds.GPFownershipRules.minFac_and_gpfOf_semiprime next.1 pt le).2

/-- Two different lower-distance residues force a physical prime pair at the
prescribed copy when the two old donors supply head-clear companions in
the promoted square band. The single newly active source cannot cover both. -/
theorem promoted_two_distance_hit {A B c d e z q r : ℕ} (hA : 0<A)
    (next : IsNextPrimeAboveCutoff z q) (after : IsNextPrimeAboveCutoff q r) (four : 4≤q)
    (du : (c+d).Coprime (primorialUpTo z)) (eu : (c+e).Coprime (primorialUpTo z))
    (dband : q^2≤c+d ∧ c+d<r^2) (eband : q^2≤c+e ∧ c+e<r^2) (dl : d≤B) (el : e≤B)
    (dp : (B-d).Prime) (ep : (B-e).Prime) (diff : d%q≠e%q) :
    min (B-d) (c+d)∈frameWinners A (B+c) ∨ min (B-e) (c+e)∈frameWinners A (B+c) := by
  by_cases pd : (c+d).Prime
  · exact Or.inl ((boundary_winner hA dl dp).mpr pd)
  · right
    apply (boundary_winner hA el ep).mpr
    by_contra pe
    have hd := (promoted_square_owner next after four du dband.1 dband.2 pd).1
    have he := (promoted_square_owner next after four eu eband.1 eband.2 pe).1
    have sd := Nat.minFac_dvd (c+d)
    have se := Nat.minFac_dvd (c+e)
    rw [hd] at sd
    rw [he] at se
    have same : Nat.ModEq q (c+d) (c+e) :=
      (Nat.modEq_zero_iff_dvd.mpr sd).trans (Nat.modEq_zero_iff_dvd.mpr se).symm
    exact diff (Nat.ModEq.add_left_cancel' c same)

/-- The full old donor bank is intersected with the small companion signal
on its physical distances. This works for all six even rails, including seeds. -/
theorem moving_window_projection {A B c z q : ℕ} (D : Finset ℕ) (hA : 0<A)
    (next : IsNextPrimeAboveCutoff z q)
    (bank : ∀ d∈D, d≤B ∧ (B-d).Prime ∧ 2≤c+d ∧ c+d<q^2) :
    D.filter (fun d => min (B-d) (c+d)∈frameWinners A (B+c)) =
    D.filter (fun d => c+d∈derivedGeneratorFinset z ∨ (c+d).Coprime (primorialUpTo z)) := by
  apply Finset.filter_congr
  intro d hd
  obtain ⟨le,prime,two,small⟩ := bank d hd
  exact (boundary_winner hA le prime).trans (companion_before_next_square next two small)

/-- A certified small companion is read on its lawful next-prime shift. The
boundary B need not coincide with P, and the older upper summand stays B-d. -/
theorem boundary_hit_in_old_bitmap {A B c d P Q s : ℕ} (hA : 0<A) (le : d≤B)
    (upper : (B-d).Prime) (lower : (c+d).Prime) (hp : P.Prime) (h3 : 3≤P)
    (next : IsNextPrimeAboveCutoff P Q) (sum : B+c=P+3+2*s) (stop : B+c≤Q+1) :
    (shiftedOverlapHits P s).Nonempty ∧ bitmapRemainder P s=0 := by
  have h := (boundary_winner (i := c) hA le upper).mpr lower
  have pair := (frameWinners_nonempty_iff_goldbach hA _).mp ⟨_,h⟩
  rw [sum] at pair
  have hit := (legal_bitmap_iff_pair hp h3 next (by omega)).mpr pair
  exact ⟨hit,(bitmap_remainder_zero_iff hp h3 next (by omega)).mpr hit⟩

/-- A boundary-minus-distance address borrows one whole copy. This is the
incoming source of the native Flicker waveform at that exact FTDM address. -/
theorem donor_copy_clock (stage : PnPlusOneEvolutionStep) (j : ℕ) {d : ℕ} (hd : d≤stage.W_n) :
    stage.p_next ∣ stage.W_n*(j+1)-d ↔
      j%stage.p_next = uniqueStruckCopyIndex stage.W_n stage.p_next (stage.W_n-d) := by
  have address : stage.W_n*j+(stage.W_n-d)=stage.W_n*(j+1)-d := by
    rw [Nat.mul_add,Nat.mul_one]
    omega
  simpa [wavesetDepthPulse_eq_dvd_indicator stage.hp_next.pos,address] using
    (PairedFTDMWave.pn1_clock_continuation stage (stage.W_n-d) j).1

/-- On a multiple of the distance, the reflected old address has that
distance as a proper divisor once the boundary lies past 2d. -/
theorem donor_blocked_on_multiple {W k d : ℕ} (two : 2≤d) (far : 2*d<W*k) (multiple : d∣k) :
    ¬(W*k-d).Prime := by
  intro prime
  have factor : d∣W*k-d := Nat.dvd_sub (multiple.trans (dvd_mul_left k W)) (dvd_refl _)
  rcases (Nat.dvd_prime prime).mp factor with one | eq <;> omega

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
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left W (show 1≤j+q by omega)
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
  obtain ⟨t,eqn⟩ := (Nat.modEq_iff_dvd' (by omega : base-d≤u)).mp phase.symm
  let k := (j+q)+q*t
  have placed : W*k=u+d := by
    change W*((j+q)+q*t)=u+d
    rw [Nat.mul_add,← Nat.mul_assoc]
    change base+W*q*t=u+d
    omega
  have big : limit<k := by
    by_contra! bad
    have bound := Nat.mul_le_mul_left W bad
    omega
  have index : k%q=j%q := by simp [k,Nat.add_mul_mod_self_left]
  have ueq : W*k-d=u := by omega
  refine ⟨k,big,index,by omega,ueq ▸ prime,?_⟩
  intro A hA c lower
  exact (boundary_winner hA (by omega : d≤W*k) (ueq ▸ prime)).mpr lower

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
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left W (show 1≤j+q by have := qp.pos; omega)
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

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
