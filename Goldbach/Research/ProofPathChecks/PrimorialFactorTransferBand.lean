import Goldbach.Research.ProofPathChecks.SemiprimeFactorTransfers

/-! A contiguous certificate from the 399th to the 420th multiple of 13#.
Each set bit witnesses both an original prime/semiprime row and a prime pair
obtained by reflecting a factor of that very semiprime at the same target. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.PrimorialFactorTransferBand

open Goldbach.Research.SquareTailCoverage (sources mem_sources pulseTrain pulseTrain_bit joinRays joinRays_bit)
open Goldbach.Research.ProofPathChecks.SegmentedRailCoverage (segmentPrime segmentPrime_bit goldbach_below_twelve_million)
open Goldbach.Research.ProofPathChecks.RoughOwnerCapacity (Row)
open Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)
open Goldbach.Research.FlickerFTDMTransmission (frameWinners frameWinners_nonempty_iff_goldbach)
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)

private def seedPrimes (limit : ℕ) := (sources limit).filter (fun p => 11≤p)

private theorem mem_seed {x H : ℕ} : x∈seedPrimes H ↔ (x≤H ∧ x.Prime) ∧ 11≤x := by
  simp [seedPrimes,mem_sources]

private def transferMask (lo width : ℕ) : ℕ :=
  let pad := 907*67
  let primes := segmentPrime (lo-pad) (width+pad)
  joinRays (seedPrimes 907) fun x =>
    (primes >>> (pad-x)) &&&
      joinRays ((seedPrimes 67).filter (fun b => b≠x)) (fun b => primes >>> (pad-x*b))

private theorem mask_receipt {lo width i : ℕ} (hl : 2*(907*67)<lo)
    (bit : (transferMask lo width).testBit i=true) :
    ∃ x b : ℕ, x.Prime ∧ b.Prime ∧ 11≤x ∧ 11≤b ∧ x≠b ∧ x≤907 ∧ b≤67 ∧
      (lo+i-x).Prime ∧ (lo+i-x*b).Prime := by
  obtain ⟨x,hx,hbit⟩ := (joinRays_bit ..).mp bit
  obtain ⟨⟨hxB,hpx⟩,hlx⟩ := mem_seed.mp hx
  rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight,segmentPrime_bit] at hbit
  obtain ⟨⟨_,hpx'⟩,hb'⟩ := hbit
  obtain ⟨b,hb,hpb'⟩ := (joinRays_bit ..).mp hb'
  obtain ⟨hb,hne⟩ := List.mem_filter.mp hb
  obtain ⟨⟨hbB,hpb⟩,hlb⟩ := mem_seed.mp hb
  have hd : x*b≤907*67 := Nat.mul_le_mul hxB hbB
  rw [Nat.testBit_shiftRight,segmentPrime_bit] at hpb'
  refine ⟨x,b,hpx,hpb,hlx,hlb, (of_decide_eq_true hne).symm,hxB,hbB,?_,?_⟩
  · convert hpx' using 1
    omega
  · obtain ⟨_,hp⟩ := hpb'
    convert hp using 1
    omega

private def lo13 : ℕ := 399*30030
private def width13 : ℕ := (420-399)*30030

private def evenMask : ℕ := (2^width13-1) &&& pulseTrain 2 (width13.log2+1)

set_option maxRecDepth 20000 in
set_option exponentiation.threshold 800000 in
set_option maxHeartbeats 6000000 in
private theorem all_bits : transferMask lo13 width13 &&& evenMask = evenMask := by decide +kernel

private theorem even_bit {i : ℕ} (hi : i<width13) (he : 2∣i) : evenMask.testBit i=true := by
  rw [evenMask,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_two_pow_sub_one,pulseTrain_bit (by decide : 0<2)]
  have hh := Nat.lt_log2_self (n := width13)
  exact ⟨decide_eq_true hi,he,by omega⟩

theorem transfer_band {A E : ℕ} (hA : 0<A) (hl : 399*30030≤E) (hh : E<420*30030) (he : E%2=0) :
    ∃ a q r x : ℕ, Row E 11 a q r ∧ (x=q ∨ x=r) ∧ x≤907 ∧ x∈frameWinners A E := by
  let i := E-lo13
  have hi : i<width13 := by dsimp [i,lo13,width13]; omega
  have hei : 2∣i := by dsimp [i,lo13]; omega
  have eq := congrArg (fun u : ℕ => u.testBit i) all_bits
  change (_ &&& evenMask).testBit i = _ at eq
  rw [Nat.testBit_and,even_bit hi hei,Bool.and_true] at eq
  obtain ⟨x,b,hx,hb,hlx,hlb,hne,hxB,hbB,hxp,hap⟩ := mask_receipt (by decide) eq
  have hE : lo13+i=E := by dsimp [lo13,i]; omega
  rw [hE] at hxp hap
  have hd : x*b≤907*67 := Nat.mul_le_mul hxB hbB
  have hpos := Nat.mul_pos hx.pos hb.pos
  let a := E-x*b
  have hsum : a+x*b=E := by dsimp [a]; omega
  have hunit : ¬a∣E := by
    rw [← hsum,Nat.dvd_add_right (dvd_refl a)]
    intro h
    have := Nat.le_of_dvd hpos h
    dsimp [a] at this
    omega
  have winner : x∈frameWinners A E :=
    (mem_frameWinners hA).mpr ⟨⟨hx.two_le,by omega⟩,hx,hxp⟩
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · exact ⟨a,x,b,x,⟨hap,hunit,hx,hb,hlx,hlt,hsum⟩,Or.inl rfl,hxB,winner⟩
  · exact ⟨a,b,x,x,⟨hap,hunit,hb,hx,hlb,hgt,by simpa [Nat.mul_comm] using hsum⟩,Or.inr rfl,hxB,winner⟩

theorem goldbach_below_12612600 {E : ℕ} (hl : 4≤E) (hh : E<12612600) (he : E%2=0) :
    Nonempty (GoldbachPrimePair E) := by
  by_cases h : E<12000000
  · exact goldbach_below_twelve_million hl he h
  · obtain ⟨_,_,_,x,_,_,_,hw⟩ := transfer_band (A := 30030) (by decide) (by omega) hh he
    exact (frameWinners_nonempty_iff_goldbach (by decide : 0<30030) E).mp ⟨x,hw⟩

open ExactFlickerGeneralizedGoldbachBinary

theorem binary_goldbach_from_activation_above_6306299 (h : MidpointWaveActivationAbove 6306299) :
    ∀ E : ℕ, 4≤E → E%2=0 → Nonempty (GoldbachPrimePair E) := by
  apply binary_goldbach_from_wave_activation_and_ftdm_selector (A := 1) (W := 1) le_rfl Nat.one_pos _ h
  intro M h2 hM
  exact goldbach_below_12612600 (by omega) (by omega) (by omega)

private theorem misses_of_prime_gap {A base H E x : ℕ} (hA : 0<A) (hh : H≤base)
    (hl : base≤E) (hu : E≤base+58) (hx : x≤H)
    (gap : segmentPrime (base-H) (H+57)=0) : x∉frameWinners A E := by
  intro hit
  obtain ⟨⟨hx2,_⟩,_,hp⟩ := (mem_frameWinners hA).mp hit
  let i := E-x-(base-H)
  have hi : i<H+57 := by dsimp [i]; omega
  have he : base-H+i=E-x := by dsimp [i]; omega
  have hb := (segmentPrime_bit (base-H) (H+57) i).mpr ⟨hi,he.symm ▸ hp⟩
  simp [gap] at hb

set_option maxRecDepth 20000 in
private theorem gap13 : segmentPrime (12072060-22) (22+57)=0 := by decide +kernel

set_option maxRecDepth 20000 in
private theorem gap5 : segmentPrime (12415740-58) (58+57)=0 := by decide +kernel

/-- All thirty even offsets in each of these primorial-anchored cells have a
factor-transfer witness. Every possible small summand through H misses there. -/
theorem two_clipped_cells {A base H E : ℕ} (hA : 0<A)
    (cell : (base=402*30030 ∧ H=22) ∨ (base=413858*30 ∧ H=58))
    (hl : base≤E) (hu : E≤base+58) (he : E%2=0) :
    (∀ x≤H, x∉frameWinners A E) ∧
      ∃ a q r x : ℕ, Row E 11 a q r ∧ (x=q ∨ x=r) ∧ H<x ∧ x≤907 ∧ x∈frameWinners A E := by
  have miss : ∀ x≤H, x∉frameWinners A E := by
    intro x hx
    rcases cell with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact misses_of_prime_gap hA (by decide) hl hu hx gap13
    · exact misses_of_prime_gap hA (by decide) hl hu hx gap5
  obtain ⟨a,q,r,x,row,hx,h907,win⟩ := transfer_band hA (by rcases cell with h|h <;> omega)
    (by rcases cell with h|h <;> omega) he
  exact ⟨miss,a,q,r,x,row,hx,by by_contra! h; exact miss x h win,h907,win⟩

set_option maxRecDepth 20000 in
/-- The left side of the 2310-cut at 18,893,490 supplies this rail-8 row.
Both factors clear source 3. Only the LPF transfer survives the square tail. -/
theorem rail_eight_factor_receipt {A : ℕ} (hA : 0<A) :
    Row 37787012 9 18891559 103 183451 ∧
    103 ∈ frameWinners A 37787012 ∧ 183451 ∉ frameWinners A 37787012 := by
  have prime (n : ℕ) (ok : OtherLocalLawsAndLimits.isPrimeSqrtExec n=true) : n.Prime :=
    (OtherLocalLawsAndLimits.isPrimeSqrtExec_eq_true_iff_prime n).mp ok
  refine ⟨⟨prime _ (by decide +kernel),by decide,by decide,prime _ (by decide +kernel),
    by decide,by decide,by decide⟩,(mem_frameWinners hA).mpr ⟨by decide,by decide,prime _ (by decide +kernel)⟩,?_⟩
  intro hw
  have hp := ((mem_frameWinners hA).mp hw).2.2
  have hd : 2161∣37787012-183451 := by decide
  rcases (Nat.dvd_prime hp).mp hd with h|h <;> norm_num at h

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.PrimorialFactorTransferBand
