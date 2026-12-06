import Goldbach.Research.MirroredMUR.ShellHeadMatching
import Goldbach.Research.PairedContinuation.LegendreVoidRails

/-! Bisection after a primorial. Keep the physical square-shell clip when
promoting the source prefix. A translated copy retains its wave coordinate. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
open PrimePulseGenerator.FactorialPrimorialGeneratorSource (IsNextPrimeAboveCutoff)
open PairedContinuation.WitnessReturn (cofactorProductRail product_rail_of_even_frame)

/-- All proper transmitted sources at a physical shell address are already
on the clock through N. A prime's depth-one self-pulse stays in the full profile. -/
theorem shell_clock_eq_proper_sources {N n : ℕ} (width : ℕ) (pos : 1 ≤ N)
    (atRow : n ∈ Finset.Ioo (N^2) ((N+1)^2)) :
    scheduledHeadHits N n = properSources width n := by
  obtain ⟨lo,hi⟩ := Finset.mem_Ioo.mp atRow
  have two : 2 ≤ n := by nlinarith
  ext p
  simp only [scheduledHeadHits, scheduled_sources_eq,
    LegendreClosure.LegendreSingleSquareShellCapstone.bp2Primes, properSources,
    Finset.mem_filter, Finset.mem_Ioc, mem_sourceBases two]
  constructor
  · rintro ⟨⟨⟨_,_⟩, prime⟩, hit⟩
    rw [onsetPulse_eq prime.pos] at hit
    by_cases pulse : p*p ≤ n ∧ p ∣ n
    · exact ⟨⟨prime,pulse.2⟩,pulse.1⟩
    · simp [pulse] at hit
  · rintro ⟨⟨prime,div⟩,onset⟩
    have bound : p ≤ N := by
      by_contra! late
      have sqBound := Nat.mul_le_mul late late
      nlinarith only [hi,onset,sqBound]
    exact ⟨⟨⟨prime.pos,bound⟩,prime⟩, by simp [onsetPulse_eq prime.pos,onset,div]⟩

/-- A hit address contributes once, including simultaneous strikes.
Counts all integers strictly between the squares, including 2 at N = 1. -/
theorem full_shell_prime_subtraction {N : ℕ} (pos : 1 ≤ N) :
    let I := Finset.Ioo (N^2) ((N+1)^2)
    (I.filter Nat.Prime).card = 2*N - (I.filter fun n => scheduledHeadHits N n ≠ ∅).card := by
  intro I
  have eq : I.filter Nat.Prime = I.filter (fun n => scheduledHeadHits N n = ∅) := by
    apply Finset.filter_congr
    intro n hn
    have lo := (Finset.mem_Ioo.mp hn).1
    rw [shell_clock_eq_proper_sources 1 pos hn, properSources_empty_iff (by nlinarith : 2 ≤ n)]
  have size : I.card = 2*N := by
    dsimp [I]
    rw [Nat.card_Ioo, show (N+1)^2 = (2*N + 1) + N^2 by ring, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have partition := Finset.card_filter_add_card_filter_not (s := I) (fun n => scheduledHeadHits N n = ∅)
  change _ + (I.filter fun n => scheduledHeadHits N n ≠ ∅).card = I.card at partition
  rw [size] at partition
  rw [eq]
  exact Nat.eq_sub_of_add_eq partition

/-- Addresses passing the pulse screen through the given source cutoff. -/
def clearRows (z : ℕ) (C : Finset ℕ) : Finset ℕ :=
  C.filter fun n => scheduledHeadHits z n = ∅

/-- At the next prime, charge only a square-onset strike reaching a
previously clear address. This works on any child of a physical bisection. -/
theorem clear_rows_next_source {z q : ℕ} (next : IsNextPrimeAboveCutoff z q) (C : Finset ℕ) :
    clearRows q C = (clearRows z C).filter (fun n => ¬(q*q ≤ n ∧ q ∣ n)) := by
  obtain ⟨prime,after,gap⟩ := next
  ext n
  simp only [clearRows, Finset.mem_filter, scheduled_head_empty]
  constructor
  · rintro ⟨member,clear⟩
    exact ⟨⟨member, fun p hp small => clear p hp (small.trans after.le)⟩,
      fun ⟨onset,hit⟩ => clear q prime le_rfl onset hit⟩
  · rintro ⟨⟨member,old⟩,fresh⟩
    refine ⟨member,fun p hp bound onset hit => ?_⟩
    by_cases prior : p ≤ z
    · exact old p hp prior onset hit
    · have equal : p = q := by
        by_contra ne
        exact gap p (Nat.lt_of_not_ge prior) (Nat.lt_of_le_of_ne bound ne) hp
      subst p
      exact fresh ⟨onset,hit⟩

/-- Each newly charged address has this next prime as its unique least
factor. Higher powers and shared strikes incur a single charge. -/
theorem promoted_debit_iff_least_factor {z q n : ℕ} (next : IsNextPrimeAboveCutoff z q)
    (two : 2 ≤ n) (C : Finset ℕ) :
    n ∈ (clearRows z C).filter (fun a => q*q ≤ a ∧ q ∣ a) ↔
      n ∈ C ∧ ¬n.Prime ∧ n.minFac = q := by
  obtain ⟨prime,after,gap⟩ := next
  have lpf := Nat.minFac_prime (show n ≠ 1 from fun h => by linarith)
  simp only [clearRows, Finset.mem_filter, scheduled_head_empty]
  constructor
  · rintro ⟨⟨member,old⟩,onset,hit⟩
    have cap := Nat.minFac_le_of_dvd prime.two_le hit
    have dead : ¬n.Prime := by
      intro np
      have equal := (Nat.prime_dvd_prime_iff_eq prime np).mp hit
      nlinarith [prime.two_le]
    refine ⟨member,dead,le_antisymm cap ?_⟩
    by_contra! smaller
    have prior : n.minFac ≤ z := by
      by_contra! late
      exact gap _ late smaller lpf
    exact old _ lpf prior ((Nat.mul_le_mul cap cap).trans onset) (Nat.minFac_dvd n)
  · rintro ⟨member,dead,owner⟩
    have onset : n.minFac*n.minFac ≤ n := by
      simpa only [sq] using Nat.minFac_sq_le_self (by linarith : 0 < n) dead
    refine ⟨⟨member,fun p pp cap _ hit => ?_⟩,owner ▸ onset,owner ▸ Nat.minFac_dvd n⟩
    have floor := Nat.minFac_le_of_dvd pp.two_le hit
    linarith

/-- A cut at any multiple of W preserves the two physical child counts,
even if the cut is an endpoint or misses the shell. Both use the promoted clock. -/
theorem promoted_bisection_balance {z q : ℕ} (next : IsNextPrimeAboveCutoff z q)
    (C : Finset ℕ) (W k : ℕ) :
    (clearRows q (C.filter fun n => n < k*W)).card +
      (clearRows q (C.filter fun n => k*W ≤ n)).card +
      ((clearRows z C).filter fun n => q*q ≤ n ∧ q ∣ n).card = (clearRows z C).card := by
  have left : clearRows q (C.filter fun n => n < k*W) =
      (clearRows q C).filter fun n => n < k*W := by ext; simp [clearRows, and_comm, and_assoc]
  have right : clearRows q (C.filter fun n => k*W ≤ n) =
      (clearRows q C).filter fun n => ¬ n < k*W := by ext; simp [clearRows, and_comm, and_assoc]
  rw [left,right,Finset.card_filter_add_card_filter_not,clear_rows_next_source next]
  rw [Nat.add_comm,Finset.card_filter_add_card_filter_not]

/-- Within one enlarged period each old unit phase misses exactly its
scheduled copy if that copy is in the selected physical clip. -/
theorem promoted_copy_indices (s : PnPlusOneEvolutionStep) {a : ℕ}
    (unit : a ∈ Topologies.ModularTopologies.unitResidueFinset s.W_n)
    (J : Finset ℕ) (clip : ∀ j ∈ J, j < s.p_next) :
    J.filter (fun j => a+j*s.W_n ∈ Topologies.ModularTopologies.unitResidueFinset
      (s.p_next*s.W_n)) = J.erase (uniqueStruckCopyIndex s.W_n s.p_next a) := by
  ext j
  by_cases member : j ∈ J
  · simp [member, pnPlusOne_unique_struck_copy_iff s unit (clip j member)]
  · simp [member]

/-- For q = 2h+1, after the old period [0,W) the new block [W,qW)
has two halves of h copies. Each contains at least h-1 promoted copies
of each old unit phase. The physical cut is (h+1)W. -/
theorem post_primorial_half_supply (s : PnPlusOneEvolutionStep) {a h : ℕ}
    (unit : a ∈ Topologies.ModularTopologies.unitResidueFinset s.W_n)
    (odd : s.p_next = 2*h+1) :
    ∀ start ∈ ({1,h+1} : Finset ℕ),
      h-1 ≤ ((Finset.Ico start (start+h)).filter fun j =>
        a+j*s.W_n ∈ Topologies.ModularTopologies.unitResidueFinset (s.p_next*s.W_n)).card := by
  intro start side
  have bound : start+h ≤ s.p_next := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at side
    rcases side with rfl | rfl <;> linarith
  rw [promoted_copy_indices s unit _ (fun j hj => (Finset.mem_Ico.mp hj).2.trans_le bound)]
  have size : (Finset.Ico start (start+h)).card = h := by simp
  by_cases hit : uniqueStruckCopyIndex s.W_n s.p_next a ∈ Finset.Ico start (start+h)
  · rw [Finset.card_erase_of_mem hit,size]
  · rw [Finset.erase_eq_of_notMem hit,size]
    exact Nat.sub_le h 1

/-- All remaining composites in the shortened shell head lie on the one
mod-12 rail set by the earlier Goldbach frame at 2(N+1). -/
theorem shell_tail_product_rail {N n : ℕ} (large : 5 ≤ N)
    (head : n ∈ oddShellHead N) (composite : ¬ n.Prime) :
    n%12 = cofactorProductRail (N+1) := by
  have loss : n ∈ earlierTailAddresses 1 N := by
    rw [earlier_tail_addresses_eq Nat.one_pos (by linarith)]
    exact Finset.mem_filter.mpr ⟨head,composite⟩
  obtain ⟨q,src,rfl⟩ := Finset.mem_image.mp loss
  obtain ⟨win,above,top,oq⟩ := Finset.mem_filter.mp src
  obtain ⟨_,qp,rp⟩ := (ForwardBitmapStepping.mem_frameWinners Nat.one_pos).mp win
  have cutoff : 3 ≤ shellSourceCutoff N := by
    have eq := Nat.sub_add_cancel (by linarith : 1 ≤ N)
    have bound : (2*N+3).sqrt < N-1 := Nat.sqrt_lt.mpr (by
      nlinarith [sq_nonneg ((N:ℤ)-5), congrArg (·^2) eq])
    unfold shellSourceCutoff
    exact Nat.le_sub_of_add_le (by linarith [Nat.succ_le_of_lt bound])
  have away {p : ℕ} (hp : p.Prime) (big : 3 < p) : p%3 ≠ 0 :=
    fun zero => (Nat.ne_of_lt big) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.dvd_of_mod_eq_zero zero))
  have hsum : q + (2*(N+1)-q) = 2*(N+1) := Nat.add_sub_of_le (by linarith)
  have hq3 : 3 < q := lt_of_le_of_lt cutoff above
  have hr3 : 3 < 2*(N+1)-q := by linarith
  have orr : (2*(N+1)-q)%2 = 1 := rp.eq_two_or_odd.resolve_left (fun h => by linarith)
  exact product_rail_of_even_frame oq orr (away qp hq3) (away rp hr3) hsum

/-- A head-clear physical address on any other rail survives every later source. -/
theorem shell_prime_off_tail_rail {N n : ℕ} (large : 5 ≤ N) (head : n ∈ oddShellHead N)
    (off : n%12 ≠ cofactorProductRail (N+1)) : n.Prime :=
  Classical.byContradiction (fun composite => off (shell_tail_product_rail large head composite))

/-- At a primorial multiple B with 6 | B, two odd head-clear addresses in
the same shell, summing to 2B, cannot both be late products. -/
theorem reflected_head_pair_has_prime {N a b B : ℕ} (large : 5 ≤ N) (aligned : 6 ∣ B)
    (sum : a+b=2*B) (left : a ∈ oddShellHead N) (right : b ∈ oddShellHead N) :
    a.Prime ∨ b.Prime := by
  by_contra! dead
  have ha := shell_tail_product_rail large left dead.1
  have hb := shell_tail_product_rail large right dead.2
  have oa := (Finset.mem_filter.mp left).2.1
  obtain ⟨k,rfl⟩ := aligned
  have h12 : a % 12 = b % 12 := ha.trans hb.symm
  have h4 : a % 4 = b % 4 := by
    rw [← Nat.mod_mod_of_dvd a (show 4 ∣ 12 from ⟨3, rfl⟩), h12,
        Nat.mod_mod_of_dvd b (show 4 ∣ 12 from ⟨3, rfl⟩)]
  have hsum4 : (a + b) % 4 = 0 := by
    rw [sum, show 2 * (6 * k) = 4 * (3 * k) by ring, Nat.mul_mod_right]
  rw [Nat.add_mod, ← h4] at hsum4
  have hdiv := Nat.div_add_mod (a % 4) 2
  have ho4 : (a % 4) % 2 = 1 := (Nat.mod_mod_of_dvd a (show 2 ∣ 4 from ⟨2, rfl⟩)).trans oa
  rw [show a % 4 + a % 4 = 2 + 4 * ((a % 4) / 2) by linarith, Nat.add_mul_mod_self_left] at hsum4
  norm_num at hsum4

/-- Each distinct lower address in a mirrored head match pays one unit of
actual shell surplus. Choose the surviving arm by its predicted rail. -/
theorem shell_surplus_of_reflected_heads {N B : ℕ} (large : 5 ≤ N) (aligned : 6 ∣ B)
    (D : Finset ℕ) (below : ∀ a ∈ D, a < B) (lower : D ⊆ oddShellHead N)
    (upper : ∀ a ∈ D, 2*B-a ∈ oddShellHead N) :
    D.card ≤ 2*N - ((Finset.Ioo (N^2) ((N+1)^2)).filter fun n => scheduledHeadHits N n ≠ ∅).card := by
  rw [← full_shell_prime_subtraction (by linarith)]
  let pick (a : ℕ) := if a%12 = cofactorProductRail (N+1) then 2*B-a else a
  apply Finset.card_le_card_of_injOn pick
  · intro a ha
    change pick a ∈ (Finset.Ioo (N^2) ((N+1)^2)).filter Nat.Prime
    have lt := below a ha
    have l := lower ha
    have u := upper a ha
    by_cases rail : a%12 = cofactorProductRail (N+1)
    · have off : (2*B-a)%12 ≠ cofactorProductRail (N+1) := by
        have parity := (Finset.mem_filter.mp l).2.1
        obtain ⟨k,rfl⟩ := aligned
        intro hb
        have hsum : a + (2 * (6 * k) - a) = 2 * (6 * k) := Nat.add_sub_of_le (by linarith)
        have h12 : a % 12 = (2 * (6 * k) - a) % 12 := rail.trans hb.symm
        have h4 : a % 4 = (2 * (6 * k) - a) % 4 := by
          rw [← Nat.mod_mod_of_dvd a (show 4 ∣ 12 from ⟨3, rfl⟩), h12,
              Nat.mod_mod_of_dvd (2 * (6 * k) - a) (show 4 ∣ 12 from ⟨3, rfl⟩)]
        have hsum4 : (a + (2 * (6 * k) - a)) % 4 = 0 := by
          rw [hsum, show 2 * (6 * k) = 4 * (3 * k) by ring, Nat.mul_mod_right]
        rw [Nat.add_mod, ← h4] at hsum4
        have hdiv := Nat.div_add_mod (a % 4) 2
        have ho4 : (a % 4) % 2 = 1 :=
          (Nat.mod_mod_of_dvd a (show 2 ∣ 4 from ⟨2, rfl⟩)).trans parity
        rw [show a % 4 + a % 4 = 2 + 4 * ((a % 4) / 2) by linarith,
            Nat.add_mul_mod_self_left] at hsum4
        norm_num at hsum4
      rw [show pick a = 2*B-a from ite_eq_left rail]
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp u).1,shell_prime_off_tail_rail large u off⟩
    · rw [show pick a = a from ite_eq_right rail]
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp l).1,shell_prime_off_tail_rail large l rail⟩
  · intro a ha b hb eq
    have la := below a ha
    have lb := below b hb
    have hsa : a + (2*B-a) = 2*B := Nat.add_sub_of_le (by linarith)
    have hsb : b + (2*B-b) = 2*B := Nat.add_sub_of_le (by linarith)
    dsimp [pick] at eq
    split_ifs at eq <;> linarith

/-- A matched head on two protected rails is a zero-slack native FTDM
Goldbach row. The endpoint shells may have different indices. -/
theorem folded_winner_off_tail_rails {width E a L U : ℕ} (pos : 0 < width)
    (low : 5 ≤ L) (high : 5 ≤ U) (oriented : 2 ≤ a ∧ a ≤ E/2)
    (left : a ∈ oddShellHead L) (right : E-a ∈ oddShellHead U)
    (lp : a%12 ≠ cofactorProductRail (L+1)) (up : (E-a)%12 ≠ cofactorProductRail (U+1)) :
    a ∈ FlickerFTDMTransmission.frameWinners width E :=
  (ForwardBitmapStepping.mem_frameWinners pos).mpr
    ⟨oriented,shell_prime_off_tail_rail low left lp,shell_prime_off_tail_rail high right up⟩

/-- Induction beyond a verified primorial. Assign each new shell to the
first stage containing its last physical address. The extension asks for a
reflected match on the shortened head, with a local aligned center in that
shell. This allows a shell crossing a boundary to retain both pieces. -/
theorem legendre_of_primorial_extensions (W h : ℕ → ℕ) (base : 25 ≤ W 0)
    (step : ∀ k, W (k+1) = (2*h k+1)*W k) (grows : ∀ k, 1 ≤ h k)
    (seed : ∀ N, 1 ≤ N → shellTop N < W 0 →
      ∃ p, N^2 < p ∧ p < (N+1)^2 ∧ p.Prime)
    (hmatches : ∀ k N, 5 ≤ N → W k ≤ shellTop N → shellTop N < (2*h k+1)*W k →
      ∃ B a b, 6 ∣ B ∧ a+b=2*B ∧ a ∈ oddShellHead N ∧ b ∈ oddShellHead N) :
    LegendreClosure.LegendreSingleSquareShellCapstone.LegendreConjectureTarget := by
  have reach (k : ℕ) : W 0+k ≤ W k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have factor := Nat.mul_le_mul_right (W k) (show 3 ≤ 2*h k+1 by linarith [grows k])
      rw [step]
      linarith
  have covered (k N : ℕ) (pos : 1 ≤ N) (inside : shellTop N < W k) :
      ∃ p, N^2 < p ∧ p < (N+1)^2 ∧ p.Prime := by
    induction k with
    | zero => exact seed N pos inside
    | succ k ih =>
      by_cases prior : shellTop N < W k
      · exact ih prior
      · have size := reach k
        have large : 5 ≤ N := by
          by_contra! small
          have hN4 : N ≤ 4 := by linarith [Nat.succ_le_of_lt small]
          have cap := Nat.mul_le_mul hN4 (show N+2 ≤ 6 by linarith)
          unfold shellTop at prior
          linarith [Nat.le_of_not_lt prior]
        obtain ⟨B,a,b,aligned,sum,ha,hb⟩ :=
          hmatches k N large (Nat.le_of_not_lt prior) (step k ▸ inside)
        have witness {n : ℕ} (row : n ∈ oddShellHead N) (prime : n.Prime) :
            ∃ p, N^2 < p ∧ p < (N+1)^2 ∧ p.Prime := by
          obtain ⟨lo,hi⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp row).1
          exact ⟨n,lo,hi,prime⟩
        exact (reflected_head_pair_has_prime large aligned sum ha hb).elim (witness ha) (witness hb)
  intro N pos
  have bound := reach (shellTop N+1)
  simpa only [sq] using covered (shellTop N+1) N pos (by linarith)

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
