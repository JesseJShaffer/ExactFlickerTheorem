import Goldbach.Research.MirroredMUR.ReciprocalShadow
import Mathlib.Data.Nat.Count

/-! Stage 11 v0.3a cofactor counts on a physical mod-12 rail. Each owner
has the exact clipped quotient interval from the Goldbach donor ledger. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open LegendreClosure.LegendreSingleSquareShellCapstone

/-- Count a positive cofactor up to and including t. -/
def railCofactorPrefix (W a t : ℕ) : ℕ :=
  Nat.count (fun i => (i+1).Coprime W ∧ (i+1)%12 = a) t

private theorem count_period_blocks (f : ℕ → Prop) [DecidablePred f] {P : ℕ}
    (periodic : ∀ i, f (i+P) = f i) (k r : ℕ) :
    Nat.count f (k*P+r) = k * Nat.count f P + Nat.count f r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_right_comm (k*P) P r, Nat.count_add']
    have counts : Nat.count (fun i => f (i+P)) (k*P+r) = Nat.count f (k*P+r) := by
      rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      exact congrArg Finset.card (Finset.filter_congr (fun i _ => (periodic i).to_iff))
    rw [counts, ih, Nat.succ_mul]
    ring

/-- Any joint period works, in particular lcm(W,12). Both the quotient
and the residual physical phase contribute. -/
theorem rail_cofactor_complete_periods {W P : ℕ} (wheel : W ∣ P) (twelve : 12 ∣ P) (a t : ℕ) :
    railCofactorPrefix W a t = t/P * railCofactorPrefix W a P + railCofactorPrefix W a (t%P) := by
  let f := fun i : ℕ => (i+1).Coprime W ∧ (i+1)%12 = a
  have periodic (i : ℕ) : f (i+P) = f i := by
    have shift : i+P+1 = i+1+P := Nat.add_right_comm i P 1
    have cop : (i+1+P).Coprime W ↔ (i+1).Coprime W := by
      obtain ⟨k, hk⟩ := wheel
      rw [hk, Nat.coprime_add_mul_left_left]
    exact propext (by
      dsimp only [f]
      rw [shift, cop, Nat.add_mod (i+1) P, Nat.mod_eq_zero_of_dvd twelve]
      simp)
  have blocks := count_period_blocks f periodic (t/P) (t%P)
  rwa [Nat.mul_comm (t/P) P, Nat.div_add_mod] at blocks

theorem cofactor_rail_of_product {q a r : ℕ} (unitRail : q%12 = 1 ∨ q%12 = 5 ∨ q%12 = 7 ∨ q%12 = 11)
    (canonical : a < 12) : (q*r)%12 = a ↔ r%12 = (q*a)%12 := by
  have square : (q*q)%12 = 1 := by
    rw [Nat.mul_mod]
    rcases unitRail with h|h|h|h <;> rw [h]
  have cancel (n : ℕ) : q*(q*n) ≡ n [MOD 12] := by
    change _ % 12 = n%12
    rw [← Nat.mul_assoc, Nat.mul_mod (q*q) n, square]
    simp
  have equiv : q*r ≡ a [MOD 12] ↔ r ≡ q*a [MOD 12] :=
    ⟨fun e => (cancel r).symm.trans (e.mul_left q), fun e => (e.mul_left q).trans (cancel a)⟩
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt canonical] using equiv

private theorem rail_prefix_card (W a t : ℕ) :
    railCofactorPrefix W a t = ((Finset.Ioc 0 t).filter (fun r => r.Coprime W ∧ r%12 = a)).card := by
  rw [railCofactorPrefix, Nat.count_eq_card_filter_range]
  apply Finset.card_bij (fun n _ => n+1)
  · intro n hn
    obtain ⟨inside, mark⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.succ_pos n, Finset.mem_range.mp inside⟩, mark⟩
  · intro n _ m _ same
    exact Nat.add_right_cancel same
  · intro r hr
    obtain ⟨inside, mark⟩ := Finset.mem_filter.mp hr
    obtain ⟨lo, hi⟩ := Finset.mem_Ioc.mp inside
    have hsub : r - 1 + 1 = r := Nat.sub_add_cancel (Nat.succ_le_of_lt lo : 1 ≤ r)
    refine ⟨r-1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.sub_lt lo Nat.zero_lt_one) hi), ?_⟩, hsub⟩
    simpa only [hsub] using mark

private theorem rail_prefix_interval (W a lo hi : ℕ) :
    ((Finset.Ioc lo hi).filter (fun r => r.Coprime W ∧ r%12 = a)).card =
      railCofactorPrefix W a hi - railCofactorPrefix W a lo := by
  let part := fun t => (Finset.Ioc 0 t).filter (fun r => r.Coprime W ∧ r%12 = a)
  have mono {s t : ℕ} (le : s ≤ t) : part s ⊆ part t :=
    Finset.filter_subset_filter _ (fun r hr => Finset.mem_Ioc.mpr
      ⟨(Finset.mem_Ioc.mp hr).1, (Finset.mem_Ioc.mp hr).2.trans le⟩)
  have eq : (Finset.Ioc lo hi).filter (fun r => r.Coprime W ∧ r%12 = a) = part hi \ part lo := by
    ext r
    simp only [part, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hprop⟩
      exact ⟨⟨⟨Nat.lt_of_le_of_lt (Nat.zero_le lo) hlo, hhi⟩, hprop⟩,
        fun ⟨⟨_, hle⟩, _⟩ => not_le_of_gt hlo hle⟩
    · rintro ⟨⟨⟨hpos, hhi⟩, hprop⟩, hnot⟩
      exact ⟨⟨Nat.lt_of_not_le fun hle => hnot ⟨⟨hpos, hle⟩, hprop⟩, hhi⟩, hprop⟩
  rw [eq, rail_prefix_card, rail_prefix_card]
  by_cases order : lo ≤ hi
  · exact Finset.card_sdiff_of_subset (mono order)
  · have sub := mono (le_of_not_ge order)
    change (part hi \ part lo).card = (part hi).card-(part lo).card
    rw [Finset.sdiff_eq_empty_iff_subset.mpr sub, Finset.card_empty,
      Nat.sub_eq_zero_of_le (Finset.card_le_card sub)]

/-- Exact prospective source row from two evaluations of the periodic prefix.
The lower endpoint of the quotient window is open. -/
theorem clipped_rail_cofactor_floor {q L a : ℕ} (pos : 0 < q) (start : 0 < L)
    (unitRail : q%12 = 1 ∨ q%12 = 5 ∨ q%12 = 7 ∨ q%12 = 11) (canonical : a < 12)
    (S H W : ℕ) :
    (clippedCofactors ((Finset.Icc L H).filter (fun n => n%12 = a)) W S L H q).card =
      railCofactorPrefix W ((q*a)%12) (H/q) - railCofactorPrefix W ((q*a)%12) (max S ((L-1)/q)) := by
  rw [← rail_prefix_interval]
  congr 1
  ext r
  have low : L ≤ q*r ↔ (L-1)/q < r := by
    rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm r q, Nat.lt_iff_add_one_le,
      Nat.sub_add_cancel (Nat.succ_le_of_lt start : 1 ≤ L)]
  have high : q*r ≤ H ↔ r ≤ H/q := by rw [Nat.le_div_iff_mul_le pos, Nat.mul_comm]
  simp only [clippedCofactors, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, max_lt_iff,
    low, high, cofactor_rail_of_product unitRail canonical, Nat.succ_le_iff]
  tauto

/-- Promoting the wheel by one fresh source removes the old cofactor rail
at the reciprocal scale t/p. The formula uses only the old wheel. -/
theorem rail_prefix_promote {p W a : ℕ} (prime : p.Prime) (fresh : p.Coprime W)
    (unitRail : p%12 = 1 ∨ p%12 = 5 ∨ p%12 = 7 ∨ p%12 = 11)
    (canonical : a < 12) (t : ℕ) :
    railCofactorPrefix W a t = railCofactorPrefix (W*p) a t +
      railCofactorPrefix W ((p*a)%12) (t/p) := by
  let old := (Finset.Ioc 0 t).filter (fun r => r.Coprime W ∧ r%12 = a)
  let donor := (Finset.Ioc 0 (t/p)).filter (fun u => u.Coprime W ∧ u%12 = (p*a)%12)
  have live : old.filter (fun r => ¬p ∣ r) =
      (Finset.Ioc 0 t).filter (fun r => r.Coprime (W*p) ∧ r%12 = a) := by
    ext r
    simp only [old, Finset.mem_filter, Nat.coprime_mul_iff_right]
    have cop : r.Coprime p ↔ ¬p ∣ r := Nat.coprime_comm.trans prime.coprime_iff_not_dvd
    tauto
  have removed : donor.card = (old.filter (fun r => p ∣ r)).card := by
    apply Finset.card_bij (fun u _ => p*u)
    · intro u hu
      obtain ⟨bounds, cop, rail⟩ := Finset.mem_filter.mp hu
      obtain ⟨positive, upper⟩ := Finset.mem_Ioc.mp bounds
      have high := (Nat.le_div_iff_mul_le prime.pos).mp upper
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨Nat.mul_pos prime.pos positive, by simpa only [Nat.mul_comm] using high⟩,
        Nat.coprime_mul_iff_left.mpr ⟨fresh, cop⟩,
        (cofactor_rail_of_product unitRail canonical).mpr rail⟩, dvd_mul_right _ _⟩
    · intro u _ v _ eq
      exact Nat.eq_of_mul_eq_mul_left prime.pos eq
    · intro r hr
      obtain ⟨present, ⟨u, rfl⟩⟩ := Finset.mem_filter.mp hr
      obtain ⟨bounds, cop, rail⟩ := Finset.mem_filter.mp present
      obtain ⟨positive, upper⟩ := Finset.mem_Ioc.mp bounds
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩,
        (Nat.coprime_mul_iff_left.mp cop).2,
        (cofactor_rail_of_product unitRail canonical).mp rail⟩, rfl⟩
      · exact (Nat.pos_of_mul_pos_left positive)
      · exact (Nat.le_div_iff_mul_le prime.pos).mpr (by simpa only [Nat.mul_comm] using upper)
  have split := old.card_filter_add_card_filter_not (fun r => p ∣ r)
  rw [live, ← removed] at split
  simpa only [rail_prefix_card, Nat.add_comm] using split.symm

private theorem rail_prefix_mono (W a : ℕ) {s t : ℕ} (le : s ≤ t) :
    railCofactorPrefix W a s ≤ railCofactorPrefix W a t := by
  rw [rail_prefix_card, rail_prefix_card]
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ fun _ h => Finset.mem_Ioc.mpr
    ⟨(Finset.mem_Ioc.mp h).1, (Finset.mem_Ioc.mp h).2.trans le⟩

/-- The lost charges on a particular clipped cofactor interval can be
forecast from the old wheel at the two divided endpoints, including empty clips. -/
theorem clipped_rail_promotion {p W a : ℕ} (prime : p.Prime) (fresh : p.Coprime W)
    (unitRail : p%12 = 1 ∨ p%12 = 5 ∨ p%12 = 7 ∨ p%12 = 11)
    (canonical : a < 12) (lo hi : ℕ) :
    railCofactorPrefix W a hi - railCofactorPrefix W a lo =
      (railCofactorPrefix (W*p) a hi - railCofactorPrefix (W*p) a lo) +
      (railCofactorPrefix W ((p*a)%12) (hi/p) - railCofactorPrefix W ((p*a)%12) (lo/p)) := by
  rw [rail_prefix_promote prime fresh unitRail canonical hi,
    rail_prefix_promote prime fresh unitRail canonical lo]
  rcases le_total lo hi with le | le
  · have h1 := rail_prefix_mono (W*p) a le
    have h2 := rail_prefix_mono W ((p*a)%12) (Nat.div_le_div_right le : lo/p ≤ hi/p)
    have aux : ∀ {a₁ b₁ a₀ b₀ : ℕ}, a₀ ≤ a₁ → b₀ ≤ b₁ →
        (a₁ + b₁) - (a₀ + b₀) = (a₁ - a₀) + (b₁ - b₀) := by
      intro a₁ b₁ a₀ b₀ ha hb
      apply Nat.sub_eq_of_eq_add
      have hre : (a₁ - a₀) + (b₁ - b₀) + (a₀ + b₀) = (a₁ - a₀ + a₀) + (b₁ - b₀ + b₀) := by ring
      rw [hre, Nat.sub_add_cancel ha, Nat.sub_add_cancel hb]
    exact aux h1 h2
  · have h1 := rail_prefix_mono (W*p) a le
    have h2 := rail_prefix_mono W ((p*a)%12) (Nat.div_le_div_right le : hi/p ≤ lo/p)
    rw [Nat.sub_eq_zero_of_le (Nat.add_le_add h1 h2),
      Nat.sub_eq_zero_of_le h1, Nat.sub_eq_zero_of_le h2, Nat.add_zero]

/-- The next source fires at this physical copy on every replay of the old
wave. No division or factorization of the endpoint is needed to find it. -/
theorem next_source_dvd_at_copy
    (s : FlickerWaveform.Evolution.PnPlusOneFlickerEvolution.PnPlusOneEvolutionStep) (j b : ℕ) :
    s.p_next ∣ s.W_n*j+b ↔ j%s.p_next =
      FlickerWaveform.Evolution.PnPlusOneFlickerEvolution.uniqueStruckCopyIndex s.W_n s.p_next b := by
  have fire := (PairedFTDMWave.pn1_clock_continuation s b j).1
  simpa only [FlickerWaveform.PrimeFlicker_Definitions.wavesetDepthPulse_eq_dvd_indicator
    s.hp_next.pos, pow_one, ite_eq_left_iff, zero_ne_one, imp_false, not_not] using fire

/-- The very same Stage 11 promotion gives the new aggregate rail count
and its individual surviving physical copies with their quotient and phase. -/
theorem next_prime_rail_step
    (s : FlickerWaveform.Evolution.PnPlusOneFlickerEvolution.PnPlusOneEvolutionStep)
    (unitRail : s.p_next%12 = 1 ∨ s.p_next%12 = 5 ∨ s.p_next%12 = 7 ∨ s.p_next%12 = 11)
    {a : ℕ} (canonical : a < 12) (t j b : ℕ) :
    railCofactorPrefix s.W_n a t = railCofactorPrefix (s.W_n*s.p_next) a t +
      railCofactorPrefix s.W_n ((s.p_next*a)%12) (t/s.p_next) ∧
    ((s.W_n*j+b).Coprime (s.W_n*s.p_next) ↔ (s.W_n*j+b).Coprime s.W_n ∧
      j%s.p_next ≠ FlickerWaveform.Evolution.PnPlusOneFlickerEvolution.uniqueStruckCopyIndex
        s.W_n s.p_next b) := by
  refine ⟨rail_prefix_promote s.hp_next (s.hp_next.coprime_iff_not_dvd.mpr s.h_not_dvd)
    unitRail canonical t, ?_⟩
  rw [Nat.coprime_mul_iff_right, Nat.coprime_comm (n := s.W_n*j+b) (m := s.p_next),
    s.hp_next.coprime_iff_not_dvd, next_source_dvd_at_copy]

/-- At the owner-specific reciprocal square root each prospective charge on
the raw bank is genuine. This includes banks clipped to a reflected donor or rail. -/
theorem reciprocal_wheel_exact_on_bank {ws z S A B : ℕ} (wheel : ℕ → ℕ)
    (D resolved : Finset ℕ) (shell : SingleSquareShell S A B) (cube : B < (z+1)^3)
    (headFits : ∀ p, p.Prime → p ∣ ws → p ≤ z) (done : resolved ⊆ bp2Primes z S)
    (fits : ∀ q ∈ bp2Primes z S, cofactorWheelFits (wheel q) S B q)
    (enough : ∀ q ∈ bp2Primes z S \ resolved, ∀ p, p.Prime → p ≤ (B/q).sqrt → p ∣ wheel q) :
    let T := D ∩ bp1RoughSurvivors ws z A B
    cellVoidMargin T D (bp2Primes z S) resolved wheel S A B = ((primesOnSubset T).card : ℤ) := by
  classical
  let T := D ∩ bp1RoughSurvivors ws z A B
  have balanced := shadow_debits_recover_prime_count (T := T) wheel shell cube
    Finset.inter_subset_right Finset.inter_subset_left fits resolved done
  have empty (q : ℕ) (pending : q ∈ bp2Primes z S \ resolved) :
      (clippedCofactors (D \ T) (wheel q) S A B q).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r slot
    obtain ⟨_, _, _, off, cop⟩ := Finset.mem_filter.mp slot
    obtain ⟨physical, outside⟩ := Finset.mem_sdiff.mp off
    apply outside
    apply Finset.mem_inter.mpr
    refine ⟨physical, (cofactor_head_iff_reciprocal_clear cube (Finset.mem_sdiff.mp pending).1
      headFits slot).mpr ?_⟩
    intro p pp small hit
    exact pp.ne_one (Nat.dvd_one.mp (cop.gcd_eq_one ▸ Nat.dvd_gcd hit (enough q pending p pp small)))
  simpa only [Finset.sum_eq_zero empty, Nat.cast_zero, add_zero] using balanced

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
