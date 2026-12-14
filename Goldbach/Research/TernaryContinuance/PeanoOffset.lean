import Goldbach.CountercaseGoldbachRules
import Goldbach.Research.PairedFTDMWave
import Goldbach.Research.ForwardBitmapStepping

/-! Even offsets on the full paired FTDM carrier. At target 2M, t counts
two-unit steps from an actual predecessor pair. The Peano turnover uses the
physical lower coordinate and includes released and entering witnesses. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.TernaryContinuance

open PairedFTDMWave (pulsePrimePairs pulsePrimePairs_iff_goldbach pulseRSC pulse_species_prime_iff)
open CountercaseGoldbachRules (buildPeanoFivePopulationLedger
  buildPeanoFivePopulationLedger_membership_and_disjoint_unions)
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open ForwardBitmapStepping (shiftedOverlapHits oddSlot frameRow)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource (IsNextPrimeAboveCutoff)

/-- The even offset X = 2t from a certified binary sum to the target 2M. -/
def OffsetAt (A B M t : ℕ) : Prop :=
  t + 2 ≤ M ∧ (pulsePrimePairs A B (2 * (M - t))).Nonempty

/-- Exact meaning of an occupied offset in ordinary integer arithmetic. -/
theorem offset_iff_pair (A B M t : ℕ) :
    OffsetAt A B M t ↔ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a+b+2*t = 2*M := by
  constructor
  · rintro ⟨h, hit⟩
    obtain ⟨w⟩ := (pulsePrimePairs_iff_goldbach ..).mp hit
    exact ⟨w.p₁, w.p₂, w.hp₁, w.hp₂, w.h_le,
      by rw [w.h_sum, ← Nat.mul_add, Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_right t 2) h)]⟩
  · rintro ⟨a, b, pa, pb, hab, sum⟩
    have ht : t+2 ≤ M := by linarith [pa.two_le, pb.two_le]
    exact ⟨ht, (pulsePrimePairs_iff_goldbach ..).mpr
      ⟨⟨a, b, pa, pb, hab, by linarith [Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_right t 2) ht)]⟩⟩⟩

theorem offset_zero_iff (A B M : ℕ) (hM : 2 ≤ M) :
    OffsetAt A B M 0 ↔ Nonempty (GoldbachPrimePair (2 * M)) := by
  simp only [OffsetAt, Nat.zero_add, hM, true_and, Nat.sub_zero, pulsePrimePairs_iff_goldbach]

/-- The initial offset is witnessed by 2+2 for every E ≥ 4. -/
theorem starting_offset (A B : ℕ) {M : ℕ} (hM : 2 ≤ M) : OffsetAt A B M (M - 2) := by
  refine ⟨le_of_eq (Nat.sub_add_cancel hM), ?_⟩
  rw [Nat.sub_sub_self hM]
  exact (pulsePrimePairs_iff_goldbach ..).mpr ValidGoldbachEvenRules.goldbach_four

/-- One certified midpoint residue class s mod d gives physical offset
X ≤ 2(d−1). The quotient is the index of the actual predecessor. -/
theorem bounded_offset_of_rail {A B M s d : ℕ} (hd : 0 < d) (hs : s < d)
    (hM : d + 1 ≤ M)
    (rail : ∀ j, 2 ≤ s + d * j → (pulsePrimePairs A B (2 * (s + d * j))).Nonempty) :
    OffsetAt A B M ((M - s) % d) ∧ (M - s) % d < d := by
  have hlt := Nat.mod_lt (M - s) hd
  have hf := Nat.div_add_mod (M - s) d
  have hsub_s : M - s + s = M := Nat.sub_add_cancel (by linarith)
  have hmod : (M - s) % d + 2 ≤ M := by linarith [Nat.succ_le_of_lt hlt]
  have he : M - (M - s) % d = s + d * ((M - s) / d) :=
    Nat.sub_eq_of_eq_add (by linarith only [hf, hsub_s])
  refine ⟨⟨hmod, ?_⟩, hlt⟩
  rw [he]
  exact rail _ (by linarith only [hf, hsub_s, hmod])

/-- A strict improvement of every positive admissible offset down from the
given bound discharges the binary target by well-founded descent. -/
theorem zero_offset_of_strict_descent {A B M b : ℕ} (start : OffsetAt A B M b)
    (reduce : ∀ t, t ≤ b → 0 < t → OffsetAt A B M t → ∃ u < t, OffsetAt A B M u) :
    OffsetAt A B M 0 := by
  have descend (t : ℕ) : t ≤ b → OffsetAt A B M t → OffsetAt A B M 0 := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro htb ht
      rcases Nat.eq_zero_or_pos t with rfl | hp
      · exact ht
      · obtain ⟨u, hu, hop⟩ := reduce t htb hp ht
        exact ih u hu (hu.le.trans htb) hop
  exact descend b le_rfl start

/-- At a first missing even the least half-offset is already one. -/
theorem first_miss_least_offset {A B M : ℕ} (hM : 3 ≤ M)
    (earlier : ∀ m, 2 ≤ m → m < M → (pulsePrimePairs A B (2 * m)).Nonempty)
    (miss : ¬ (pulsePrimePairs A B (2 * M)).Nonempty) :
    OffsetAt A B M 1 ∧ ∀ t < 1, ¬ OffsetAt A B M t := by
  have hsub : M - 1 + 1 = M := Nat.sub_add_cancel (by linarith)
  refine ⟨⟨by linarith, earlier _ (by linarith) (by linarith)⟩, ?_⟩
  intro t ht h
  have : t = 0 := Nat.lt_one_iff.mp ht
  subst t
  exact miss (by simpa only [Nat.sub_zero] using h.2)

/-- The archived lower-coordinate ledger starts at 3. Above midpoint 2
the paired FTDM carrier's 2 cannot have a prime even complement. -/
theorem pulse_rows_eq_peano_rows (A B : ℕ) {M : ℕ} (hM : 3 ≤ M) :
    pulsePrimePairs A B (2 * M) =
      ((Finset.Icc 3 M).filter Nat.Prime).filter (fun a => (2 * M - a).Prime) := by
  ext a
  simp only [pulsePrimePairs, Finset.mem_filter, Finset.mem_Icc, Nat.mul_div_right M Nat.two_pos]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hl, hu⟩
    have pa := (pulse_species_prime_iff A a hlo).mp hl
    have pb := (pulse_species_prime_iff B (2 * M - a)
      (by linarith [Nat.sub_add_cancel (show a ≤ 2 * M by linarith)])).mp hu
    have ne : a ≠ 2 := by
      rintro rfl
      have dvd : 2 ∣ 2 * M - 2 := ⟨M - 1, by rw [Nat.mul_sub_left_distrib, Nat.mul_one]⟩
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pb).mp dvd
      linarith [Nat.sub_add_cancel (show 2 ≤ 2 * M by linarith)]
    exact ⟨⟨⟨Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hlo ne.symm), hhi⟩, pa⟩, pb⟩
  · rintro ⟨⟨⟨_, hhi⟩, pa⟩, pb⟩
    exact ⟨⟨pa.two_le, hhi⟩, (pulse_species_prime_iff A a pa.two_le).mpr pa,
      (pulse_species_prime_iff B _ pb.two_le).mpr pb⟩

/-- The four possible winning populations at the successor, on the same
physical lower addresses as the full FTDM wave. -/
theorem peano_successor_FTDM (A B W m : ℕ) (hm : 2 ≤ m) :
    let L := buildPeanoFivePopulationLedger W m (m + 1)
    pulsePrimePairs A B (2 * (m + 1)) =
      L.retainedTwin ∪ L.relRough ∪ L.relWheel ∪ L.entrantWin := by
  rw [pulse_rows_eq_peano_rows A B (by linarith : 3 ≤ m + 1)]
  exact (buildPeanoFivePopulationLedger_membership_and_disjoint_unions W m (m + 1)).2.2.2.2.2.2.2.1.2.2.2

/-- The complement reflection at a Cayley apex, as a permutation of ℤ. -/
def cayleyReflection (E : ℤ) : Equiv.Perm ℤ where
  toFun x := E - x
  invFun x := E - x
  left_inv _ := by dsimp only; ring
  right_inv _ := by dsimp only; ring

/-- Composition in the permutation group transports the reflected address
by the difference of the two apices. -/
theorem cayley_peano_translation (E h x : ℤ) :
    (cayleyReflection (E + h) * cayleyReflection E) x = x + h := by
  change E + h - (E - x) = x + h
  ring

/-- At a fixed reverse index, the Cayley group step on the forward address
is the exact Peano slide of both decoded FTDM samples in the MUR bitmap. -/
theorem cayley_bitmap_slide {A P s j : ℕ} (hA : 0 < A) (hj : 2 * (j+1) ≤ P) :
    let E : ℤ := (P : ℤ) + 3 + 2 * s
    (cayleyReflection (E + 2) * cayleyReflection E) (oddSlot (s+j)) = (oddSlot (s+1+j) : ℤ) ∧
    (frameRow A P (s+1) j).1 = (frameRow A P s (j+1)).1 ∧
    (frameRow A P (s+1) j).2 = (frameRow A P s j).2 := by
  refine ⟨?_, ForwardBitmapStepping.slide_frameRow hA hj⟩
  rw [cayley_peano_translation]
  simp only [oddSlot, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- The oriented winning bitmap for the actual P to Q step equals the
Peano population union at the same target. -/
theorem bitmap_eq_peano_populations {P Q A s m : ℕ} (W : ℕ) (hA : 0 < A)
    (hp : P.Prime) (h₃ : 3 ≤ P) (hq : IsNextPrimeAboveCutoff P Q)
    (hstop : P+3+2*s ≤ Q+1) (he : P+3+2*s = 2*(m+1)) :
    let L := buildPeanoFivePopulationLedger W m (m+1)
    ((shiftedOverlapHits P s).filter (fun j => oddSlot (s+j) ≤ P-2*j)).image
      (fun j => oddSlot (s+j)) =
      L.retainedTwin ∪ L.relRough ∪ L.relWheel ∪ L.entrantWin := by
  rw [ForwardBitmapStepping.forward_eq_frameWinners hA hp h₃ hq hstop,
    FlickerFTDMTransmission.frameWinners_eq_pulsePrimePairs hA, he]
  exact peano_successor_FTDM A A W m (by linarith)

/-- Successive even targets 210k+206 and 210k+208 cannot retain any prime
summand in any orientation. A prime pair at the successor must be newly won. -/
theorem no_shared_prime_on_208 (k : ℕ) {a b c : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (old : a + b = 210 * k + 206) (next : a + c = 210 * k + 208) : False := by
  have h203 : ¬ (210 * k + 203).Prime := by
    intro h
    have hd : 7 ∣ 210 * k + 203 := ⟨30 * k + 29, by ring⟩
    have he := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 7) h).mp hd
    linarith
  have h205 : ¬ (210 * k + 205).Prime := by
    intro h
    have hd : 5 ∣ 210 * k + 205 := ⟨42 * k + 41, by ring⟩
    have he := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) h).mp hd
    linarith
  have nonzero {p : ℕ} (hp : p.Prime) (hne : p ≠ 3) : p % 3 ≠ 0 := fun hz =>
    hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero hz)).symm
  have ha3 := nonzero ha (fun h => h203 ((show b = 210 * k + 203 by linarith) ▸ hb))
  have hb3 := nonzero hb (fun h => h203 ((show a = 210 * k + 203 by linarith) ▸ ha))
  have hc3 := nonzero hc (fun h => h205 ((show a = 210 * k + 205 by linarith) ▸ ha))
  have hmod1 : (a % 3 + b % 3) % 3 = 2 := by
    rw [← Nat.add_mod, old, show 210 * k + 206 = 3 * (70 * k + 68) + 2 by ring, Nat.mul_add_mod]
  have hmod2 : (a % 3 + c % 3) % 3 = 1 := by
    rw [← Nat.add_mod, next, show 210 * k + 208 = 3 * (70 * k + 69) + 1 by ring, Nat.mul_add_mod]
  have ha_lt := Nat.mod_lt a (by norm_num : 0 < 3)
  have hb_lt := Nat.mod_lt b (by norm_num : 0 < 3)
  have hc_lt := Nat.mod_lt c (by norm_num : 0 < 3)
  generalize hra : a % 3 = ra at ha3 ha_lt hmod1 hmod2
  generalize hrb : b % 3 = rb at hb3 hb_lt hmod1
  generalize hrc : c % 3 = rc at hc3 hc_lt hmod2
  interval_cases ra <;> interval_cases rb <;> interval_cases rc <;> simp_all

end ExactFlickerTheorem.Goldbach.Research.TernaryContinuance
