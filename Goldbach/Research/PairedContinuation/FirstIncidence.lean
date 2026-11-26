import Goldbach.Research.PairedContinuation.SignedWaveSum
import Goldbach.Research.ProofPathChecks.SemiprimeOwnerMatching
import Goldbach.Research.OffsetTimingReciprocalWave
import Goldbach.Research.SemiprimeDifference

/-! Joint least-prime-factor incidence on the actual lower and reflected
addresses of two rows. The same-row specialization gives an overlap credit. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open FlickerWaveform.Evolution.PnPlusOneFlickerEvolution (PnPlusOneEvolutionStep uniqueStruckCopyIndex)
open FlickerWaveform.PrimeFlicker_Definitions (wavesetDepthPulse_eq_dvd_indicator)
open Goldbach.Research.PairedFTDMWave (pn1_clock_continuation)
open Goldbach.Research.OffsetTimingReciprocalWave (subcubic_semiprime_factorization)
open LimitsAndBounds.GPFownershipRules (minFac_and_gpfOf_semiprime)
open Goldbach.Research.ProofPathChecks.SemiprimeOwnerMatching (received_semiprime)
open Goldbach.Research.FlickerFTDMTransmission (pairedRead pairedRead_at)
open FTDM_Orthogonal_WaveModulator.BurauGapRepresentation (readTDMBurauState)
open FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet (FTDMCodedSample)

/-- An endpoint charged to its least prime factor. Its prime seed passes. -/
def ProperOwner (q n : ℕ) : Prop := n.minFac = q ∧ ¬ n.Prime

instance (q n : ℕ) : Decidable (ProperOwner q n) :=
  inferInstanceAs (Decidable (n.minFac = q ∧ ¬ n.Prime))

/-- The head bound is strict. A square enters with cofactor equal to its source. -/
theorem properOwner_iff {q z n : ℕ} (hq : q.Prime) (hz : z < q)
    (h₂ : 2 ≤ n) (hc : n < (z + 1) ^ 3) :
    ProperOwner q n ↔ ∃ k : ℕ, k.Prime ∧ q ≤ k ∧ n = q * k := by
  constructor
  · rintro ⟨hm, hn⟩
    obtain ⟨p, k, _, hk, _, hpk, hprod, hp⟩ :=
      subcubic_semiprime_factorization h₂ (hm ▸ hz) le_rfl hc hn
    have heq : p = q := hp.symm.trans hm
    exact ⟨k, hk, heq ▸ hpk, heq ▸ hprod⟩
  · rintro ⟨k, hk, hle, rfl⟩
    exact ⟨(minFac_and_gpfOf_semiprime hq hk hle).1, Nat.not_prime_mul hq.ne_one hk.ne_one⟩

/-- At fixed physical endpoints, one lower placement plus one smaller pair
is sufficient to recover the other placement. Handles the midpoint square. -/
theorem two_owners_iff_smaller_pair {q z x g : ℕ} (hq : q.Prime) (hz : z < q)
    (hx : 2 ≤ x) (hxg : x ≤ g) (hc : g < (z + 1) ^ 3) :
    ProperOwner q x ∧ ProperOwner q g ↔
      q ∣ x + g ∧ ∃ k l : ℕ, k.Prime ∧ l.Prime ∧ q ≤ k ∧ k ≤ l ∧
        x = q * k ∧ k + l = (x + g) / q := by
  rw [properOwner_iff hq hz hx (hxg.trans_lt hc), properOwner_iff hq hz (hx.trans hxg) hc]
  constructor
  · rintro ⟨⟨k, hk, hqk, hxk⟩, ⟨l, hl, _, hgl⟩⟩
    rw [hxk, hgl] at hxg ⊢
    rw [← Nat.mul_add, Nat.mul_div_cancel_left _ hq.pos]
    exact ⟨dvd_mul_right .., k, l, hk, hl, hqk, Nat.le_of_mul_le_mul_left hxg hq.pos, rfl, rfl⟩
  · rintro ⟨hd, k, l, hk, hl, hqk, hkl, hxk, hsum⟩
    have h : q * (k + l) = x + g := hsum ▸ Nat.mul_div_cancel' hd
    rw [Nat.mul_add, ← hxk] at h
    exact ⟨⟨k, hk, hqk, hxk⟩, l, hl, hqk.trans hkl, (Nat.add_left_cancel h).symm⟩

/-- At one physical row the smaller target is exactly E/q. Such a hit
charges both sides but consumes a single row. -/
theorem same_row_iff {q z E a : ℕ} (hq : q.Prime) (hz : z < q)
    (ha : a ≤ E) (h₂ : 2 ≤ a) (hmid : a ≤ E - a) (hc : E - a < (z + 1) ^ 3) :
    ProperOwner q a ∧ ProperOwner q (E - a) ↔
      q ∣ E ∧ ∃ k l : ℕ, k.Prime ∧ l.Prime ∧ q ≤ k ∧ k ≤ l ∧ a = q * k ∧ k + l = E / q := by
  simpa only [Nat.add_sub_of_le ha] using two_owners_iff_smaller_pair hq hz h₂ hmid hc

/-- Distinct lower rows on the physical half-carrier force strict cofactor
order. Their smaller even target also has the semiprime witness k*l. -/
theorem distinct_row_witness {q z E a b : ℕ} (hq : q.Prime) (hz : z < q)
    (ha : a ≤ E / 2) (hb : b ≤ E / 2) (hab : a ≠ b) (h₂ : 2 ≤ a)
    (hc : E - b < (z + 1) ^ 3) (hown : ProperOwner q a ∧ ProperOwner q (E - b)) :
    let D := a + (E - b)
    q ∣ D ∧ D / q < E ∧ (2 < q → Even (D / q)) ∧
      ∃ k l : ℕ, k.Prime ∧ l.Prime ∧ q ≤ k ∧ k < l ∧ a = q * k ∧ E - b = q * l ∧
        k + l = D / q ∧ k * l - ((k - 1) * (l - 1) - 1) = D / q ∧
        signedWave (-(k : ℤ)) l / ((l : ℤ) - k) = (D / q : ℕ) := by
  dsimp only
  have hlt : a < E - b := by lia
  obtain ⟨hd, k, l, hk, hl, hqk, _, hx, hsum⟩ :=
    (two_owners_iff_smaller_pair hq hz h₂ hlt.le hc).mp hown
  have hprod : q * (k + l) = a + (E - b) := hsum ▸ Nat.mul_div_cancel' hd
  rw [Nat.mul_add, ← hx] at hprod
  have hg := (Nat.add_left_cancel hprod).symm
  have hkl : k < l := Nat.lt_of_mul_lt_mul_left (hx ▸ hg ▸ hlt)
  have hsmall : (a + (E - b)) / q < E := by
    apply (Nat.div_lt_iff_lt_mul hq.pos).mpr
    exact (show a + (E - b) < E * 2 by lia).trans_le (Nat.mul_le_mul_left E hq.two_le)
  have heven (hodd : 2 < q) : Even ((a + (E - b)) / q) := by
    rw [← hsum]
    exact (hk.odd_of_ne_two (hodd.trans_le hqk).ne').add_odd
      (hl.odd_of_ne_two ((hodd.trans_le hqk).trans hkl).ne')
  refine ⟨hd, hsmall, heven, k, l, hk, hl, hqk, hkl, hx, hg, hsum, ?_, ?_⟩
  · exact (SemiprimeDifference.product_sub_shifted_predecessors hk.two_le hl.two_le).trans hsum
  · rw [← hsum, Nat.cast_add, add_comm (k : ℤ)]
    exact (reflected_factor_wave k l).2.2 hkl.ne

/-- A full return on the integer copy clock. Both products are equivalent
to their original equations, also when h is negative. -/
theorem signed_cofactor_return (A q t i j E k l h : ℤ) :
    (A * (t + q * h) + i = q * (k + A * h) ∧
      E - (A * (t + q * h) + j) = q * (l - A * h)) ↔
    (A * t + i = q * k ∧ E - (A * t + j) = q * l) := by
  rw [mul_add A, mul_add q, mul_sub q, mul_left_comm A q]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> lia

/-- Rebase the native P(n+1) clock at the lower end L of the clipped tile
range. Its first divisibility incidence is root copies after L. -/
theorem first_divisible_copy (s : PnPlusOneEvolutionStep) (L i : ℕ) :
    let r := uniqueStruckCopyIndex s.W_n s.p_next (s.W_n * L + i)
    (∀ d : ℕ, s.p_next ∣ s.W_n * (L + d) + i ↔ d % s.p_next = r) ∧
      s.p_next ∣ s.W_n * (L + r) + i ∧
      ∀ d < r, ¬ s.p_next ∣ s.W_n * (L + d) + i := by
  let a := s.W_n * L + i
  let r := uniqueStruckCopyIndex s.W_n s.p_next a
  have phase (d : ℕ) : s.p_next ∣ s.W_n * (L + d) + i ↔ d % s.p_next = r := by
    have hp := (pn1_clock_continuation s a d).1
    rw [wavesetDepthPulse_eq_dvd_indicator s.hp_next.pos, pow_one] at hp
    have he : s.W_n * (L + d) + i = s.W_n * d + a := by
      dsimp [a]
      rw [Nat.mul_add]
      ac_rfl
    simpa [he, r] using hp
  have hcop := (s.hp_next.coprime_iff_not_dvd.mpr s.h_not_dvd).symm
  have hr : r < s.p_next := by
    simpa [r, uniqueStruckCopyIndex, FlickerWaveform.PrimeFlicker_Definitions.clockPeriod,
      hcop.gcd_eq_one] using FlickerWaveform.PrimeFlicker_Definitions.clockPhaseNat_lt_period
        (A := s.W_n) (a : ℤ) s.hp_next.pos
  exact ⟨phase, (phase r).mpr (Nat.mod_eq_of_lt hr), fun d hd hit =>
    hd.ne ((Nat.mod_eq_of_lt (hd.trans hr)).symm.trans ((phase d).mp hit))⟩

/-- Read the first possible divisibility clock and the placed prime cofactors
at the same copy in a finite clip. This equivalence tests actual ownership. -/
theorem clipped_joint_iff (s : PnPlusOneEvolutionStep) (z L J i j E d : ℕ)
    (hz : z < s.p_next) (h₂ : 2 ≤ s.W_n * (L + d) + i)
    (horient : s.W_n * (L + d) + i ≤ E - (s.W_n * (L + d) + j))
    (hc : E - (s.W_n * (L + d) + j) < (z + 1) ^ 3) :
    let x := s.W_n * (L + d) + i
    let g := E - (s.W_n * (L + d) + j)
    let q := s.p_next
    d < J ∧ ProperOwner q x ∧ ProperOwner q g ↔
      d < J ∧ d % q = uniqueStruckCopyIndex s.W_n q (s.W_n * L + i) ∧
        q ∣ x + g ∧ ∃ k l : ℕ, k.Prime ∧ l.Prime ∧ q ≤ k ∧ k ≤ l ∧
          x = q * k ∧ k + l = (x + g) / q := by
  dsimp only
  rw [two_owners_iff_smaller_pair s.hp_next hz h₂ horient hc]
  constructor
  · rintro ⟨hd, hdiv, k, l, hk, hl, hqk, hkl, hx, hsum⟩
    exact ⟨hd, ((first_divisible_copy s L i).1 d).mp ⟨k, hx⟩, hdiv,
      k, l, hk, hl, hqk, hkl, hx, hsum⟩
  · exact fun ⟨hd, _, hp⟩ => ⟨hd, hp⟩

private theorem next_le_prime (s : PnPlusOneEvolutionStep) {p : ℕ}
    (hp : p.Prime) (hlt : s.p_next < p) : s.p_after ≤ p :=
  le_of_not_gt (fun h => s.h_adj p hlt h hp)

/-- On a native next-prime stage the forward interior consists entirely of
composite coordinates. Reflection gives a division-free signed gap reading. -/
theorem next_prime_wave (s : PnPlusOneEvolutionStep) :
    let p := s.p_next
    let r := s.p_after
    (p : ℤ) + r = signedWave p r - 2 * (Topologies.PureBaseN.interiorGapSum p r : ℤ) ∧
    (r : ℤ) - p = 2 * (∑ j ∈ Finset.range (p + r + 1), (-(p : ℤ) + (j : ℤ))) -
      signedWave p r ∧
    ∀ m ∈ Finset.Ioo p r, ¬ m.Prime := by
  exact ⟨endpoint_sum_from_interior s.h_lt, reflected_gap_from_inclusive ..,
    fun m hm => s.h_adj m (Finset.mem_Ioo.mp hm).1 (Finset.mem_Ioo.mp hm).2⟩

/-- Consecutive native stages give the two square-onset thresholds for a
distinct-row loss. Excluding the lower square promotes both cofactors. -/
theorem distinct_row_onsets (s u : PnPlusOneEvolutionStep) (hsu : u.p_next = s.p_after)
    {z E a b : ℕ} (hz : z < s.p_next) (ha : a ≤ E / 2) (hb : b ≤ E / 2)
    (hab : a ≠ b) (h₂ : 2 ≤ a) (hc : E - b < (z + 1) ^ 3)
    (hown : ProperOwner s.p_next a ∧ ProperOwner s.p_next (E - b)) :
    s.p_next * (s.p_next + s.p_after) ≤ a + (E - b) ∧
    (a ≠ s.p_next ^ 2 → s.p_next * (s.p_after + u.p_after) ≤ a + (E - b)) := by
  obtain ⟨_, _, _, k, l, hk, hl, hqk, hkl, hx, hg, _⟩ :=
    distinct_row_witness s.hp_next hz ha hb hab h₂ hc hown
  have hsum : a + (E - b) = s.p_next * (k + l) := by rw [hx, hg, Nat.mul_add]
  rw [hsum]
  refine ⟨Nat.mul_le_mul_left _ (Nat.add_le_add hqk (next_le_prime s hl (hqk.trans_lt hkl))), ?_⟩
  intro hns
  have hk' := next_le_prime s hk (lt_of_le_of_ne hqk (fun h => hns (by rw [hx, ← h, sq])))
  have hl' := next_le_prime u hl (hsu ▸ hk'.trans_lt hkl)
  exact Nat.mul_le_mul_left _ (Nat.add_le_add hk' hl')

/-- The two divisor and quotient channels on a received FTDM sample. -/
def readsFactors {A : ℕ} (s : FTDMCodedSample A) (q k : ℕ) : Prop :=
  s.lpfDivisor = q ∧ s.lpfCofactor = k ∧ s.gpfDivisor = k ∧ s.gpfCofactor = q

/-- Read the lower signal at a and the upper signal at b. Both use the
original target, anchor, and reflected borrow. -/
theorem two_row_receiver {A E a b q k l : ℕ} (hA : 0 < A) (ha : a ≤ E) (hb : b ≤ E)
    (hq : q.Prime) (hk : k.Prime) (hl : l.Prime) (hqk : q ≤ k) (hql : q ≤ l)
    (hx : a = q * k) (hg : E - b = q * l) :
    readsFactors (pairedRead A E (readTDMBurauState A a)).1 q k ∧
    readsFactors (pairedRead A E (readTDMBurauState A b)).2 q l := by
  have hmirror : E - (E - a) = a := Nat.sub_sub_self ha
  have h := received_semiprime hA (Nat.sub_le E a) (hmirror.trans hx) hq hk hqk
  rw [pairedRead_at hA (Nat.sub_le E a), hmirror] at h
  constructor
  · rw [pairedRead_at hA ha]
    exact h
  · exact received_semiprime hA hb hg hq hl hql

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
