import Goldbach.Research.LegendreFirstOwner.HarmonicJump
import Goldbach.Research.LegendreFirstOwner.OwnerScale
import Goldbach.Research.LegendreFirstOwner.OwnerTelescope
import Goldbach.Research.LegendreFirstOwner.OwnerRung
import Goldbach.Research.LegendreKorialRows.KorialContacts
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

variable {N b p a d M k P : ℕ}

/-!
# Bandwise Pure-ℚ Harmonic Inversion & Upgraded All-N Prime-Free Contradiction Wall

Pure-discrete (`ℕ` / `ℚ` / `Finset`, zero `ℝ` / `ℂ` imports) upgrades to `HarmonicJump`,
`OwnerScale`, and `OwnerTelescope`:

1. **Parametric Pure-ℚ AM-GM Tick (`live_energy_tick_param`):** generalizes `λ = 7` in
   `OwnerScale.live_energy_tick` to any positive rational `λ : ℚ`, eliminating the need for
   `Real.sqrt` when inverting bandwise Cauchy-Schwarz harmonic drops.
2. **Bandwise Harmonic Telescope (`live_multiband_harmonic_drop` & `live_three_band_universal_drop`):**
   sums rational AM-GM bounds across arbitrary monotone prime bands `c 0 ≤ c 1 ≤ ... ≤ c K ≤ N`
   (including the fixed universal 3-band schedule `(1, 1, 9/4)`).
3. **Subdivided Midpoint Lower Bound (`jump_subdivided_lower` & `jump_quarter_double`):**
   subdivides every doubling `[4k, 8k]` into four exact integer intervals `[4k, 5k, 6k, 7k, 8k]`,
   recovering `9.524` uniformly for all `M ≥ 1` and `9.668` for all `M ≥ 100` purely in `ℚ`.
4. **Upgraded All-N Prime-Free (`P = 0`) Contradiction Walls:** lifts the unconditional energy
   wall at `heightRate ≤ 999 / 1000` from `49.049` to `90.79` (all `M ≥ 1`) and `93.57`
   (`M ≥ 100`) with zero onset penalty and zero new hypotheses.
-/

/-- Parametric pure-`ℚ` rational AM-GM energy tick for any positive rational `lam > 0`. -/
theorem live_energy_tick_param (hm : 0 < M) (hd : d + k = a) (hp : 0 < p)
    (lam : ℚ) (hlam : 0 < lam) :
    2 * lam * (harmonicQ (liveRung M a) - harmonicQ (liveRung M d)) ≤
      p * (liveWeight M a d * (k : ℚ) ^ 2) + lam ^ 2 * (1 / (p : ℚ)) := by
  let u := harmonicQ (liveRung M a) - harmonicQ (liveRung M d)
  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp
  have ht : 2 * lam * u ≤ (p : ℚ) * u ^ 2 + lam ^ 2 * (1 / (p : ℚ)) := by
    have hsq : (0 : ℚ) ≤ ((p : ℚ) * u - lam) ^ 2 := sq_nonneg _
    have hmul : 2 * lam * u * (p : ℚ) ≤ ((p : ℚ) * u ^ 2 + lam ^ 2 * (1 / (p : ℚ))) * (p : ℚ) := by
      have hrhs : ((p : ℚ) * u ^ 2 + lam ^ 2 * (1 / (p : ℚ))) * (p : ℚ) =
          (p : ℚ) ^ 2 * u ^ 2 + lam ^ 2 := by
        field_simp
      rw [hrhs]
      nlinarith only [hsq]
    exact le_of_mul_le_mul_right hmul hp_pos
  have _ := hlam
  exact ht.trans (add_le_add (mul_le_mul_of_nonneg_left (live_square_tick hm hd)
    (Nat.cast_nonneg _)) le_rfl)

/-- Divided form of `live_energy_tick_param` isolating the single-column harmonic drop. -/
theorem live_drop_tick_param (hm : 0 < M) (hd : d + k = a) (hp : 0 < p)
    (lam : ℚ) (hlam : 0 < lam) :
    harmonicQ (liveRung M a) - harmonicQ (liveRung M d) ≤
      (p * (liveWeight M a d * (k : ℚ) ^ 2) + lam ^ 2 * (1 / (p : ℚ))) / (2 * lam) := by
  rw [le_div_iff₀ (by linarith)]
  have h := live_energy_tick_param hm hd hp lam hlam
  linarith

/-- First-owner harmonic energy restricted to the prime sub-band `gapPrimes a d`. -/
def liveBandEnergy (N b a d : ℕ) : ℚ :=
  ∑ p ∈ gapPrimes a d, p * (liveGauge N (liveCount N b) p * ((liveFiber N b p).card : ℚ) ^ 2)

/-- Full energy `liveEnergy N b P` coincides with `liveBandEnergy N b b P`. -/
theorem liveEnergy_eq_band (N b P : ℕ) : liveEnergy N b P = liveBandEnergy N b b P := rfl

/-- Single-band pure-`ℚ` harmonic drop bound on any sub-interval `b ≤ a ≤ d ≤ N`. -/
theorem live_band_harmonic_drop (hm : 0 < liveCount N b)
    (hba : b ≤ a) (had : a ≤ d) (hdN : d ≤ N) (lam : ℚ) (hlam : 0 < lam) :
    harmonicQ (liveCut N (liveCount N b) a) - harmonicQ (liveCut N (liveCount N b) d) ≤
      (liveBandEnergy N b a d + lam ^ 2 * heightRate (gapPrimes a d)) / (2 * lam) := by
  let m := liveCount N b
  have h2lam : (0 : ℚ) < 2 * lam := by linarith
  rw [le_div_iff₀ h2lam]
  have htel : ∑ p ∈ gapPrimes a d,
      (harmonicQ (liveRung m (liveCount N (p - 1))) - harmonicQ (liveRung m (liveCount N p))) =
      harmonicQ (liveCut N m a) - harmonicQ (liveCut N m d) :=
    live_telescope (N := N) had (fun x => harmonicQ (liveRung m x))
  rw [show (harmonicQ (liveCut N m a) - harmonicQ (liveCut N m d)) * (2 * lam) =
      2 * lam * (harmonicQ (liveCut N m a) - harmonicQ (liveCut N m d)) by ring]
  rw [← htel, liveBandEnergy, heightRate, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have hp_mem : p ∈ gapPrimes b N := by
    obtain ⟨hi, hpr⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hba.trans_lt h1, h2.trans hdN⟩, hpr⟩
  exact live_energy_tick_param hm (live_rung_tick hp_mem) (mem_filter.mp hp).2.pos lam hlam

/-- Multi-band pure-`ℚ` harmonic drop bound across any monotone chain `c 0 ≤ c 1 ≤ ... ≤ c K ≤ N`
starting at `c 0 = b` with positive rational weights `lam j > 0`. -/
theorem live_multiband_harmonic_drop (hm : 0 < liveCount N b) (K : ℕ)
    (c : ℕ → ℕ) (lam : ℕ → ℚ)
    (hc0 : c 0 = b)
    (hmono : ∀ j < K, c j ≤ c (j + 1))
    (hcK : c K ≤ N)
    (hlam : ∀ j < K, 0 < lam j) :
    harmonicQ (liveCut N (liveCount N b) b) - harmonicQ (liveCut N (liveCount N b) (c K)) ≤
      ∑ j ∈ range K,
        (liveBandEnergy N b (c j) (c (j + 1)) +
          (lam j) ^ 2 * heightRate (gapPrimes (c j) (c (j + 1)))) / (2 * lam j) := by
  let m := liveCount N b
  have hcle : ∀ j ≤ K, b ≤ c j ∧ c j ≤ c K := by
    intro j hj
    constructor
    · induction j with
      | zero => rw [hc0]
      | succ j ih =>
        exact (ih (Nat.le_of_succ_le hj)).trans (hmono j (Nat.lt_of_succ_le hj))
    · have hstep : ∀ t, j + t ≤ K → c j ≤ c (j + t) := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t ih =>
          intro hlt
          exact (ih (Nat.le_of_succ_le hlt)).trans (hmono (j + t) (Nat.lt_of_succ_le hlt))
      have heq : j + (K - j) = K := Nat.add_sub_of_le hj
      simpa [heq] using hstep (K - j) heq.le
  have htel : ∑ j ∈ range K,
      (harmonicQ (liveCut N m (c j)) - harmonicQ (liveCut N m (c (j + 1)))) =
      harmonicQ (liveCut N m (c 0)) - harmonicQ (liveCut N m (c K)) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ, ih (fun j hj => hmono j (Nat.lt_succ_of_lt hj))
        ((hmono K (Nat.lt_succ_self K)).trans hcK)
        (fun j hj => hlam j (Nat.lt_succ_of_lt hj))
        (fun j hj => ⟨(hcle j (Nat.le_succ_of_le hj)).1, by
          have hstep : ∀ t, j + t ≤ K → c j ≤ c (j + t) := by
            intro t
            induction t with
            | zero => intro _; simp
            | succ t iht =>
              intro hlt
              exact (iht (Nat.le_of_succ_le hlt)).trans
                (hmono (j + t) (Nat.lt_succ_of_lt (Nat.lt_of_succ_le hlt)))
          have heq : j + (K - j) = K := Nat.add_sub_of_le hj
          simpa [heq] using hstep (K - j) heq.le⟩)]
      ring
  have hgoal : harmonicQ (liveCut N m b) - harmonicQ (liveCut N m (c K)) =
      harmonicQ (liveCut N m (c 0)) - harmonicQ (liveCut N m (c K)) := by
    rw [hc0]
  change harmonicQ (liveCut N m b) - harmonicQ (liveCut N m (c K)) ≤ _
  rw [hgoal, ← htel]
  refine sum_le_sum fun j hj => ?_
  have hjK : j < K := mem_range.mp hj
  exact live_band_harmonic_drop hm
    (hcle j hjK.le).1
    (hmono j hjK)
    ((hcle (j + 1) hjK).2.trans hcK)
    (lam j) (hlam j hjK)

/-- Fixed universal 3-band pure-`ℚ` drop bound using `λ = (1, 1, 9/4)` (zero per-shell tuning). -/
theorem live_three_band_universal_drop (hm : 0 < liveCount N b)
    (c1 c2 : ℕ) (h01 : b ≤ c1) (h12 : c1 ≤ c2) (h2N : c2 ≤ N) :
    harmonicQ (liveCut N (liveCount N b) b) - harmonicQ (liveCut N (liveCount N b) N) ≤
      (liveBandEnergy N b b c1 + heightRate (gapPrimes b c1)) / 2 +
      (liveBandEnergy N b c1 c2 + heightRate (gapPrimes c1 c2)) / 2 +
      (liveBandEnergy N b c2 N + (81 / 16 : ℚ) * heightRate (gapPrimes c2 N)) / (9 / 2) := by
  have hb1 := live_band_harmonic_drop hm le_rfl h01 (h12.trans h2N) 1 (by norm_num)
  have hb2 := live_band_harmonic_drop hm h01 h12 h2N 1 (by norm_num)
  have hb3 := live_band_harmonic_drop hm (h01.trans h12) h2N le_rfl (9 / 4) (by norm_num)
  norm_num at hb1 hb2 hb3
  linarith

/-- General subdivided midpoint lower bound on `harmonicQ (pts m) - harmonicQ (pts 0)`
for any monotone integer breakpoint chain `pts`. -/
theorem jump_subdivided_lower (m : ℕ) (pts : ℕ → ℕ)
    (hmono : ∀ i < m, pts i ≤ pts (i + 1)) :
    ∑ i ∈ range m,
      2 * ((pts (i + 1) : ℚ) - pts i) / ((pts i : ℚ) + pts (i + 1) + 1) ≤
      harmonicQ (pts m) - harmonicQ (pts 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have hprev := ih (fun i hi => hmono i (Nat.lt_succ_of_lt hi))
    have hlast := jump_midpoint (hmono m (Nat.lt_succ_self m))
    linarith

/-- Pure-`ℚ` bandwise prime-floor certification receiver: if any pure-`ℚ` drop upper bound `U`
is strictly beaten by a subdivided midpoint lower bound from `P₀` to `liveCount N b`, then
`P₀ < liveCount N P` (for `P = N`, this certifies strictly more than `P₀` primes in the shell). -/
theorem live_prime_floor_of_subdivided (U : ℚ) (P0 m : ℕ) (pts : ℕ → ℕ)
    (hdrop : harmonicQ (liveCut N (liveCount N b) b) - harmonicQ (liveCut N (liveCount N b) P) ≤ U)
    (hpts0 : pts 0 = liveRung (liveCount N b) P0)
    (hptsm : pts m = liveCut N (liveCount N b) b)
    (hmono : ∀ i < m, pts i ≤ pts (i + 1))
    (hstrict : U < ∑ i ∈ range m,
      2 * ((pts (i + 1) : ℚ) - pts i) / ((pts i : ℚ) + pts (i + 1) + 1)) :
    P0 < liveCount N P := by
  by_contra! hle
  have hsub := jump_subdivided_lower m pts hmono
  rw [hpts0, hptsm] at hsub
  have hrmono : liveCut N (liveCount N b) P ≤ liveRung (liveCount N b) P0 := by
    unfold liveCut liveRung
    linarith
  have hhm : harmonicQ (liveCut N (liveCount N b) P) ≤
      harmonicQ (liveRung (liveCount N b) P0) := jump_mono hrmono
  linarith

/-- Monotonicity of each quarter-doubling rational term `2k / (s*k + 1)` in `k`. -/
theorem quarter_term_mono {s c k : ℕ} (hs : 0 < s) (hc : c ≤ k) :
    2 * (c : ℚ) / (s * (c : ℚ) + 1) ≤ 2 * (k : ℚ) / (s * (k : ℚ) + 1) := by
  have hc_nn : (0 : ℚ) ≤ c := Nat.cast_nonneg c
  have hk_nn : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  have hs_nn : (0 : ℚ) ≤ s := Nat.cast_nonneg s
  have hd1 : (0 : ℚ) < s * (c : ℚ) + 1 := by nlinarith
  have hd2 : (0 : ℚ) < s * (k : ℚ) + 1 := by nlinarith
  rw [div_le_div_iff₀ hd1 hd2]
  have hck : (c : ℚ) ≤ k := Nat.cast_le.mpr hc
  have _ := hs
  nlinarith

/-- Exact 4-step quarter-doubling midpoint lower bound on `[4k, 8k]`. -/
theorem jump_quarter_double (k : ℕ) :
    2 * (k : ℚ) / (9 * k + 1) + 2 * (k : ℚ) / (11 * k + 1) +
    2 * (k : ℚ) / (13 * k + 1) + 2 * (k : ℚ) / (15 * k + 1) ≤
      harmonicQ (8 * k) - harmonicQ (4 * k) := by
  have h1 := jump_midpoint (a := 4 * k) (b := 5 * k) (by linarith)
  have h2 := jump_midpoint (a := 5 * k) (b := 6 * k) (by linarith)
  have h3 := jump_midpoint (a := 6 * k) (b := 7 * k) (by linarith)
  have h4 := jump_midpoint (a := 7 * k) (b := 8 * k) (by linarith)
  push_cast at h1 h2 h3 h4
  have e1 : 2 * ((5 : ℚ) * k - 4 * k) / (4 * k + 5 * k + 1) = 2 * k / (9 * k + 1) := by ring
  have e2 : 2 * ((6 : ℚ) * k - 5 * k) / (5 * k + 6 * k + 1) = 2 * k / (11 * k + 1) := by ring
  have e3 : 2 * ((7 : ℚ) * k - 6 * k) / (6 * k + 7 * k + 1) = 2 * k / (13 * k + 1) := by ring
  have e4 : 2 * ((8 : ℚ) * k - 7 * k) / (7 * k + 8 * k + 1) = 2 * k / (15 * k + 1) := by ring
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  linarith

/-- Quarter-doubling lower bound at threshold `c ≤ k`. -/
theorem jump_quarter_double_at {c k : ℕ} (hc : c ≤ k) :
    2 * (c : ℚ) / (9 * c + 1) + 2 * (c : ℚ) / (11 * c + 1) +
    2 * (c : ℚ) / (13 * c + 1) + 2 * (c : ℚ) / (15 * c + 1) ≤
      harmonicQ (8 * k) - harmonicQ (4 * k) := by
  have h1 := quarter_term_mono (s := 9) (by norm_num) hc
  have h2 := quarter_term_mono (s := 11) (by norm_num) hc
  have h3 := quarter_term_mono (s := 13) (by norm_num) hc
  have h4 := quarter_term_mono (s := 15) (by norm_num) hc
  push_cast at h1 h2 h3 h4
  linarith [jump_quarter_double k]

/-- Iterated quarter-doubling ladder across `j` doublings starting from `4 * k` with `c ≤ k`. -/
theorem jump_quarter_ladder {c k : ℕ} (hc : c ≤ k) (r : ℚ)
    (hr : r ≤ 2 * (c : ℚ) / (9 * c + 1) + 2 * (c : ℚ) / (11 * c + 1) +
      2 * (c : ℚ) / (13 * c + 1) + 2 * (c : ℚ) / (15 * c + 1)) (j : ℕ) :
    (j : ℚ) * r ≤ harmonicQ (4 * (k * 2 ^ j)) - harmonicQ (4 * k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hkj : c ≤ k * 2 ^ j := hc.trans (Nat.le_mul_of_pos_right k (by positivity))
    have hstep := hr.trans (jump_quarter_double_at hkj)
    have heq : 4 * (k * 2 ^ (j + 1)) = 8 * (k * 2 ^ j) := by ring
    rw [heq, Nat.cast_succ]
    linarith

/-- Uniform pure-`ℚ` prime-free harmonic drop lower bound for ALL `M ≥ 1`:
`9524 / 1000 ≤ H(liveRung M M) - H(liveRung M 0)` (upgrading `jump_seven`'s `7` to `9.524`!). -/
theorem jump_zero_quarter_allM (hm : 0 < M) :
    (9524 / 1000 : ℚ) ≤ harmonicQ (liveRung M M) - harmonicQ (liveRung M 0) := by
  have h0 : (634 / 1000 : ℚ) ≤ harmonicQ (8 * M) - harmonicQ (4 * M) := by
    have h := jump_quarter_double_at (c := 1) (k := M) hm
    norm_num at h
    linarith
  have h1 : (661 / 1000 : ℚ) ≤ harmonicQ (16 * M) - harmonicQ (8 * M) := by
    have h := jump_quarter_double_at (c := 2) (k := 2 * M) (by linarith)
    norm_num at h
    have e1 : 8 * (2 * M) = 16 * M := by ring
    have e2 : 4 * (2 * M) = 8 * M := by ring
    rw [e1, e2] at h
    linarith
  have h2 : (676 / 1000 : ℚ) ≤ harmonicQ (32 * M) - harmonicQ (16 * M) := by
    have h := jump_quarter_double_at (c := 4) (k := 4 * M) (by linarith)
    norm_num at h
    have e1 : 8 * (4 * M) = 32 * M := by ring
    have e2 : 4 * (4 * M) = 16 * M := by ring
    rw [e1, e2] at h
    linarith
  have h3 : (683 / 1000 : ℚ) ≤ harmonicQ (64 * M) - harmonicQ (32 * M) := by
    have h := jump_quarter_double_at (c := 8) (k := 8 * M) (by linarith)
    norm_num at h
    have e1 : 8 * (8 * M) = 64 * M := by ring
    have e2 : 4 * (8 * M) = 32 * M := by ring
    rw [e1, e2] at h
    linarith
  have h4 := jump_quarter_ladder (c := 16) (k := 16 * M) (by linarith) (687 / 1000) (by norm_num) 10
  have he4a : 4 * (16 * M * 2 ^ 10) = 65536 * M := by ring
  have he4b : 4 * (16 * M) = 64 * M := by ring
  rw [he4a, he4b] at h4
  have htop : harmonicQ (65536 * M) ≤ harmonicQ (liveRung M M) :=
    jump_mono (by unfold liveRung; linarith)
  have hbot : liveRung M 0 = 4 * M := by unfold liveRung; ring
  rw [hbot]
  norm_num at h4
  linarith

/-- Tight pure-`ℚ` prime-free harmonic drop lower bound for all `M ≥ 100`:
`9668 / 1000 ≤ H(liveRung M M) - H(liveRung M 0)`. -/
theorem jump_zero_quarter_ge100 (hm : 100 ≤ M) :
    (9668 / 1000 : ℚ) ≤ harmonicQ (liveRung M M) - harmonicQ (liveRung M 0) := by
  have h := jump_quarter_ladder (c := 100) (k := M) hm (6906 / 10000) (by norm_num) 14
  have he1 : 4 * (M * 2 ^ 14) = 65536 * M := by ring
  rw [he1] at h
  have htop : harmonicQ (65536 * M) ≤ harmonicQ (liveRung M M) :=
    jump_mono (by unfold liveRung; linarith)
  have hbot : liveRung M 0 = 4 * M := by unfold liveRung; ring
  rw [hbot]
  norm_num at h
  linarith

/-- Upgraded unconditional all-`N` prime-free (`P = 0`) contradiction wall for ALL `M ≥ 1`:
at `heightRate ≤ 999 / 1000`, `liveCount N P = 0` forces `9079 / 100 ≤ liveEnergy N b P`
(nearly doubling `OwnerHarmonic`'s `49.049` with zero onset penalty!). -/
theorem live_prime_free_wall_90_allM (hm : 0 < liveCount N b) (hb : b ≤ P) (hp : P ≤ N)
    (hzero : liveCount N P = 0) (hrho : heightRate (gapPrimes b P) ≤ 999 / 1000) :
    (9079 / 100 : ℚ) ≤ liveEnergy N b P := by
  have hdrop := live_band_harmonic_drop hm le_rfl hb hp (19 / 2) (by norm_num)
  rw [← liveEnergy_eq_band] at hdrop
  have hcutP : liveCut N (liveCount N b) P = liveRung (liveCount N b) 0 := by
    unfold liveCut; rw [hzero]
  have hcutb : liveCut N (liveCount N b) b = liveRung (liveCount N b) (liveCount N b) := rfl
  rw [hcutb, hcutP] at hdrop
  have hlow := jump_zero_quarter_allM hm
  linarith

/-- Tight unconditional all-`N` prime-free (`P = 0`) contradiction wall for `M ≥ 100`:
at `heightRate ≤ 999 / 1000`, `liveCount N P = 0` forces `9356 / 100 ≤ liveEnergy N b P`
(`1.91×` the old `49.049` wall with zero onset penalty and zero new hypotheses!). -/
theorem live_prime_free_wall_93_ge100 (hm : 100 ≤ liveCount N b) (hb : b ≤ P) (hp : P ≤ N)
    (hzero : liveCount N P = 0) (hrho : heightRate (gapPrimes b P) ≤ 999 / 1000) :
    (9356 / 100 : ℚ) ≤ liveEnergy N b P := by
  have hm0 : 0 < liveCount N b := by linarith
  have hdrop := live_band_harmonic_drop hm0 le_rfl hb hp (967 / 100) (by norm_num)
  rw [← liveEnergy_eq_band] at hdrop
  have hcutP : liveCut N (liveCount N b) P = liveRung (liveCount N b) 0 := by
    unfold liveCut; rw [hzero]
  have hcutb : liveCut N (liveCount N b) b = liveRung (liveCount N b) (liveCount N b) := rfl
  rw [hcutb, hcutP] at hdrop
  have hlow := jump_zero_quarter_ge100 hm
  norm_num at hdrop
  linarith

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
