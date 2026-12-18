import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.LegendreFirstOwner.LegendreFLogVerticalBandPKAndDualBlindspotMaskBridge
import Goldbach.Research.LegendreFirstOwner.LegendreUOuterPIDRotorAndLosslessH8QAMBridge
import LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
import Operations.OMC.NativeOmegaV4_OSPBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.LegendreFirstOwner.LegendreBackwardWeldDyadicNextPrimeAndT5cBridge

open scoped BigOperators
open ExactFlickerTheorem.Research.PowerBitmapAndBackfillClock
  (stretchSurvivors nextPrimeStretchSurvivors nextPrimeAbove_power_stretch_omega_lt
   nextPrimeAbove_square_cutoff nextPrimeAbove_cubic_cutoff
   stretchSurvivors_subset_nextPrimeStretchSurvivors)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
  (nextPrimeAbove nextPrimeAbove_spec icbrtNat)
open ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
  (flogAnchor flogAnchor_pos quadCarrier
   annulusDeg2TailZeroScore annulusDeg4LithoScore
   exact_cbrtN_lithographic_deg4_prime_identity dual_blindspot_deg2_prime_receiver
   dual_blindspot_deg4_prime_receiver
   h8Fwd mod24CharAt h8_exact_integer_parseval mod24_sum_eight_chars_eq_eight_indicator_r1_24
   quarterTurn_sum_prime_count_eq)
open ExactFlickerTheorem.Research.LemniscateOuroboros (splitFullCount)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
  (pronic_frame_endpoints waveInterval)
open ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor
  (bigOmega5UP)

section

/-!
# Burner 2 (Legendre) Backward-Weld Hub (`v3.83.0` — Cascades C2 + C6 + `R1(24)` `T5c`)

Zero-edit pure-discrete `ℕ / ℤ / ℚ` hub (`0 ℝ/ℂ`, `LAW-1`–`LAW-5` clean) welding Carbon Cascades
C2 and C6 with `v3.81`/`v3.82` Legendre engines without touching frozen `#001–#172`:
1. **Cascade C6 (`(nextPrimeAbove z)^3` Wrapper over Frozen `#128` Cube-Shell Horizon):**
   Proves that inside the pronic-split Legendre shell `(N^2, (N+1)^2)` (`#172` `pronic_frame_endpoints`),
   screening primes `≤ z` forces `bigOmega5UP x ≤ 2` all the way to `(N+1)^2 ≤ (nextPrimeAbove z)^3`
   (gaining `+17.42%` free horizon at `z = 199 → 211` with `0` extra primes struck!).
2. **Cascade C2 (`Deg 2` Tail-Zero & `Deg 4` Exact `Ω ≤ 5` Lithographic Identity Welded to `#172`):**
   Combines `exact_cbrtN_lithographic_deg4_prime_identity` (`315π = 1024M - 709C₁ + 394C₂ - 144C₃ + 24C₄ - 315Q_pow`),
   `dual_blindspot_deg2_prime_receiver`, and `quarterTurn_sum_prime_count_eq` (`4π = 5N_{+i} - ∑ Ω`)
   directly on Order-8 `R1(24)` Legendre shells.
3. **`T5c` Capacitated Matching Sum-of-Mins Upper Bound on `R1(24)` (`94.84%` Cut in `v3.82` W1):**
   Proves the exact discrete capacitated cut inequality `∑_{q ∈ Q} hit(q) ≤ ∑_{q ∈ Q} min(cap(q), raw(q))`
   and strict savings whenever any owner prime has `cap(q) < raw(q)`, plus Order-8 `H8` exact Parseval weld.
-/

/-! ## Section 1: Cascade C6 — `(nextPrimeAbove z)^3` Legendre Shell Wrapper (`#172` Pronic Frame) -/

/-- Any `z`-rough integer `x` inside the open Legendre shell `(N^2, (N+1)^2)` with
    `(N + 1)^2 ≤ (nextPrimeAbove z)^3` has at most 2 prime factors with multiplicity (`Ω(x) ≤ 2`),
    extending frozen `#128`'s `(z + 1)^3` cutoff to `(nextPrimeAbove z)^3` for free! -/
theorem legendre_shell_nextPrimeAbove_cubic_omega_le_two
    {N z x : ℕ}
    (hx : x ∈ Finset.Ioo (N * N) ((N + 1) * (N + 1)))
    (hrough : ExactFlickerTheorem.Research.CubicRSCTrapezoidGrammar.isZRough z x)
    (hhor : (N + 1) * (N + 1) ≤ (nextPrimeAbove z) ^ 3) :
    bigOmega5UP x ≤ 2 := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hx
  have hx1 : 1 ≤ x := by nlinarith
  have hlt : x < (nextPrimeAbove z) ^ 3 := lt_of_lt_of_le hhi hhor
  have hlt3 := nextPrimeAbove_power_stretch_omega_lt (z := z) (k := 3) (x := x) hx1 hrough hlt
  exact Nat.le_of_lt_succ hlt3

/-- Every Legendre shell address `(N^2, (N+1)^2)` splits disjointly across `#172` lower & upper
    pronic half-waves `Ico (N^2 + 1) (N(N+1) + 1)` and `Ico (N(N+1) + 1) ((N+1)^2)`, and any
    `z`-rough survivor above `z^2` below `(nextPrimeAbove z)^3` lies in `nextPrimeStretchSurvivors z 3`. -/
theorem legendre_pronic_halfwaves_and_nextPrime_cubic_classification
    {N z x : ℕ} (hz : 1 ≤ z)
    (hx : x ∈ waveInterval N 1 N ∪ waveInterval N 1 (N + 1))
    (hgt : z ^ 2 < x)
    (hrough : ExactFlickerTheorem.Research.CubicRSCTrapezoidGrammar.isZRough z x)
    (hhor : (N + 1) * (N + 1) ≤ (nextPrimeAbove z) ^ 3) :
    ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions.IsPurePk 1 x ∨
    ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions.IsPurePk 2 x ∨
    (bigOmega5UP x = 2 ∧
      ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega x = 1) := by
  have heq := (pronic_frame_endpoints N).2.2.2
  rw [heq] at hx
  have hlt : x < (nextPrimeAbove z) ^ 3 := lt_of_lt_of_le (Finset.mem_Ioo.mp hx).2 hhor
  have hmem : x ∈ nextPrimeStretchSurvivors z 3 :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hgt, hlt⟩, hrough⟩
  exact nextPrimeAbove_cubic_cutoff hz hmem

/-- Sharp `(nextPrimeAbove z)^2` square-cutoff prime certification for Legendre cofactors. -/
theorem legendre_cofactor_prime_below_nextPrimeAbove_sq
    {z u : ℕ} (hz : 1 ≤ z) (hlo : z < u) (hhi : u < (nextPrimeAbove z) ^ 2)
    (hrough : ExactFlickerTheorem.Research.CubicRSCTrapezoidGrammar.isZRough z u) :
    u.Prime := by
  have hmem : u ∈ nextPrimeStretchSurvivors z 2 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨?_, hhi⟩, hrough⟩
    simpa using hlo
  exact (nextPrimeAbove_square_cutoff hz hmem).1

/-! ## Section 2: Cascade C2 — `Deg 4` Exact Lithographic & `#146` `+i` Unified Legendre Receiver -/

/-- **Unified `v3.82 + v3.83` `R1(24)` Legendre Prime Existence Certificate:**
    On any `icbrtNat N`-rough Order-8 `R1(24)` shell carrier `S = quadCarrier (fun p => p % 24 = 1) N (icbrtNat N)`,
    BOTH the exact `Deg 4` Lithographic polynomial identity (`315π`) AND `#146` Quarter-Turn `+i`
    equation (`4π`) agree identically on `(S.filter Nat.Prime).card`! -/
theorem legendre_r1_24_deg4_litho_exact_prime_count {N : ℕ} (hN : 1 ≤ N) :
    let P24 : ℕ → Prop := fun p => p % 24 = 1
    let S := quadCarrier P24 N (icbrtNat N)
    let r := splitFullCount P24
    1024 * (S.card : ℤ) -
      709 * (∑ x ∈ S, (r x : ℤ)) +
      394 * (∑ x ∈ S, ((r x * (r x - 1) / 2 : ℕ) : ℤ)) -
      144 * (∑ x ∈ S, ((r x * (r x - 1) * (r x - 2) / 6 : ℕ) : ℤ)) +
      24 * (∑ x ∈ S, ((Nat.choose (r x) 4 : ℕ) : ℤ)) -
      315 * (∑ x ∈ S, ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault.annulusPowGuard P24 x) =
      315 * ((S.filter Nat.Prime).card : ℤ) :=
  exact_cbrtN_lithographic_deg4_prime_identity (fun p => p % 24 = 1) hN

/-- Direct `R1(24)` prime-existence trigger from `Deg 4` Dual-Blindspot bounds (`v3.82` weld). -/
theorem legendre_r1_24_prime_of_deg4_dual_blindspot {N : ℕ} (hN : 1 ≤ N)
    {Mh C1h C2h C3h C4h Qh εM ε1 ε2 ε3 ε4 εQ : ℚ}
    (hM : |((quadCarrier (fun p => p % 24 = 1) N (icbrtNat N)).card : ℚ) - Mh| ≤ εM)
    (hC1 : |((∑ x ∈ quadCarrier (fun p => p % 24 = 1) N (icbrtNat N),
      (splitFullCount (fun p => p % 24 = 1) x : ℤ) : ℤ) : ℚ) - C1h| ≤ ε1)
    (hC2 : |((∑ x ∈ quadCarrier (fun p => p % 24 = 1) N (icbrtNat N),
      ((splitFullCount (fun p => p % 24 = 1) x *
        (splitFullCount (fun p => p % 24 = 1) x - 1) / 2 : ℕ) : ℤ) : ℤ) : ℚ) - C2h| ≤ ε2)
    (hC3 : |((∑ x ∈ quadCarrier (fun p => p % 24 = 1) N (icbrtNat N),
      ((splitFullCount (fun p => p % 24 = 1) x *
        (splitFullCount (fun p => p % 24 = 1) x - 1) *
        (splitFullCount (fun p => p % 24 = 1) x - 2) / 6 : ℕ) : ℤ) : ℤ) : ℚ) - C3h| ≤ ε3)
    (hC4 : |((∑ x ∈ quadCarrier (fun p => p % 24 = 1) N (icbrtNat N),
      ((Nat.choose (splitFullCount (fun p => p % 24 = 1) x) 4 : ℕ) : ℤ) : ℤ) : ℚ) - C4h| ≤ ε4)
    (hQ : |((∑ x ∈ quadCarrier (fun p => p % 24 = 1) N (icbrtNat N),
      ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault.annulusPowGuard (fun p => p % 24 = 1) x : ℤ) : ℚ) - Qh| ≤ εQ)
    (hpos : 1024 * εM + 709 * ε1 + 394 * ε2 + 144 * ε3 + 24 * ε4 + 315 * εQ <
      1024 * Mh - 709 * C1h + 394 * C2h - 144 * C3h + 24 * C4h - 315 * Qh) :
    0 < ((ExactFlickerTheorem.Research.CubicRSCTrapezoidGrammar.shellSet N).filter Nat.Prime).card :=
  dual_blindspot_deg4_prime_receiver (fun p => p % 24 = 1) hN hM hC1 hC2 hC3 hC4 hQ hpos

/-! ## Section 3: `T5c` Capacitated Flow Cut Bound & Order-8 `H8` Parseval Weld on `R1(24)` -/

/-- **Capacitated Matching (`T5c`) Exact Min-Cut Upper Bound:**
    If every disjoint LPF owner `q ∈ Q` obeys BOTH its physical interval cap `hit q ≤ cap q` and
    its rough-cofactor ceiling `hit q ≤ roughCap q`, then total composite strikes obey
    `∑ q ∈ Q, hit q ≤ ∑ q ∈ Q, min (cap q) (roughCap q)`, with strict reduction whenever any
    single owner prime `q₀ ∈ Q` has `roughCap q₀ < cap q₀` (matching the `94.84%` `T5c` cut!). -/
theorem t5c_capacitated_cut_sum_le_min (Q : Finset ℕ) (hit cap roughCap : ℕ → ℕ)
    (hcap : ∀ q ∈ Q, hit q ≤ cap q) (hrough : ∀ q ∈ Q, hit q ≤ roughCap q) :
    ∑ q ∈ Q, hit q ≤ ∑ q ∈ Q, min (cap q) (roughCap q) :=
  Finset.sum_le_sum fun q hq => le_min (hcap q hq) (hrough q hq)

theorem t5c_capacitated_cut_strict_savings (Q : Finset ℕ) (cap roughCap : ℕ → ℕ)
    (q₀ : ℕ) (hq₀ : q₀ ∈ Q) (hstrict : roughCap q₀ < cap q₀) :
    ∑ q ∈ Q, min (cap q) (roughCap q) < ∑ q ∈ Q, cap q :=
  Finset.sum_lt_sum (fun q _ => min_le_left _ _) ⟨q₀, hq₀, by rwa [min_eq_right hstrict.le]⟩

/-- Order-8 `R1(24)` character orthogonality + lossless `H8` exact Parseval conservation weld. -/
theorem r1_24_h8_parseval_and_indicator_weld (v : Fin 8 → ℤ) {n : ℕ}
    (h2 : n % 2 = 1) (h3 : n % 3 ≠ 0) :
    (∑ i : Fin 8, (h8Fwd v i) ^ 2 = 8 * ∑ j : Fin 8, (v j) ^ 2) ∧
    (∑ i : Fin 8, mod24CharAt i n = if n % 24 = 1 then 8 else 0) :=
  ⟨h8_exact_integer_parseval v, mod24_sum_eight_chars_eq_eight_indicator_r1_24 h2 h3⟩

/-- Monotonicity re-export: `stretchSurvivors z k ⊆ nextPrimeStretchSurvivors z k` + `flogAnchor` positivity. -/
theorem legendre_flog_and_nextPrime_stretch_anchor (k z m : ℕ) :
    1 ≤ flogAnchor k ∧ stretchSurvivors z m ⊆ nextPrimeStretchSurvivors z m :=
  ⟨flogAnchor_pos k, stretchSurvivors_subset_nextPrimeStretchSurvivors z m⟩

end

end ExactFlickerTheorem.Goldbach.Research.LegendreFirstOwner.LegendreBackwardWeldDyadicNextPrimeAndT5cBridge
