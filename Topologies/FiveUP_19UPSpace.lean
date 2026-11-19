module

public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
public import Topologies.PrimeModularSignatures

set_option autoImplicit false

namespace ExactFlickerTheorem.Topologies.FiveUP_19UPSpace

@[expose] public section

/-- Enumeration of the 14 canonical 5UP / 19UP Procession families (`2026-10-03` Registry + `2026-10-05` Geometric LPF-Rail). -/
inductive ProcessionFamilyKind where
  | UnitProcession                -- #1: (N, lpf(N), N / lpf(N))
  | SquaresProcession             -- #2: (N, max {d ∣ N : d ≤ ⌊√N⌋}, N / Y_□)
  | InverseProcession             -- #3: (N, N / lpf(N), lpf(N))
  | ModularProcession             -- #4: (N, ⌊N / F⌋, N mod F)
  | TotientProcession             -- #5: (N, φ(N), N / φ(N) ∈ ℚ)
  | ProximityProcession           -- #6: (N, N - P_prev(N), P_next(N) - N)
  | OmegaProcession               -- #7: (N, Ω(N), ω(N))
  | PartitionProcession           -- #8: (E, R ∈ ℚ, K_min)
  | ScaleInvariantProcession      -- #9: (N, ⌊log_2 N⌋, N - 2^Y)
  | SqrtPrimeBoundaryProcession   -- #10 (19UP): Option (min {p ∣ E : Prime p ∧ p > ⌊√E⌋}, E - Y)
  | LeastOddFactorProcession      -- #11 (19UP): Option (min {p ∣ E : Prime p ∧ p > 2}, E - W)
  | MidpointPrimeProcession       -- #12 (19UP): (E, min {p prime : p > E/2}, E - S)
  | ComplementaryProcession       -- #13: (E, p, E - p) for 3 ≤ p ≤ E/2
  | GeometricLPFRailProcession    -- #14 (2026-10-05): (N, 2(N + lpf(N)), Ω(N), ω(N))
  deriving DecidableEq, Repr

/-- `#6` `ProximityProcession`: `(N, N - P_prev(N), P_next(N) - N)` measuring external prime-desert span
    (`prevPrimeBelow N = max {p ∈ [2, N) | Prime p}` with `0` for `N ≤ 2`; `nextPrimeAbove N = min {p > N | Prime p}`). -/
def prevPrimeBelow (N : ℕ) : ℕ :=
  let S := (Finset.Ico 2 N).filter (fun p => Domains.PvenDomains.detectionZeroSupport p == ∅)
  if h : S.Nonempty then S.max' h else 0

noncomputable def nextPrimeAbove (N : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (N + 1))

noncomputable def proximityProcessionChart (N : ℕ) : ℕ × ℕ × ℕ :=
  (N, N - prevPrimeBelow N, nextPrimeAbove N - N)

/-- `#13` `ComplementaryProcession`: layered Goldbach candidate space `(E, p, E - p)` over `3 ≤ p ≤ E / 2`. -/
def complementaryProcessionLayer (E : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc 3 (E / 2)).filter
    (fun p => Domains.PvenDomains.detectionZeroSupport p == ∅)).image (fun p => (E, p, E - p))

/-- `#8` `PartitionProcession`: indexed by `(E, R ∈ ℚ)` with mirror fracture anchors `M_1 = (1/2 - R)E`, `M_2 = (1/2 + R)E` and `K_min`. -/
def partitionLowerAnchorQ (E : ℕ) (R : ℚ) : ℚ := ((1 : ℚ) / 2 - R) * (E : ℚ)
def partitionUpperAnchorQ (E : ℕ) (R : ℚ) : ℚ := ((1 : ℚ) / 2 + R) * (E : ℚ)

def partitionKMinQ (E : ℕ) (R : ℚ) : Option ℚ :=
  let W := (complementaryProcessionLayer E).filter
    (fun t => Domains.PvenDomains.detectionZeroSupport t.2.2 == ∅)
  let D := W.image (fun t => |(t.2.1 : ℚ) - partitionLowerAnchorQ E R|)
  if h : D.Nonempty then some (D.min' h) else none

/-- `#10` `SqrtPrimeBoundaryProcession` (`19UP` branch — distinct from `SquaresProcession`!):
    selects least prime divisor `p > ⌊√X⌋` and additive complement `X - Y` (`none` if none exists). -/
def sqrtPrimeBoundaryProcession (X : ℕ) : Option (ℕ × ℕ) :=
  let S := (Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport X).filter
    (fun p => Domains.NaturalNumbers.isqrtExec X < p)
  if h : S.Nonempty then
    let Y := S.min' h
    some (Y, X - Y)
  else none

/-- `#11` `LeastOddFactorProcession` (`19UP` branch): least odd prime divisor `W > 2` and additive complement `X - W`. -/
def leastOddFactorProcession (X : ℕ) : Option (ℕ × ℕ) :=
  let S := (Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport X).filter (fun p => 2 < p)
  if h : S.Nonempty then
    let W := S.min' h
    some (W, X - W)
  else none

/-- `#12` `MidpointPrimeProcession` (`19UP` branch): first prime `S > E / 2` and complement `T = E - S`. -/
noncomputable def midpointPrimeProcessionChart (E : ℕ) : ℕ × ℕ × ℕ :=
  let S := nextPrimeAbove (E / 2)
  (E, S, E - S)

/-- Dual GPF ownership view `(N, GPF(N), N / GPF(N))` (`Step72` Class 3B; retained as dual view, not replacing LPF). -/
def gpfDualChart (N : ℕ) : ℕ × ℕ × ℕ :=
  if N == 0 then (0, 0, 0)
  else
    let S := Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport N
    let g := if h : S.Nonempty then S.max' h else 1
    (N, g, N / g)

/-- **`NumericSignature5UP`:** heterogeneous bundle of compatible procession states over shared cardinal `X`
    (explicitly typed rather than forced into a fixed 19D Euclidean vector). -/
structure NumericSignature5UP (X : ℕ) where
  unitState : ℕ × ℕ × ℕ
  inverseState : ℕ × ℕ × ℕ
  squaresState : ℕ × ℕ × ℕ
  geometricRailState : ArithmeticTopologies.CombinedGeometricState
  omegaState : ℕ × ℕ × ℕ
  totientState : ℕ × ℕ × ℚ
  scaleState : ℕ × ℕ × ℕ
  fmsZeroSurplus : ℕ

def numericSignature5UPOf (X : ℕ) : NumericSignature5UP X :=
  { unitState := Domains.PvenDomains.unitProcessionChart X
    inverseState := Domains.PvenDomains.inverseProcessionChart X
    squaresState := GeometricTopologies.squaresProcessionChart X
    geometricRailState := ArithmeticTopologies.combinedGeometricStateOf X
    omegaState := Domains.ExactExponentDomains_PrimeEx.omegaProcessionChart X
    totientState := ModularTopologies.totientProcessionChart X
    scaleState := PureBaseN.scaleInvariantProcessionChart X
    fmsZeroSurplus := PrimeModularSignatures.fmsPmsZeroSurplus X }

/-- **`FiberEmbeddedRelation` (`5iBER` — 5UP Indexed Bundle of Embedded Relations):**
    Typed relational bridge between two indexed procession maps `P₁ : I₁ → S₁` and `P₂ : I₂ → S₂`. -/
structure FiberEmbeddedRelation {I₁ S₁ I₂ S₂ : Type}
    (P₁ : Domains.NaturalNumbers.ProcessionMap I₁ S₁)
    (P₂ : Domains.NaturalNumbers.ProcessionMap I₂ S₂) where
  alignIndex : I₁ → I₂ → Prop
  relState : S₁ → S₂ → Prop
  h_sound : ∀ i₁ i₂, alignIndex i₁ i₂ → relState (P₁ i₁) (P₂ i₂)

/-- Primorial wheel ladder from `5UP` (`P_2# = 6`) through `19UP` (`P_8# = 19# = 9,699,690`). -/
def primorialLadder : Fin 8 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 6
  | ⟨2, _⟩ => 30
  | ⟨3, _⟩ => 210
  | ⟨4, _⟩ => 2310
  | ⟨5, _⟩ => 30030
  | ⟨6, _⟩ => 510510
  | ⟨7, _⟩ => 9699690

abbrev W_5UP : ℕ := 6
abbrev W_19UP : ℕ := 9699690

theorem proximityProcession_gap_span {N : ℕ} (hN : 3 ≤ N) :
    let (_, y, z) := proximityProcessionChart N
    prevPrimeBelow N < N ∧ N < nextPrimeAbove N ∧
    y + z = nextPrimeAbove N - prevPrimeBelow N := by
  dsimp only [proximityProcessionChart]
  have h2_mem :
      2 ∈ (Finset.Ico 2 N).filter (fun p => Domains.PvenDomains.detectionZeroSupport p == ∅) := by
    simp only [Finset.mem_filter, Finset.mem_Ico, beq_iff_eq]
    exact ⟨⟨le_rfl, hN⟩, (Domains.PvenDomains.c04_prime_iff_unit_terminal le_rfl).1.mp (by norm_num)⟩
  have hne :
      ((Finset.Ico 2 N).filter
        (fun p => Domains.PvenDomains.detectionZeroSupport p == ∅)).Nonempty :=
    ⟨2, h2_mem⟩
  have hprev_lt : prevPrimeBelow N < N := by
    unfold prevPrimeBelow
    simp only [hne, ↓reduceDIte]
    have hmem := Finset.max'_mem _ hne
    exact (Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1).2
  have hnext_ge : N + 1 ≤ nextPrimeAbove N :=
    (Nat.find_spec (Nat.exists_infinite_primes (N + 1))).1
  have hnext_gt : N < nextPrimeAbove N := Nat.lt_of_succ_le hnext_ge
  have hprev_le : prevPrimeBelow N ≤ N := Nat.le_of_lt hprev_lt
  have hN_le_next : N ≤ nextPrimeAbove N := Nat.le_of_lt hnext_gt
  refine ⟨hprev_lt, hnext_gt, ?_⟩
  apply Nat.eq_sub_of_add_eq
  have h1 : N - prevPrimeBelow N + prevPrimeBelow N = N := Nat.sub_add_cancel hprev_le
  have h2 : nextPrimeAbove N - N + N = nextPrimeAbove N := Nat.sub_add_cancel hN_le_next
  linarith

theorem leastOdd_lt_sqrtPrimeBoundary_when_both_defined {X W V Y Z : ℕ}
    (h_odd : leastOddFactorProcession X = some (W, V))
    (h_hi : sqrtPrimeBoundaryProcession X = some (Y, Z)) :
    W ≤ Y ∧ (X % 2 = 1 → ¬ Nat.Prime X → W < Y) ∧ Domains.NaturalNumbers.isqrtExec X < Y := by
  unfold leastOddFactorProcession at h_odd
  unfold sqrtPrimeBoundaryProcession at h_hi
  set S_odd := (Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport X).filter (fun p => 2 < p)
  set S_hi := (Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport X).filter
    (fun p => Domains.NaturalNumbers.isqrtExec X < p)
  by_cases hne_odd : S_odd.Nonempty
  · simp only [hne_odd, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h_odd
    obtain ⟨hW_eq, _⟩ := h_odd
    by_cases hne_hi : S_hi.Nonempty
    · simp only [hne_hi, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h_hi
      obtain ⟨hY_eq, _⟩ := h_hi
      have hY_mem_hi : Y ∈ S_hi := hY_eq ▸ Finset.min'_mem S_hi hne_hi
      obtain ⟨hY_supp, hsqrt_lt_Y⟩ := Finset.mem_filter.mp hY_mem_hi
      have hX1 : 1 ≤ X := by
        by_contra h0
        have hX0 : X = 0 := Nat.eq_zero_of_not_pos h0
        subst hX0
        simp [Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport] at hY_supp
      obtain ⟨hY_prime, hY_dvd⟩ :=
        (Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hX1).mp hY_supp
      have hX2 : 2 ≤ X := hY_prime.two_le.trans (Nat.le_of_dvd hX1 hY_dvd)
      have hY_gt2 : 2 < Y := by
        by_contra hle2
        have hY_eq2 : Y = 2 := le_antisymm (Nat.le_of_not_gt hle2) hY_prime.two_le
        subst hY_eq2
        have hisqrt_le1 : Domains.NaturalNumbers.isqrtExec X ≤ 1 :=
          Nat.lt_succ_iff.mp hsqrt_lt_Y
        obtain ⟨_, hX_lt⟩ := Domains.NaturalNumbers.isqrtExec_spec X
        have hX_lt4 : X < 4 := by
          have hmul : (Domains.NaturalNumbers.isqrtExec X + 1) *
              (Domains.NaturalNumbers.isqrtExec X + 1) ≤ 4 :=
            Nat.mul_le_mul (Nat.add_le_add_right hisqrt_le1 1) (Nat.add_le_add_right hisqrt_le1 1)
          exact lt_of_lt_of_le hX_lt hmul
        obtain ⟨p_odd, hp_odd_mem⟩ := hne_odd
        obtain ⟨hp_supp, hp_gt2⟩ := Finset.mem_filter.mp hp_odd_mem
        obtain ⟨_, hp_dvd⟩ :=
          (Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff (by linarith)).mp hp_supp
        have hp_le_X : p_odd ≤ X := Nat.le_of_dvd (by linarith) hp_dvd
        have hp_eq3 : p_odd = 3 := le_antisymm (Nat.lt_succ_iff.mp (lt_of_le_of_lt hp_le_X hX_lt4))
          (Nat.succ_le_of_lt hp_gt2)
        have hX_eq3 : X = 3 := le_antisymm (Nat.lt_succ_iff.mp hX_lt4) (hp_eq3 ▸ hp_le_X)
        subst hX_eq3
        norm_num at hY_dvd
      have hY_in_odd : Y ∈ S_odd := Finset.mem_filter.mpr ⟨hY_supp, hY_gt2⟩
      have hW_le_Y : W ≤ Y := hW_eq ▸ Finset.min'_le S_odd Y hY_in_odd
      refine ⟨hW_le_Y, ?_, hsqrt_lt_Y⟩
      intro hX_odd hX_comp
      obtain ⟨_, hmin_le_sqrt⟩ := GeometricTopologies.composite_minFac_le_isqrtExec hX2 hX_comp
      have hmin_prime : Nat.Prime X.minFac := Nat.minFac_prime (by linarith)
      have hmin_ne2 : X.minFac ≠ 2 := by
        intro hm2
        have h2_dvd : 2 ∣ X := hm2 ▸ Nat.minFac_dvd X
        have hmod0 : X % 2 = 0 := Nat.mod_eq_zero_of_dvd h2_dvd
        linarith
      have hmin_gt2 : 2 < X.minFac := lt_of_le_of_ne hmin_prime.two_le hmin_ne2.symm
      have hmin_in_odd : X.minFac ∈ S_odd :=
        Finset.mem_filter.mpr
          ⟨(Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff (by linarith)).mpr
            ⟨hmin_prime, Nat.minFac_dvd X⟩, hmin_gt2⟩
      have hW_le_min : W ≤ X.minFac := hW_eq ▸ Finset.min'_le S_odd X.minFac hmin_in_odd
      exact lt_of_le_of_lt (hW_le_min.trans hmin_le_sqrt) hsqrt_lt_Y
    · simp [hne_hi] at h_hi
  · simp [hne_odd] at h_odd

theorem midpointPrimeProcession_goldbach_criterion {E : ℕ} (_hE : 6 ≤ E) (hEven : E % 2 = 0) :
    let (_, S, T) := midpointPrimeProcessionChart E
    T ≤ E / 2 ∧ E / 2 < S ∧ (Nat.Prime T → Nat.Prime S ∧ S + T = E) := by
  dsimp only [midpointPrimeProcessionChart]
  unfold nextPrimeAbove
  set S := Nat.find (Nat.exists_infinite_primes (E / 2 + 1))
  obtain ⟨hS_ge, hS_prime⟩ := Nat.find_spec (Nat.exists_infinite_primes (E / 2 + 1))
  change E / 2 + 1 ≤ S at hS_ge
  change Nat.Prime S at hS_prime
  have hE_eq : 2 * (E / 2) = E := by
    have hdm := Nat.div_add_mod E 2
    rw [hEven, add_zero] at hdm
    exact hdm
  have hT_le : E - S ≤ E / 2 :=
    Nat.sub_le_of_le_add (by linarith)
  refine ⟨hT_le, Nat.lt_of_succ_le hS_ge, ?_⟩
  intro hT_prime
  have hT_pos : 2 ≤ E - S := hT_prime.two_le
  have hS_le_E : S ≤ E := by
    by_contra hgt
    have hsub0 : E - S = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hgt)
    rw [hsub0] at hT_pos
    linarith
  exact ⟨hS_prime, Nat.add_sub_of_le hS_le_E⟩

theorem unit_squares_agree_iff_prime_or_primeSquare_or_semiprime_minFac {N : ℕ} (hN : 2 ≤ N) :
    (¬ Nat.Prime N →
      (Domains.PvenDomains.unitYV4 N = GeometricTopologies.squareYV4 N ↔
        ∀ d : ℕ, 2 ≤ d → d ∣ N → d ≤ Domains.NaturalNumbers.isqrtExec N →
          d = Domains.PvenDomains.unitYV4 N)) := by
  intro h_comp
  obtain ⟨hy_eq, _, _⟩ := Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div hN
  obtain ⟨_, hmin_sqrt⟩ := GeometricTopologies.composite_minFac_le_isqrtExec hN h_comp
  obtain ⟨hsq_dvd, hsq_sqrt, _, _, hsq_max⟩ := GeometricTopologies.c06_squareYV4_greatest_le_sqrt hN
  have hmin_prime : Nat.Prime N.minFac := Nat.minFac_prime (by linarith)
  have hmin_le_sq : Domains.PvenDomains.unitYV4 N ≤ GeometricTopologies.squareYV4 N := by
    rw [hy_eq]
    exact hsq_max N.minFac (by linarith [hmin_prime.two_le]) (Nat.minFac_dvd N) hmin_sqrt
  constructor
  · intro heq d hd2 hd_dvd hd_sqrt
    have h1 : Domains.PvenDomains.unitYV4 N ≤ d := by
      rw [hy_eq]
      exact Nat.minFac_le_of_dvd hd2 hd_dvd
    have h2 : d ≤ Domains.PvenDomains.unitYV4 N := by
      rw [heq]
      exact hsq_max d (by linarith) hd_dvd hd_sqrt
    exact le_antisymm h2 h1
  · intro hall
    have hsq_ge2 : 2 ≤ GeometricTopologies.squareYV4 N :=
      (hy_eq ▸ hmin_prime.two_le).trans hmin_le_sq
    exact (hall (GeometricTopologies.squareYV4 N) hsq_ge2 hsq_dvd hsq_sqrt).symm

theorem primorialLadder_pos_and_dvd_succ (s : Fin 7) :
    1 ≤ primorialLadder s.castSucc ∧ primorialLadder s.castSucc ∣ primorialLadder s.succ := by
  rcases s with ⟨i, hi⟩
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | h1
  · change 1 ≤ primorialLadder ⟨0, _⟩ ∧ primorialLadder ⟨0, _⟩ ∣ primorialLadder ⟨1, _⟩
    unfold primorialLadder; norm_num
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h1) with rfl | h2
  · change 1 ≤ primorialLadder ⟨1, _⟩ ∧ primorialLadder ⟨1, _⟩ ∣ primorialLadder ⟨2, _⟩
    unfold primorialLadder; norm_num
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h2) with rfl | h3
  · change 1 ≤ primorialLadder ⟨2, _⟩ ∧ primorialLadder ⟨2, _⟩ ∣ primorialLadder ⟨3, _⟩
    unfold primorialLadder; norm_num
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h3) with rfl | h4
  · change 1 ≤ primorialLadder ⟨3, _⟩ ∧ primorialLadder ⟨3, _⟩ ∣ primorialLadder ⟨4, _⟩
    unfold primorialLadder; norm_num
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h4) with rfl | h5
  · change 1 ≤ primorialLadder ⟨4, _⟩ ∧ primorialLadder ⟨4, _⟩ ∣ primorialLadder ⟨5, _⟩
    unfold primorialLadder; norm_num
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h5) with rfl | h6
  · change 1 ≤ primorialLadder ⟨5, _⟩ ∧ primorialLadder ⟨5, _⟩ ∣ primorialLadder ⟨6, _⟩
    unfold primorialLadder; norm_num
  have hi6 : i = 6 := le_antisymm (Nat.lt_succ_iff.mp hi) (Nat.succ_le_of_lt h6)
  subst hi6
  change 1 ≤ primorialLadder ⟨6, _⟩ ∧ primorialLadder ⟨6, _⟩ ∣ primorialLadder ⟨7, _⟩
  unfold primorialLadder; norm_num

theorem gpfDualChart_reconstruct {N : ℕ} (hN : 2 ≤ N) :
    let (x, g, u) := gpfDualChart N
    x = N ∧ Nat.Prime g ∧ g * u = N ∧
      ∀ p ∈ Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport N, p ≤ g := by
  unfold gpfDualChart
  have hN0 : (N == 0) = false := beq_false_of_ne (by linarith)
  rw [hN0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  set S := Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport N
  have hN1 : 1 ≤ N := by linarith
  have hmin_prime : Nat.Prime N.minFac := Nat.minFac_prime (by linarith)
  have hne : S.Nonempty :=
    ⟨N.minFac,
      (Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hN1).mpr
        ⟨hmin_prime, Nat.minFac_dvd N⟩⟩
  simp only [hne, ↓reduceDIte]
  have hg_mem : S.max' hne ∈ S := Finset.max'_mem S hne
  obtain ⟨hg_prime, hg_dvd⟩ :=
    (Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hN1).mp hg_mem
  exact ⟨trivial, hg_prime, Nat.mul_div_cancel' hg_dvd, fun p hp => Finset.le_max' S p hp⟩

theorem numericSignature5UPOf_fields (X : ℕ) :
    (numericSignature5UPOf X).unitState = Domains.PvenDomains.unitProcessionChart X ∧
    (numericSignature5UPOf X).inverseState = Domains.PvenDomains.inverseProcessionChart X ∧
    (numericSignature5UPOf X).squaresState = GeometricTopologies.squaresProcessionChart X ∧
    (numericSignature5UPOf X).geometricRailState = ArithmeticTopologies.combinedGeometricStateOf X ∧
    (numericSignature5UPOf X).omegaState = Domains.ExactExponentDomains_PrimeEx.omegaProcessionChart X ∧
    (numericSignature5UPOf X).totientState = ModularTopologies.totientProcessionChart X ∧
    (numericSignature5UPOf X).scaleState = PureBaseN.scaleInvariantProcessionChart X ∧
    (numericSignature5UPOf X).fmsZeroSurplus = PrimeModularSignatures.fmsPmsZeroSurplus X :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem partitionKMinQ_eq_none_iff_and_le_witness (E : ℕ) (R : ℚ) :
    (partitionLowerAnchorQ E R + partitionUpperAnchorQ E R = (E : ℚ)) ∧
    (partitionKMinQ E R = none ↔
      ∀ p : ℕ, 3 ≤ p → p ≤ E / 2 → ¬ (Nat.Prime p ∧ Nat.Prime (E - p))) ∧
    (∀ p : ℕ, 3 ≤ p → p ≤ E / 2 → Nat.Prime p → Nat.Prime (E - p) →
      ∃ d : ℚ, partitionKMinQ E R = some d ∧ d ≤ |(p : ℚ) - partitionLowerAnchorQ E R|) := by
  have hsum : partitionLowerAnchorQ E R + partitionUpperAnchorQ E R = (E : ℚ) := by
    unfold partitionLowerAnchorQ partitionUpperAnchorQ
    ring
  set W := (complementaryProcessionLayer E).filter
    (fun t => Domains.PvenDomains.detectionZeroSupport t.2.2 == ∅)
  set D := W.image (fun t => |(t.2.1 : ℚ) - partitionLowerAnchorQ E R|)
  have h_mem_W : ∀ p : ℕ, 3 ≤ p → p ≤ E / 2 → Nat.Prime p → Nat.Prime (E - p) →
      (E, p, E - p) ∈ W := by
    intro p hp3 hp_half hp hEp
    have h2p_le : 2 * p ≤ E := (Nat.mul_le_mul_left 2 hp_half).trans (Nat.mul_div_le E 2)
    have hEp_ge2 : 2 ≤ E - p := Nat.le_sub_of_add_le (by linarith)
    unfold W complementaryProcessionLayer
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc, beq_iff_eq]
    exact ⟨⟨p, ⟨⟨hp3, hp_half⟩,
      (Domains.PvenDomains.c04_prime_iff_unit_terminal (by linarith)).1.mp hp⟩, rfl⟩,
      (Domains.PvenDomains.c04_prime_iff_unit_terminal hEp_ge2).1.mp hEp⟩
  refine ⟨hsum, ?_, ?_⟩
  · unfold partitionKMinQ
    change (if h : D.Nonempty then some (D.min' h) else none) = none ↔ _
    constructor
    · intro hnone p hp3 hp_half ⟨hp, hEp⟩
      have hd_ne : D.Nonempty :=
        ⟨|(p : ℚ) - partitionLowerAnchorQ E R|,
          Finset.mem_image.mpr ⟨(E, p, E - p), h_mem_W p hp3 hp_half hp hEp, rfl⟩⟩
      simp [hd_ne] at hnone
    · intro hno
      have hd_not : ¬ D.Nonempty := by
        rintro ⟨_, hd⟩
        obtain ⟨t, htW, _⟩ := Finset.mem_image.mp hd
        unfold W complementaryProcessionLayer at htW
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc, beq_iff_eq] at htW
        obtain ⟨⟨p, ⟨⟨hp3, hp_half⟩, hp_det⟩, rfl⟩, hEp_det⟩ := htW
        have h2p_le : 2 * p ≤ E := (Nat.mul_le_mul_left 2 hp_half).trans (Nat.mul_div_le E 2)
        have hEp_ge2 : 2 ≤ E - p := Nat.le_sub_of_add_le (by linarith)
        have hp_pr : Nat.Prime p :=
          (Domains.PvenDomains.c04_prime_iff_unit_terminal (by linarith)).1.mpr hp_det
        have hEp_pr : Nat.Prime (E - p) :=
          (Domains.PvenDomains.c04_prime_iff_unit_terminal hEp_ge2).1.mpr hEp_det
        exact hno p hp3 hp_half ⟨hp_pr, hEp_pr⟩
      simp [hd_not]
  · intro p hp3 hp_half hp hEp
    have hmem_D : |(p : ℚ) - partitionLowerAnchorQ E R| ∈ D :=
      Finset.mem_image.mpr ⟨(E, p, E - p), h_mem_W p hp3 hp_half hp hEp, rfl⟩
    have hd_ne : D.Nonempty := ⟨_, hmem_D⟩
    refine ⟨D.min' hd_ne, ?_, Finset.min'_le D _ hmem_D⟩
    unfold partitionKMinQ
    change (if h : D.Nonempty then some (D.min' h) else none) = some (D.min' hd_ne)
    simp [hd_ne]

end

end ExactFlickerTheorem.Topologies.FiveUP_19UPSpace
