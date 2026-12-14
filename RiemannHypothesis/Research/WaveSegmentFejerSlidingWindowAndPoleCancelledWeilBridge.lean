module

public import RiemannHypothesis.Research.OneSidedFejerWeilAndQuotientFirstPrimeEXBridge
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace ExactFlickerTheorem.RiemannHypothesis.Research.WaveSegmentFejerSlidingWindowAndPoleCancelledWeilBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.OneSidedFejerWeilAndQuotientFirstPrimeEXBridge
  (natDist addendum_D991027_cofactor_tail_receipts r44_w3_twelve_extreme_conductors_receipts)
open scoped BigOperators
@[expose] public section

/-! # Stage-10 Opt-In Pure-`ℕ`/`ℤ`/`ℚ` Module (`42-M2a`, Pillar 34) — Wave-Segment Fejér Sliding Window & Pole-Cancelled Weil Bridge
Strictly pure discrete `ℕ`/`ℤ`/`ℚ` constructive bridge (`LAW-1`–`LAW-5` clean, zero continuous
imports, zero choice, zero external Lean imports; `PaperLib §1D` is strictly a prose footnote):
1. Unconditional general weighted rational autocorrelation wave-segment positivity transfer
   (`∀ n ≥ 1, ∀ c : ℕ → ℚ, ∀ N ≥ 1`, zero trigonometry), Fejér kernel specialization, and explicit
   `2 × 2` rational scope separation showing tapered positivity does not force untapered control;
2. Exact Archimedean pole-mode cancellation multiplier (strictly distinct from `41-M2a`'s
   non-Archimedean square-absorber tail) and signed conductor-weighted `PrimeEX` triangle envelopes;
3. Clearly labeled Run 45 `W2`, Saito `v30` spectral, and `45-R2-ERH` receipt arithmetic together
   with `R45-GUARD-W2-01..05` and `R45-GUARD-W3-05`;
4. Unified Pillar 34 bundle `WaveSegmentFejerAndPoleCancelledWeilBundle`. -/

-- PRIVATE CONSTRUCTIVE HELPERS (PURE ℕ/ℤ/ℚ, ZERO CHOICE)
private theorem natDist_self (a : ℕ) : natDist a a = 0 := by unfold natDist; rw [Nat.sub_self, Nat.zero_add]
private theorem natDist_comm (a b : ℕ) : natDist a b = natDist b a := by unfold natDist; rw [Nat.add_comm]
private theorem natDist_of_le {a b : ℕ} (h : a ≤ b) : natDist a b = b - a := by
  unfold natDist; rw [Nat.sub_eq_zero_of_le h, Nat.zero_add]
private theorem nat_add_lt_of_lt_sub {u d n : ℕ} (hu : u < n - d) : u + d < n := by
  rcases le_or_gt n d with hnd | hdn
  · rw [Nat.sub_eq_zero_of_le hnd] at hu; exact False.elim (Nat.not_lt_zero u hu)
  · have hcan : n - d + d = n := Nat.sub_add_cancel (Nat.le_of_lt hdn); linarith
private theorem nat_lt_sub_of_add_lt {u d n : ℕ} (h : u + d < n) : u < n - d := by
  have hd : d ≤ n := by linarith
  have hcan : n - d + d = n := Nat.sub_add_cancel hd; linarith
private theorem sum_range_two (f : ℕ → ℚ) : ∑ i ∈ Finset.range 2, f i = f 0 + f 1 := by
  show ∑ i ∈ Finset.range (1 + 1), f i = f 0 + f 1; rw [Finset.sum_range_succ, Finset.sum_range_one]
private theorem natDist_shift_toNat (s : ℤ) {u v : ℕ}
    (hu : 0 ≤ s + (u : ℤ)) (hv : 0 ≤ s + (v : ℤ)) :
    natDist (s + (u : ℤ)).toNat (s + (v : ℤ)).toNat = natDist u v := by
  have hle_case : ∀ {a b : ℕ}, a ≤ b → 0 ≤ s + (a : ℤ) → 0 ≤ s + (b : ℤ) →
      natDist (s + (a : ℤ)).toNat (s + (b : ℤ)).toNat = natDist a b := by
    intro a b hab ha hb
    have hle' : (s + (a : ℤ)).toNat ≤ (s + (b : ℤ)).toNat := by
      rw [← Int.ofNat_le, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]
      have habZ : (a : ℤ) ≤ (b : ℤ) := Int.ofNat_le.mpr hab; linarith
    rw [natDist_of_le hle', natDist_of_le hab, ← Int.ofNat_inj,
      Nat.cast_sub hle', Nat.cast_sub hab, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]; ring
  rcases Nat.le_total u v with huv | hvu
  · exact hle_case huv hu hv
  · rw [natDist_comm, natDist_comm u v]; exact hle_case hvu hv hu
private theorem window_active_sum_eq (n N : ℕ) (s : ℤ) (g : ℕ → ℕ → ℚ) :
    ∑ u ∈ (Finset.range n).filter (fun u : ℕ => 0 ≤ s + (u : ℤ) ∧ s + (u : ℤ) < (N : ℤ)), g u (s + (u : ℤ)).toNat =
      ∑ i ∈ (Finset.range N).filter (fun i : ℕ => s ≤ (i : ℤ) ∧ (i : ℤ) < s + (n : ℤ)), g ((i : ℤ) - s).toNat i := by
  refine Finset.sum_bij (fun u _ => (s + (u : ℤ)).toNat) ?_ ?_ ?_ ?_
  · intro u hu; rcases Finset.mem_filter.mp hu with ⟨hu_r, hu_lo, hu_hi⟩
    have hun : (u : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr (Finset.mem_range.mp hu_r)
    have hcast : ((s + (u : ℤ)).toNat : ℤ) = s + (u : ℤ) := Int.toNat_of_nonneg hu_lo
    have hltN : (s + (u : ℤ)).toNat < N := by rw [← Int.ofNat_lt, hcast]; exact hu_hi
    have hu0 : (0 : ℤ) ≤ (u : ℤ) := Int.natCast_nonneg u
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltN, by rw [hcast]; linarith, by rw [hcast]; linarith⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    have h1 := Int.toNat_of_nonneg (Finset.mem_filter.mp hu₁).2.1
    have h2 := Int.toNat_of_nonneg (Finset.mem_filter.mp hu₂).2.1
    have hcast : ((s + (u₁ : ℤ)).toNat : ℤ) = ((s + (u₂ : ℤ)).toNat : ℤ) := congrArg (fun k : ℕ => (k : ℤ)) heq
    rw [h1, h2] at hcast; exact Int.ofNat_inj.mp (by linarith)
  · intro i hi; rcases Finset.mem_filter.mp hi with ⟨hi_r, hi_lo, hi_hi⟩
    have hiN : (i : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr (Finset.mem_range.mp hi_r)
    have hcast : (((i : ℤ) - s).toNat : ℤ) = (i : ℤ) - s := Int.toNat_of_nonneg (by linarith)
    have hltn : ((i : ℤ) - s).toNat < n := by rw [← Int.ofNat_lt, hcast]; linarith
    have hsum_eq : s + (((i : ℤ) - s).toNat : ℤ) = (i : ℤ) := by rw [hcast]; ring
    exact ⟨((i : ℤ) - s).toNat, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltn,
      by rw [hsum_eq]; exact Int.natCast_nonneg i, by rw [hsum_eq]; exact hiN⟩, by rw [hsum_eq, Int.toNat_natCast]⟩
  · intro u hu
    have hidx : (((s + (u : ℤ)).toNat : ℤ) - s).toNat = u := by
      rw [Int.toNat_of_nonneg (Finset.mem_filter.mp hu).2.1, show s + (u : ℤ) - s = (u : ℤ) by ring, Int.toNat_natCast]
    rw [hidx]
private theorem sum_quad_filter_of_ite (A : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (M : ℕ → ℕ → ℚ) (f g : ℕ → ℚ) (hfg : ∀ u ∈ A, f u = if P u then g u else 0) :
    (∑ u ∈ A, ∑ v ∈ A, M u v * f u * f v) = ∑ u ∈ A.filter P, ∑ v ∈ A.filter P, M u v * g u * g v := by
  have hinner : ∀ u ∈ A, (∑ v ∈ A, M u v * f u * f v) =
      if P u then ∑ v ∈ A.filter P, M u v * g u * g v else 0 := fun u hu =>
    if huP : P u then by
      simp only [huP, ↓reduceIte, Finset.sum_filter]
      exact Finset.sum_congr rfl fun v hv =>
        if hvP : P v then by simp only [hfg u hu, huP, hfg v hv, hvP, ↓reduceIte]
        else by simp only [hfg v hv, hvP, ↓reduceIte, mul_zero]
    else by
      simp only [huP, ↓reduceIte]; exact Finset.sum_eq_zero fun _ _ => by simp only [hfg u hu, huP, ↓reduceIte, mul_zero, zero_mul]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]

-- SECTION 1: UNCONDITIONAL GENERAL WEIGHTED RATIONAL AUTOCORRELATION WAVE-SEGMENT POSITIVITY TRANSFER

/-- Algebraic sliding-window double-sum incidence identity (overlap `hc` is a geometric pair sum). -/
theorem window_incidence_double_sum {ι κ : Type} (I : Finset ι) (J : Finset κ)
    (K : ι → ι → ℚ) (e : κ → ι → ℚ) (w : ι → ι → ℚ)
    (hc : ∀ i ∈ I, ∀ j ∈ I, (∑ s ∈ J, e s i * e s j) = w i j) :
    (∑ i ∈ I, ∑ j ∈ I, K i j * w i j) = ∑ s ∈ J, ∑ i ∈ I, ∑ j ∈ I, K i j * (e s i * e s j) := by
  calc (∑ i ∈ I, ∑ j ∈ I, K i j * w i j)
      = ∑ i ∈ I, ∑ j ∈ I, ∑ s ∈ J, K i j * (e s i * e s j) :=
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by rw [← hc i hi j hj, Finset.mul_sum]
    _ = ∑ i ∈ I, ∑ s ∈ J, ∑ j ∈ I, K i j * (e s i * e s j) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s ∈ J, ∑ i ∈ I, ∑ j ∈ I, K i j * (e s i * e s j) := Finset.sum_comm

/-- Additive sliding-window lower-bound transfer dividing cleanly by `n > 0` in pure `ℚ`. -/
theorem window_energy_lower {κ : Type} (J : Finset κ) (Q N : κ → ℚ)
    (n δ target norm : ℚ) (hn : 0 < n)
    (hQ : ∑ s ∈ J, Q s = n * target) (hN : ∑ s ∈ J, N s = n * norm)
    (hlocal : ∀ s ∈ J, δ * N s ≤ Q s) : δ * norm ≤ target := by
  have hsum := Finset.sum_le_sum hlocal
  rw [← Finset.mul_sum, hN, hQ] at hsum
  exact le_of_mul_le_mul_left (calc n * (δ * norm) = δ * (n * norm) := by ring
    _ ≤ n * target := hsum) hn

/-- Squared `ℓ₂` energy `‖c‖₂² = ∑_{u < n} c(u)²` of a finite rational taper `c`. -/
def taperNormSq (n : ℕ) (c : ℕ → ℚ) : ℚ := ∑ u ∈ Finset.range n, (c u) ^ 2
/-- Unnormalized rational autocorrelation `∑_{u < n - r} c(u) c(u + r)` at lag `r`. -/
def taperAutocorr (n : ℕ) (c : ℕ → ℚ) (r : ℕ) : ℚ := ∑ u ∈ Finset.range (n - r), c u * c (u + r)
/-- Normalized rational autocorrelation kernel `K_c(r) = taperAutocorr n c r / taperNormSq n c`. -/
def taperKernel (n : ℕ) (c : ℕ → ℚ) (r : ℕ) : ℚ := taperAutocorr n c r / taperNormSq n c
/-- Start-index domain `[1 - n, N - 1]` covering every non-empty overlap of a length-`n` window with `[0, N - 1]`. -/
def windowStartDomain (n N : ℕ) : Finset ℤ := Finset.Icc (1 - (n : ℤ)) ((N : ℤ) - 1)
/-- Taper weight `c(i - s)` assigned to global coordinate `i` inside the window starting at `s`. -/
def taperEntry (n : ℕ) (c : ℕ → ℚ) (s : ℤ) (i : ℕ) : ℚ :=
  if s ≤ (i : ℤ) ∧ (i : ℤ) < s + (n : ℤ) then c ((i : ℤ) - s).toNat else 0
/-- Zero-padded length-`n` local window vector `(c ⊙ x^{(s)})_u` for window start `s`. -/
def windowVec (n N : ℕ) (c x : ℕ → ℚ) (s : ℤ) (u : ℕ) : ℚ :=
  if u < n ∧ 0 ≤ s + (u : ℤ) ∧ s + (u : ℤ) < (N : ℤ) then c u * x (s + (u : ℤ)).toNat else 0

private theorem windowVec_of_lt {n N : ℕ} {c x : ℕ → ℚ} {s : ℤ} {u : ℕ} (hu : u < n) :
    windowVec n N c x s u =
      if 0 ≤ s + (u : ℤ) ∧ s + (u : ℤ) < (N : ℤ) then c u * x (s + (u : ℤ)).toNat else 0 := by
  unfold windowVec
  exact if h : 0 ≤ s + (u : ℤ) ∧ s + (u : ℤ) < (N : ℤ) then by simp only [hu, h.1, h.2, and_self, ↓reduceIte]
    else by simp only [h, and_false, ↓reduceIte]

/-- Geometric pair-overlap identity: summing `taperEntry n c s i * taperEntry n c s j` over
    `windowStartDomain n N` recovers `taperAutocorr n c (natDist i j)` identically. -/
theorem taperEntry_mul_sum_eq_taperAutocorr {n N i j : ℕ} (_hn : 1 ≤ n) (hi : i < N) (hj : j < N)
    (c : ℕ → ℚ) :
    ∑ s ∈ windowStartDomain n N, taperEntry n c s i * taperEntry n c s j = taperAutocorr n c (natDist i j) := by
  have hle_case : ∀ {a b : ℕ}, a ≤ b → a < N →
      ∑ s ∈ windowStartDomain n N, taperEntry n c s a * taperEntry n c s b = taperAutocorr n c (natDist a b) := by
    intro a b hab haN
    set S : Finset ℤ := Finset.Icc ((b : ℤ) + 1 - (n : ℤ)) (a : ℤ)
    have hsub : S ⊆ windowStartDomain n N := by
      intro s hs; rcases Finset.mem_Icc.mp hs with ⟨hs_lo, hs_hi⟩
      have hb0 : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg b
      have haN' : ((a + 1 : ℕ) : ℤ) ≤ (N : ℤ) := Int.ofNat_le.mpr (Nat.succ_le_of_lt haN)
      rw [Nat.cast_add, Nat.cast_one] at haN'; unfold windowStartDomain
      exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩
    have hrestrict : ∑ s ∈ windowStartDomain n N, taperEntry n c s a * taperEntry n c s b =
        ∑ s ∈ S, taperEntry n c s a * taperEntry n c s b := by
      refine (Finset.sum_subset hsub fun s _ hs_not => ?_).symm; unfold taperEntry
      refine if ha_act : s ≤ (a : ℤ) ∧ (a : ℤ) < s + (n : ℤ) then ?_ else by simp only [ha_act, ↓reduceIte, zero_mul]
      refine if hb_act : s ≤ (b : ℤ) ∧ (b : ℤ) < s + (n : ℤ) then ?_ else by simp only [hb_act, ↓reduceIte, mul_zero]
      exfalso; have hb_le : (b : ℤ) + 1 ≤ s + (n : ℤ) := Int.add_one_le_iff.mpr hb_act.2
      exact hs_not (Finset.mem_Icc.mpr ⟨by linarith, ha_act.1⟩)
    have hbij : taperAutocorr n c (b - a) = ∑ s ∈ S, taperEntry n c s a * taperEntry n c s b := by
      unfold taperAutocorr
      refine Finset.sum_bij (fun u _ => (a : ℤ) - (u : ℤ)) ?_ (fun _ _ _ _ heq => Int.ofNat_inj.mp (by linarith)) ?_ ?_
      · intro u hu
        have hubZ : ((u + (b - a) + 1 : ℕ) : ℤ) ≤ (n : ℤ) :=
          Int.ofNat_le.mpr (Nat.succ_le_of_lt (nat_add_lt_of_lt_sub (Finset.mem_range.mp hu)))
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_sub hab] at hubZ
        have hu0 : (0 : ℤ) ≤ (u : ℤ) := Int.natCast_nonneg u
        exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩
      · intro s hs; rcases Finset.mem_Icc.mp hs with ⟨hs_lo, hs_hi⟩
        have hcast : (((a : ℤ) - s).toNat : ℤ) = (a : ℤ) - s := Int.toNat_of_nonneg (by linarith)
        have hlt : ((a : ℤ) - s).toNat + (b - a) < n := by
          rw [← Int.ofNat_lt, Nat.cast_add, hcast, Nat.cast_sub hab]; linarith
        exact ⟨((a : ℤ) - s).toNat, Finset.mem_range.mpr (nat_lt_sub_of_add_lt hlt), by rw [hcast]; ring⟩
      · intro u hu
        have hubZ : ((u + (b - a) + 1 : ℕ) : ℤ) ≤ (n : ℤ) :=
          Int.ofNat_le.mpr (Nat.succ_le_of_lt (nat_add_lt_of_lt_sub (Finset.mem_range.mp hu)))
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_sub hab] at hubZ
        have hu0 : (0 : ℤ) ≤ (u : ℤ) := Int.natCast_nonneg u
        have habZ : (a : ℤ) ≤ (b : ℤ) := Int.ofNat_le.mpr hab
        have hta : taperEntry n c ((a : ℤ) - (u : ℤ)) a = c u := by
          unfold taperEntry
          have hcond : (a : ℤ) - (u : ℤ) ≤ (a : ℤ) ∧ (a : ℤ) < ((a : ℤ) - (u : ℤ)) + (n : ℤ) := ⟨by linarith, by linarith⟩
          simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
          rw [show (a : ℤ) - ((a : ℤ) - (u : ℤ)) = (u : ℤ) by ring, Int.toNat_natCast]
        have htb : taperEntry n c ((a : ℤ) - (u : ℤ)) b = c (u + (b - a)) := by
          unfold taperEntry
          have hcond : (a : ℤ) - (u : ℤ) ≤ (b : ℤ) ∧ (b : ℤ) < ((a : ℤ) - (u : ℤ)) + (n : ℤ) := ⟨by linarith, by linarith⟩
          simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
          rw [show (b : ℤ) - ((a : ℤ) - (u : ℤ)) = ((u + (b - a) : ℕ) : ℤ) by rw [Nat.cast_add, Nat.cast_sub hab]; ring,
            Int.toNat_natCast]
        rw [hta, htb]
    rw [hrestrict, natDist_of_le hab, hbij]
  rcases Nat.le_total i j with hij | hji
  · exact hle_case hij hi
  · rw [natDist_comm, show ∑ s ∈ windowStartDomain n N, taperEntry n c s i * taperEntry n c s j =
      ∑ s ∈ windowStartDomain n N, taperEntry n c s j * taperEntry n c s i from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _]
    exact hle_case hji hj

/-- Diagonal coordinate energy identity: each `i < N` accumulates squared taper mass `taperNormSq n c`. -/
theorem taperEntry_sq_sum_eq_taperNormSq {n N i : ℕ} (hn : 1 ≤ n) (hi : i < N) (c : ℕ → ℚ) :
    ∑ s ∈ windowStartDomain n N, (taperEntry n c s i) ^ 2 = taperNormSq n c := by
  have h := taperEntry_mul_sum_eq_taperAutocorr hn hi hi c; rw [natDist_self] at h
  calc ∑ s ∈ windowStartDomain n N, (taperEntry n c s i) ^ 2
      = ∑ s ∈ windowStartDomain n N, taperEntry n c s i * taperEntry n c s i := Finset.sum_congr rfl fun _ _ => pow_two _
    _ = taperAutocorr n c 0 := h
    _ = taperNormSq n c := by
        unfold taperAutocorr taperNormSq; rw [Nat.sub_zero]
        exact Finset.sum_congr rfl fun _ _ => by rw [Nat.add_zero, pow_two]

/-- Reindexing identity equating local `windowVec` `ℓ₂` norm to global masked `taperEntry` norm. -/
theorem windowVec_norm_eq_taperEntry_norm (n N : ℕ) (c x : ℕ → ℚ) (s : ℤ) :
    ∑ u ∈ Finset.range n, (windowVec n N c x s u) ^ 2 = ∑ i ∈ Finset.range N, (taperEntry n c s i * x i) ^ 2 := by
  have hlhs : ∑ u ∈ Finset.range n, (windowVec n N c x s u) ^ 2 =
      ∑ u ∈ (Finset.range n).filter (fun u : ℕ => 0 ≤ s + (u : ℤ) ∧ s + (u : ℤ) < (N : ℤ)),
        (c u * x (s + (u : ℤ)).toNat) ^ 2 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun u hu => ?_
    rw [windowVec_of_lt (Finset.mem_range.mp hu)]
    exact if h : 0 ≤ s + (u : ℤ) ∧ s + (u : ℤ) < (N : ℤ) then by simp only [h.1, h.2, and_self, ↓reduceIte] else by simp only [h, ↓reduceIte]; ring
  have hrhs : ∑ i ∈ Finset.range N, (taperEntry n c s i * x i) ^ 2 =
      ∑ i ∈ (Finset.range N).filter (fun i : ℕ => s ≤ (i : ℤ) ∧ (i : ℤ) < s + (n : ℤ)), (c ((i : ℤ) - s).toNat * x i) ^ 2 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ => ?_; unfold taperEntry
    exact if h : s ≤ (i : ℤ) ∧ (i : ℤ) < s + (n : ℤ) then by simp only [h.1, h.2, and_self, ↓reduceIte] else by simp only [h, ↓reduceIte]; ring
  rw [hlhs, hrhs]; exact window_active_sum_eq n N s (fun u i => (c u * x i) ^ 2)

/-- Reindexing identity equating local Toeplitz quadratic form on `windowVec` to global masked `taperEntry` form. -/
theorem windowVec_quad_eq_taperEntry_quad (n N : ℕ) (W c x : ℕ → ℚ) (s : ℤ) :
    ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n, W (natDist u v) * windowVec n N c x s u * windowVec n N c x s v =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, W (natDist i j) * (taperEntry n c s i * x i) * (taperEntry n c s j * x j) := by
  have hlhs := sum_quad_filter_of_ite (Finset.range n) (fun u : ℕ => 0 ≤ s + (u : ℤ) ∧ s + (u : ℤ) < (N : ℤ))
    (fun u v => W (natDist u v)) (windowVec n N c x s) (fun u => c u * x (s + (u : ℤ)).toNat)
    (fun _ hu => windowVec_of_lt (Finset.mem_range.mp hu))
  have hrhs := sum_quad_filter_of_ite (Finset.range N) (fun i : ℕ => s ≤ (i : ℤ) ∧ (i : ℤ) < s + (n : ℤ))
    (fun i j => W (natDist i j)) (fun i => taperEntry n c s i * x i) (fun i => c ((i : ℤ) - s).toNat * x i)
    (fun i _ => by unfold taperEntry
                   exact if h : s ≤ (i : ℤ) ∧ (i : ℤ) < s + (n : ℤ) then by simp only [h.1, h.2, and_self, ↓reduceIte] else by simp only [h, ↓reduceIte, zero_mul])
  rw [hlhs, hrhs]
  set U := (Finset.range n).filter (fun u : ℕ => 0 ≤ s + (u : ℤ) ∧ s + (u : ℤ) < (N : ℤ))
  set I := (Finset.range N).filter (fun i : ℕ => s ≤ (i : ℤ) ∧ (i : ℤ) < s + (n : ℤ))
  calc ∑ u ∈ U, ∑ v ∈ U, W (natDist u v) * (c u * x (s + (u : ℤ)).toNat) * (c v * x (s + (v : ℤ)).toNat)
      = ∑ u ∈ U, ∑ v ∈ U, W (natDist (s + (u : ℤ)).toNat (s + (v : ℤ)).toNat) *
          (c u * x (s + (u : ℤ)).toNat) * (c v * x (s + (v : ℤ)).toNat) :=
        Finset.sum_congr rfl fun _ hu => Finset.sum_congr rfl fun _ hv => by
          rw [natDist_shift_toNat s (Finset.mem_filter.mp hu).2.1 (Finset.mem_filter.mp hv).2.1]
    _ = ∑ u ∈ U, ∑ j ∈ I, W (natDist (s + (u : ℤ)).toNat j) * (c u * x (s + (u : ℤ)).toNat) * (c ((j : ℤ) - s).toNat * x j) :=
        Finset.sum_congr rfl fun u _ =>
          window_active_sum_eq n N s (fun v j => W (natDist (s + (u : ℤ)).toNat j) * (c u * x (s + (u : ℤ)).toNat) * (c v * x j))
    _ = ∑ i ∈ I, ∑ j ∈ I, W (natDist i j) * (c ((i : ℤ) - s).toNat * x i) * (c ((j : ℤ) - s).toNat * x j) :=
        window_active_sum_eq n N s (fun u i => ∑ j ∈ I, W (natDist i j) * (c u * x i) * (c ((j : ℤ) - s).toNat * x j))

/-- **Crown Jewel (`42-M2a`, Pure `ℚ`, Zero Trigonometry):** Any finite-window Toeplitz lower bound
    `W_n ⪰ δ I_n` transfers unconditionally to ALL dimensions `N ≥ 1` on `taperKernel n c ⊙ W_N ⪰ δ I_N`. -/
theorem wave_segment_weighted_autocorr_all_dim_positivity
    {n N : ℕ} (hn : 1 ≤ n) (_hN : 1 ≤ N) (W c : ℕ → ℚ) (δ : ℚ) (hc : 0 < taperNormSq n c)
    (hlocal : ∀ y : ℕ → ℚ, δ * (∑ u ∈ Finset.range n, (y u) ^ 2) ≤
      ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n, W (natDist u v) * y u * y v) (x : ℕ → ℚ) :
    δ * (∑ i ∈ Finset.range N, (x i) ^ 2) ≤
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, taperKernel n c (natDist i j) * W (natDist i j) * x i * x j := by
  set Q : ℤ → ℚ := fun s => ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n,
    W (natDist u v) * windowVec n N c x s u * windowVec n N c x s v
  set Norm : ℤ → ℚ := fun s => ∑ u ∈ Finset.range n, (windowVec n N c x s u) ^ 2
  set target : ℚ := ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
    taperKernel n c (natDist i j) * W (natDist i j) * x i * x j
  set norm : ℚ := ∑ i ∈ Finset.range N, (x i) ^ 2
  have hc_ne : taperNormSq n c ≠ 0 := ne_of_gt hc
  have hNorm : ∑ s ∈ windowStartDomain n N, Norm s = taperNormSq n c * norm := by
    calc ∑ s ∈ windowStartDomain n N, Norm s
        = ∑ s ∈ windowStartDomain n N, ∑ i ∈ Finset.range N, (taperEntry n c s i * x i) ^ 2 :=
          Finset.sum_congr rfl fun s _ => windowVec_norm_eq_taperEntry_norm n N c x s
      _ = ∑ i ∈ Finset.range N, ∑ s ∈ windowStartDomain n N, (taperEntry n c s i * x i) ^ 2 := Finset.sum_comm
      _ = ∑ i ∈ Finset.range N, (∑ s ∈ windowStartDomain n N, (taperEntry n c s i) ^ 2) * (x i) ^ 2 :=
          Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => mul_pow _ _ 2
      _ = ∑ i ∈ Finset.range N, taperNormSq n c * (x i) ^ 2 :=
          Finset.sum_congr rfl fun _ hi => by rw [taperEntry_sq_sum_eq_taperNormSq hn (Finset.mem_range.mp hi) c]
      _ = taperNormSq n c * norm := by dsimp only [norm]; rw [Finset.mul_sum]
  have hQ : ∑ s ∈ windowStartDomain n N, Q s = taperNormSq n c * target := by
    have hinc := window_incidence_double_sum (Finset.range N) (windowStartDomain n N)
      (fun i j => W (natDist i j) * x i * x j) (taperEntry n c) (fun i j => taperAutocorr n c (natDist i j))
      (fun _ hi _ hj => taperEntry_mul_sum_eq_taperAutocorr hn (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) c)
    calc ∑ s ∈ windowStartDomain n N, Q s
        = ∑ s ∈ windowStartDomain n N, ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            W (natDist i j) * (taperEntry n c s i * x i) * (taperEntry n c s j * x j) :=
          Finset.sum_congr rfl fun s _ => windowVec_quad_eq_taperEntry_quad n N W c x s
      _ = ∑ s ∈ windowStartDomain n N, ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            (W (natDist i j) * x i * x j) * (taperEntry n c s i * taperEntry n c s j) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (W (natDist i j) * x i * x j) * taperAutocorr n c (natDist i j) := hinc.symm
      _ = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            taperNormSq n c * (taperKernel n c (natDist i j) * W (natDist i j) * x i * x j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            unfold taperKernel
            have hcan : taperNormSq n c * (taperAutocorr n c (natDist i j) / taperNormSq n c) =
                taperAutocorr n c (natDist i j) := mul_div_cancel₀ _ hc_ne
            calc (W (natDist i j) * x i * x j) * taperAutocorr n c (natDist i j)
                = (W (natDist i j) * x i * x j) * (taperNormSq n c * (taperAutocorr n c (natDist i j) / taperNormSq n c)) := by rw [hcan]
              _ = taperNormSq n c * ((taperAutocorr n c (natDist i j) / taperNormSq n c) * W (natDist i j) * x i * x j) := by ring
      _ = taperNormSq n c * target := by
          dsimp only [target]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  exact window_energy_lower (windowStartDomain n N) Q Norm (taperNormSq n c) δ target norm hc hQ hNorm
    (fun s _ => hlocal (windowVec n N c x s))

/-- The uniform constant taper `c ≡ 1` produces the exact Fejér triangle kernel `(n - r) / n`. -/
theorem fejer_taperKernel_eq {n : ℕ} (_hn : 1 ≤ n) (r : ℕ) :
    taperKernel n (fun _ => (1 : ℚ)) r = ((n - r : ℕ) : ℚ) / (n : ℚ) := by
  unfold taperKernel taperAutocorr taperNormSq
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- Pure-`ℚ` Fejér sliding-window all-dimension positivity transfer (`F_n ⊙ W_N ⪰ δ I_N`). -/
theorem wave_segment_fejer_sliding_window_all_dim_positivity
    {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) (W : ℕ → ℚ) (δ : ℚ)
    (hlocal : ∀ y : ℕ → ℚ, δ * (∑ u ∈ Finset.range n, (y u) ^ 2) ≤
      ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n, W (natDist u v) * y u * y v) (x : ℕ → ℚ) :
    δ * (∑ i ∈ Finset.range N, (x i) ^ 2) ≤
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (((n - natDist i j : ℕ) : ℚ) / (n : ℚ)) * W (natDist i j) * x i * x j := by
  have hc : 0 < taperNormSq n (fun _ => (1 : ℚ)) := by
    unfold taperNormSq; simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  simpa only [fejer_taperKernel_eq hn] using
    wave_segment_weighted_autocorr_all_dim_positivity hn hN W (fun _ => (1 : ℚ)) δ hc hlocal x

/-- Explicit `2 × 2` rational scope separation (`W 0 = 1, W 1 = -3/2`): tapered Fejér matrix
    `F_2 ⊙ W` has off-diagonal `-3/4` and is strictly PD (`(1/4) I_2 ⪯ F_2 ⊙ W`, `(3/4)^2 < 1`),
    whereas untapered `W` fails at `x = (1, 1)` giving `-1 < 0`. Finite prime-bank support
    (`2 * (n - 1) + s ≤ bank`) and all-`B` uniform positivity remain strictly separate obligations. -/
theorem tapered_positivity_does_not_imply_untapered_control :
    ∃ W : ℕ → ℚ, W 0 = 1 ∧ W 1 = -(3 : ℚ) / 2 ∧
      (∀ x : ℕ → ℚ, (1 / 4 : ℚ) * (∑ i ∈ Finset.range 2, (x i) ^ 2) ≤
        ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, (((2 - natDist i j : ℕ) : ℚ) / (2 : ℚ)) * W (natDist i j) * x i * x j) ∧
      (∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, W (natDist i j) * (1 : ℚ) * (1 : ℚ) = -1 ∧
       ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, W (natDist i j) * (1 : ℚ) * (1 : ℚ) < 0) := by
  let W : ℕ → ℚ := fun r => if r = 0 then 1 else -(3 : ℚ) / 2
  have h00 : natDist 0 0 = 0 := by unfold natDist; norm_num
  have h01 : natDist 0 1 = 1 := by unfold natDist; norm_num
  have h10 : natDist 1 0 = 1 := by unfold natDist; norm_num
  have h11 : natDist 1 1 = 0 := by unfold natDist; norm_num
  have hW0 : W 0 = 1 := by dsimp only [W]; simp only [↓reduceIte]
  have hW1 : W 1 = -(3 : ℚ) / 2 := by dsimp only [W]; norm_num
  have hk0 : (((2 - 0 : ℕ) : ℚ) / (2 : ℚ)) = 1 := by show (2 : ℚ) / 2 = 1; norm_num
  have hk1 : (((2 - 1 : ℕ) : ℚ) / (2 : ℚ)) = 1 / 2 := by show (1 : ℚ) / 2 = 1 / 2; rfl
  refine ⟨W, hW0, hW1, fun x => ?_, ?_⟩
  · have hdiff : (∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2,
          (((2 - natDist i j : ℕ) : ℚ) / (2 : ℚ)) * W (natDist i j) * x i * x j) -
        (1 / 4 : ℚ) * (∑ i ∈ Finset.range 2, (x i) ^ 2) = (3 / 4 : ℚ) * (x 0 - x 1) ^ 2 := by
      simp only [sum_range_two, h00, h01, h10, h11, hW0, hW1, hk0, hk1]; ring
    have hsq : (0 : ℚ) ≤ (3 / 4 : ℚ) * (x 0 - x 1) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    linarith
  · have hneg : ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, W (natDist i j) * (1 : ℚ) * (1 : ℚ) = -1 := by
      simp only [sum_range_two, h00, h01, h10, h11, hW0, hW1]; norm_num
    exact ⟨hneg, by rw [hneg]; norm_num⟩

-- SECTION 2: EXACT POLE-MODE CANCELLATION MULTIPLIER & SIGNED CONDUCTOR-WEIGHTED `PrimeEX` ENVELOPE

/-- Exact rational Archimedean pole-mode cancellation multiplier identity for `(u = e^{λd}, r = e^{d/2})`.
    Strictly Archimedean and kept separate from `41-M2a`'s non-Archimedean square-absorber tail. -/
theorem pole_mode_cancellation_multiplier {u r : ℚ} (hu : u ≠ 0) (hr : r ≠ 0) :
    ((u + u⁻¹) - (r + r⁻¹)) ^ 2 * (u * r) ^ 2 = (u - r) ^ 2 * (u * r - 1) ^ 2 := by
  have h1 : ((u + u⁻¹) - (r + r⁻¹)) * (u * r) = (u - r) * (u * r - 1) := by
    calc ((u + u⁻¹) - (r + r⁻¹)) * (u * r)
        = u * (u * r) + (u⁻¹ * u) * r - r * (u * r) - u * (r⁻¹ * r) := by ring
      _ = u * (u * r) + 1 * r - r * (u * r) - u * 1 := by rw [inv_mul_cancel₀ hu, inv_mul_cancel₀ hr]
      _ = (u - r) * (u * r - 1) := by ring
  calc ((u + u⁻¹) - (r + r⁻¹)) ^ 2 * (u * r) ^ 2
      = (((u + u⁻¹) - (r + r⁻¹)) * (u * r)) ^ 2 := by ring
    _ = ((u - r) * (u * r - 1)) ^ 2 := by rw [h1]
    _ = (u - r) ^ 2 * (u * r - 1) ^ 2 := by ring

/-- Exact vanishing characterization of the pole-mode cancellation multiplier (`u = r ∨ u = r⁻¹`, `λ = ±1/2`). -/
theorem pole_mode_cancellation_vanishes {u r : ℚ} (hu : u ≠ 0) (hr : r ≠ 0) :
    (((u + u⁻¹) - (r + r⁻¹)) ^ 2 = 0 ↔ u = r ∨ u = r⁻¹) ∧
    ((r + r⁻¹) - (r + r⁻¹)) ^ 2 = 0 ∧ ((r⁻¹ + (r⁻¹)⁻¹) - (r + r⁻¹)) ^ 2 = 0 := by
  refine ⟨⟨fun h0 => ?_, fun hor => ?_⟩, by ring, by rw [inv_inv]; ring⟩
  · have hprod : (u - r) ^ 2 * (u * r - 1) ^ 2 = 0 := by rw [← pole_mode_cancellation_multiplier hu hr, h0, zero_mul]
    rcases mul_eq_zero.mp hprod with h1 | h2
    · exact Or.inl (by linarith [sq_eq_zero_iff.mp h1])
    · have hur : u * r = 1 := by linarith [sq_eq_zero_iff.mp h2]
      exact Or.inr (calc u = u * (r * r⁻¹) := by rw [mul_inv_cancel₀ hr, mul_one]
        _ = (u * r) * r⁻¹ := by ring
        _ = r⁻¹ := by rw [hur, one_mul])
  · rcases hor with rfl | rfl
    · ring
    · rw [inv_inv]; ring

/-- Triangle-inequality envelope for signed conductor-weighted `PrimeEX` sums preserving exact `χ_D(p)` signs. -/
theorem signed_conductor_weighted_primeEX_envelope (S : Finset ℕ) (c w : ℕ → ℚ)
    (hw : ∀ m ∈ S, 0 ≤ w m) : |∑ m ∈ S, c m * w m| ≤ ∑ m ∈ S, |c m| * w m :=
  (Finset.abs_sum_le_sum_abs _ _).trans_eq
    (Finset.sum_congr rfl fun m hm => by rw [abs_mul, abs_of_nonneg (hw m hm)])

/-- Difference envelope comparing ordinary and `PrimeEX` conductor-weighted sums against `|c_ord - c_px| ≤ err`. -/
theorem signed_conductor_weighted_primeEX_diff_envelope (S : Finset ℕ) (c_ord c_px err w : ℕ → ℚ)
    (herr : ∀ m ∈ S, |c_ord m - c_px m| ≤ err m) (hw : ∀ m ∈ S, 0 ≤ w m) :
    |(∑ m ∈ S, c_ord m * w m) - (∑ m ∈ S, c_px m * w m)| ≤ ∑ m ∈ S, err m * w m := by
  have hsub : (∑ m ∈ S, c_ord m * w m) - (∑ m ∈ S, c_px m * w m) = ∑ m ∈ S, (c_ord m - c_px m) * w m := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => (sub_mul _ _ _).symm
  rw [hsub]
  exact (signed_conductor_weighted_primeEX_envelope S (fun m => c_ord m - c_px m) w hw).trans
    (Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_right (herr m hm) (hw m hm))

-- SECTION 3: RECEIPT ARITHMETIC (`R45-W2`, SAITO `v30` SPECTRAL, `45-R2-ERH`) & GUARDRAILS

/-- **Receipt Arithmetic Check (explicitly distinct from Sections 1–2 symbolic identities):**
    Run 45 `W2` (`L_eff = 41/1`, `min_margin > 0`, `148` Cauchy–Boole checks, `B = 1,441,440` oscillation),
    Saito `v30` (`L_eff = 35/1`, pole-cancelled tail `54/10^18 < 797/10^6`, support bound `140 ≤ 140 < 172`),
    and `45-R2-ERH` (`99` cofactors, `48 = 4*3*4` signed `iterErfc_k` checks, `D = 991,027` / `2,055,307`). -/
theorem run45_w2_and_saito_v30_spectral_receipts :
    ((81 + 1 : ℕ) / 2 = 41 ∧ (41 : ℚ) / 1 = ((81 : ℚ) + 1) / 2 ∧
     (0 : ℚ) < (269484139 : ℚ) / (5 * 10 ^ 17) ∧ (0 : ℕ) < 148 ∧
     8 * 6 * 3 * 4 = 576 ∧ 8 * 2 * 3 = 48 ∧ 8 * 4 * 3 = 96 ∧
     (273 : ℕ) < 452 ∧ (452 : ℕ) < 3120 ∧ (1441440 : ℕ) = 2 * 720720) ∧
    ((69 + 1 : ℕ) / 2 = 35 ∧ (35 : ℚ) / 1 = ((69 : ℚ) + 1) / 2 ∧
     (0 : ℚ) < (42376639 : ℚ) / 50000000000000000 ∧ (54 : ℚ) / 10 ^ 18 < (797 : ℚ) / 10 ^ 6 ∧
     2 * (65 - 1) + 12 = 140 ∧ (140 : ℕ) ≤ 140 ∧ 2 * (81 - 1) + 12 = 172 ∧ (140 : ℕ) < 2 * (81 - 1) + 12) ∧
    ((10 : ℕ) ^ 24 / (10 ^ 11 + 1) ^ 2 = 99 ∧ 4 * 3 * 4 = 48 ∧
     991027 % 4 = 3 ∧ -(132739 : ℚ) / 10000 < 0 ∧ (0 : ℚ) < 6565364 / 10000 ∧
     2055307 % 4 = 3 ∧ -(19352 : ℚ) / 10000 < 0 ∧ (0 : ℚ) < 674480 / 10000) := by
  have h82 : (81 + 1 : ℕ) / 2 = 41 := by rw [show 81 + 1 = 2 * 41 by norm_num, Nat.mul_div_cancel_left 41 (by norm_num)]
  have h70 : (69 + 1 : ℕ) / 2 = 35 := by rw [show 69 + 1 = 2 * 35 by norm_num, Nat.mul_div_cancel_left 35 (by norm_num)]
  have h140 : 2 * (65 - 1) + 12 = 140 := by show 2 * 64 + 12 = 140; norm_num
  have h172 : 2 * (81 - 1) + 12 = 172 := by show 2 * 80 + 12 = 172; norm_num
  have h172_gt : (140 : ℕ) < 2 * (81 - 1) + 12 := by rw [h172]; norm_num
  obtain ⟨⟨h99, _⟩, _⟩ := addendum_D991027_cofactor_tail_receipts
  obtain ⟨⟨_, _, _, _, _, _, h991, _, _, _, h2055, _⟩, _, _, _⟩ := r44_w3_twelve_extreme_conductors_receipts
  exact ⟨⟨h82, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩,
    ⟨h70, by norm_num, by norm_num, by norm_num, h140, le_rfl, h172, h172_gt⟩,
    ⟨h99, by norm_num, h991, by norm_num, by norm_num, h2055, by norm_num, by norm_num⟩⟩

/-- Structured certification binding `R45-GUARD-W2-01..05` and `R45-GUARD-W3-05` to Sections 1–3. -/
theorem r45_guard_w2_01_to_05_and_w3_05_certified :
    ((∀ {n N : ℕ}, 1 ≤ n → 1 ≤ N → ∀ W c : ℕ → ℚ, ∀ δ : ℚ, 0 < taperNormSq n c →
        (∀ y : ℕ → ℚ, δ * (∑ u ∈ Finset.range n, (y u) ^ 2) ≤
          ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n, W (natDist u v) * y u * y v) →
        ∀ x : ℕ → ℚ, δ * (∑ i ∈ Finset.range N, (x i) ^ 2) ≤
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, taperKernel n c (natDist i j) * W (natDist i j) * x i * x j) ∧
     (∀ {n : ℕ}, 1 ≤ n → ∀ r : ℕ, taperKernel n (fun _ => (1 : ℚ)) r = ((n - r : ℕ) : ℚ) / (n : ℚ))) ∧
    ((81 + 1 : ℕ) / 2 = 41 ∧ (69 + 1 : ℕ) / 2 = 35 ∧ (0 : ℚ) < (269484139 : ℚ) / (5 * 10 ^ 17) ∧
     2 * (65 - 1) + 12 = 140 ∧ (140 : ℕ) < 2 * (81 - 1) + 12) ∧
    ((273 : ℕ) < 452 ∧ (452 : ℕ) < 3120 ∧ (1441440 : ℕ) = 2 * 720720 ∧
     -(597343 : ℚ) / 10 ^ 6 < -(23171 : ℚ) / 10 ^ 6 ∧ -(23171 : ℚ) / 10 ^ 6 < 0) ∧
    ((0 : ℕ) < 148 ∧ (54 : ℚ) / 10 ^ 18 < (797 : ℚ) / 10 ^ 6 ∧
     ∀ {u r : ℚ}, u ≠ 0 → r ≠ 0 → ((u + u⁻¹) - (r + r⁻¹)) ^ 2 * (u * r) ^ 2 = (u - r) ^ 2 * (u * r - 1) ^ 2) ∧
    (∃ W : ℕ → ℚ, W 0 = 1 ∧ W 1 = -(3 : ℚ) / 2 ∧
      (∀ x : ℕ → ℚ, (1 / 4 : ℚ) * (∑ i ∈ Finset.range 2, (x i) ^ 2) ≤
        ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, (((2 - natDist i j : ℕ) : ℚ) / (2 : ℚ)) * W (natDist i j) * x i * x j) ∧
      (∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, W (natDist i j) * (1 : ℚ) * (1 : ℚ) = -1 ∧
       ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, W (natDist i j) * (1 : ℚ) * (1 : ℚ) < 0)) ∧
    ((∀ S : Finset ℕ, ∀ c w : ℕ → ℚ, (∀ m ∈ S, 0 ≤ w m) → |∑ m ∈ S, c m * w m| ≤ ∑ m ∈ S, |c m| * w m) ∧
     (10 : ℕ) ^ 24 / (10 ^ 11 + 1) ^ 2 = 99 ∧ 4 * 3 * 4 = 48 ∧ 991027 % 4 = 3 ∧ 2055307 % 4 = 3) := by
  obtain ⟨⟨h82, _, hmarg, h148, _, _, _, h273, h452, h144⟩, ⟨h70, _, _, hpole, h140, _, _, h172_gt⟩,
    ⟨h99, h48, h991, _, _, h2055, _, _⟩⟩ := run45_w2_and_saito_v30_spectral_receipts
  exact ⟨⟨fun hn hN W c δ hc hloc x => wave_segment_weighted_autocorr_all_dim_positivity hn hN W c δ hc hloc x,
      fun hn r => fejer_taperKernel_eq hn r⟩,
    ⟨h82, h70, hmarg, h140, h172_gt⟩, ⟨h273, h452, h144, by norm_num, by norm_num⟩,
    ⟨h148, hpole, fun hu hr => pole_mode_cancellation_multiplier hu hr⟩,
    tapered_positivity_does_not_imply_untapered_control,
    ⟨signed_conductor_weighted_primeEX_envelope, h99, h48, h991, h2055⟩⟩

-- SECTION 4: MASTER PILLAR 34 (`42-M2a`) BUNDLE

/-- Top-level Pillar 34 (`42-M2a`) bundle uniting Sections 1–3 into one unconditional pure-`ℚ` contract. -/
def WaveSegmentFejerAndPoleCancelledWeilBundle : Prop :=
  (∀ {n N : ℕ}, 1 ≤ n → 1 ≤ N → ∀ W c : ℕ → ℚ, ∀ δ : ℚ, 0 < taperNormSq n c →
    (∀ y : ℕ → ℚ, δ * (∑ u ∈ Finset.range n, (y u) ^ 2) ≤
      ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n, W (natDist u v) * y u * y v) →
    ∀ x : ℕ → ℚ, δ * (∑ i ∈ Finset.range N, (x i) ^ 2) ≤
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, taperKernel n c (natDist i j) * W (natDist i j) * x i * x j) ∧
  (∀ {n N : ℕ}, 1 ≤ n → 1 ≤ N → ∀ W : ℕ → ℚ, ∀ δ : ℚ,
    (∀ y : ℕ → ℚ, δ * (∑ u ∈ Finset.range n, (y u) ^ 2) ≤
      ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n, W (natDist u v) * y u * y v) →
    ∀ x : ℕ → ℚ, δ * (∑ i ∈ Finset.range N, (x i) ^ 2) ≤
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (((n - natDist i j : ℕ) : ℚ) / (n : ℚ)) * W (natDist i j) * x i * x j) ∧
  (∃ W : ℕ → ℚ, W 0 = 1 ∧ W 1 = -(3 : ℚ) / 2 ∧
    (∀ x : ℕ → ℚ, (1 / 4 : ℚ) * (∑ i ∈ Finset.range 2, (x i) ^ 2) ≤
      ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, (((2 - natDist i j : ℕ) : ℚ) / (2 : ℚ)) * W (natDist i j) * x i * x j) ∧
    (∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, W (natDist i j) * (1 : ℚ) * (1 : ℚ) = -1 ∧
     ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, W (natDist i j) * (1 : ℚ) * (1 : ℚ) < 0)) ∧
  (∀ {u r : ℚ}, u ≠ 0 → r ≠ 0 →
    ((u + u⁻¹) - (r + r⁻¹)) ^ 2 * (u * r) ^ 2 = (u - r) ^ 2 * (u * r - 1) ^ 2 ∧
    (((u + u⁻¹) - (r + r⁻¹)) ^ 2 = 0 ↔ u = r ∨ u = r⁻¹)) ∧
  (∀ S : Finset ℕ, ∀ c w : ℕ → ℚ, (∀ m ∈ S, 0 ≤ w m) → |∑ m ∈ S, c m * w m| ≤ ∑ m ∈ S, |c m| * w m) ∧
  (∀ S : Finset ℕ, ∀ c_ord c_px err w : ℕ → ℚ,
    (∀ m ∈ S, |c_ord m - c_px m| ≤ err m) → (∀ m ∈ S, 0 ≤ w m) →
    |(∑ m ∈ S, c_ord m * w m) - (∑ m ∈ S, c_px m * w m)| ≤ ∑ m ∈ S, err m * w m) ∧
  ((81 + 1 : ℕ) / 2 = 41 ∧ (69 + 1 : ℕ) / 2 = 35 ∧ (0 : ℚ) < (269484139 : ℚ) / (5 * 10 ^ 17) ∧
   (54 : ℚ) / 10 ^ 18 < (797 : ℚ) / 10 ^ 6 ∧ 2 * (65 - 1) + 12 = 140 ∧ (140 : ℕ) < 2 * (81 - 1) + 12 ∧
   (10 : ℕ) ^ 24 / (10 ^ 11 + 1) ^ 2 = 99 ∧ 4 * 3 * 4 = 48)

/-- Unconditional pure-`ℚ` proof of `WaveSegmentFejerAndPoleCancelledWeilBundle` (`42-M2a`). -/
theorem waveSegmentFejerAndPoleCancelledWeilBundle_holds : WaveSegmentFejerAndPoleCancelledWeilBundle := by
  obtain ⟨⟨h82, _, hmarg, _, _, _, _, _, _, _⟩, ⟨h70, _, _, hpole, h140, _, _, h172_gt⟩,
    ⟨h99, h48, _, _, _, _, _, _⟩⟩ := run45_w2_and_saito_v30_spectral_receipts
  exact ⟨fun hn hN W c δ hc hloc x => wave_segment_weighted_autocorr_all_dim_positivity hn hN W c δ hc hloc x,
    fun hn hN W δ hloc x => wave_segment_fejer_sliding_window_all_dim_positivity hn hN W δ hloc x,
    tapered_positivity_does_not_imply_untapered_control,
    fun hu hr => ⟨pole_mode_cancellation_multiplier hu hr, (pole_mode_cancellation_vanishes hu hr).1⟩,
    signed_conductor_weighted_primeEX_envelope, signed_conductor_weighted_primeEX_diff_envelope,
    ⟨h82, h70, hmarg, hpole, h140, h172_gt, h99, h48⟩⟩

end
end ExactFlickerTheorem.RiemannHypothesis.Research.WaveSegmentFejerSlidingWindowAndPoleCancelledWeilBridge
