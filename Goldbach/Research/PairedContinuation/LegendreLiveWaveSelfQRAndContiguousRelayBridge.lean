module

public import LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
public import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLiveWaveSelfQRAndContiguousRelayBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
  (waveInterval waveIsDead translatedCoset phaseSlotCovered
   dead_forces_slot_phase selected_slot_band_live live_frame_to_legendre
   sqResidues sqDisp sqPhaseMinDisp squarePhaseDisplacement square_phase_displacement_placement)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
  (lifted_quotient_eq lifted_remainder_eq)

/-!
# Legendre Live-Wave Universal `self-QR` Edge-Cut, `D_□ = 1` & Contiguous `#172` Relay Bridge
Pure discrete (`ℕ`/`ℤ`/`ZMod`, zero continuous imports, zero nonconstructive choice, zero forbidden tokens):
1. **Universal `self-QR` Edge-Cut Theorem:** For every `N, a, q : ℕ` with `q ∣ (N^2 + a)`,
   `IsSquare (-(a : ZMod q))` (witnessed directly by `(N : ZMod q)`), and for every odd prime `q`,
   the set of hit nonzero residues is bounded by the exact quadratic-residue half-shell `(q - 1) / 2`;
2. **`#172` Square-Anchored Displacement `D_□ = 1`, `v3.26-GUARD-02` `≥ 4`-Wave Invariant & Forced
   `#163` `d = 3` Recovery:** Exact `squarePhaseDisplacement A (sqShiftedPhases A) = 1` for all `A ≥ 1`,
   non-singleton `≥ 4`-wave QR band invariant (`localized_W4_selfQR_satisfies_guard02`), 3-prime lifted
   remainder identity, exact 3-set inclusion–exclusion & residual survival recovery, and `q ≥ W_b` phase
   distinctness;
3. **Direct `#172.live_frame_to_legendre` Contiguous Relay Receiver:** General single-width and
   multi-stage contiguous relay receivers, verified `v3.26` 5-stage geometry on `N ∈ [15, 434]`, and
   a compact unconditional 2-stage certified relay (`A = 6, 12`) proving Legendre on `N ∈ [3, 9]`.
-/

-- Section 1: Universal `self-QR` Edge-Cut Theorem (Pure `ℕ`/`ZMod`)
/-- **Universal `self-QR` Edge-Cut Theorem:** `q ∣ (N^2 + a)` forces `IsSquare (-(a : ZMod q))`,
    witnessed directly by `(N : ZMod q)`. Holds for all `N, a, q : ℕ`. -/
theorem selfQR_edge_cut_isSquare {N a q : ℕ} (hdvd : q ∣ N ^ 2 + a) :
    IsSquare (-(a : ZMod q)) := by
  refine ⟨(N : ZMod q), ?_⟩
  have hz : ((N ^ 2 + a : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (N ^ 2 + a) q).mpr hdvd
  rw [Nat.cast_add, Nat.cast_pow, sq] at hz
  calc -(a : ZMod q) = 0 - (a : ZMod q) := (zero_sub _).symm
    _ = ((N : ZMod q) * (N : ZMod q) + (a : ZMod q)) - (a : ZMod q) := by rw [← hz]
    _ = (N : ZMod q) * (N : ZMod q) := by ring
/-- Square-anchored wave specialization: `j * A + δ = N^2` and `q ∣ (j * A + δ + a)` forces `IsSquare (-(a : ZMod q))`. -/
theorem selfQR_wave_slot_isSquare {N A δ j a q : ℕ}
    (hanchor : j * A + δ = N ^ 2) (hdvd : q ∣ j * A + δ + a) :
    IsSquare (-(a : ZMod q)) :=
  selfQR_edge_cut_isSquare (hanchor ▸ hdvd)
/-- Computable nonzero quadratic residues `(x * x) % q` on `1..q-1`, half-shell image, and `self-QR` hit residues. -/
def nonzeroSqResidues (q : ℕ) : Finset ℕ := (Finset.Icc 1 (q - 1)).image (fun x => (x * x) % q)
def halfSqResidues (q : ℕ) : Finset ℕ := (Finset.Icc 1 ((q - 1) / 2)).image (fun x => (x * x) % q)
def selfQRHitResidues (q : ℕ) : Finset ℕ := (Finset.Icc 1 (q - 1)).filter (fun a => q - a ∈ nonzeroSqResidues q)
private theorem sq_mod_sub_eq {q x : ℕ} (hle : x ≤ q) : ((q - x) * (q - x)) % q = (x * x) % q := by
  have hxq : q - x + x = q := Nat.sub_add_cancel hle
  have h : (q - x) * (q - x) + x * q = x * x + (q - x) * q :=
    calc (q - x) * (q - x) + x * q = (q - x) * (q - x) + x * (q - x + x) := by rw [hxq]
      _ = x * x + (q - x) * (q - x + x) := by ring
      _ = x * x + (q - x) * q := by rw [hxq]
  have hm := congrArg (· % q) h
  rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at hm
private theorem dvd_sub_of_mod_eq_aux {x y m : ℕ} (hxy : x ≤ y) (hmod : x % m = y % m) : m ∣ (y - x) := by
  refine ⟨y / m - x / m, ?_⟩
  have h1 := Nat.div_add_mod x m; have h2 := Nat.div_add_mod y m
  rw [Nat.mul_sub_left_distrib]; apply Nat.sub_eq_of_eq_add
  have := Nat.sub_add_cancel (Nat.mul_le_mul_left m (@Nat.div_le_div_right x y m hxy)); rw [hmod] at h1; linarith
/-- Folding symmetry: for every odd `q ≥ 3`, `nonzeroSqResidues q` equals the half-shell image `halfSqResidues q`. -/
theorem nonzeroSqResidues_eq_halfSqResidues {q : ℕ} (hq3 : 3 ≤ q) (hodd : q % 2 = 1) :
    nonzeroSqResidues q = halfSqResidues q := by
  have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel (by linarith : 1 ≤ q)
  have hq_ev : (q - 1) % 2 = 0 := (Nat.mod_two_eq_zero_or_one (q - 1)).resolve_right fun h1 => by
    have hm := congrArg (· % 2) hq1; rw [Nat.add_mod, h1, hodd] at hm; norm_num at hm
  have h2half : 2 * ((q - 1) / 2) = q - 1 := by have := Nat.div_add_mod (q - 1) 2; linarith
  apply Finset.Subset.antisymm
  · intro r hr; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr; obtain ⟨hx1, hxhi⟩ := Finset.mem_Icc.mp hx
    rcases le_or_gt x ((q - 1) / 2) with hle | hgt
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_Icc.mpr ⟨hx1, hle⟩, rfl⟩
    · refine Finset.mem_image.mpr ⟨q - x, Finset.mem_Icc.mpr ⟨?_, ?_⟩, sq_mod_sub_eq (by linarith)⟩
      · have := Nat.sub_add_cancel (by linarith : x ≤ q); linarith
      · have := Nat.sub_add_cancel (by linarith : x ≤ q); linarith
  · exact Finset.image_subset_image fun x hx =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1, le_trans (Finset.mem_Icc.mp hx).2 (Nat.div_le_self (q - 1) 2)⟩
/-- **Exact quadratic-residue half-shell cardinality for odd primes `q`:** `(nonzeroSqResidues q).card = (q - 1) / 2`. -/
theorem card_nonzeroSqResidues_eq_half_of_prime {q : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q) :
    (nonzeroSqResidues q).card = (q - 1) / 2 ∧ 2 * (nonzeroSqResidues q).card = q - 1 := by
  have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by linarith)
  have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel hq.pos
  have hq_ev : (q - 1) % 2 = 0 := (Nat.mod_two_eq_zero_or_one (q - 1)).resolve_right fun h1 => by
    have hm := congrArg (· % 2) hq1; rw [Nat.add_mod, h1, hodd] at hm; norm_num at hm
  have h2half : 2 * ((q - 1) / 2) = q - 1 := by have := Nat.div_add_mod (q - 1) 2; linarith
  have hinj : Set.InjOn (fun x => (x * x) % q) (↑(Finset.Icc 1 ((q - 1) / 2))) := by
    intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨_, hx1_hi⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hx₁)
    obtain ⟨_, hx2_hi⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hx₂)
    have haux : ∀ a b : ℕ, b ≤ (q - 1) / 2 → a < b → (a * a) % q = (b * b) % q → False :=
      fun a b hb hab hmod => by
        have hdvd := dvd_sub_of_mod_eq_aux (Nat.mul_le_mul (le_of_lt hab) (le_of_lt hab)) hmod
        have hba := Nat.sub_add_cancel (le_of_lt hab)
        have hfac : b * b - a * a = (b - a) * (b + a) := Nat.sub_eq_of_eq_add
          (calc b * b = (b - a + a) * (b - a + a) := by rw [hba]
            _ = (b - a) * ((b - a + a) + a) + a * a := by ring
            _ = (b - a) * (b + a) + a * a := by rw [hba])
        rw [hfac] at hdvd
        rcases hq.dvd_mul.mp hdvd with hd1 | hd2
        · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hab) hd1; linarith
        · have := Nat.le_of_dvd (by linarith : 0 < b + a) hd2; linarith
    exact (lt_trichotomy x₁ x₂).elim (fun h => False.elim (haux x₁ x₂ hx2_hi h heq))
      fun h => h.elim id fun h => False.elim (haux x₂ x₁ hx1_hi h heq.symm)
  have hcard : (nonzeroSqResidues q).card = (q - 1) / 2 := by
    rw [nonzeroSqResidues_eq_halfSqResidues hq3 hodd]; unfold halfSqResidues
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, Nat.add_sub_cancel]
  exact ⟨hcard, by linarith⟩
/-- Constructive equivalence between `selfQRHitResidues q` and `IsSquare (-(a : ZMod q))` on `1 ≤ a < q`. -/
theorem selfQRHitResidues_mem_iff_isSquare {q a : ℕ} (hq : Nat.Prime q) (ha1 : 1 ≤ a) (haq : a < q) :
    a ∈ selfQRHitResidues q ↔ IsSquare (-(a : ZMod q)) := by
  have : NeZero q := ⟨hq.pos.ne'⟩
  constructor
  · intro ha; obtain ⟨x, _, hxm⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).2
    refine selfQR_edge_cut_isSquare (N := x) ⟨x * x / q + 1, ?_⟩
    have hdm := Nat.div_add_mod (x * x) q; have hqa := Nat.sub_add_cancel (le_of_lt haq)
    rw [hxm] at hdm; rw [sq, mul_add, mul_one]; linarith
  · rintro ⟨r, hr⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, Nat.le_pred_of_lt haq⟩, ?_⟩
    set x := r.val; have hx_lt : x < q := ZMod.val_lt r; have hx_cast : (x : ZMod q) = r := ZMod.natCast_zmod_val r
    have hzero : ((x * x + a : ℕ) : ZMod q) = 0 := by rw [Nat.cast_add, Nat.cast_mul, hx_cast, ← hr]; ring
    have hdvd : q ∣ x * x + a := (ZMod.natCast_eq_zero_iff (x * x + a) q).mp hzero
    have hx1 : 1 ≤ x := by
      by_contra hx0; rw [Nat.eq_zero_of_not_pos hx0, mul_zero, zero_add] at hdvd
      exact Nat.not_lt_of_ge (Nat.le_of_dvd ha1 hdvd) haq
    obtain ⟨k, hk⟩ := hdvd
    have hk1 : 1 ≤ k := by by_contra hk0; rw [Nat.eq_zero_of_not_pos hk0, mul_zero] at hk; linarith [Nat.zero_le (x * x)]
    have hxx : x * x = (q - a) + (k - 1) * q := by
      have hkq : (k - 1) * q + q = q * k :=
        calc (k - 1) * q + q = (k - 1 + 1) * q := by ring
          _ = q * k := by rw [Nat.sub_add_cancel hk1, mul_comm]
      have := Nat.sub_add_cancel (le_of_lt haq); linarith
    have hmod : (x * x) % q = q - a := by rw [hxx, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.sub_lt hq.pos ha1)]
    exact Finset.mem_image.mpr ⟨x, Finset.mem_Icc.mpr ⟨hx1, Nat.le_pred_of_lt hx_lt⟩, hmod⟩
/-- **Exact half-shell cardinality of `selfQRHitResidues q` for odd primes `q`:** -/
theorem card_selfQRHitResidues_eq_half {q : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q) :
    (selfQRHitResidues q).card = (q - 1) / 2 ∧ 2 * (selfQRHitResidues q).card = q - 1 := by
  have hmem_rng : ∀ r ∈ nonzeroSqResidues q, 1 ≤ r ∧ r ≤ q - 1 := fun r hr => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr; obtain ⟨hx1, hxhi⟩ := Finset.mem_Icc.mp hx
    have hxlt : x < q := lt_of_le_of_lt hxhi (Nat.sub_lt hq.pos (by norm_num))
    have hnd : ¬ (q ∣ x * x) := fun hd =>
      (hq.dvd_mul.mp hd).elim (fun h => Nat.not_lt_of_ge (Nat.le_of_dvd hx1 h) hxlt)
        (fun h => Nat.not_lt_of_ge (Nat.le_of_dvd hx1 h) hxlt)
    have hpos : 1 ≤ (x * x) % q := Nat.pos_of_ne_zero fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
    exact ⟨hpos, Nat.le_pred_of_lt (Nat.mod_lt _ hq.pos)⟩
  have heq_img : selfQRHitResidues q = (nonzeroSqResidues q).image (fun r => q - r) := by
    ext a; simp only [selfQRHitResidues, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]; constructor
    · rintro ⟨⟨ha1, hahi⟩, hqa⟩
      exact ⟨q - a, hqa, Nat.sub_sub_self (le_trans hahi (Nat.sub_le q 1))⟩
    · rintro ⟨r, hr, rfl⟩; obtain ⟨hr1, hrhi⟩ := hmem_rng r hr
      have hrlt : r < q := lt_of_le_of_lt hrhi (Nat.sub_lt hq.pos (by norm_num))
      have hsub1 : 1 ≤ q - r := by have := Nat.sub_add_cancel hrlt.le; linarith
      have hsubhi : q - r ≤ q - 1 := by have := Nat.sub_add_cancel hrlt.le; have := Nat.sub_add_cancel hq.pos; linarith
      exact ⟨⟨hsub1, hsubhi⟩, (Nat.sub_sub_self hrlt.le).symm ▸ hr⟩
  have hinj : Set.InjOn (fun r => q - r) (↑(nonzeroSqResidues q)) := fun r₁ hr₁ r₂ hr₂ h => by
    have h1 := le_trans (hmem_rng r₁ (Finset.mem_coe.mp hr₁)).2 (Nat.sub_le q 1)
    have h2 := le_trans (hmem_rng r₂ (Finset.mem_coe.mp hr₂)).2 (Nat.sub_le q 1)
    have := Nat.sub_add_cancel h1; have := Nat.sub_add_cancel h2; linarith
  rw [heq_img, Finset.card_image_of_injOn hinj]
  exact card_nonzeroSqResidues_eq_half_of_prime hq hq3
/-- **Quadratic-Residue Half-Shell Bound on Hit Residues:**
    For any odd prime `q` and any finite set `S` of offsets `a` with `q ∤ a` that each receive at least
    one square-anchored hit `q ∣ (N^2 + a)`, at most `(q - 1) / 2` distinct residues mod `q` can be hit. -/
theorem selfQR_hit_residues_card_le_half {q : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q)
    (S : Finset ℕ) (hnd : ∀ a ∈ S, ¬ (q ∣ a)) (hhit : ∀ a ∈ S, ∃ N : ℕ, q ∣ N ^ 2 + a) :
    S.image (· % q) ⊆ selfQRHitResidues q ∧
    (S.image (· % q)).card ≤ (q - 1) / 2 ∧
    2 * (S.image (· % q)).card ≤ q - 1 := by
  have hsub : S.image (· % q) ⊆ selfQRHitResidues q := by
    intro r hr; obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨N, hdvd⟩ := hhit a haS
    have hmod_pos : 1 ≤ a % q := Nat.pos_of_ne_zero fun h0 => hnd a haS (Nat.dvd_of_mod_eq_zero h0)
    have hdvd_mod : q ∣ N ^ 2 + a % q := by
      obtain ⟨k, hk⟩ := hdvd; refine ⟨k - a / q, ?_⟩
      have hdm := Nat.div_add_mod a q; rw [Nat.mul_sub_left_distrib]
      exact (Nat.sub_eq_of_eq_add (by linarith)).symm
    exact (selfQRHitResidues_mem_iff_isSquare hq hmod_pos (Nat.mod_lt a hq.pos)).mpr
      (selfQR_edge_cut_isSquare hdvd_mod)
  obtain ⟨hcard, h2card⟩ := card_selfQRHitResidues_eq_half hq hq3
  have hle : (S.image (· % q)).card ≤ (q - 1) / 2 := hcard ▸ Finset.card_le_card hsub
  exact ⟨hsub, hle, by linarith⟩

-- Section 2: `#172` Square-Anchored Displacement `D_□ = 1`, `v3.26-GUARD-02` & Forced `#163` `d = 3` Recovery
/-- Shifted square-residue phase bank `S_{QR+1}(A) = {(r + 1) % A | r ∈ sqResidues A}`. -/
def sqShiftedPhases (A : ℕ) : Finset ℕ := (sqResidues A).image (fun r => (r + 1) % A)
theorem sqResidues_nonempty {A : ℕ} (hA : 0 < A) : (sqResidues A).Nonempty :=
  ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hA, by rw [Nat.zero_mul, Nat.zero_mod]⟩⟩
theorem sqShiftedPhases_nonempty {A : ℕ} (hA : 0 < A) : (sqShiftedPhases A).Nonempty :=
  (sqResidues_nonempty hA).image _
/-- Every residue `r < A` hits exact unit displacement `sqDisp A ((r + 1) % A) r = 1`. -/
theorem sqDisp_shifted_eq_one {A r : ℕ} (hr : r < A) : sqDisp A ((r + 1) % A) r = 1 := by
  unfold sqDisp
  rcases lt_or_eq_of_le (show r + 1 ≤ A from hr) with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt,
      show r + 1 + A - 1 - r = A by rw [Nat.sub_sub]; exact Nat.sub_eq_of_eq_add (by ring), Nat.mod_self]
  · rw [heq, Nat.mod_self, Nat.zero_add,
      show A - 1 - r = 0 by rw [Nat.sub_sub, Nat.add_comm 1 r, heq, Nat.sub_self], Nat.zero_mod]
/-- **Universal `#172` Square-Anchored Displacement `D_□(A, S_{QR+1}) = 1` (`∀ A ≥ 1`):** -/
theorem squarePhaseDisplacement_sqShiftedPhases_eq_one {A : ℕ} (hA : 0 < A) :
    squarePhaseDisplacement A (sqShiftedPhases A) (sqShiftedPhases_nonempty hA) (sqResidues_nonempty hA) = 1 := by
  have hSA : ∀ δ ∈ sqShiftedPhases A, δ < A := fun δ hδ => by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hδ; exact Nat.mod_lt _ hA
  have hle1 : squarePhaseDisplacement A (sqShiftedPhases A) (sqShiftedPhases_nonempty hA) (sqResidues_nonempty hA) ≤ 1 :=
    (square_phase_displacement_placement hA (sqShiftedPhases A) (sqShiftedPhases_nonempty hA) hSA
      (sqResidues_nonempty hA) fun r hr => by
        have hrA : r < A := by obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hr; exact Nat.mod_lt _ hA
        exact ⟨(r + 1) % A, Finset.mem_image_of_mem _ hr, le_of_eq (sqDisp_shifted_eq_one hrA)⟩).1
  have h0 : 0 ∈ sqResidues A := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hA, by rw [Nat.zero_mul, Nat.zero_mod]⟩
  have hge1 : 1 ≤ squarePhaseDisplacement A (sqShiftedPhases A) (sqShiftedPhases_nonempty hA) (sqResidues_nonempty hA) :=
    le_trans (Finset.le_inf' (sqShiftedPhases_nonempty hA) (fun δ => sqDisp A δ 0) fun _ _ => Nat.le_add_right 1 _)
      (Finset.le_sup' (fun r => sqPhaseMinDisp A (sqShiftedPhases A) r (sqShiftedPhases_nonempty hA)) h0)
  exact le_antisymm hle1 hge1
/-- **`v3.26-GUARD-02` QR-admissible wave-index band & non-singleton `≥ 4`-wave invariant:** -/
def qrAdmissibleBand (A δ j₀ j₁ : ℕ) (mods : Finset ℕ) : Finset ℕ :=
  (Finset.Icc j₀ j₁).filter (fun j => ∀ m ∈ mods, (j * A + δ) % m ∈ sqResidues m)
def guard02NonSingletonBand (A δ j₀ j₁ : ℕ) (mods : Finset ℕ) : Prop :=
  4 ≤ (qrAdmissibleBand A δ j₀ j₁ mods).card
theorem guard02_band_width_ge_four {A δ j₀ j₁ : ℕ} {mods : Finset ℕ}
    (hguard : guard02NonSingletonBand A δ j₀ j₁ mods) : j₀ + 3 ≤ j₁ := by
  have hle : 4 ≤ j₁ + 1 - j₀ := by
    calc 4 ≤ (qrAdmissibleBand A δ j₀ j₁ mods).card := hguard
      _ ≤ (Finset.Icc j₀ j₁).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = j₁ + 1 - j₀ := Nat.card_Icc j₀ j₁
  by_contra hlt
  have hsub : j₁ + 1 - j₀ ≤ 3 := Nat.sub_le_of_le_add (by linarith)
  linarith
/-- Localized `W_b = 4` `self-QR` band `[j₀, j₀ + 3]` (`mods = ∅`) unconditionally satisfies `v3.26-GUARD-02`. -/
theorem localized_W4_selfQR_satisfies_guard02 (A δ j₀ : ℕ) :
    (qrAdmissibleBand A δ j₀ (j₀ + 3) ∅).card = 4 ∧ guard02NonSingletonBand A δ j₀ (j₀ + 3) ∅ := by
  have heq : qrAdmissibleBand A δ j₀ (j₀ + 3) ∅ = Finset.Icc j₀ (j₀ + 3) := by
    ext j; rw [qrAdmissibleBand, Finset.mem_filter]
    exact ⟨fun h => h.1, fun hj => ⟨hj, fun _ hm => False.elim (Finset.notMem_empty _ hm)⟩⟩
  have hcard : (qrAdmissibleBand A δ j₀ (j₀ + 3) ∅).card = 4 := by
    rw [heq, Nat.card_Icc]; exact Nat.sub_eq_of_eq_add (by ring)
  exact ⟨hcard, le_of_eq hcard.symm⟩
/-- Every square-anchored wave `j * A + δ = N^2` inside `[j₀, j₁]` belongs to `qrAdmissibleBand`. -/
theorem sq_wave_mem_qrAdmissibleBand {A δ j₀ j₁ j N : ℕ} {mods : Finset ℕ}
    (hj : j ∈ Finset.Icc j₀ j₁) (hsq : j * A + δ = N ^ 2) (hm_pos : ∀ m ∈ mods, 0 < m) :
    j ∈ qrAdmissibleBand A δ j₀ j₁ mods :=
  Finset.mem_filter.mpr ⟨hj, fun m hm => Finset.mem_image.mpr
    ⟨N % m, Finset.mem_range.mpr (Nat.mod_lt N (hm_pos m hm)), by rw [← Nat.mul_mod, ← sq, ← hsq]⟩⟩
/-- **Exact `#163` 3-prime lifted quotient-shear remainder identity (`d = 3`):** -/
theorem lifted_three_prime_remainder_eq {X p₁ p₂ p₃ : ℕ} (h1 : 0 < p₁) (h2 : 0 < p₂) (h3 : 0 < p₃) :
    X % (p₃ * (p₂ * p₁)) = X % p₁ + p₁ * ((X / p₁) % p₂) + (p₂ * p₁) * (((X / p₁) / p₂) % p₃) := by
  rw [lifted_remainder_eq X (p₂ * p₁) p₃ (Nat.mul_pos h2 h1) h3,
    lifted_remainder_eq X p₁ p₂ h1 h2, lifted_quotient_eq X p₁ p₂ h1 h2]
/-- **Exact `#163` `d = 3` 3-set inclusion–exclusion conservation identity (pure `ℕ`):** -/
theorem forced_163_d3_inclusion_exclusion_nat (H₁ H₂ H₃ : Finset ℕ) :
    (H₁ ∪ H₂ ∪ H₃).card + (H₁ ∩ H₂).card + (H₁ ∩ H₃).card + (H₂ ∩ H₃).card =
      H₁.card + H₂.card + H₃.card + (H₁ ∩ H₂ ∩ H₃).card := by
  have h12 := Finset.card_inter_add_card_union H₁ H₂
  have h123 := Finset.card_inter_add_card_union (H₁ ∪ H₂) H₃
  have hdist : (H₁ ∪ H₂) ∩ H₃ = (H₁ ∩ H₃) ∪ (H₂ ∩ H₃) := Finset.union_inter_distrib_right H₁ H₂ H₃
  have hint := Finset.card_inter_add_card_union (H₁ ∩ H₃) (H₂ ∩ H₃)
  have h3 : (H₁ ∩ H₃) ∩ (H₂ ∩ H₃) = H₁ ∩ H₂ ∩ H₃ := by
    ext x; simp only [Finset.mem_inter]
    exact ⟨fun ⟨⟨a, _⟩, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, b, c⟩⟩
  rw [h3] at hint; rw [hdist] at h123; linarith
/-- **Forced `#163` `d = 3` Conflict-Mask Recovery Identity & Residual Live-Slot Survival:**
    Measures exact slot recovery over uncoupled `d = 0` caps and certifies live-slot survival
    whenever `(R ∩ (U \ (H₁ ∪ H₂ ∪ H₃))).card < (U \ (H₁ ∪ H₂ ∪ H₃)).card`. -/
theorem forced_163_d3_residual_recovery_and_survival (U H₁ H₂ H₃ R : Finset ℕ)
    (h1 : H₁ ⊆ U) (h2 : H₂ ⊆ U) (h3 : H₃ ⊆ U) (hR : R ⊆ U) :
    let H := H₁ ∪ H₂ ∪ H₃
    let U_rem := U \ H
    (U_rem.card : ℤ) - ((R ∩ U_rem).card : ℤ) =
      ((U.card : ℤ) - ((H₁.card + H₂.card + H₃.card + R.card : ℕ) : ℤ)) +
        (((H₁ ∩ H₂).card + (H₁ ∩ H₃).card + (H₂ ∩ H₃).card : ℕ) : ℤ) -
        ((H₁ ∩ H₂ ∩ H₃).card : ℤ) + ((R ∩ H).card : ℤ) ∧
    ((R ∩ U_rem).card < U_rem.card → ∃ a ∈ U, a ∉ H₁ ∧ a ∉ H₂ ∧ a ∉ H₃ ∧ a ∉ R) := by
  dsimp only; set H := H₁ ∪ H₂ ∪ H₃; set U_rem := U \ H
  have hHU : H ⊆ U := Finset.union_subset (Finset.union_subset h1 h2) h3
  have hU_split : U_rem.card + H.card = U.card := Finset.card_sdiff_add_card_eq_card hHU
  have hR_eq : R ∩ U_rem = R \ H := by
    ext a; simp only [U_rem, Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun ⟨haR, _, haH⟩ => ⟨haR, haH⟩, fun ⟨haR, haH⟩ => ⟨haR, hR haR, haH⟩⟩
  have hR_split : (R ∩ U_rem).card + (R ∩ H).card = R.card := by
    rw [hR_eq]; exact Finset.card_sdiff_add_card_inter R H
  have hie := forced_163_d3_inclusion_exclusion_nat H₁ H₂ H₃
  have hU_z : (U_rem.card : ℤ) + (H.card : ℤ) = (U.card : ℤ) := by exact_mod_cast hU_split
  have hR_z : ((R ∩ U_rem).card : ℤ) + ((R ∩ H).card : ℤ) = (R.card : ℤ) := by exact_mod_cast hR_split
  have hie_z : (H.card : ℤ) + ((H₁ ∩ H₂).card : ℤ) + ((H₁ ∩ H₃).card : ℤ) + ((H₂ ∩ H₃).card : ℤ) =
      (H₁.card : ℤ) + (H₂.card : ℤ) + (H₃.card : ℤ) + ((H₁ ∩ H₂ ∩ H₃).card : ℤ) := by exact_mod_cast hie
  refine ⟨by simp only [Nat.cast_add]; linarith, fun hlt => ?_⟩
  have hdiff : (U_rem \ (R ∩ U_rem)).card + (R ∩ U_rem).card = U_rem.card :=
    Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by linarith : 0 < (U_rem \ (R ∩ U_rem)).card)
  obtain ⟨haUrem, haNot⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨haU, haNotH⟩ := Finset.mem_sdiff.mp haUrem
  have haNot1 : a ∉ H₁ := fun h => haNotH (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have haNot2 : a ∉ H₂ := fun h => haNotH (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have haNot3 : a ∉ H₃ := fun h => haNotH (Finset.mem_union_right _ h)
  have haNotR : a ∉ R := fun h => haNot (Finset.mem_inter.mpr ⟨h, haUrem⟩)
  exact ⟨a, haU, haNot1, haNot2, haNot3, haNotR⟩
/-- **Band-width `q ≥ W_b` distinct-phase soundness:** if `q` is prime, `q ∤ A`, and `j₁ - j₀ < q`,
    then all wave indices `j ∈ Icc j₀ j₁` have pairwise distinct phases `(j * A + δ) % q`. -/
theorem distinct_wave_phases_of_width_le_prime {A δ j₀ j₁ q : ℕ}
    (hq : Nat.Prime q) (hnd : ¬ (q ∣ A)) (hw : j₁ - j₀ < q) :
    Set.InjOn (fun j => (j * A + δ) % q) (↑(Finset.Icc j₀ j₁)) := by
  intro a ha b hb heq
  obtain ⟨ha0, ha1⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp ha)
  obtain ⟨hb0, hb1⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hb)
  have haux : ∀ u v : ℕ, j₀ ≤ u → v ≤ j₁ → u < v → (u * A + δ) % q = (v * A + δ) % q → False :=
    fun u v hu0 hv1 huv hmod => by
      have hdvd := dvd_sub_of_mod_eq_aux (Nat.add_le_add_right (Nat.mul_le_mul_right A (le_of_lt huv)) δ) hmod
      have hsub : (v * A + δ) - (u * A + δ) = (v - u) * A := by
        have := Nat.sub_add_cancel (le_of_lt huv)
        exact Nat.sub_eq_of_eq_add (calc v * A + δ = ((v - u) + u) * A + δ := by rw [this]
          _ = (v - u) * A + (u * A + δ) := by ring)
      rw [hsub] at hdvd
      rcases hq.dvd_mul.mp hdvd with hdv | hdA
      · have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt huv) hdv
        have := Nat.sub_add_cancel (le_of_lt huv)
        have := Nat.sub_add_cancel (le_trans hu0 (le_trans (le_of_lt huv) hv1)); linarith
      · exact hnd hdA
  exact (lt_trichotomy a b).elim (fun h => False.elim (haux a b ha0 hb1 h heq))
    fun h => h.elim id fun h => False.elim (haux b a hb0 ha1 h heq.symm)

-- Section 3: Direct `#172.live_frame_to_legendre` Contiguous Relay Receiver & Compact Certificate
/-- **Single-Width All-QR-Phase `#172` Live-Wave Receiver:**
    If width `A` stays live across all `δ ∈ sqShiftedPhases A` for `j < L`, with `A ≤ 2 * N_lo` and
    `N_hi^2 + 1 < L * A`, then every `N ∈ Icc N_lo N_hi` has a prime in `(N^2, (N + 1)^2)`. -/
theorem single_width_sqShifted_live_to_legendre {A L N_lo N_hi : ℕ} (hA : 0 < A)
    (hlo : A ≤ 2 * N_lo) (hhi : N_hi ^ 2 + 1 < L * A)
    (hlive : ∀ δ ∈ sqShiftedPhases A, ∀ j : ℕ, j < L → ¬ waveIsDead A δ j) :
    ∀ N ∈ Finset.Icc N_lo N_hi, ∃ p : ℕ, Nat.Prime p ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  intro N hN; obtain ⟨hNlo, hNhi⟩ := Finset.mem_Icc.mp hN
  set δ := (N ^ 2 + 1) % A; set j := (N ^ 2 + 1) / A
  have hδ_mem : δ ∈ sqShiftedPhases A := Finset.mem_image.mpr
    ⟨(N * N) % A, Finset.mem_image.mpr ⟨N % A, Finset.mem_range.mpr (Nat.mod_lt N hA), by rw [← Nat.mul_mod]⟩,
      by rw [Nat.add_mod ((N * N) % A), Nat.mod_mod, ← Nat.add_mod, ← sq]⟩
  have hj_lt : j < L := (Nat.div_lt_iff_lt_mul hA).mpr
    (by have := Nat.pow_le_pow_left hNhi 2; linarith)
  have hjA : j * A + δ = N ^ 2 + 1 := by rw [mul_comm]; exact Nat.div_add_mod (N ^ 2 + 1) A
  have hlo_f : N * N < j * A + δ := by rw [hjA, sq]; linarith
  have hhi_f : (j + 1) * A + δ ≤ (N + 1) * (N + 1) := by
    linarith [hjA, show (j + 1) * A + δ = (j * A + δ) + A by ring,
      show (N + 1) * (N + 1) = N ^ 2 + 2 * N + 1 by ring]
  obtain ⟨p, hpP, hpl, hph⟩ := live_frame_to_legendre hlo_f hhi_f (hlive δ hδ_mem j hj_lt)
  exact ⟨p, hpP, by rw [sq]; exact hpl, by rw [sq]; exact hph⟩
/-- One certified stage of a contiguous `#172` live-wave Legendre relay. -/
structure LiveWaveRelayStage where
  A : ℕ
  L : ℕ
  nLo : ℕ
  nHi : ℕ
def RelayStageValid (st : LiveWaveRelayStage) : Prop :=
  0 < st.A ∧ st.A ≤ 2 * st.nLo ∧ st.nHi ^ 2 + 1 < st.L * st.A ∧
    ∀ δ ∈ sqShiftedPhases st.A, ∀ j : ℕ, j < st.L → ¬ waveIsDead st.A δ j
def RelayChainContiguous : List LiveWaveRelayStage → ℕ → ℕ → Prop
  | [], nLo, nHi => nHi < nLo
  | [st], nLo, nHi => st.nLo ≤ nLo ∧ nHi ≤ st.nHi
  | st :: st' :: rest, nLo, nHi =>
      st.nLo ≤ nLo ∧ st'.nLo ≤ st.nHi + 1 ∧ RelayChainContiguous (st' :: rest) (st.nHi + 1) nHi
theorem relayChainContiguous_covers :
    ∀ (stages : List LiveWaveRelayStage) (nLo nHi : ℕ),
      RelayChainContiguous stages nLo nHi →
      ∀ N ∈ Finset.Icc nLo nHi, ∃ st ∈ stages, st.nLo ≤ N ∧ N ≤ st.nHi
  | [], nLo, nHi, hcont, N, hN => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hN; unfold RelayChainContiguous at hcont; linarith
  | [st], nLo, nHi, hcont, N, hN => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hN; unfold RelayChainContiguous at hcont
      exact ⟨st, List.mem_cons_self, by linarith, by linarith⟩
  | st :: st' :: rest, nLo, nHi, hcont, N, hN => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hN; obtain ⟨hlo, _, hrest⟩ := hcont
      rcases le_or_gt N st.nHi with hle | hgt
      · exact ⟨st, List.mem_cons_self, by linarith, hle⟩
      · obtain ⟨s, hs, hs1, hs2⟩ :=
          relayChainContiguous_covers (st' :: rest) (st.nHi + 1) nHi hrest N (Finset.mem_Icc.mpr ⟨hgt, h2⟩)
        exact ⟨s, List.mem_cons_of_mem st hs, hs1, hs2⟩
/-- **General Contiguous `#172` Live-Wave Relay Receiver:**
    Any finite contiguous list of valid `self-QR` live-wave stages delivers Legendre primes across `[N_lo, N_hi]`. -/
theorem contiguous_relay_chain_to_legendre {stages : List LiveWaveRelayStage} {N_lo N_hi : ℕ}
    (hvalid : ∀ st ∈ stages, RelayStageValid st) (hcont : RelayChainContiguous stages N_lo N_hi) :
    ∀ N ∈ Finset.Icc N_lo N_hi, ∃ p : ℕ, Nat.Prime p ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := fun N hN => by
  obtain ⟨st, hst, hlo, hhi⟩ := relayChainContiguous_covers stages N_lo N_hi hcont N hN
  obtain ⟨hA, h2lo, hhiL, hlive⟩ := hvalid st hst
  exact single_width_sqShifted_live_to_legendre hA h2lo hhiL hlive N (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
/-- `v3.26` 5-stage all-phase relay geometry (`A ∈ {30, 60, 120, 210, 420}`, covering `N ∈ [15, 434]`). -/
def v326FiveStageRelay : List LiveWaveRelayStage :=
  [⟨30, 33, 15, 31⟩, ⟨60, 97, 30, 76⟩, ⟨120, 177, 60, 145⟩, ⟨210, 225, 105, 217⟩, ⟨420, 449, 210, 434⟩]
theorem v326_five_stage_relay_geometry_contiguous :
    RelayChainContiguous v326FiveStageRelay 15 434 ∧
    (∀ st ∈ v326FiveStageRelay, 0 < st.A ∧ st.A ≤ 2 * st.nLo ∧ st.nHi ^ 2 + 1 < st.L * st.A ∧ st.A < st.L) ∧
    ((∀ st ∈ v326FiveStageRelay, ∀ δ ∈ sqShiftedPhases st.A, ∀ j : ℕ, j < st.L → ¬ waveIsDead st.A δ j) →
      ∀ N ∈ Finset.Icc 15 434, ∃ p : ℕ, Nat.Prime p ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2) := by
  have hcont : RelayChainContiguous v326FiveStageRelay 15 434 := by
    dsimp only [v326FiveStageRelay, RelayChainContiguous]; norm_num
  have hgeom : ∀ st ∈ v326FiveStageRelay,
      0 < st.A ∧ st.A ≤ 2 * st.nLo ∧ st.nHi ^ 2 + 1 < st.L * st.A ∧ st.A < st.L := by
    intro st hst; unfold v326FiveStageRelay at hst
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine ⟨hcont, hgeom, fun hlive => contiguous_relay_chain_to_legendre (fun st hst => ?_) hcont⟩
  obtain ⟨h1, h2, h3, _⟩ := hgeom st hst
  exact ⟨h1, h2, h3, hlive st hst⟩
/-- Compact 2-stage unconditional relay (`A = 6, L = 5` and `A = 12, L = 8`, covering `N ∈ [3, 9]`). -/
def compactTwoStageRelay : List LiveWaveRelayStage := [⟨6, 5, 3, 5⟩, ⟨12, 8, 6, 9⟩]
private theorem not_waveIsDead_of_prime {A δ j p : ℕ}
    (hp : Nat.Prime p) (hlo : j * A + δ ≤ p) (hhi : p < (j + 1) * A + δ) : ¬ waveIsDead A δ j :=
  fun hdead => hdead p (Finset.mem_Ico.mpr ⟨hlo, hhi⟩) hp
private theorem sqShiftedPhases_6_le_five {δ : ℕ} (hδ : δ ∈ sqShiftedPhases 6) : δ ≤ 5 := by
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hδ
  exact Nat.le_pred_of_lt (Nat.mod_lt _ (by norm_num : 0 < 6))
private theorem sq_mod12_cases : ∀ n : ℕ, n < 12 → ((n * n) % 12 + 1) % 12 ≤ 5 ∨ ((n * n) % 12 + 1) % 12 = 10
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => by norm_num
  | _ + 12, h => False.elim (by linarith)
private theorem sqShiftedPhases_12_cases {δ : ℕ} (hδ : δ ∈ sqShiftedPhases 12) : δ ≤ 5 ∨ δ = 10 := by
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hδ; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hr
  exact sq_mod12_cases n (Finset.mem_range.mp hn)
private theorem stage6_live {δ : ℕ} (hδ5 : δ ≤ 5) : ∀ j : ℕ, j < 5 → ¬ waveIsDead 6 δ j
  | 0, _ => not_waveIsDead_of_prime (by norm_num : Nat.Prime 5) (by linarith) (by linarith)
  | 1, _ => not_waveIsDead_of_prime (by norm_num : Nat.Prime 11) (by linarith) (by linarith)
  | 2, _ => not_waveIsDead_of_prime (by norm_num : Nat.Prime 17) (by linarith) (by linarith)
  | 3, _ => not_waveIsDead_of_prime (by norm_num : Nat.Prime 23) (by linarith) (by linarith)
  | 4, _ => not_waveIsDead_of_prime (by norm_num : Nat.Prime 29) (by linarith) (by linarith)
  | _ + 5, h => False.elim (by linarith)
private theorem stage12_live {δ : ℕ} (hδc : δ ≤ 5 ∨ δ = 10) : ∀ j : ℕ, j < 8 → ¬ waveIsDead 12 δ j := by
  have hδ10 : δ ≤ 10 := hδc.elim (fun h => by linarith) (fun e => by linarith)
  intro j hj
  match j, hj with
  | 0, _ => exact not_waveIsDead_of_prime (by norm_num : Nat.Prime 11) (by linarith) (by linarith)
  | 1, _ => exact not_waveIsDead_of_prime (by norm_num : Nat.Prime 23) (by linarith) (by linarith)
  | 2, _ =>
      exact hδc.elim
        (fun h5 => not_waveIsDead_of_prime (by norm_num : Nat.Prime 31) (by linarith) (by linarith))
        (fun h10 => not_waveIsDead_of_prime (by norm_num : Nat.Prime 37) (by linarith) (by linarith))
  | 3, _ => exact not_waveIsDead_of_prime (by norm_num : Nat.Prime 47) (by linarith) (by linarith)
  | 4, _ => exact not_waveIsDead_of_prime (by norm_num : Nat.Prime 59) (by linarith) (by linarith)
  | 5, _ => exact not_waveIsDead_of_prime (by norm_num : Nat.Prime 71) (by linarith) (by linarith)
  | 6, _ => exact not_waveIsDead_of_prime (by norm_num : Nat.Prime 83) (by linarith) (by linarith)
  | 7, _ =>
      exact hδc.elim
        (fun h5 => not_waveIsDead_of_prime (by norm_num : Nat.Prime 89) (by linarith) (by linarith))
        (fun h10 => not_waveIsDead_of_prime (by norm_num : Nat.Prime 97) (by linarith) (by linarith))
  | _ + 8, h => exact False.elim (by linarith)
/-- **Compact Unconditional Certified `#172` Contiguous Relay (`N ∈ [3, 9]`):**
    Instantiates `contiguous_relay_chain_to_legendre` directly via `#172.live_frame_to_legendre`. -/
theorem compact_two_stage_relay_legendre_3_to_9 :
    ∀ N ∈ Finset.Icc 3 9, ∃ p : ℕ, Nat.Prime p ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  refine contiguous_relay_chain_to_legendre (stages := compactTwoStageRelay) ?_
    (by dsimp only [compactTwoStageRelay, RelayChainContiguous]; norm_num)
  intro st hst; unfold compactTwoStageRelay at hst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl
  · exact ⟨by norm_num, by norm_num, by norm_num, fun _ hδ => stage6_live (sqShiftedPhases_6_le_five hδ)⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, fun _ hδ => stage12_live (sqShiftedPhases_12_cases hδ)⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLiveWaveSelfQRAndContiguousRelayBridge
