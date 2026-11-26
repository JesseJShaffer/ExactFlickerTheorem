import RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
import RiemannHypothesis.Research.NativeOmegaV4WeilAndAnchorBridge
import RiemannHypothesis.Research.BetaOctupoleContinuationArchiveImport
import RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.EFTWeilLcmAnchorAndMultipoleBridge

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.NativeOmegaV4WeilAndAnchorBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding
open ExactFlickerTheorem.RiemannHypothesis.Research.BetaOctupoleContinuationArchiveImport
open ExactFlickerTheorem.RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CompressedAnchorsAndReciprocityArchiveImport

/-!
# `GRH19a` (Option D): EFT-Native Guinand–Weil, `lcmAnchor` Abel Transform & Multipole Continuation Bridge

Unifies `GRH5`, `GRH6`, `GRH8`, `GRH13`, and `GRH14` under strict `LAW-5` hygiene (`< 900` lines,
zero forbidden tokens or kernel overrides):
1. **All-Order Multipole Parity & Sharp Euler-Lift Barrier (`RH-GUARD-16a`):**
   Proves universal mirror parity vanishing for arbitrary odd/even weights, the exact leading-moment
   Euler lift `M_k(p*A) = (p - w(p)*p^k) * M_k(A)` (for `p ∤ A`) and `p * M_k(A)` (for `p ∣ A`),
   and proves that for every `k ≥ 2`, NO prime-factor promotion of `A` can annihilate a nonzero
   leading moment `M_k` — locking sharp single-anchor ceilings `M_3(20*d) ≠ 0` (`chi4Z`) and
   `M_2(12*d) ≠ 0` (`chi12Z`) for every `d ≥ 1`.
2. **Even Primitive `χ_{+12}` Quadrupole Continuation on `Re(s) > -1`:**
   Proves `M_0(A) = M_1(A) = 0`, symmetric 2-step MVT decay `O(j^{-(σ+2)})`, and unconditional
   summability of `signedLighthouseWaveBlock A (j + 1) chi12Z s` on `-1 < s.re` for every `12 ∣ A`
   (including `6! = 720`, `7!/3! = 840`, Squarorial `900`, and `lcmAnchor B` for `B ≥ 4`).
3. **`GRH14` `lcmAnchor` Abel–Weil Identity & `GRH8` 3-Way Depth Split on `GRH5`:**
   Rewrites any finite-prefix prime-power Weil sum identically in terms of `log (lcmAnchor n)` and
   its 3-way multiplicative folding (`primorialAnchor`, `lcmAnchor ∘ sqrt`, `oddGeThreePowAnchor`),
   and decomposes the full infinite `GRH5` `primePowerWeilSum` into its exact summable depth-1,
   even-depth, and odd-depth-`≥ 3` channels, reindexing the even-depth wave identically onto the
   `1 / m`-damped squared-character double-frequency sum.
-/

-- ============================================================================
-- Section 1: All-Order Multipole Parity, Leading-Moment Euler Lift & Barrier
-- ============================================================================

/-- Centered `k`-th coprime-slot moment `M_k(A, w) = ∑_{u ∈ U(A)} w(u) * (2u - A)^k`. -/
def centeredSlotMoment (A : ℕ) (w : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ u ∈ lighthouseCoprimeSlots A, w u * (2 * (u : ℤ) - (A : ℤ)) ^ k

/-- Even primitive Mod-12 Dirichlet character `χ_{+12}(n) ∈ {-1, 0, 1}`. -/
def chi12Z (n : ℕ) : ℤ :=
  if n % 12 = 1 ∨ n % 12 = 11 then 1
  else if n % 12 = 5 ∨ n % 12 = 7 then -1
  else 0

private theorem mem_coprime_mirror {A u : ℕ} (hu : u ∈ lighthouseCoprimeSlots A) :
    A - u ∈ lighthouseCoprimeSlots A := by
  obtain ⟨hioo, hcop⟩ := Finset.mem_filter.mp hu
  obtain ⟨hu0, huA⟩ := Finset.mem_Ioo.mp hioo
  refine Finset.mem_filter.mpr
    ⟨Finset.mem_Ioo.mpr ⟨Nat.sub_pos_of_lt huA, Nat.sub_lt (by lia) hu0⟩, ?_⟩
  rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
  have hsum : (A - u) + u = A := Nat.sub_add_cancel huA.le
  have hgcd : Nat.gcd (A - u) A = Nat.gcd u A := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (A - u) A)
      have hd1 : Nat.gcd (A - u) A ∣ A - u := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd (A - u) A ∣ (A - u) + u := by rw [hsum]; exact Nat.gcd_dvd_right _ _
      exact (Nat.dvd_add_right hd1).mp hd2
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right u A)
      have hd1 : Nat.gcd u A ∣ u := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd u A ∣ (A - u) + u := by rw [hsum]; exact Nat.gcd_dvd_right _ _
      exact (Nat.dvd_add_left hd1).mp hd2
  rw [hgcd, hcop]

private theorem sum_coprime_mirror_int {A : ℕ} (f : ℕ → ℤ) :
    (∑ u ∈ lighthouseCoprimeSlots A, f (A - u)) = ∑ u ∈ lighthouseCoprimeSlots A, f u := by
  refine Finset.sum_bij (fun u _ => A - u) ?_ ?_ ?_ ?_
  · intro u hu; exact mem_coprime_mirror hu
  · intro u₁ hu₁ u₂ hu₂ heq
    have h1 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu₁).1).2
    have h2 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu₂).1).2
    lia
  · intro v hv
    exact ⟨A - v, mem_coprime_mirror hv,
      Nat.sub_sub_self (Finset.mem_Ioo.mp (Finset.mem_filter.mp hv).1).2.le⟩
  · intro _ _; rfl

/-- **`GRH19a.1` (Universal All-Order Mirror Parity Vanishing):**
    1. Any mirror-antisymmetric weight (`w (A - u) = -w u`) has `M_{2m}(A, w) = 0` for all `m`.
    2. Any mirror-symmetric weight (`w (A - u) = w u`) has `M_{2m+1}(A, w) = 0` for all `m`. -/
theorem grh19a_even_odd_multipole_parity_vanishing (A : ℕ) (w : ℕ → ℤ) :
    ((∀ u ∈ lighthouseCoprimeSlots A, w (A - u) = -w u) →
      ∀ m : ℕ, centeredSlotMoment A w (2 * m) = 0) ∧
    ((∀ u ∈ lighthouseCoprimeSlots A, w (A - u) = w u) →
      ∀ m : ℕ, centeredSlotMoment A w (2 * m + 1) = 0) := by
  constructor
  · intro hodd m
    unfold centeredSlotMoment
    have hneg : (∑ u ∈ lighthouseCoprimeSlots A, w u * (2 * (u : ℤ) - (A : ℤ)) ^ (2 * m)) =
        -(∑ u ∈ lighthouseCoprimeSlots A, w u * (2 * (u : ℤ) - (A : ℤ)) ^ (2 * m)) := by
      calc (∑ u ∈ lighthouseCoprimeSlots A, w u * (2 * (u : ℤ) - (A : ℤ)) ^ (2 * m))
          = ∑ u ∈ lighthouseCoprimeSlots A,
              w (A - u) * (2 * ((A - u : ℕ) : ℤ) - (A : ℤ)) ^ (2 * m) :=
            (sum_coprime_mirror_int _).symm
        _ = ∑ u ∈ lighthouseCoprimeSlots A, -(w u * (2 * (u : ℤ) - (A : ℤ)) ^ (2 * m)) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have hle : u ≤ A := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1).2.le
            rw [hodd u hu, Nat.cast_sub hle,
              show 2 * ((A : ℤ) - (u : ℤ)) - (A : ℤ) = -(2 * (u : ℤ) - (A : ℤ)) by ring,
              pow_mul, neg_sq, ← pow_mul]; ring
        _ = -(∑ u ∈ lighthouseCoprimeSlots A, w u * (2 * (u : ℤ) - (A : ℤ)) ^ (2 * m)) := by
            rw [Finset.sum_neg_distrib]
    linarith
  · intro heven m
    unfold centeredSlotMoment
    have hneg : (∑ u ∈ lighthouseCoprimeSlots A, w u * (2 * (u : ℤ) - (A : ℤ)) ^ (2 * m + 1)) =
        -(∑ u ∈ lighthouseCoprimeSlots A, w u * (2 * (u : ℤ) - (A : ℤ)) ^ (2 * m + 1)) := by
      calc (∑ u ∈ lighthouseCoprimeSlots A, w u * (2 * (u : ℤ) - (A : ℤ)) ^ (2 * m + 1))
          = ∑ u ∈ lighthouseCoprimeSlots A,
              w (A - u) * (2 * ((A - u : ℕ) : ℤ) - (A : ℤ)) ^ (2 * m + 1) :=
            (sum_coprime_mirror_int _).symm
        _ = ∑ u ∈ lighthouseCoprimeSlots A, -(w u * (2 * (u : ℤ) - (A : ℤ)) ^ (2 * m + 1)) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have hle : u ≤ A := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1).2.le
            rw [heven u hu, Nat.cast_sub hle,
              show 2 * ((A : ℤ) - (u : ℤ)) - (A : ℤ) = -(2 * (u : ℤ) - (A : ℤ)) by ring,
              pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
        _ = -(∑ u ∈ lighthouseCoprimeSlots A, w u * (2 * (u : ℤ) - (A : ℤ)) ^ (2 * m + 1)) := by
            rw [Finset.sum_neg_distrib]
    linarith

private theorem sum_coprime_lift_centered {B p k : ℕ} {w : ℕ → ℤ}
    (hB2 : 2 ≤ B) (hper : ∀ q r : ℕ, w (q * B + r) = w r)
    (hlow : ∀ j : ℕ, j < k → centeredSlotMoment B w j = 0) :
    (∑ u ∈ (Finset.Ioo 0 (p * B)).filter (fun u => Nat.Coprime u B),
      w u * (2 * (u : ℤ) - ((p * B : ℕ) : ℤ)) ^ k) =
      (p : ℤ) * centeredSlotMoment B w k := by
  have hbij : (∑ u ∈ (Finset.Ioo 0 (p * B)).filter (fun u => Nat.Coprime u B),
        w u * (2 * (u : ℤ) - ((p * B : ℕ) : ℤ)) ^ k) =
      ∑ qr ∈ Finset.range p ×ˢ lighthouseCoprimeSlots B,
        w (qr.1 * B + qr.2) * (2 * ((qr.1 * B + qr.2 : ℕ) : ℤ) - ((p * B : ℕ) : ℤ)) ^ k := by
    symm; refine Finset.sum_bij (fun qr _ => qr.1 * B + qr.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro qr hqr
      obtain ⟨hq, hr⟩ := Finset.mem_product.mp hqr
      obtain ⟨hrIoo, hrcop⟩ := Finset.mem_filter.mp hr
      obtain ⟨hr0, hrB⟩ := Finset.mem_Ioo.mp hrIoo
      have : (qr.1 + 1) * B ≤ p * B := Nat.mul_le_mul_right B (Finset.mem_range.mp hq)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by lia, by linarith⟩,
        by simpa [Nat.coprime_mul_left_add_right] using hrcop⟩
    · intro qr₁ hqr₁ qr₂ hqr₂ heq
      have hr₁ := Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_product.mp hqr₁).2).1
      have hr₂ := Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_product.mp hqr₂).2).1
      have hmod : qr₁.2 = qr₂.2 := by
        have h1 : (qr₁.1 * B + qr₁.2) % B = qr₁.2 := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₁.2]
        have h2 : (qr₂.1 * B + qr₂.2) % B = qr₂.2 := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₂.2]
        rw [← h1, ← h2, heq]
      exact Prod.ext (mul_right_cancel₀ (by lia : B ≠ 0) (by lia)) hmod
    · intro u hu
      obtain ⟨huIoo, hucop⟩ := Finset.mem_filter.mp hu
      obtain ⟨hu0, huPB⟩ := Finset.mem_Ioo.mp huIoo
      have hr_pos : 0 < u % B := by
        by_contra h0
        have h1 : B ∣ 1 := by have : B ∣ Nat.gcd u B := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by lia)) (dvd_refl B); rwa [hucop.gcd_eq_one] at this
        have : B ≤ 1 := Nat.le_of_dvd (by norm_num) h1; lia
      have hr_cop : Nat.Coprime (u % B) B := by
        have : Nat.Coprime ((u / B) * B + u % B) B := by rwa [mul_comm, Nat.div_add_mod u B]
        simpa [Nat.coprime_mul_left_add_right] using this
      exact ⟨(u / B, u % B), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [mul_comm])),
        Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hr_pos, Nat.mod_lt u (by lia)⟩, hr_cop⟩⟩,
        by change (u / B) * B + u % B = u; rw [mul_comm]; exact Nat.div_add_mod u B⟩
  rw [hbij, Finset.sum_product]
  have hinner : ∀ q ∈ Finset.range p,
      (∑ r ∈ lighthouseCoprimeSlots B,
        w (q * B + r) * (2 * ((q * B + r : ℕ) : ℤ) - ((p * B : ℕ) : ℤ)) ^ k) =
      centeredSlotMoment B w k := by
    intro q _; set c : ℤ := (2 * (q : ℤ) + 1 - (p : ℤ)) * (B : ℤ)
    have hexp : ∀ r ∈ lighthouseCoprimeSlots B,
        w (q * B + r) * (2 * ((q * B + r : ℕ) : ℤ) - ((p * B : ℕ) : ℤ)) ^ k =
          ∑ j ∈ Finset.range (k + 1),
            ((k.choose j : ℤ) * c ^ (k - j)) * (w r * (2 * (r : ℤ) - (B : ℤ)) ^ j) := fun r _ => by
      rw [hper q r, show 2 * ((q * B + r : ℕ) : ℤ) - ((p * B : ℕ) : ℤ) =
          (2 * (r : ℤ) - (B : ℤ)) + c by dsimp only [c]; push_cast; ring,
        add_pow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm, Finset.sum_range_succ]
    have hlow_sum : (∑ j ∈ Finset.range k, ∑ r ∈ lighthouseCoprimeSlots B,
        ((k.choose j : ℤ) * c ^ (k - j)) * (w r * (2 * (r : ℤ) - (B : ℤ)) ^ j)) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [← Finset.mul_sum]; change ((k.choose j : ℤ) * c ^ (k - j)) * centeredSlotMoment B w j = 0
        rw [hlow j (Finset.mem_range.mp hj), mul_zero]
    rw [hlow_sum, zero_add, ← Finset.mul_sum, Nat.choose_self, Nat.sub_self, pow_zero]
    simp [centeredSlotMoment]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem centered_euler_lift_step {B p k : ℕ} {w : ℕ → ℤ}
    (hB2 : 2 ≤ B) (hp : p.Prime)
    (hper : ∀ q r : ℕ, w (q * B + r) = w r)
    (hmul : ∀ a b : ℕ, w (a * b) = w a * w b)
    (hlow : ∀ j : ℕ, j < k → centeredSlotMoment B w j = 0) :
    (¬ p ∣ B → centeredSlotMoment (p * B) w k =
      ((p : ℤ) - w p * (p : ℤ) ^ k) * centeredSlotMoment B w k) ∧
    (p ∣ B → centeredSlotMoment (p * B) w k = (p : ℤ) * centeredSlotMoment B w k) := by
  constructor
  · intro hpB
    have hcop_pB : Nat.Coprime p B := hp.coprime_iff_not_dvd.mpr hpB
    set S_all := (Finset.Ioo 0 (p * B)).filter fun u => Nat.Coprime u B
    set S_div := S_all.filter fun u => p ∣ u
    have hpart : S_all.filter (fun u => ¬ p ∣ u) = lighthouseCoprimeSlots (p * B) := by
      ext u; simp only [S_all, lighthouseCoprimeSlots, Finset.mem_filter]
      exact ⟨fun ⟨⟨hIoo, hcopB⟩, hndvd⟩ => ⟨hIoo, Nat.Coprime.mul_right (hp.coprime_iff_not_dvd.mpr hndvd).symm hcopB⟩,
        fun ⟨hIoo, hcopPB⟩ => ⟨⟨hIoo, hcopPB.coprime_mul_left_right⟩, hp.coprime_iff_not_dvd.mp hcopPB.coprime_mul_right_right.symm⟩⟩
    have hsplit := Finset.sum_filter_add_sum_filter_not S_all (fun u => p ∣ u)
      (fun u => w u * (2 * (u : ℤ) - ((p * B : ℕ) : ℤ)) ^ k)
    rw [hpart] at hsplit
    have hSdiv : (∑ u ∈ S_div, w u * (2 * (u : ℤ) - ((p * B : ℕ) : ℤ)) ^ k) =
        w p * (p : ℤ) ^ k * centeredSlotMoment B w k := by
      have hbij : (∑ u ∈ S_div, w u * (2 * (u : ℤ) - ((p * B : ℕ) : ℤ)) ^ k) =
          ∑ r ∈ lighthouseCoprimeSlots B,
            w (p * r) * (2 * ((p * r : ℕ) : ℤ) - ((p * B : ℕ) : ℤ)) ^ k := by
        symm; refine Finset.sum_bij (fun r _ => p * r) ?_ (fun _ _ _ _ h => mul_left_cancel₀ hp.ne_zero h) ?_ (fun _ _ => rfl)
        · intro r hr; obtain ⟨hrIoo, hrcop⟩ := Finset.mem_filter.mp hr; obtain ⟨hr0, hrB⟩ := Finset.mem_Ioo.mp hrIoo
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr
            ⟨Nat.mul_pos hp.pos hr0, Nat.mul_lt_mul_of_pos_left hrB hp.pos⟩, hcop_pB.mul_left hrcop⟩, dvd_mul_right p r⟩
        · intro u hu; obtain ⟨huAll, ⟨r, rfl⟩⟩ := Finset.mem_filter.mp hu
          obtain ⟨huIoo, hucopB⟩ := Finset.mem_filter.mp huAll; obtain ⟨hpr0, hprB⟩ := Finset.mem_Ioo.mp huIoo
          exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨Nat.pos_of_mul_pos_left hpr0, Nat.lt_of_mul_lt_mul_left hprB⟩,
            hucopB.coprime_mul_left⟩, rfl⟩
      rw [hbij, centeredSlotMoment, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hmul p r, show 2 * ((p * r : ℕ) : ℤ) - ((p * B : ℕ) : ℤ) =
          (p : ℤ) * (2 * (r : ℤ) - (B : ℤ)) by push_cast; ring, mul_pow]; ring
    have hSall := sum_coprime_lift_centered (p := p) hB2 hper hlow
    change (∑ u ∈ S_div, w u * (2 * (u : ℤ) - ((p * B : ℕ) : ℤ)) ^ k) +
      centeredSlotMoment (p * B) w k = ∑ u ∈ S_all, w u * (2 * (u : ℤ) - ((p * B : ℕ) : ℤ)) ^ k at hsplit
    rw [hSdiv, hSall] at hsplit; linarith
  · intro hpB
    have heq : lighthouseCoprimeSlots (p * B) =
        (Finset.Ioo 0 (p * B)).filter fun u => Nat.Coprime u B := by
      ext u; simp only [lighthouseCoprimeSlots, Finset.mem_filter]
      exact ⟨fun ⟨hIoo, hcop⟩ => ⟨hIoo, hcop.coprime_mul_left_right⟩,
        fun ⟨hIoo, hcopB⟩ => ⟨hIoo, Nat.Coprime.mul_right (Nat.Coprime.coprime_dvd_right hpB hcopB) hcopB⟩⟩
    unfold centeredSlotMoment; rw [heq]; exact sum_coprime_lift_centered (p := p) hB2 hper hlow

private theorem euler_factor_ne_zero_of_ge_two {p k : ℕ} {wp : ℤ}
    (hp : p.Prime) (hk : 2 ≤ k) (hwp : |wp| ≤ 1) :
    (p : ℤ) - wp * (p : ℤ) ^ k ≠ 0 := by
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have hpk : (p : ℤ) ^ 2 ≤ (p : ℤ) ^ k :=
    pow_le_pow_right₀ (by linarith) hk
  have hlt : (p : ℤ) < (p : ℤ) ^ k := by nlinarith
  have hcases : wp = -1 ∨ wp = 0 ∨ wp = 1 := by
    have h := abs_le.mp hwp; lia
  rcases hcases with rfl | rfl | rfl <;> linarith

private theorem chi12Z_props :
    (∀ q r : ℕ, chi12Z (q * 12 + r) = chi12Z r) ∧
    (∀ a b : ℕ, chi12Z (a * b) = chi12Z a * chi12Z b) ∧
    (∀ A u : ℕ, 12 ∣ A → u ≤ A → chi12Z (A - u) = chi12Z u) ∧
    (∀ n : ℕ, |chi12Z n| ≤ 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q r; unfold chi12Z
    have hmod : (q * 12 + r) % 12 = r % 12 := by
      rw [show q * 12 + r = r + 12 * q by ring, Nat.add_mul_mod_self_left]
    rw [hmod]
  · intro a b; unfold chi12Z
    have ha : a % 12 < 12 := Nat.mod_lt a (by norm_num)
    have hb : b % 12 < 12 := Nat.mod_lt b (by norm_num)
    rw [Nat.mul_mod]
    have ha_c : a % 12 = 0 ∨ a % 12 = 1 ∨ a % 12 = 2 ∨ a % 12 = 3 ∨ a % 12 = 4 ∨ a % 12 = 5 ∨
        a % 12 = 6 ∨ a % 12 = 7 ∨ a % 12 = 8 ∨ a % 12 = 9 ∨ a % 12 = 10 ∨ a % 12 = 11 := by lia
    have hb_c : b % 12 = 0 ∨ b % 12 = 1 ∨ b % 12 = 2 ∨ b % 12 = 3 ∨ b % 12 = 4 ∨ b % 12 = 5 ∨
        b % 12 = 6 ∨ b % 12 = 7 ∨ b % 12 = 8 ∨ b % 12 = 9 ∨ b % 12 = 10 ∨ b % 12 = 11 := by lia
    rcases ha_c with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
      rcases hb_c with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
      simp [h1, h2]
  · intro A u h12 hu; rcases h12 with ⟨m, rfl⟩; unfold chi12Z
    have hmod : u % 12 = 0 ∨ u % 12 = 1 ∨ u % 12 = 2 ∨ u % 12 = 3 ∨ u % 12 = 4 ∨ u % 12 = 5 ∨
        u % 12 = 6 ∨ u % 12 = 7 ∨ u % 12 = 8 ∨ u % 12 = 9 ∨ u % 12 = 10 ∨ u % 12 = 11 := by lia
    rcases hmod with h | h | h | h | h | h | h | h | h | h | h | h <;>
      · have hs : (12 * m - u) % 12 = (12 - u % 12) % 12 := by lia
        simp [h, hs]
  · intro n; unfold chi12Z; split_ifs <;> norm_num

private theorem chi4Z_abs_le_one (n : ℕ) : |chi4Z n| ≤ 1 := by
  unfold chi4Z; split_ifs <;> norm_num

private theorem chi12_M0_M1_M2_at_12 :
    centeredSlotMoment 12 chi12Z 0 = 0 ∧
    centeredSlotMoment 12 chi12Z 1 = 0 ∧
    centeredSlotMoment 12 chi12Z 2 = 192 := by
  have hslots : lighthouseCoprimeSlots 12 = {1, 5, 7, 11} := by
    ext u
    simp only [lighthouseCoprimeSlots, Finset.mem_filter, Finset.mem_Ioo,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ⟨⟨h0, h12⟩, hcop⟩
      have h2 : u % 2 ≠ 0 := fun hm => by
        have : 2 ∣ Nat.gcd u 12 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hm) (by norm_num)
        rw [hcop.gcd_eq_one] at this; norm_num at this
      have h3 : u % 3 ≠ 0 := fun hm => by
        have : 3 ∣ Nat.gcd u 12 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hm) (by norm_num)
        rw [hcop.gcd_eq_one] at this; norm_num at this
      lia
    · rintro (rfl | rfl | rfl | rfl) <;>
        exact ⟨⟨by norm_num, by norm_num⟩, by norm_num [Nat.Coprime]⟩
  unfold centeredSlotMoment; rw [hslots]
  refine ⟨?_, ?_, ?_⟩ <;> simp [chi12Z]

private theorem chi4_M3_at_20 : centeredSlotMoment 20 chi4Z 3 = -5760 := by
  have hslots : lighthouseCoprimeSlots 20 = {1, 3, 7, 9, 11, 13, 17, 19} := by
    ext u
    simp only [lighthouseCoprimeSlots, Finset.mem_filter, Finset.mem_Ioo,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ⟨⟨h0, h20⟩, hcop⟩
      have h2 : u % 2 ≠ 0 := fun hm => by
        have : 2 ∣ Nat.gcd u 20 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hm) (by norm_num)
        rw [hcop.gcd_eq_one] at this; norm_num at this
      have h5 : u % 5 ≠ 0 := fun hm => by
        have : 5 ∣ Nat.gcd u 20 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hm) (by norm_num)
        rw [hcop.gcd_eq_one] at this; norm_num at this
      lia
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        exact ⟨⟨by norm_num, by norm_num⟩, by norm_num [Nat.Coprime]⟩
  unfold centeredSlotMoment; rw [hslots]; simp [chi4Z]

/-- **`GRH19a.2` (Exact Leading-Moment Euler-Lift Law & `RH-GUARD-16a` Sharp Multipole Barrier):**
    1. Whenever all lower moments `< k` vanish at `B ≥ 2`, prime promotion satisfies
       `M_k(p*B) = (p - w(p)*p^k) * M_k(B)` (`p ∤ B`) and `M_k(p*B) = p * M_k(B)` (`p ∣ B`).
    2. **Sharp Multipole Non-Vanishing Barrier (`k ≥ 2`):** Because `|p - w(p)*p^k| ≥ p(p^{k-1}-1) ≥ 2`,
       NO finite multiplier `d ≥ 1` can annihilate a nonzero leading moment `M_k(A)` for `k ≥ 2`.
    3. **Concrete Ceilings:** For EVERY `d ≥ 1`, `M_3(20 * d, chi4Z) ≠ 0` (`Octupole Re(s) > -2` is sharp)
       and `M_2(12 * d, chi12Z) ≠ 0` (`Quadrupole Re(s) > -1` is sharp)! -/
theorem grh19a_leading_moment_euler_lift_and_sharp_barrier :
    (∀ {B p k : ℕ} {w : ℕ → ℤ}, 2 ≤ B → p.Prime →
      (∀ q r : ℕ, w (q * B + r) = w r) →
      (∀ a b : ℕ, w (a * b) = w a * w b) →
      (∀ j : ℕ, j < k → centeredSlotMoment B w j = 0) →
      (¬ p ∣ B → centeredSlotMoment (p * B) w k =
        ((p : ℤ) - w p * (p : ℤ) ^ k) * centeredSlotMoment B w k) ∧
      (p ∣ B → centeredSlotMoment (p * B) w k = (p : ℤ) * centeredSlotMoment B w k)) ∧
    (∀ {A k : ℕ} {w : ℕ → ℤ}, 2 ≤ A → 2 ≤ k →
      (∀ q r : ℕ, w (q * A + r) = w r) →
      (∀ a b : ℕ, w (a * b) = w a * w b) →
      (∀ n : ℕ, |w n| ≤ 1) →
      (∀ j : ℕ, j < k → centeredSlotMoment A w j = 0) →
      centeredSlotMoment A w k ≠ 0 →
      ∀ d : ℕ, 1 ≤ d →
        (∀ j : ℕ, j < k → centeredSlotMoment (d * A) w j = 0) ∧
        centeredSlotMoment (d * A) w k ≠ 0) ∧
    (∀ d : ℕ, 1 ≤ d → centeredSlotMoment (d * 20) chi4Z 3 ≠ 0) ∧
    (∀ d : ℕ, 1 ≤ d → centeredSlotMoment (d * 12) chi12Z 2 ≠ 0) := by
  have hlift : ∀ {B p k : ℕ} {w : ℕ → ℤ}, 2 ≤ B → p.Prime →
      (∀ q r : ℕ, w (q * B + r) = w r) →
      (∀ a b : ℕ, w (a * b) = w a * w b) →
      (∀ j : ℕ, j < k → centeredSlotMoment B w j = 0) →
      (¬ p ∣ B → centeredSlotMoment (p * B) w k =
        ((p : ℤ) - w p * (p : ℤ) ^ k) * centeredSlotMoment B w k) ∧
      (p ∣ B → centeredSlotMoment (p * B) w k = (p : ℤ) * centeredSlotMoment B w k) :=
    fun hB2 hp hper hmul hlow => centered_euler_lift_step hB2 hp hper hmul hlow
  have hbar : ∀ {A k : ℕ} {w : ℕ → ℤ}, 2 ≤ A → 2 ≤ k →
      (∀ q r : ℕ, w (q * A + r) = w r) →
      (∀ a b : ℕ, w (a * b) = w a * w b) →
      (∀ n : ℕ, |w n| ≤ 1) →
      (∀ j : ℕ, j < k → centeredSlotMoment A w j = 0) →
      centeredSlotMoment A w k ≠ 0 →
      ∀ d : ℕ, 1 ≤ d →
        (∀ j : ℕ, j < k → centeredSlotMoment (d * A) w j = 0) ∧
        centeredSlotMoment (d * A) w k ≠ 0 := by
    intro A k w hA2 hk2 hper hmul habs hlow0 hne0 d
    induction d using Nat.strong_induction_on with
    | ind m ih =>
      intro hm1
      by_cases hm_eq : m = 1
      · subst hm_eq; simpa using ⟨hlow0, hne0⟩
      · have hm2 : 2 ≤ m := by lia
        set p := m.minFac
        have hp : p.Prime := Nat.minFac_prime (by lia)
        set d' := m / p
        have hpd : p * d' = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
        have hd'_pos : 1 ≤ d' := by
          by_contra h0; have : d' = 0 := by lia
          rw [this, mul_zero] at hpd; lia
        have hd'_lt : d' < m := by nlinarith [hp.two_le]
        obtain ⟨hlow', hne'⟩ := ih d' hd'_lt hd'_pos
        have hB2 : 2 ≤ d' * A := by nlinarith
        have hper' : ∀ q r : ℕ, w (q * (d' * A) + r) = w r := fun q r => by
          rw [show q * (d' * A) + r = (q * d') * A + r by ring]; exact hper (q * d') r
        have hmul_eq : m * A = p * (d' * A) := by rw [← hpd, mul_assoc]
        rw [hmul_eq]
        have hlow_new : ∀ j : ℕ, j < k → centeredSlotMoment (p * (d' * A)) w j = 0 := fun j hj => by
          have hstep := hlift hB2 hp hper' hmul (fun i hi => hlow' i (lt_trans hi hj))
          by_cases hdiv : p ∣ d' * A
          · rw [hstep.2 hdiv, hlow' j hj, mul_zero]
          · rw [hstep.1 hdiv, hlow' j hj, mul_zero]
        refine ⟨hlow_new, ?_⟩
        have hstepk := hlift hB2 hp hper' hmul hlow'
        by_cases hdiv : p ∣ d' * A
        · rw [hstepk.2 hdiv]
          exact mul_ne_zero (by exact_mod_cast hp.ne_zero) hne'
        · rw [hstepk.1 hdiv]
          exact mul_ne_zero (euler_factor_ne_zero_of_ge_two hp hk2 (habs p)) hne'
  refine ⟨hlift, hbar, ?_, ?_⟩
  · intro d hd
    have h20 : (∀ j : ℕ, j < 3 → centeredSlotMoment 20 chi4Z j = 0) := by
      have h012 := beta_M0_M1_M2_vanish_of_twenty_dvd (by norm_num : 1 ≤ 20) (dvd_refl 20)
      intro j hj
      have hjc : j = 0 ∨ j = 1 ∨ j = 2 := by lia
      rcases hjc with rfl | rfl | rfl
      · simpa [centeredSlotMoment] using h012.1
      · simpa [centeredSlotMoment] using h012.2.1
      · simpa [centeredSlotMoment] using h012.2.2
    have hper20 : ∀ q r : ℕ, chi4Z (q * 20 + r) = chi4Z r := fun q r =>
      chi4Z_add_mul_four (by norm_num : 4 ∣ 20)
    exact (hbar (by norm_num : 2 ≤ 20) (by norm_num : 2 ≤ 3) hper20 chi4Z_mul chi4Z_abs_le_one
      h20 (by rw [chi4_M3_at_20]; norm_num) d hd).2
  · intro d hd
    have h12 : (∀ j : ℕ, j < 2 → centeredSlotMoment 12 chi12Z j = 0) := by
      intro j hj
      have hjc : j = 0 ∨ j = 1 := by lia
      rcases hjc with rfl | rfl
      · exact chi12_M0_M1_M2_at_12.1
      · exact chi12_M0_M1_M2_at_12.2.1
    exact (hbar (by norm_num : 2 ≤ 12) (by norm_num : 2 ≤ 2) chi12Z_props.1 chi12Z_props.2.1
      chi12Z_props.2.2.2 h12 (by rw [chi12_M0_M1_M2_at_12.2.2]; norm_num) d hd).2

-- ============================================================================
-- Section 2: Even Primitive `χ_{+12}` Quadrupole Continuation on `Re(s) > -1`
-- ============================================================================

private theorem hasDerivAt_one_add_cpow_loc (α : ℂ) {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt (fun y : ℝ => (((1 + y : ℝ) : ℂ) ^ α))
      (α * (((1 + x : ℝ) : ℂ) ^ (α - 1))) x := by
  have hslit : ((1 + x : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hx))
  have h1 : HasDerivAt (fun z : ℂ => (1 : ℂ) + z) (1 : ℂ) (x : ℂ) := by
    simpa using (hasDerivAt_id (x : ℂ)).const_add (1 : ℂ)
  have h2 : HasDerivAt (fun z : ℂ => z ^ α) (α * ((1 + x : ℝ) : ℂ) ^ (α - 1)) ((1 : ℂ) + (x : ℂ)) := by
    simpa [Complex.ofReal_add, Complex.ofReal_one] using
      (Complex.hasStrictDerivAt_cpow_const (c := α) hslit).hasDerivAt
  have h3 := (h2.comp (x : ℂ) h1).comp_ofReal
  have hfun : (fun y : ℝ => (((1 + y : ℝ) : ℂ) ^ α)) =
      (fun y : ℝ => ((fun z : ℂ => z ^ α) ∘ (fun z : ℂ => (1 : ℂ) + z)) (y : ℂ)) := by
    ext y; simp
  rw [hfun]; convert h3 using 1; ring

private theorem hasDerivAt_one_sub_cpow_loc (α : ℂ) {x : ℝ} (hx : 0 < 1 - x) :
    HasDerivAt (fun y : ℝ => (((1 - y : ℝ) : ℂ) ^ α))
      (-α * (((1 - x : ℝ) : ℂ) ^ (α - 1))) x := by
  have hslit : ((1 - x : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hx))
  have h1 : HasDerivAt (fun z : ℂ => (1 : ℂ) - z) (-1 : ℂ) (x : ℂ) := by
    simpa using (hasDerivAt_id (x : ℂ)).const_sub (1 : ℂ)
  have h2 : HasDerivAt (fun z : ℂ => z ^ α) (α * ((1 - x : ℝ) : ℂ) ^ (α - 1)) ((1 : ℂ) - (x : ℂ)) := by
    simpa [Complex.ofReal_sub, Complex.ofReal_one] using
      (Complex.hasStrictDerivAt_cpow_const (c := α) hslit).hasDerivAt
  have h3 := (h2.comp (x : ℂ) h1).comp_ofReal
  have hfun : (fun y : ℝ => (((1 - y : ℝ) : ℂ) ^ α)) =
      (fun y : ℝ => ((fun z : ℂ => z ^ α) ∘ (fun z : ℂ => (1 : ℂ) - z)) (y : ℂ)) := by
    ext y; simp
  rw [hfun]; convert h3 using 1; ring

private theorem symm_cpow_quadrupole_bound (s : ℂ) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ x : ℝ, |x| ≤ 1 / 2 →
      ‖(((1 + x : ℝ) : ℂ) ^ (-s)) + (((1 - x : ℝ) : ℂ) ^ (-s)) - 2‖ ≤ M₂ * |x| ^ 2 := by
  let B2 : ℝ := max ((1 / 2 : ℝ) ^ ((-s - 2).re)) ((3 / 2 : ℝ) ^ ((-s - 2).re))
  let M₂ : ℝ := 2 * ‖s * (s + 1)‖ * B2
  have hB2_nn : 0 ≤ B2 := (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _).trans (le_max_left _ _)
  have hM₂_nn : 0 ≤ M₂ := mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hB2_nn
  refine ⟨M₂, hM₂_nn, fun x hx => ?_⟩
  let g0 : ℝ → ℂ := fun y => (((1 + y : ℝ) : ℂ) ^ (-s)) + (((1 - y : ℝ) : ℂ) ^ (-s)) - 2
  let g1 : ℝ → ℂ := fun y => (-s) * ((((1 + y : ℝ) : ℂ) ^ (-s - 1)) - (((1 - y : ℝ) : ℂ) ^ (-s - 1)))
  let g2 : ℝ → ℂ := fun y => (s * (s + 1)) * ((((1 + y : ℝ) : ℂ) ^ (-s - 2)) + (((1 - y : ℝ) : ℂ) ^ (-s - 2)))
  have hcpow_bd : ∀ u : ℝ, (1 / 2 : ℝ) ≤ u → u ≤ 3 / 2 → ‖((u : ℝ) : ℂ) ^ (-s - 2)‖ ≤ B2 := fun u h1 h2 => by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    by_cases hre : 0 ≤ (-s - 2).re
    · exact (Real.rpow_le_rpow (by linarith) h2 hre).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) h1 (le_of_not_ge hre)).trans (le_max_left _ _)
  have hg1_deriv : ∀ y ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
      HasDerivWithinAt g1 (g2 y) (Set.Icc (-(1 / 2)) (1 / 2)) y := fun y hy => by
    obtain ⟨hy1, hy2⟩ := Set.mem_Icc.mp hy
    have h1 := hasDerivAt_one_add_cpow_loc (-s - 1) (by linarith)
    have h2 := hasDerivAt_one_sub_cpow_loc (-s - 1) (by linarith)
    have hsub : HasDerivAt g1 (g2 y) y := by
      convert (h1.sub h2).const_mul (-s) using 1
      dsimp only [g2]; rw [show (-s - 1 - 1 : ℂ) = -s - 2 by ring]; ring
    exact hsub.hasDerivWithinAt
  have hg2_bd : ∀ y ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2), ‖g2 y‖ ≤ M₂ := fun y hy => by
    obtain ⟨hy1, hy2⟩ := Set.mem_Icc.mp hy
    have h1 := hcpow_bd (1 + y) (by linarith) (by linarith)
    have h2 := hcpow_bd (1 - y) (by linarith) (by linarith)
    calc ‖g2 y‖ = ‖s * (s + 1)‖ * ‖(((1 + y : ℝ) : ℂ) ^ (-s - 2)) + (((1 - y : ℝ) : ℂ) ^ (-s - 2))‖ := norm_mul _ _
      _ ≤ ‖s * (s + 1)‖ * (B2 + B2) := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _)
      _ = M₂ := by dsimp only [M₂]; ring
  have hg1_bd : ∀ y ∈ Set.Icc (-|x|) |x|, ‖g1 y‖ ≤ M₂ * |x| := fun y hy => by
    obtain ⟨hy1, hy2⟩ := Set.mem_Icc.mp hy
    have h0_in : (0 : ℝ) ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
    have hy_in : y ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg1_deriv hg2_bd
      (convex_Icc (-(1 / 2)) (1 / 2)) h0_in hy_in
    have hg10 : g1 0 = 0 := by simp [g1]
    rw [hg10, sub_zero, sub_zero, Real.norm_eq_abs] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hy1, hy2⟩) hM₂_nn)
  have hg0_deriv : ∀ y ∈ Set.Icc (-|x|) |x|, HasDerivWithinAt g0 (g1 y) (Set.Icc (-|x|) |x|) y := fun y hy => by
    obtain ⟨hy1, hy2⟩ := Set.mem_Icc.mp hy
    have h1 := hasDerivAt_one_add_cpow_loc (-s) (by linarith)
    have h2 := hasDerivAt_one_sub_cpow_loc (-s) (by linarith)
    have hall : HasDerivAt g0 (g1 y) y := by
      convert (h1.add h2).sub_const (2 : ℂ) using 1
      dsimp only [g1]; ring
    exact hall.hasDerivWithinAt
  have h0_in2 : (0 : ℝ) ∈ Set.Icc (-|x|) |x| := ⟨neg_nonpos.mpr (abs_nonneg x), abs_nonneg x⟩
  have hx_in2 : x ∈ Set.Icc (-|x|) |x| := abs_le.mp (le_refl |x|)
  have hmv2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg0_deriv hg1_bd
    (convex_Icc (-|x|) |x|) h0_in2 hx_in2
  have hg00 : g0 0 = 0 := by dsimp only [g0]; norm_num
  rw [hg00, sub_zero, sub_zero, Real.norm_eq_abs] at hmv2
  calc ‖g0 x‖ ≤ (M₂ * |x|) * |x| := hmv2
    _ = M₂ * |x| ^ 2 := by ring

/-- **`GRH19a.3` (Even Primitive `χ_{+12}` Quadrupole `O(j^{-(σ+2)})` Decay & `Re(s) > -1` Continuation):**
    For EVERY anchor `A ≥ 1` with `12 ∣ A` (covering `6! = 720`, `7!/3! = 840`, Squarorial `900`, and
    `lcmAnchor B` for `B ≥ 4`):
    1. `M_0(A, chi12Z) = 0` and `M_1(A, chi12Z) = 0`;
    2. `‖signedLighthouseWaveBlock A j chi12Z s‖ ≤ C * j^{-(s.re + 2)}` for all `j ≥ 1`;
    3. `Summable (fun j => signedLighthouseWaveBlock A (j + 1) chi12Z s)` on the entire half-plane **`-1 < s.re`**! -/
theorem grh19a_chi12_quadrupole_decay_and_continuation_neg_one_lt_re {A : ℕ}
    (hA : 1 ≤ A) (h12 : 12 ∣ A) (s : ℂ) :
    centeredSlotMoment A chi12Z 0 = 0 ∧
    centeredSlotMoment A chi12Z 1 = 0 ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, 1 ≤ j →
      ‖signedLighthouseWaveBlock A j chi12Z s‖ ≤ C * (j : ℝ) ^ (-(s.re + 2))) ∧
    (-1 < s.re → Summable (fun j : ℕ => signedLighthouseWaveBlock A (j + 1) chi12Z s)) := by
  obtain ⟨d, rfl⟩ := h12
  have hd : 1 ≤ d := by
    by_contra h0; have : d = 0 := by lia
    rw [this, mul_zero] at hA; lia
  have h12_low : ∀ j : ℕ, j < 2 → centeredSlotMoment 12 chi12Z j = 0 := fun j hj => by
    have : j = 0 ∨ j = 1 := by lia
    rcases this with rfl | rfl
    · exact chi12_M0_M1_M2_at_12.1
    · exact chi12_M0_M1_M2_at_12.2.1
  have hbar_12 := (grh19a_leading_moment_euler_lift_and_sharp_barrier.2.1
    (by norm_num : 2 ≤ 12) (by norm_num : 2 ≤ 2) chi12Z_props.1 chi12Z_props.2.1
    chi12Z_props.2.2.2 h12_low (by rw [chi12_M0_M1_M2_at_12.2.2]; norm_num) d hd).1
  have hM0 : centeredSlotMoment (12 * d) chi12Z 0 = 0 := by
    rw [mul_comm]; exact hbar_12 0 (by norm_num)
  have hM1 : centeredSlotMoment (12 * d) chi12Z 1 = 0 := by
    rw [mul_comm]; exact hbar_12 1 (by norm_num)
  have hdec : ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, 1 ≤ j →
      ‖signedLighthouseWaveBlock (12 * d) j chi12Z s‖ ≤ C * (j : ℝ) ^ (-(s.re + 2)) := by
    obtain ⟨M₂, hM₂_nn, hquad⟩ := symm_cpow_quadrupole_bound s
    set A' := 12 * d
    have hA'_pos : (0 : ℝ) < (A' : ℝ) := by exact_mod_cast hA
    let B0 : ℝ := max ((A' : ℝ) ^ (-s.re)) ((2 * (A' : ℝ)) ^ (-s.re))
    have hB0_nn : 0 ≤ B0 := (Real.rpow_nonneg hA'_pos.le _).trans (le_max_left _ _)
    let C : ℝ := ((lighthouseCoprimeSlots A').card : ℝ) * B0 * M₂
    refine ⟨C, by positivity, fun j hj => ?_⟩
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    let cR : ℝ := ((j : ℝ) + 1 / 2) * (A' : ℝ)
    have hc_pos : 0 < cR := by dsimp only [cR]; positivity
    have hM0C : ∑ u ∈ lighthouseCoprimeSlots A', (chi12Z u : ℂ) * ((cR : ℂ) ^ (-s)) * 2 = 0 := by
      have hpull : ∀ u ∈ lighthouseCoprimeSlots A',
          (chi12Z u : ℂ) * ((cR : ℂ) ^ (-s)) * 2 =
            (((cR : ℂ) ^ (-s)) * 2) * (chi12Z u : ℂ) := fun _ _ => by ring
      rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum]
      have hsum0 : (∑ u ∈ lighthouseCoprimeSlots A', (chi12Z u : ℂ)) = 0 := by
        have hI : (∑ u ∈ lighthouseCoprimeSlots A', chi12Z u) = 0 := by
          simpa [centeredSlotMoment] using hM0
        exact_mod_cast hI
      rw [hsum0, mul_zero]
    have hmirror : signedLighthouseWaveBlock A' j chi12Z s =
        ∑ u ∈ lighthouseCoprimeSlots A', (chi12Z u : ℂ) * ((j * A' + (A' - u) : ℕ) : ℂ) ^ (-s) := by
      unfold signedLighthouseWaveBlock
      refine Finset.sum_bij (fun u _ => A' - u) ?_ ?_ ?_ ?_
      · intro u hu; exact mem_coprime_mirror hu
      · intro u₁ hu₁ u₂ hu₂ heq
        have h1 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu₁).1).2
        have h2 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu₂).1).2
        lia
      · intro v hv
        exact ⟨A' - v, mem_coprime_mirror hv,
          Nat.sub_sub_self (Finset.mem_Ioo.mp (Finset.mem_filter.mp hv).1).2.le⟩
      · intro u hu
        have hle : u ≤ A' := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1).2.le
        rw [chi12Z_props.2.2.1 A' u (dvd_mul_right 12 d) hle, Nat.sub_sub_self hle]
    have hpair : (2 : ℂ) * signedLighthouseWaveBlock A' j chi12Z s =
        ∑ u ∈ lighthouseCoprimeSlots A',
          (chi12Z u : ℂ) * ((cR : ℂ) ^ (-s)) *
            ((((1 + ((u : ℝ) - (A' : ℝ) / 2) / cR : ℝ) : ℂ) ^ (-s)) +
             (((1 - ((u : ℝ) - (A' : ℝ) / 2) / cR : ℝ) : ℂ) ^ (-s)) - 2) := by
      have h2sum : (2 : ℂ) * signedLighthouseWaveBlock A' j chi12Z s =
          ∑ u ∈ lighthouseCoprimeSlots A',
            (chi12Z u : ℂ) * (((j * A' + u : ℕ) : ℂ) ^ (-s) + ((j * A' + (A' - u) : ℕ) : ℂ) ^ (-s)) := by
        calc (2 : ℂ) * signedLighthouseWaveBlock A' j chi12Z s
            = signedLighthouseWaveBlock A' j chi12Z s + signedLighthouseWaveBlock A' j chi12Z s := by ring
          _ = (∑ u ∈ lighthouseCoprimeSlots A', (chi12Z u : ℂ) * ((j * A' + u : ℕ) : ℂ) ^ (-s)) +
              (∑ u ∈ lighthouseCoprimeSlots A', (chi12Z u : ℂ) * ((j * A' + (A' - u) : ℕ) : ℂ) ^ (-s)) := by
              conv_lhs => arg 2; rw [hmirror]
              rfl
          _ = _ := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h2sum, ← sub_zero (∑ u ∈ lighthouseCoprimeSlots A', _), ← hM0C, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hle : u ≤ A' := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1).2.le
      have heq1 : ((j * A' + u : ℕ) : ℂ) ^ (-s) = ((cR : ℂ) ^ (-s)) * (((1 + ((u : ℝ) - (A' : ℝ) / 2) / cR : ℝ) : ℂ) ^ (-s)) := by
        have hmul : ((j * A' + u : ℕ) : ℝ) = cR * (1 + ((u : ℝ) - (A' : ℝ) / 2) / cR) := by push_cast; dsimp only [cR]; field_simp [hc_pos.ne']; ring
        rw [show ((j * A' + u : ℕ) : ℂ) = (cR : ℂ) * ((1 + ((u : ℝ) - (A' : ℝ) / 2) / cR : ℝ) : ℂ) by exact_mod_cast hmul, Complex.ofReal_mul_cpow hc_pos.le]
      have heq2 : ((j * A' + (A' - u) : ℕ) : ℂ) ^ (-s) = ((cR : ℂ) ^ (-s)) * (((1 - ((u : ℝ) - (A' : ℝ) / 2) / cR : ℝ) : ℂ) ^ (-s)) := by
        have hmul : ((j * A' + (A' - u) : ℕ) : ℝ) = cR * (1 - ((u : ℝ) - (A' : ℝ) / 2) / cR) := by push_cast; rw [Nat.cast_sub hle]; dsimp only [cR]; field_simp [hc_pos.ne']; ring
        rw [show ((j * A' + (A' - u) : ℕ) : ℂ) = (cR : ℂ) * ((1 - ((u : ℝ) - (A' : ℝ) / 2) / cR : ℝ) : ℂ) by exact_mod_cast hmul, Complex.ofReal_mul_cpow hc_pos.le]
      rw [heq1, heq2]; ring
    have hc_norm : ‖(cR : ℂ) ^ (-s)‖ ≤ B0 * (j : ℝ) ^ (-s.re) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hc_pos, Complex.neg_re]
      by_cases hre : 0 ≤ -s.re
      · calc cR ^ (-s.re) ≤ ((j : ℝ) * (2 * (A' : ℝ))) ^ (-s.re) := Real.rpow_le_rpow hc_pos.le (by dsimp only [cR]; nlinarith) hre
          _ = (2 * (A' : ℝ)) ^ (-s.re) * (j : ℝ) ^ (-s.re) := by rw [Real.mul_rpow hj_pos.le (by positivity), mul_comm]
          _ ≤ B0 * (j : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hj_pos.le _)
      · calc cR ^ (-s.re) ≤ ((j : ℝ) * (A' : ℝ)) ^ (-s.re) := Real.rpow_le_rpow_of_nonpos (mul_pos hj_pos hA'_pos) (by dsimp only [cR]; nlinarith) (le_of_not_ge hre)
          _ = (A' : ℝ) ^ (-s.re) * (j : ℝ) ^ (-s.re) := by rw [Real.mul_rpow hj_pos.le hA'_pos.le, mul_comm]
          _ ≤ B0 * (j : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hj_pos.le _)
    have hnorm2 : 2 * ‖signedLighthouseWaveBlock A' j chi12Z s‖ ≤ 2 * (C * (j : ℝ) ^ (-(s.re + 2))) := by
      rw [show 2 * ‖signedLighthouseWaveBlock A' j chi12Z s‖ = ‖(2 : ℂ) * signedLighthouseWaveBlock A' j chi12Z s‖ by rw [norm_mul]; norm_num, hpair]
      calc ‖∑ u ∈ lighthouseCoprimeSlots A', _‖
          ≤ ∑ u ∈ lighthouseCoprimeSlots A', ‖(chi12Z u : ℂ) * ((cR : ℂ) ^ (-s)) *
              ((((1 + ((u : ℝ) - (A' : ℝ) / 2) / cR : ℝ) : ℂ) ^ (-s)) + (((1 - ((u : ℝ) - (A' : ℝ) / 2) / cR : ℝ) : ℂ) ^ (-s)) - 2)‖ := norm_sum_le _ _
        _ ≤ ∑ _u ∈ lighthouseCoprimeSlots A', B0 * (j : ℝ) ^ (-s.re) * (M₂ * (j : ℝ) ^ (-2 : ℝ)) := by
              refine Finset.sum_le_sum fun u hu => ?_
              have huA : (u : ℝ) ≤ (A' : ℝ) := by exact_mod_cast (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1).2.le
              have hchi_le : ‖(chi12Z u : ℂ)‖ ≤ 1 := by unfold chi12Z; split_ifs <;> norm_num
              have hx_le : |((u : ℝ) - (A' : ℝ) / 2) / cR| ≤ 1 / (2 * (j : ℝ)) := by
                rw [abs_div, abs_of_pos hc_pos, div_le_div_iff₀ hc_pos (by positivity)]
                have habs : |(u : ℝ) - (A' : ℝ) / 2| ≤ (A' : ℝ) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
                dsimp only [cR]; nlinarith
              have hx_half : |((u : ℝ) - (A' : ℝ) / 2) / cR| ≤ 1 / 2 :=
                hx_le.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
              have hsq : |((u : ℝ) - (A' : ℝ) / 2) / cR| ^ 2 ≤ (j : ℝ) ^ (-2 : ℝ) := by
                have hinv : (1 / (2 * (j : ℝ))) ^ 2 ≤ (j : ℝ) ^ (-2 : ℝ) := by
                  rw [show (j : ℝ) ^ (-2 : ℝ) = ((j : ℝ) ^ (2 : ℕ))⁻¹ by rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hj_pos.le, Real.rpow_natCast],
                    one_div, inv_pow, mul_pow]
                  exact inv_anti₀ (pow_pos hj_pos 2) (by nlinarith [pow_pos hj_pos 2])
                exact (pow_le_pow_left₀ (abs_nonneg _) hx_le 2).trans hinv
              rw [norm_mul, norm_mul]
              calc ‖(chi12Z u : ℂ)‖ * ‖(cR : ℂ) ^ (-s)‖ * ‖_‖
                  ≤ 1 * (B0 * (j : ℝ) ^ (-s.re)) * (M₂ * |((u : ℝ) - (A' : ℝ) / 2) / cR| ^ 2) :=
                    mul_le_mul (mul_le_mul hchi_le hc_norm (norm_nonneg _) (by norm_num))
                      (hquad _ hx_half) (norm_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg hB0_nn (Real.rpow_nonneg hj_pos.le _)))
                _ ≤ B0 * (j : ℝ) ^ (-s.re) * (M₂ * (j : ℝ) ^ (-2 : ℝ)) := by
                    rw [one_mul]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hM₂_nn) (mul_nonneg hB0_nn (Real.rpow_nonneg hj_pos.le _))
        _ = C * ((j : ℝ) ^ (-s.re) * (j : ℝ) ^ (-2 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [C]; ring
        _ = C * (j : ℝ) ^ (-(s.re + 2)) := by rw [← Real.rpow_add hj_pos]; congr 2; ring
        _ ≤ 2 * (C * (j : ℝ) ^ (-(s.re + 2))) := by
              have : 0 ≤ C * (j : ℝ) ^ (-(s.re + 2)) := mul_nonneg (by positivity) (Real.rpow_nonneg hj_pos.le _); linarith
    linarith
  refine ⟨hM0, hM1, hdec, fun hs => ?_⟩
  obtain ⟨C, _, hbd⟩ := hdec
  have hp : 1 < s.re + 2 := by linarith
  have hps : Summable (fun j : ℕ => C * (((j + 1 : ℕ) : ℝ) ^ (s.re + 2))⁻¹) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hp)).mul_left C
  refine Summable.of_norm_bounded (g := fun j : ℕ => C * (((j + 1 : ℕ) : ℝ) ^ (s.re + 2))⁻¹) hps fun j => ?_
  have h1 := hbd (j + 1) (Nat.succ_pos j)
  have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  rwa [Real.rpow_neg hpos.le] at h1

-- ============================================================================
-- Section 3: `GRH14` `lcmAnchor` Abel–Weil Identity & `GRH8` 3-Way Depth Split
-- ============================================================================

/-- Depth-1 primary-prime channel of `GRH5`'s Guinand–Weil prime-power sum. -/
noncomputable def primePowerWeilDepth1Sum (χZ : ℕ → ℂ) (g : ℝ → ℂ) : ℂ :=
  ∑' n : ℕ, if n.Prime then primePowerWeilTerm χZ g n else 0

/-- Even-depth (`n = p^{2m}`) channel of `GRH5`'s Guinand–Weil prime-power sum. -/
noncomputable def primePowerWeilEvenDepthSum (χZ : ℕ → ℂ) (g : ℝ → ℂ) : ℂ :=
  ∑' n : ℕ, if isEvenPrimePow n then primePowerWeilTerm χZ g n else 0

/-- Odd-depth `≥ 3` (`n = p^{2k+1}, k ≥ 1`) channel of `GRH5`'s Guinand–Weil prime-power sum. -/
noncomputable def primePowerWeilOddGe3Sum (χZ : ℕ → ℂ) (g : ℝ → ℂ) : ℂ :=
  ∑' n : ℕ, if isOddPrimePowGeThree n then primePowerWeilTerm χZ g n else 0

/-- Reindexed `1 / m`-damped squared-character double-frequency term for the even-depth Weil wave. -/
noncomputable def primePowerWeilEvenSquareTerm (χZ : ℕ → ℂ) (g : ℝ → ℂ) (m : ℕ) : ℂ :=
  if isSingleSourceFlicker m then
    -((singleSourceVonMangoldtR m : ℝ) : ℂ) / ((m : ℝ) : ℂ) *
      (χZ m ^ 2 * g (2 * Real.log (m : ℝ)) + starRingEnd ℂ (χZ m ^ 2) * g (-(2 * Real.log (m : ℝ))))
  else 0

private theorem log_lcmAnchor_step (n : ℕ) (hn : 1 ≤ n) :
    Real.log (lcmAnchor n : ℝ) - Real.log (lcmAnchor (n - 1) : ℝ) = singleSourceVonMangoldtR n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rw [Nat.add_sub_cancel, log_lcmAnchor_eq_sum_vonMangoldt (m + 1), log_lcmAnchor_eq_sum_vonMangoldt m,
    singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1]
  have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
  rw [hsplit, Finset.sum_insert (by simp : m + 1 ∉ Finset.Icc 1 m)]
  ring

/-- **`GRH19a.4` (`GRH14` `lcmAnchor` Abel–Stieltjes Weil Prefix Identity & `GRH8` 3-Way Split):**
    For EVERY cutoff `B ≥ 2` and ANY complex weight `H : ℕ → ℂ`:
    1. `∑_{n=2}^B Λ(n) * H(n) = log(L_B) * H(B) - ∑_{n=2}^{B-1} log(L_n) * (H(n+1) - H(n))`,
       where `L_n = lcmAnchor n = lcm(1..n)`;
    2. Substituting `GRH14`'s pure-`ℕ` multiplicative folding `L_n = W_n * L_{⌊√n⌋} * M_{odd≥3}(n)`
       splits the Abel-transformed prefix Weil sum identically into its three `GRH8` depth channels! -/
theorem grh19a_lcmAnchor_abel_weil_prefix_and_grh8_split {B : ℕ} (hB : 2 ≤ B) (H : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 2 B, ((singleSourceVonMangoldtR n : ℝ) : ℂ) * H n) =
      ((Real.log (lcmAnchor B : ℝ) : ℝ) : ℂ) * H B -
      ∑ n ∈ Finset.Icc 2 (B - 1), ((Real.log (lcmAnchor n : ℝ) : ℝ) : ℂ) * (H (n + 1) - H n) ∧
    (∀ n : ℕ, Real.log (lcmAnchor n : ℝ) =
      Real.log (primorialAnchor n : ℝ) + Real.log (lcmAnchor (Nat.sqrt n) : ℝ) +
        Real.log (oddGeThreePowAnchor n : ℝ)) := by
  have hlog_split : ∀ n : ℕ, Real.log (lcmAnchor n : ℝ) =
      Real.log (primorialAnchor n : ℝ) + Real.log (lcmAnchor (Nat.sqrt n) : ℝ) +
        Real.log (oddGeThreePowAnchor n : ℝ) := fun n => by
    have hfold := lcmAnchor_exact_grh8_multiplicative_folding n
    have hW : (0 : ℝ) < (primorialAnchor n : ℝ) := by
      have hpos : 0 < primorialAnchor n := by
        unfold primorialAnchor
        exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
      exact_mod_cast hpos
    have hL : (0 : ℝ) < (lcmAnchor (Nat.sqrt n) : ℝ) := by exact_mod_cast lcmAnchor_pos (Nat.sqrt n)
    have hM : (0 : ℝ) < (oddGeThreePowAnchor n : ℝ) := by
      unfold oddGeThreePowAnchor
      refine Nat.cast_pos.mpr (Finset.prod_pos fun m hm => ?_)
      obtain ⟨p, k, hp, hk, _, rfl⟩ := (Finset.mem_filter.mp hm).2
      have h1 : 1 < p ^ k := lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by lia) p)
      exact (Nat.minFac_prime (by lia)).pos
    rw [hfold]; push_cast
    rw [Real.log_mul (ne_of_gt (mul_pos hW hL)) (ne_of_gt hM), Real.log_mul (ne_of_gt hW) (ne_of_gt hL)]
  refine ⟨?_, hlog_split⟩
  have hbase : ∀ k : ℕ, 2 ≤ k →
      (∑ n ∈ Finset.Icc 2 k, ((singleSourceVonMangoldtR n : ℝ) : ℂ) * H n) =
        ((Real.log (lcmAnchor k : ℝ) : ℝ) : ℂ) * H k -
        ∑ n ∈ Finset.Icc 2 (k - 1), ((Real.log (lcmAnchor n : ℝ) : ℝ) : ℂ) * (H (n + 1) - H n) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have h1 : Real.log (lcmAnchor 1 : ℝ) = 0 := by
        rw [log_lcmAnchor_eq_sum_vonMangoldt 1]
        simp [ArithmeticFunction.vonMangoldt_apply_one]
      have hstep := log_lcmAnchor_step 2 (by norm_num)
      rw [show (2 : ℕ) - 1 = 1 by norm_num, h1, sub_zero] at hstep
      have hIcc : Finset.Icc 2 1 = ∅ := Finset.Icc_eq_empty (by norm_num)
      rw [Finset.Icc_self, Finset.sum_singleton, hIcc, Finset.sum_empty, sub_zero, ← hstep]
    | succ m hm ih =>
      have hsplit1 : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
      have hsplit2 : Finset.Icc 2 m = insert m (Finset.Icc 2 (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
      have hnmem1 : m + 1 ∉ Finset.Icc 2 m := by simp only [Finset.mem_Icc]; lia
      have hnmem2 : m ∉ Finset.Icc 2 (m - 1) := by simp only [Finset.mem_Icc]; lia
      rw [hsplit1, Finset.sum_insert hnmem1, ih, Nat.add_sub_cancel, hsplit2, Finset.sum_insert hnmem2]
      have hstep := log_lcmAnchor_step (m + 1) (by lia)
      rw [Nat.add_sub_cancel] at hstep
      rw [← hstep]; push_cast; ring
  exact hbase B hB

private theorem prime_pow_inj_loc {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : 1 ≤ a) (h : p ^ a = q ^ b) : p = q ∧ a = b := by
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow (by rw [← h]; exact dvd_pow_self p (by lia)))
  subst hpq; exact ⟨rfl, Nat.pow_right_injective hp.two_le h⟩

private theorem primePow_trichotomy_loc {n : ℕ} (hn : IsPrimePow n) :
    (n.Prime ∧ ¬ isEvenPrimePow n ∧ ¬ isOddPrimePowGeThree n) ∨
    (¬ n.Prime ∧ isEvenPrimePow n ∧ ¬ isOddPrimePowGeThree n) ∨
    (¬ n.Prime ∧ ¬ isEvenPrimePow n ∧ isOddPrimePowGeThree n) := by
  rw [isPrimePow_nat_iff] at hn; obtain ⟨p, k, hp, hk_pos, rfl⟩ := hn
  by_cases hk1 : k = 1
  · subst hk1; rw [pow_one]; left
    refine ⟨hp, fun ⟨q, m, hq, hm, hEq⟩ => by have := (prime_pow_inj_loc hp hq le_rfl (by simpa using hEq)).2; lia,
      fun ⟨q, m, hq, hm, _, hEq⟩ => by have := (prime_pow_inj_loc hp hq le_rfl (by simpa using hEq)).2; lia⟩
  · by_cases hev : k % 2 = 0
    · right; left
      refine ⟨fun hpr => by have := (prime_pow_inj_loc hp hpr (by lia) (show p ^ k = (p ^ k) ^ 1 by simp)).2; lia,
        ⟨p, k / 2, hp, by lia, by rw [show 2 * (k / 2) = k by lia]⟩,
        fun ⟨q, m, hq, _, hmod, hEq⟩ => by have := (prime_pow_inj_loc hp hq (by lia) hEq).2; lia⟩
    · right; right
      refine ⟨fun hpr => by have := (prime_pow_inj_loc hp hpr (by lia) (show p ^ k = (p ^ k) ^ 1 by simp)).2; lia,
        fun ⟨q, m, hq, _, hEq⟩ => by have := (prime_pow_inj_loc hp hq (by lia) hEq).2; lia,
        ⟨p, k, hp, by lia, by lia, rfl⟩⟩

/-- **`GRH19a.5` (`GRH5` × `GRH8` Exact Summable 3-Way Depth Split & Even-Depth Square Reindexing):**
    For EVERY `GRH5` shifted Gaussian–Toeplitz autocorrelation `g = shiftedGaussianConv S α t₀ x c`
    (`α > 0`) and EVERY bounded weight `‖χZ n‖ ≤ 1`:
    1. `primePowerWeilSum χZ g` splits identically into its three summable `GRH8` channels:
       `primePowerWeilDepth1Sum χZ g + primePowerWeilEvenDepthSum χZ g + primePowerWeilOddGe3Sum χZ g`.
    2. Whenever `χZ (m * m) = χZ m ^ 2` for all `m`, the even-depth channel reindexes identically
       via `n = m^2` onto the `1 / m`-damped squared-character double-frequency Weil wave! -/
theorem grh19a_primePowerWeilSum_grh8_depth_split_and_even_square_reindex
    {ι : Type*} (S : Finset ι) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) (x : ι → ℝ) (c : ι → ℂ)
    (χZ : ℕ → ℂ) (hχ : ∀ n : ℕ, ‖χZ n‖ ≤ 1) :
    let g := shiftedGaussianConv S α t₀ x c
    primePowerWeilSum χZ g =
      primePowerWeilDepth1Sum χZ g + primePowerWeilEvenDepthSum χZ g + primePowerWeilOddGe3Sum χZ g ∧
    ((∀ m : ℕ, χZ (m * m) = χZ m ^ 2) →
      primePowerWeilEvenDepthSum χZ g = ∑' m : ℕ, primePowerWeilEvenSquareTerm χZ g m) := by
  dsimp only; set g := shiftedGaussianConv S α t₀ x c
  have hnorm_sum : Summable (fun n : ℕ => ‖primePowerWeilTerm χZ g n‖) :=
    (primePowerWeilSum_summable_and_6fact_bisection S hα t₀ x c χZ hχ).2.1
  have hsub_sum : ∀ {P : ℕ → Prop} [DecidablePred P], Summable (fun n : ℕ => if P n then primePowerWeilTerm χZ g n else 0) :=
    fun {P} _ => Summable.of_norm_bounded hnorm_sum fun n => by split_ifs <;> simp
  have hs1 : Summable (fun n : ℕ => if n.Prime then primePowerWeilTerm χZ g n else 0) := hsub_sum
  have hs2 : Summable (fun n : ℕ => if isEvenPrimePow n then primePowerWeilTerm χZ g n else 0) := hsub_sum
  have hs3 : Summable (fun n : ℕ => if isOddPrimePowGeThree n then primePowerWeilTerm χZ g n else 0) := hsub_sum
  have hsplit : primePowerWeilSum χZ g =
      primePowerWeilDepth1Sum χZ g + primePowerWeilEvenDepthSum χZ g + primePowerWeilOddGe3Sum χZ g := by
    unfold primePowerWeilSum primePowerWeilDepth1Sum primePowerWeilEvenDepthSum primePowerWeilOddGe3Sum
    rw [← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_add hs3]
    refine tsum_congr fun n => ?_
    by_cases hn0 : n = 0
    · subst hn0
      have h0 : primePowerWeilTerm χZ g 0 = 0 := by
        unfold primePowerWeilTerm
        simp [singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1]
      simp [h0]
    · by_cases hss : isSingleSourceFlicker n = true
      · have hpp : IsPrimePow n := by
          obtain ⟨p, e, hp, he, rfl⟩ := (isSingleSourceFlicker_iff_primePow (Nat.pos_of_ne_zero hn0)).mp hss
          exact hp.isPrimePow.pow (by lia)
        rcases primePow_trichotomy_loc hpp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
          simp [h1, h2, h3]
      · have h0 : primePowerWeilTerm χZ g n = 0 := by
          unfold primePowerWeilTerm; simp [Bool.eq_false_iff.mpr hss]
        simp [h0]
  refine ⟨hsplit, fun hsq => ?_⟩
  unfold primePowerWeilEvenDepthSum
  have hinj : Function.Injective (fun m : ℕ => m ^ 2) := fun a b hab => by
    have : a * a = b * b := by simpa [sq] using hab
    nlinarith
  have htsum_eq := Function.Injective.tsum_eq (f := fun n : ℕ => if isEvenPrimePow n then primePowerWeilTerm χZ g n else 0)
    hinj (by
      intro n hne
      by_cases hev : isEvenPrimePow n
      · obtain ⟨p, k, hp, hk, rfl⟩ := hev
        exact ⟨p ^ k, by dsimp only; rw [← pow_mul, mul_comm]⟩
      · exact False.elim (hne (by simp [hev])))
  rw [← htsum_eq]
  refine tsum_congr fun m => ?_
  unfold primePowerWeilEvenSquareTerm primePowerWeilTerm
  by_cases hm0 : m = 0
  · subst hm0
    simp [singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1]
  · by_cases hss : isSingleSourceFlicker m = true
    · obtain ⟨p, k, hp, hk, rfl⟩ := (isSingleSourceFlicker_iff_primePow (Nat.pos_of_ne_zero hm0)).mp hss
      have hsq_pow : (p ^ k) ^ 2 = p ^ (2 * k) := by rw [← pow_mul, mul_comm]
      have hev : isEvenPrimePow ((p ^ k) ^ 2) := ⟨p, k, hp, hk, hsq_pow⟩
      have hpos2 : 1 ≤ (p ^ k) ^ 2 := by rw [hsq_pow]; exact Nat.one_le_pow _ _ hp.pos
      have hss2 : isSingleSourceFlicker ((p ^ k) ^ 2) = true :=
        (isSingleSourceFlicker_iff_primePow hpos2).mpr ⟨p, 2 * k, hp, by lia, hsq_pow⟩
      have hvm : singleSourceVonMangoldtR ((p ^ k) ^ 2) = singleSourceVonMangoldtR (p ^ k) := by
        rw [singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1,
          singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1, hsq_pow,
          ArithmeticFunction.vonMangoldt_apply_pow (by lia), ArithmeticFunction.vonMangoldt_apply_pow (by lia)]
      have hsqrt : Real.sqrt (((p ^ k) ^ 2 : ℕ) : ℝ) = ((p ^ k : ℕ) : ℝ) := by
        push_cast; exact Real.sqrt_sq (by positivity)
      have hlog : Real.log (((p ^ k) ^ 2 : ℕ) : ℝ) = 2 * Real.log ((p ^ k : ℕ) : ℝ) := by
        push_cast; rw [Real.log_pow]; norm_num
      have hchi : χZ ((p ^ k) ^ 2) = χZ (p ^ k) ^ 2 := by rw [sq]; exact hsq (p ^ k)
      simp only [hev, hss, hss2, ↓reduceIte]
      rw [hvm, hsqrt, hlog, hchi]
    · have hfalse : isSingleSourceFlicker m = false := Bool.eq_false_iff.mpr hss
      have hnev : ¬ isEvenPrimePow (m ^ 2) := by
        rintro ⟨p, k, hp, hk, hEq⟩
        have hm_eq : m = p ^ k := hinj (by dsimp only; rw [hEq, ← pow_mul, mul_comm])
        exact hss ((isSingleSourceFlicker_iff_primePow (Nat.pos_of_ne_zero hm0)).mpr ⟨p, k, hp, hk, hm_eq⟩)
      simp [hfalse, hnev]

#print axioms grh19a_even_odd_multipole_parity_vanishing
#print axioms grh19a_leading_moment_euler_lift_and_sharp_barrier
#print axioms grh19a_chi12_quadrupole_decay_and_continuation_neg_one_lt_re
#print axioms grh19a_lcmAnchor_abel_weil_prefix_and_grh8_split
#print axioms grh19a_primePowerWeilSum_grh8_depth_split_and_even_square_reindex

end ExactFlickerTheorem.RiemannHypothesis.Research.EFTWeilLcmAnchorAndMultipoleBridge
