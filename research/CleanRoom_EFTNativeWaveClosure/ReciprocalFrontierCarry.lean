module

public import SharpFullFrontier
public import Goldbach.Research.PairedContinuation.LegendreReciprocalWallKq2MultiShellAndSmoothnessBridge
public import Goldbach.Research.PairedContinuation.OMCReciprocalCutlineAndRamanujanFoldEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreReciprocalWallKq2MultiShellAndSmoothnessBridge
  (legendreShellHi reciprocal_wall_single_block_quotient_and_defect near_band_half_shell_unique_odd_cofactor)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OMCReciprocalCutlineAndRamanujanFoldEngine
  (g4_reciprocal_carry_mirror_law multi_ray_scaled_reciprocal_shear_cancellation)

/-- An occupied reciprocal block records its shell displacement as the
complement of the starting remainder. -/
theorem reciprocal_shell_exit_remainder {N q u b : ℕ} (hN : 2 ≤ N)
    (hq : 2 ≤ q) (hwall : q ≤ N / 2 + 1) (hb : 0 < b) (hhi : b ≤ 2 * N)
    (hx : q * u = N * N + b) :
    N * N / u = q - 1 ∧ (N * N) % u + b = u := by
  have hlo : N ^ 2 < q * u := by rw [hx, pow_two]; linarith
  have hU : q * u ≤ legendreShellHi N := by simpa [hx, legendreShellHi, pow_two] using hhi
  have hq' := (reciprocal_wall_single_block_quotient_and_defect hN hq hwall hlo hU).1
  rw [pow_two] at hq'
  have hdu := Nat.div_add_mod (N * N) u
  rw [hq'] at hdu
  have hstep := congrArg (fun i : ℕ => i * u) (Nat.sub_add_cancel (by linarith : 1 ≤ q))
  refine ⟨hq', ?_⟩
  nlinarith

/-- The sheared square read exposes the source remainder and the
cofactor remainder separately on every lifted modulus. -/
theorem nested_square_endpoint_remainder (p s a b : ℕ) (hp : 0 < p) (ha : 0 < a) :
    let z := p + 2 * s + (s * s + b) / p
    ((p + s) * (p + s) + b) % (p * a) = p * (z % a) + (s * s + b) % p := by
  intro z
  let r := p * (z % a) + (s * s + b) % p
  have hpRead := Nat.div_add_mod (s * s + b) p
  have haRead := Nat.div_add_mod z a
  have hright : (p + s) * (p + s) + b = r + p * a * (z / a) := by
    have hmul := congrArg (fun t : ℕ => p * t) haRead
    dsimp only [r, z] at hmul ⊢
    nlinarith
  have hr : r < p * a := by
    have hrp := Nat.mod_lt (s * s + b) hp
    have hra := Nat.succ_le_of_lt (Nat.mod_lt z ha)
    have hmul := Nat.mul_le_mul_left p hra
    dsimp only [r]
    nlinarith
  change ((p + s) * (p + s) + b) % (p * a) = r
  rw [hright, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- Every quotient block keeps the same source/cofactor lift, including
the blocks whose source is far below the square root. -/
theorem quotient_block_square_remainder (N p a b : ℕ) (hp : 0 < p) (ha : 0 < a) :
    let j := N / p
    let s := N % p
    let z := j * (N + s) + (s * s + b) / p
    (N * N + b) % (p * a) = p * (z % a) + (s * s + b) % p := by
  intro j s z
  let r := p * (z % a) + (s * s + b) % p
  have hN : p * j + s = N := Nat.div_add_mod N p
  have hN' : p * j * (N + s) + s * s = N * N := by
    calc
      _ = p * j * ((p * j + s) + s) + s * s := by rw [hN]
      _ = (p * j + s) * (p * j + s) := by ring
      _ = _ := by rw [hN]
  have hpRead := Nat.div_add_mod (s * s + b) p
  have haRead := congrArg (fun t : ℕ => p * t) (Nat.div_add_mod z a)
  have hright : N * N + b = r + p * a * (z / a) := by
    dsimp only [r, z] at haRead ⊢
    nlinarith
  have hr : r < p * a := by
    have hrp := Nat.mod_lt (s * s + b) hp
    have hra := Nat.succ_le_of_lt (Nat.mod_lt z ha)
    have hmul := Nat.mul_le_mul_left p hra
    dsimp only [r]
    nlinarith
  change (N * N + b) % (p * a) = r
  rw [hright, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- Conditioned on a source strike, the deeper pulse is reread on the
integer cofactor rail. Only the two endpoint remainders disturb its
complete-period mass. -/
theorem prime_power_conditional_carry {p k L U : ℕ} (hLU : L ≤ U) :
    let D := p ^ k
    let a := L / p
    let b := U / p
    let hit := U / p ^ (k + 1) - L / p ^ (k + 1)
    D * hit + b % D = (b - a) + a % D := by
  intro D a b hit
  have hab : a ≤ b := Nat.div_le_div_right hLU
  have heq : hit = b / D - a / D := by
    dsimp [hit, D, a, b]
    rw [pow_succ', Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  have hq : a / D ≤ b / D := Nat.div_le_div_right hab
  have hqsub := congrArg (fun n : ℕ => D * n) (Nat.sub_add_cancel hq)
  have hsub := Nat.sub_add_cancel hab
  have ha := Nat.div_add_mod a D
  have hb := Nat.div_add_mod b D
  rw [heq]
  nlinarith

/-- Every two-factor projection of a sharp triprime has passed the
square-root cutoff. Its entire open shell has at most one odd quotient. -/
theorem sharp_triprime_pair_odd_quotient_unique {N q s r u v : ℕ}
    (hr : r ≤ N) (hx : N * N < q * s * r)
    (hu : u % 2 = 1) (hv : v % 2 = 1)
    (hU : q * s * u ≤ N * N + 2 * N) (hL : N * N < q * s * u)
    (hV : q * s * v ≤ N * N + 2 * N) (hL' : N * N < q * s * v) :
    N < q * s ∧ u = v := by
  have hpair : N < q * s := lt_of_not_ge fun h =>
    not_le_of_gt hx (Nat.mul_le_mul h hr)
  have horder : N * N ≤ N * N + 2 * N := Nat.le_add_right _ _
  refine ⟨hpair, near_band_half_shell_unique_odd_cofactor (N := 2 * N) ?_
    horder ?_ hu hv ⟨hL.le, hU⟩ ⟨hL'.le, hV⟩⟩
  · simpa using hpair
  · simp

/-- The incoming displacement and the multiplier stay on the same
factor ray when the exact scaled square identity is applied. -/
theorem scaled_square_shell_factor_ray (N offset p u a b D : ℤ)
    (hx : p * u = N ^ 2 + offset) :
    let δ := D - b * p
    let s := b * p + a * u - 2 * D
    let r := a * b * (N ^ 2 + offset) - D * D
    δ ^ 2 + s * δ - (D * s - r) = 0 ∧
      (s + 2 * D) ^ 2 - 4 * (a * b * (N ^ 2 + offset)) = (a * u - b * p) ^ 2 := by
  intro δ s r
  have h := multi_ray_scaled_reciprocal_shear_cancellation (N ^ 2 + offset) a b p u D D r 0 δ s hx
    (by dsimp [r]; ring) (by ring) (by dsimp [δ]; ring) (by dsimp [δ, s]; ring)
  simpa only [zero_add, add_zero, two_mul, add_assoc] using h

/-- Mirroring a triangular endpoint pair at a common physical address
requires the carry determined by the origin residue t. -/
theorem shared_endpoint_mirror_carry (lower upper m K t Q r : ℤ)
    (hE : lower + upper = m * K + t) (hx : lower = m * Q + r)
    (hr₀ : 0 ≤ r) (hr : r < m) (ht₀ : 0 ≤ t) (ht : t < m) :
    let carry : ℤ := if t < r then 1 else 0
    let ru := t - r + m * carry
    upper = m * (K - Q - carry) + ru ∧ 0 ≤ ru ∧ ru < m ∧
      r - ru = 2 * r - t - m * carry := by
  intro carry ru
  by_cases h : t < r
  · have hm := g4_reciprocal_carry_mirror_law (m * K) m K (lower - t) Q (r - t) rfl
      (by linarith) (by linarith) (by linarith)
    dsimp only [ru, carry]
    rw [ite_eq_left h]
    refine ⟨?_, by linarith [hm.2.1], by linarith [hm.2.2.1], by ring⟩
    linarith [hm.1]
  · have hle := le_of_not_gt h
    dsimp only [ru, carry]
    rw [ite_eq_right h]
    refine ⟨?_, by linarith, by linarith, by ring⟩
    simp only [mul_zero, add_zero, sub_zero]
    linarith

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
