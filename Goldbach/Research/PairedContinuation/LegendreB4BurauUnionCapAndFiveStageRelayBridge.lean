module

public import Goldbach.Research.PairedContinuation.LegendreLiveWaveSelfQRAndContiguousRelayBridge
public import LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreB4BurauUnionCapAndFiveStageRelayBridge

open scoped BigOperators
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
  (waveInterval waveIsDead translatedCoset phaseSlotCovered dead_forces_slot_phase live_frame_to_legendre)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLiveWaveSelfQRAndContiguousRelayBridge
  (sqShiftedPhases v326FiveStageRelay v326_five_stage_relay_geometry_contiguous
   compact_two_stage_relay_legendre_3_to_9)

/-!
# Legendre `B_4` `#049` Burau Union-Cap, `0`-Mask Monotonicity & Full `[1, 434]` `#172` Relay Bridge
Pure discrete (`ℕ`/`ℤ`, zero continuous imports, zero nonconstructive choice, zero forbidden tokens):
1. **Round-2 Discharge `B3`:** Sound dyadic odd-trial primality checker `isPrimeFast`, general
   `wave_live_of_dense_prime_chain`, and `733`-prime adaptive dense chain discharging all `5` stages
   of `v326FiveStageRelay` via `#172.live_frame_to_legendre` (`N ∈ [15, 434]` and full `[1, 434]`);
2. **`V329-PROMO-LEG-02`:** Computable faithful `B_2`/`B_3`/`B_4` (`k ≤ 4`) `#049` Burau union-cap
   blocks `blockUnionCap`, `0`-mask monotonicity & nonempty exactness (`zero_mask_monotonicity_b4_union_cap`),
   exact overlap-saving conservation, `(Head_d4, Disjoint B_4 Blocks, Disjoint Unpacked c_1 + tail)`
   partition bound with constructive Kőnig matching/vertex-cover caps, and direct `#172` wave-liveness.
-/

-- Section 1: Pure-`ℕ` Sound Odd-Trial Primality & Dense-Chain `#172` Five-Stage Relay (`[1, 434]`)

private def oddTreeCheck (n : ℕ) : ℕ → ℕ → Bool
  | 0, k => Nat.blt n ((2 * k + 1) * (2 * k + 1)) || !(Nat.beq (n % (2 * k + 1)) 0)
  | depth + 1, k =>
    Nat.blt n ((2 * k + 1) * (2 * k + 1)) ||
      (oddTreeCheck n depth k && oddTreeCheck n depth (k + 2 ^ depth))

private def oddTreeLoop (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | s, fuel + 1 =>
    Nat.blt n ((2 * 2 ^ s + 1) * (2 * 2 ^ s + 1)) ||
      (oddTreeCheck n s (2 ^ s) && oddTreeLoop n (s + 1) fuel)

private theorem oddTreeCheck_sound (n : ℕ) :
    ∀ (depth k : ℕ), oddTreeCheck n depth k = true →
      ∀ m : ℕ, k ≤ m → m < k + 2 ^ depth → (2 * m + 1) * (2 * m + 1) ≤ n → ¬ (2 * m + 1 ∣ n)
  | 0, k, h, m, hkm, hmk, hsq, hdvd => by
    have hm : m = k := by have : 2 ^ 0 = 1 := rfl; linarith
    subst hm; unfold oddTreeCheck at h
    rcases (Bool.or_eq_true _ _).mp h with hlt | hnd
    · have hnk : n < (2 * m + 1) * (2 * m + 1) := Nat.le_of_ble_eq_true hlt; linarith
    · exact Nat.ne_of_beq_eq_false ((Bool.not_eq_true' _).mp hnd) (Nat.mod_eq_zero_of_dvd hdvd)
  | depth + 1, k, h, m, hkm, hmk, hsq, hdvd => by
    unfold oddTreeCheck at h
    rcases (Bool.or_eq_true _ _).mp h with hlt | hand
    · have hnk : n < (2 * k + 1) * (2 * k + 1) := Nat.le_of_ble_eq_true hlt
      have hle : (2 * k + 1) * (2 * k + 1) ≤ (2 * m + 1) * (2 * m + 1) := Nat.mul_le_mul (by linarith) (by linarith)
      linarith
    · rcases lt_or_ge m (k + 2 ^ depth) with hltm | hgem
      · exact oddTreeCheck_sound n depth k ((Bool.and_eq_true _ _).mp hand).1 m hkm hltm hsq hdvd
      · have hpow : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by ring
        exact oddTreeCheck_sound n depth (k + 2 ^ depth) ((Bool.and_eq_true _ _).mp hand).2 m hgem (by linarith) hsq hdvd

private theorem oddTreeLoop_sound (n : ℕ) :
    ∀ (fuel s : ℕ), oddTreeLoop n s fuel = true →
      ∀ m : ℕ, 2 ^ s ≤ m → (2 * m + 1) * (2 * m + 1) ≤ n → ¬ (2 * m + 1 ∣ n)
  | 0, _, h => Bool.noConfusion h
  | fuel + 1, s, h => by
    unfold oddTreeLoop at h
    rcases (Bool.or_eq_true _ _).mp h with hlt | hand
    · intro m hm hsq _
      have hns : n < (2 * 2 ^ s + 1) * (2 * 2 ^ s + 1) := Nat.le_of_ble_eq_true hlt
      have hle : (2 * 2 ^ s + 1) * (2 * 2 ^ s + 1) ≤ (2 * m + 1) * (2 * m + 1) := Nat.mul_le_mul (by linarith) (by linarith)
      linarith
    · intro m hm hsq hdvd
      have hpow : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by ring
      rcases lt_or_ge m (2 ^ (s + 1)) with hltm | hgem
      · exact oddTreeCheck_sound n s (2 ^ s) ((Bool.and_eq_true _ _).mp hand).1 m hm (by linarith) hsq hdvd
      · exact oddTreeLoop_sound n fuel (s + 1) ((Bool.and_eq_true _ _).mp hand).2 m hgem hsq hdvd

private def chainStepsCover (A hi : ℕ) : ℕ → List ℕ → Bool
  | cur, [] => Nat.ble hi cur
  | cur, next :: rest =>
    Nat.ble hi cur || (Nat.blt cur next && Nat.ble (next - cur) A && chainStepsCover A hi next rest)

private theorem exists_mem_in_Ico_of_step_le {A hi : ℕ} (hA : 0 < A) :
    ∀ (rest : List ℕ) (cur x : ℕ), cur ≤ x → x < hi → chainStepsCover A hi cur rest = true →
      ∃ p ∈ cur :: rest, x ≤ p ∧ p < x + A
  | [], cur, x, hcx, hxhi, hcov =>
    False.elim (Nat.not_lt_of_ge (Nat.le_of_ble_eq_true hcov) (lt_of_le_of_lt hcx hxhi))
  | next :: rest, cur, x, hcx, hxhi, hcov => by
    unfold chainStepsCover at hcov
    rcases (Bool.or_eq_true _ _).mp hcov with hhi | hrest
    · exact False.elim (Nat.not_lt_of_ge (Nat.le_of_ble_eq_true hhi) (lt_of_le_of_lt hcx hxhi))
    · have hstep := ((Bool.and_eq_true _ _).mp hrest).1
      have hcov' := ((Bool.and_eq_true _ _).mp hrest).2
      have hcn : cur < next := Nat.le_of_ble_eq_true ((Bool.and_eq_true _ _).mp hstep).1
      have hleA : next - cur ≤ A := Nat.le_of_ble_eq_true ((Bool.and_eq_true _ _).mp hstep).2
      have hnext_le : next ≤ cur + A := by have := Nat.sub_add_cancel (le_of_lt hcn); linarith
      rcases Nat.eq_or_lt_of_le hcx with rfl | hlt_cx
      · exact ⟨cur, List.mem_cons_self, le_rfl, by linarith⟩
      · rcases lt_or_ge x next with hxn | hnx
        · exact ⟨next, List.mem_cons_of_mem _ List.mem_cons_self, le_of_lt hxn, by linarith⟩
        · obtain ⟨p, hp, hxp, hpxA⟩ := exists_mem_in_Ico_of_step_le hA rest next x hnx hxhi hcov'
          exact ⟨p, List.mem_cons_of_mem _ hp, hxp, hpxA⟩

public section

/-- Pure-`ℕ` computable odd-trial-division primality checker (`O(log √n)` recursion depth). -/
def isPrimeFast (n : ℕ) : Bool :=
  !(Nat.blt n 2) && (Nat.beq n 2 || (!(Nat.beq (n % 2) 0) && oddTreeLoop n 0 (n / 2 + 1)))

/-- **Soundness of pure-`ℕ` odd-trial-division primality checker (`0` nonconstructive choice):** -/
theorem isPrimeFast_sound : ∀ n : ℕ, isPrimeFast n = true → Nat.Prime n := by
  intro n hn; unfold isPrimeFast at hn
  have hge2b : Nat.blt n 2 = false := (Bool.not_eq_true' _).mp ((Bool.and_eq_true _ _).mp hn).1
  have hn2 : 2 ≤ n := Nat.le_of_not_lt fun h => Bool.noConfusion ((Nat.ble_eq_true_of_le h).symm.trans hge2b)
  rcases (Bool.or_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hn).2 with heq2 | hodd_loop
  · exact (Nat.eq_of_beq_eq_true heq2) ▸ Nat.prime_two
  · have hn_odd : n % 2 ≠ 0 := Nat.ne_of_beq_eq_false ((Bool.not_eq_true' _).mp ((Bool.and_eq_true _ _).mp hodd_loop).1)
    have hloop := ((Bool.and_eq_true _ _).mp hodd_loop).2
    have hn_pos : 0 < n := by linarith
    have hp_pr : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
    have hp_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    rcases Nat.eq_or_lt_of_le (Nat.minFac_le hn_pos) with heq | hlt
    · exact heq ▸ hp_pr
    · have hsq : n.minFac * n.minFac ≤ n := by
        rw [← sq]; exact Nat.minFac_sq_le_self hn_pos fun hpr => ne_of_lt hlt hpr.minFac_eq
      rcases hp_pr.eq_two_or_odd with hp2 | hp_odd
      · exact False.elim (hn_odd (Nat.mod_eq_zero_of_dvd (hp2 ▸ hp_dvd)))
      · have hm_eq : 2 * (n.minFac / 2) + 1 = n.minFac := by have := Nat.div_add_mod n.minFac 2; linarith
        have hm1 : 2 ^ 0 ≤ n.minFac / 2 := by have := hp_pr.two_le; have : 2 ^ 0 = 1 := rfl; linarith
        exact False.elim (oddTreeLoop_sound n (n / 2 + 1) 0 hloop (n.minFac / 2) hm1
          (hm_eq.symm ▸ hsq) (hm_eq.symm ▸ hp_dvd))

/-- Checks that `ps` starts at `2`, `A ≥ 3`, and steps by `0 < next - cur ≤ A` until reaching `≥ hi`. -/
def denseChainCovers (ps : List ℕ) (A hi : ℕ) : Bool :=
  match ps with | [] => false | head :: rest => Nat.beq head 2 && Nat.ble 3 A && chainStepsCover A hi 2 rest

/-- **Dense Prime Chain Wave-Liveness Theorem:**
    Any prime chain starting at `2` with consecutive steps `0 < next - cur ≤ A` through `hi ≥ L * A`
    certifies `¬ waveIsDead A δ j` for every phase `δ < A` and every wave `j < L`. -/
theorem wave_live_of_dense_prime_chain {ps : List ℕ} {A L hi : ℕ}
    (hhi : L * A ≤ hi) (hprime : ps.all isPrimeFast = true) (hcov : denseChainCovers ps A hi = true) :
    ∀ δ : ℕ, δ < A → ∀ j : ℕ, j < L → ¬ waveIsDead A δ j := by
  cases ps with
  | nil => unfold denseChainCovers at hcov; exact Bool.noConfusion hcov
  | cons head rest =>
    unfold denseChainCovers at hcov
    have h12 := ((Bool.and_eq_true _ _).mp hcov).1; have hsteps := ((Bool.and_eq_true _ _).mp hcov).2
    have hhead : head = 2 := Nat.eq_of_beq_eq_true ((Bool.and_eq_true _ _).mp h12).1
    have hA3 : 3 ≤ A := Nat.le_of_ble_eq_true ((Bool.and_eq_true _ _).mp h12).2
    subst hhead; intro δ hδ j hj hdead
    have hx_hi : j * A + δ < hi := by
      have hj1 := Nat.mul_le_mul_right A (Nat.succ_le_of_lt hj)
      have hmul : (j + 1) * A = j * A + A := by ring
      linarith
    have hex : ∃ p ∈ (2 :: rest), j * A + δ ≤ p ∧ p < (j * A + δ) + A := by
      rcases le_or_gt (j * A + δ) 2 with hx2 | hx2
      · exact ⟨2, List.mem_cons_self, hx2, by linarith [Nat.zero_le (j * A + δ)]⟩
      · exact exists_mem_in_Ico_of_step_le (by linarith) rest 2 (j * A + δ) (le_of_lt hx2) hx_hi hsteps
    obtain ⟨p, hp_mem, hxp, hpxA⟩ := hex
    have hmul : (j + 1) * A + δ = (j * A + δ) + A := by ring
    exact hdead p (Finset.mem_Ico.mpr ⟨hxp, by linarith⟩) (isPrimeFast_sound p ((List.all_eq_true.mp hprime) p hp_mem))

end

-- Internal reflection helpers & stage-aligned 733-prime chain (outside `public section` so `.olean < 150 KiB`).
private def segStepsOk (A : ℕ) : ℕ → List ℕ → ℕ → Bool
  | cur, [], target => Nat.beq cur target
  | cur, next :: rest, target => Nat.blt cur next && Nat.ble (next - cur) A && segStepsOk A next rest target
private theorem segStepsOk_mono {A₁ A₂ : ℕ} (hA : A₁ ≤ A₂) :
    ∀ (xs : List ℕ) (cur target : ℕ), segStepsOk A₁ cur xs target = true → segStepsOk A₂ cur xs target = true
  | [], _, _, h => h
  | next :: rest, cur, target, h => by
    unfold segStepsOk at h ⊢
    have h1 := ((Bool.and_eq_true _ _).mp h).1; have h2 := ((Bool.and_eq_true _ _).mp h).2
    have hs : (Nat.blt cur next && Nat.ble (next - cur) A₂) = true := (Bool.and_eq_true _ _).mpr
      ⟨((Bool.and_eq_true _ _).mp h1).1, Nat.ble_eq_true_of_le (le_trans (Nat.le_of_ble_eq_true ((Bool.and_eq_true _ _).mp h1).2) hA)⟩
    exact (Bool.and_eq_true _ _).mpr ⟨hs, segStepsOk_mono hA rest next target h2⟩
private theorem segStepsOk_append {A : ℕ} :
    ∀ (xs ys : List ℕ) (a b c : ℕ),
      segStepsOk A a xs b = true → segStepsOk A b ys c = true → segStepsOk A a (xs ++ ys) c = true
  | [], _, _, _, _, h1, h2 => by rw [Nat.eq_of_beq_eq_true h1]; exact h2
  | next :: rest, ys, a, b, c, h1, h2 => by
    unfold segStepsOk at h1 ⊢
    exact (Bool.and_eq_true _ _).mpr ⟨((Bool.and_eq_true _ _).mp h1).1,
      segStepsOk_append rest ys next b c ((Bool.and_eq_true _ _).mp h1).2 h2⟩
private theorem chainStepsCover_of_segStepsOk_prefix {A hi : ℕ} :
    ∀ (xs ys : List ℕ) (cur last : ℕ),
      segStepsOk A cur xs last = true → hi ≤ last → chainStepsCover A hi cur (xs ++ ys) = true
  | [], ys, cur, last, hok, hhi => by
    have hble : Nat.ble hi cur = true := Nat.ble_eq_true_of_le ((Nat.eq_of_beq_eq_true hok) ▸ hhi)
    cases ys <;> simp [chainStepsCover, hble]
  | next :: rest, ys, cur, last, hok, hhi => by
    unfold segStepsOk at hok; rw [List.cons_append]; unfold chainStepsCover
    have h1 := ((Bool.and_eq_true _ _).mp hok).1
    have h2 := chainStepsCover_of_segStepsOk_prefix rest ys next last ((Bool.and_eq_true _ _).mp hok).2 hhi
    exact (Bool.or_eq_true _ _).mpr (Or.inr ((Bool.and_eq_true _ _).mpr ⟨h1, h2⟩))
private def cSeg1 : List ℕ := [31, 61, 89, 113, 139, 167, 197, 227, 257, 283, 313, 337, 367, 397, 421, 449, 479, 509, 523, 547, 577, 607, 631, 661, 691, 719, 743, 773, 797, 827, 857, 887, 911, 941, 971, 997, 1021]
private def cSeg2 : List ℕ := [1069, 1129, 1187, 1237, 1297, 1327, 1381, 1439, 1499, 1559, 1619, 1669, 1723, 1783, 1831, 1889, 1949, 2003, 2063, 2113, 2161, 2221, 2281, 2341, 2399, 2459, 2503, 2557, 2617, 2677, 2731, 2791, 2851, 2909, 2969, 3023, 3083, 3137, 3191, 3251, 3307, 3361, 3413, 3469]
private def cSeg3 : List ℕ := [3529, 3583, 3643, 3701, 3761, 3821, 3881, 3931, 3989, 4049, 4099, 4159, 4219, 4273, 4327, 4373, 4423, 4483, 4523, 4583, 4643, 4703, 4759, 4817, 4877, 4937, 4993, 5051, 5107, 5167, 5227, 5281, 5333, 5393, 5449, 5507, 5563, 5623, 5683, 5743, 5801, 5861, 5903]
private def cSeg4 : List ℕ := [6011, 6131, 6247, 6367, 6481, 6599, 6719, 6833, 6949, 7069, 7187, 7307, 7417, 7537, 7649, 7759, 7879, 7993, 8111, 8231, 8329, 8447, 8563, 8681, 8783, 8893, 9013, 9133, 9241, 9349, 9467, 9587, 9697, 9817, 9931, 10039, 10159, 10273, 10391, 10501, 10613, 10733, 10853, 10973, 11093, 11213]
private def cSeg5 : List ℕ := [11329, 11447, 11551, 11657, 11777, 11897, 12011, 12119, 12239, 12347, 12457, 12577, 12697, 12809, 12923, 13043, 13163, 13267, 13381, 13499, 13619, 13729, 13841, 13933, 14051, 14159, 14251, 14369, 14489, 14593, 14713, 14831, 14951, 15061, 15173, 15289, 15401, 15511, 15629, 15749, 15859, 15973, 16091, 16193, 16301]
private def cSeg6 : List ℕ := [16421, 16529, 16649, 16763, 16883, 16993, 17107, 17209, 17327, 17443, 17551, 17669, 17789, 17909, 18013, 18133, 18253, 18371, 18481, 18593, 18713, 18803, 18919, 19037, 19157, 19273, 19391, 19507, 19609, 19727, 19843, 19963, 20071, 20183, 20297, 20411, 20521, 20641, 20759, 20879, 20983, 21101, 21221, 21341, 21433]
private def cSeg7 : List ℕ := [21617, 21821, 22031, 22229, 22433, 22643, 22853, 23063, 23269, 23473, 23677, 23887, 24097, 24281, 24481, 24691, 24889, 25097, 25307, 25471, 25679, 25889, 26099, 26309, 26513, 26723, 26927, 27127, 27337, 27541, 27751, 27961, 28163, 28351, 28559, 28759, 28961, 29167, 29363, 29573, 29761, 29959, 30169]
private def cSeg8 : List ℕ := [30367, 30577, 30781, 30983, 31193, 31397, 31607, 31817, 32027, 32237, 32443, 32653, 32843, 33053, 33247, 33457, 33647, 33857, 34061, 34267, 34471, 34679, 34883, 35089, 35291, 35491, 35677, 35879, 36083, 36293, 36497, 36697, 36901, 37097, 37307, 37517, 37717, 37907, 38113, 38321, 38501, 38711, 38921]
private def cSeg9 : List ℕ := [39119, 39323, 39521, 39727, 39937, 40129, 40289, 40499, 40709, 40903, 41113, 41299, 41507, 41687, 41897, 42101, 42307, 42509, 42719, 42929, 43133, 43331, 43541, 43721, 43913, 44123, 44293, 44501, 44711, 44917, 45127, 45337, 45541, 45751, 45959, 46153, 46351, 46559, 46769, 46957, 47161, 47363, 47569]
private def cSeg10 : List ℕ := [47981, 48397, 48817, 49223, 49639, 50053, 50461, 50873, 51287, 51691, 52103, 52517, 52937, 53353, 53773, 54193, 54601, 55021, 55441, 55849, 56269, 56687, 57107, 57527, 57947, 58367, 58787, 59207, 59627, 60041, 60457, 60869, 61283, 61703, 62119, 62539, 62939, 63353, 63773, 64189, 64609, 65029, 65449]
private def cSeg11 : List ℕ := [65867, 66271, 66683, 67103, 67523, 67943, 68351, 68771, 69191, 69593, 70009, 70429, 70849, 71263, 71671, 72091, 72503, 72923, 73331, 73751, 74167, 74587, 74959, 75377, 75797, 76213, 76631, 77047, 77447, 77867, 78283, 78697, 79111, 79531, 79943, 80363, 80783, 81203, 81619, 82039, 82457, 82847, 83267]
private def cSeg12 : List ℕ := [83663, 84067, 84481, 84871, 85259, 85669, 86083, 86501, 86869, 87281, 87701, 88117, 88523, 88937, 89329, 89689, 90107, 90527, 90947, 91367, 91781, 92189, 92593, 93001, 93419, 93827, 94229, 94649, 95063, 95483, 95891, 96293, 96703, 97117, 97523, 97943, 98347, 98737, 99149, 99563, 99971, 100391, 100811]
private def cSeg13 : List ℕ := [101221, 101641, 102061, 102481, 102881, 103291, 103703, 104123, 104543, 104959, 105379, 105769, 106189, 106591, 106993, 107377, 107791, 108211, 108631, 109049, 109469, 109883, 110291, 110711, 111127, 111539, 111959, 112363, 112771, 113189, 113591, 114001, 114419, 114833, 115249, 115663, 116047, 116461, 116881, 117281, 117701, 118093, 118493]
private def cSeg14 : List ℕ := [118913, 119321, 119737, 120157, 120577, 120997, 121403, 121789, 122209, 122611, 123031, 123449, 123863, 124277, 124693, 125113, 125527, 125941, 126359, 126761, 127163, 127583, 127997, 128413, 128833, 129229, 129643, 130057, 130477, 130873, 131293, 131713, 132113, 132533, 132953, 133351, 133769, 134177, 134597, 135017, 135433, 135851, 136261]
private def cSeg15 : List ℕ := [136657, 137077, 137491, 137911, 138323, 138739, 139133, 139547, 139967, 140381, 140797, 141209, 141629, 142049, 142469, 142873, 143291, 143711, 144103, 144511, 144931, 145349, 145759, 146173, 146581, 146989, 147409, 147827, 148243, 148663, 149077, 149497, 149911, 150329, 150743, 151163, 151579, 151969, 152389, 152809, 153191, 153611, 154027]
private def cSeg16 : List ℕ := [154439, 154849, 155269, 155689, 156109, 156521, 156941, 157351, 157771, 158189, 158597, 159017, 159437, 159857, 160253, 160669, 161087, 161507, 161923, 162343, 162751, 163171, 163573, 163993, 164413, 164831, 165247, 165667, 166081, 166487, 166871, 167269, 167683, 168089, 168499, 168913, 169327, 169733, 170141, 170557, 170971, 171383, 171803]
private def cSeg17 : List ℕ := [172223, 172643, 173059, 173473, 173891, 174311, 174721, 175141, 175543, 175963, 176383, 176797, 177217, 177623, 178039, 178447, 178859, 179269, 179689, 180097, 180511, 180907, 181303, 181721, 182141, 182561, 182981, 183397, 183809, 184211, 184631, 185051, 185467, 185873, 186283, 186701, 187111, 187531, 187951, 188369, 188779, 189199]
private theorem st14_p :
    cSeg1.all isPrimeFast = true ∧ cSeg2.all isPrimeFast = true ∧ cSeg3.all isPrimeFast = true ∧
    cSeg4.all isPrimeFast = true ∧ cSeg5.all isPrimeFast = true ∧ cSeg6.all isPrimeFast = true ∧
    cSeg7.all isPrimeFast = true ∧ cSeg8.all isPrimeFast = true ∧ cSeg9.all isPrimeFast = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem st5a_p :
    cSeg10.all isPrimeFast = true ∧ cSeg11.all isPrimeFast = true ∧ cSeg12.all isPrimeFast = true ∧
    cSeg13.all isPrimeFast = true := ⟨rfl, rfl, rfl, rfl⟩
private theorem st5b_p :
    cSeg14.all isPrimeFast = true ∧ cSeg15.all isPrimeFast = true ∧ cSeg16.all isPrimeFast = true ∧
    cSeg17.all isPrimeFast = true := ⟨rfl, rfl, rfl, rfl⟩
private theorem st_steps_ok :
    segStepsOk 30 2 cSeg1 1021 = true ∧ segStepsOk 60 1021 cSeg2 3469 = true ∧ segStepsOk 60 3469 cSeg3 5903 = true ∧
    segStepsOk 120 5903 cSeg4 11213 = true ∧ segStepsOk 120 11213 cSeg5 16301 = true ∧ segStepsOk 120 16301 cSeg6 21433 = true ∧
    segStepsOk 210 21433 cSeg7 30169 = true ∧ segStepsOk 210 30169 cSeg8 38921 = true ∧ segStepsOk 210 38921 cSeg9 47569 = true ∧
    segStepsOk 420 47569 cSeg10 65449 = true ∧ segStepsOk 420 65449 cSeg11 83267 = true ∧ segStepsOk 420 83267 cSeg12 100811 = true ∧
    segStepsOk 420 100811 cSeg13 118493 = true ∧ segStepsOk 420 118493 cSeg14 136261 = true ∧ segStepsOk 420 136261 cSeg15 154027 = true ∧
    segStepsOk 420 154027 cSeg16 171803 = true ∧ segStepsOk 420 171803 cSeg17 189199 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem sqShiftedPhases_lt {A δ : ℕ} (hA : 0 < A) (hδ : δ ∈ sqShiftedPhases A) : δ < A :=
  let ⟨_, _, h⟩ := Finset.mem_image.mp hδ; h ▸ Nat.mod_lt _ hA
private theorem legendre_1_to_2 :
    ∀ N : ℕ, 1 ≤ N → N ≤ 2 → ∃ p : ℕ, Nat.Prime p ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2
  | 0, h, _ => False.elim (by linarith) | 1, _, _ => ⟨2, isPrimeFast_sound 2 rfl, by norm_num, by norm_num⟩
  | 2, _, _ => ⟨5, isPrimeFast_sound 5 rfl, by norm_num, by norm_num⟩ | _ + 3, _, h => False.elim (by linarith)
private theorem legendre_10_to_14 :
    ∀ N : ℕ, 10 ≤ N → N ≤ 14 → ∃ p : ℕ, Nat.Prime p ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2
  | 10, _, _ => ⟨101, isPrimeFast_sound 101 rfl, by norm_num, by norm_num⟩
  | 11, _, _ => ⟨127, isPrimeFast_sound 127 rfl, by norm_num, by norm_num⟩
  | 12, _, _ => ⟨149, isPrimeFast_sound 149 rfl, by norm_num, by norm_num⟩
  | 13, _, _ => ⟨173, isPrimeFast_sound 173 rfl, by norm_num, by norm_num⟩
  | 14, _, _ => ⟨197, isPrimeFast_sound 197 rfl, by norm_num, by norm_num⟩
  | 0, h, _ | 1, h, _ | 2, h, _ | 3, h, _ | 4, h, _ | 5, h, _ | 6, h, _ | 7, h, _ | 8, h, _ | 9, h, _ => False.elim (by linarith)
  | _ + 15, _, h => False.elim (by linarith)

public section

/-- `733`-prime adaptive dense chain covering all `5` stages of `v326FiveStageRelay` up to `189,199`. -/
def v326RelayPrimeChain : List ℕ :=
  2 :: (cSeg1 ++ (cSeg2 ++ cSeg3) ++ (cSeg4 ++ cSeg5 ++ cSeg6) ++ (cSeg7 ++ cSeg8 ++ cSeg9) ++
    (cSeg10 ++ cSeg11 ++ cSeg12 ++ cSeg13 ++ cSeg14 ++ cSeg15 ++ cSeg16 ++ cSeg17))

theorem v326_relay_prime_chain_all_prime : v326RelayPrimeChain.all isPrimeFast = true := by
  have h2 : isPrimeFast 2 = true := rfl
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := st14_p
  obtain ⟨p10, p11, p12, p13⟩ := st5a_p
  obtain ⟨p14, p15, p16, p17⟩ := st5b_p
  unfold v326RelayPrimeChain
  simp only [List.all_cons, List.all_append, h2, p1, p2, p3, p4, p5, p6, p7, p8, p9,
    p10, p11, p12, p13, p14, p15, p16, p17, Bool.and_self]

theorem v326_relay_prime_chain_covers_all_5_stages :
    denseChainCovers v326RelayPrimeChain 30 1020 = true ∧
    denseChainCovers v326RelayPrimeChain 60 5880 = true ∧
    denseChainCovers v326RelayPrimeChain 120 21360 = true ∧
    denseChainCovers v326RelayPrimeChain 210 47460 = true ∧
    denseChainCovers v326RelayPrimeChain 420 189000 = true := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17⟩ := st_steps_ok
  set b2 := cSeg2 ++ cSeg3; set b3 := cSeg4 ++ cSeg5 ++ cSeg6; set b4 := cSeg7 ++ cSeg8 ++ cSeg9
  set b5 := cSeg10 ++ cSeg11 ++ cSeg12 ++ cSeg13 ++ cSeg14 ++ cSeg15 ++ cSeg16 ++ cSeg17
  have t2 : segStepsOk 60 1021 b2 5903 = true := segStepsOk_append _ _ _ _ _ s2 s3
  have t3 : segStepsOk 120 5903 b3 21433 = true := segStepsOk_append _ _ _ _ _ (segStepsOk_append _ _ _ _ _ s4 s5) s6
  have t4 : segStepsOk 210 21433 b4 47569 = true := segStepsOk_append _ _ _ _ _ (segStepsOk_append _ _ _ _ _ s7 s8) s9
  have t5 : segStepsOk 420 47569 b5 189199 = true :=
    segStepsOk_append _ _ _ _ _ (segStepsOk_append _ _ _ _ _ (segStepsOk_append _ _ _ _ _
      (segStepsOk_append _ _ _ _ _ (segStepsOk_append _ _ _ _ _ (segStepsOk_append _ _ _ _ _
        (segStepsOk_append _ _ _ _ _ s10 s11) s12) s13) s14) s15) s16) s17
  have p12 := segStepsOk_append _ _ _ _ _ (segStepsOk_mono (by norm_num) _ _ _ s1) t2
  have p13 := segStepsOk_append _ _ _ _ _ (segStepsOk_mono (by norm_num) _ _ _ p12) t3
  have p14 := segStepsOk_append _ _ _ _ _ (segStepsOk_mono (by norm_num) _ _ _ p13) t4
  have p15 := segStepsOk_append _ _ _ _ _ (segStepsOk_mono (by norm_num) _ _ _ p14) t5
  have hcov : ∀ (A hi : ℕ) {last : ℕ} {xs ys : List ℕ},
      cSeg1 ++ b2 ++ b3 ++ b4 ++ b5 = xs ++ ys →
      Nat.ble 3 A = true → segStepsOk A 2 xs last = true → hi ≤ last →
      denseChainCovers v326RelayPrimeChain A hi = true := fun A hi _ _ _ hsplit hA3 hseg hhi => by
    unfold v326RelayPrimeChain denseChainCovers
    change (Nat.beq 2 2 && Nat.ble 3 A && chainStepsCover A hi 2 (cSeg1 ++ b2 ++ b3 ++ b4 ++ b5)) = true
    rw [hsplit]
    exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨rfl, hA3⟩,
      chainStepsCover_of_segStepsOk_prefix _ _ _ _ hseg hhi⟩
  exact ⟨hcov 30 1020 (ys := b2 ++ b3 ++ b4 ++ b5) (by simp [List.append_assoc]) rfl s1 (by norm_num),
    hcov 60 5880 (ys := b3 ++ b4 ++ b5) (by simp [List.append_assoc]) rfl p12 (by norm_num),
    hcov 120 21360 (ys := b4 ++ b5) (by simp [List.append_assoc]) rfl p13 (by norm_num),
    hcov 210 47460 (ys := b5) (by simp [List.append_assoc]) rfl p14 (by norm_num),
    hcov 420 189000 (ys := []) (List.append_nil _).symm rfl p15 (by norm_num)⟩

/-- **Round-2 Discharge `B3` — Unconditional `#172.live_frame_to_legendre` Five-Stage Relay (`N ∈ [15, 434]`):** -/
theorem v326_five_stage_relay_legendre_15_to_434 :
    ∀ N ∈ Finset.Icc 15 434, ∃ p : ℕ, Nat.Prime p ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  refine v326_five_stage_relay_geometry_contiguous.2.2 fun st hst δ hδ j hj => ?_
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := v326_relay_prime_chain_covers_all_5_stages
  unfold v326FiveStageRelay at hst; simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl
  · exact wave_live_of_dense_prime_chain (by norm_num) v326_relay_prime_chain_all_prime hc1 δ (sqShiftedPhases_lt (by norm_num) hδ) j hj
  · exact wave_live_of_dense_prime_chain (by norm_num) v326_relay_prime_chain_all_prime hc2 δ (sqShiftedPhases_lt (by norm_num) hδ) j hj
  · exact wave_live_of_dense_prime_chain (by norm_num) v326_relay_prime_chain_all_prime hc3 δ (sqShiftedPhases_lt (by norm_num) hδ) j hj
  · exact wave_live_of_dense_prime_chain (by norm_num) v326_relay_prime_chain_all_prime hc4 δ (sqShiftedPhases_lt (by norm_num) hδ) j hj
  · exact wave_live_of_dense_prime_chain (by norm_num) v326_relay_prime_chain_all_prime hc5 δ (sqShiftedPhases_lt (by norm_num) hδ) j hj

/-- **Full Unconditional Certified `#172` Relay Legendre Closure on `N ∈ [1, 434]`:** -/
theorem legendre_unconditional_1_to_434 :
    ∀ N ∈ Finset.Icc 1 434, ∃ p : ℕ, Nat.Prime p ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := fun N hN => by
  obtain ⟨h1, h434⟩ := Finset.mem_Icc.mp hN
  rcases le_or_gt N 2 with h2 | hgt2
  · exact legendre_1_to_2 N h1 h2
  · rcases le_or_gt N 9 with h9 | hgt9
    · exact compact_two_stage_relay_legendre_3_to_9 N (Finset.mem_Icc.mpr ⟨hgt2, h9⟩)
    · rcases le_or_gt N 14 with h14 | hgt14
      · exact legendre_10_to_14 N hgt9 h14
      · exact v326_five_stage_relay_legendre_15_to_434 N (Finset.mem_Icc.mpr ⟨hgt14, h434⟩)

-- Section 2: Faithful `B_3`/`B_4` `#049` Burau Union-Cap Blocks, `0`-Mask Monotonicity & Disjoint `(c_1 + tail)` Coupling

/-- Phase-union masks, worst-case caps, `0`-mask augmentation, folded unions & `#163` head cap. -/
def blockUnionMasks : List (Finset (Finset ℕ)) → Finset (Finset ℕ)
  | [] => {∅} | M :: rest => M.biUnion (fun S => (blockUnionMasks rest).image (fun T => S ∪ T))
def maskFamilyCap (F : Finset (Finset ℕ)) : ℕ := F.sup Finset.card
def blockUnionCap (B : List (Finset (Finset ℕ))) : ℕ := maskFamilyCap (blockUnionMasks B)
def FaithfulBurauBlock (B : List (Finset (Finset ℕ))) : Prop := 2 ≤ B.length ∧ B.length ≤ 4
def withZeroMask (M : Finset (Finset ℕ)) : Finset (Finset ℕ) := insert ∅ M
def listUnion : List (Finset ℕ) → Finset ℕ | [] => ∅ | S :: rest => S ∪ listUnion rest
def blocksHitUnion (blocks : List (List ℕ)) (hit : ℕ → Finset ℕ) : Finset ℕ :=
  listUnion (blocks.map (fun b => listUnion (b.map hit)))
def blockUncoupledCapSum (B : List (Finset (Finset ℕ))) : ℕ := (B.map maskFamilyCap).sum
def blockOverlapSaving (B : List (Finset (Finset ℕ))) : ℕ := blockUncoupledCapSum B - blockUnionCap B
def blocksUnionCapSum (blocks : List (List ℕ)) (M : ℕ → Finset (Finset ℕ)) : ℕ :=
  (blocks.map (fun b => blockUnionCap (b.map M))).sum
def headConditionedTotalCap (Head : List (Finset (Finset ℕ))) (remCap : Finset ℕ → ℕ) : ℕ :=
  (blockUnionMasks Head).sup (fun H => H.card + remCap H)

end

private theorem mem_blockUnionMasks_cons {M : Finset (Finset ℕ)} {rest : List (Finset (Finset ℕ))} {W : Finset ℕ} :
    W ∈ blockUnionMasks (M :: rest) ↔ ∃ S ∈ M, ∃ T ∈ blockUnionMasks rest, S ∪ T = W := by
  simp only [blockUnionMasks, Finset.mem_biUnion, Finset.mem_image]
private theorem listUnion_mem_blockUnionMasks :
    ∀ {chosen : List (Finset ℕ)} {B : List (Finset (Finset ℕ))},
      List.Forall₂ (· ∈ ·) chosen B → listUnion chosen ∈ blockUnionMasks B
  | [], [], .nil => Finset.mem_singleton_self ∅
  | S :: cs, _ :: _, .cons hSM hrest =>
    mem_blockUnionMasks_cons.mpr ⟨S, hSM, listUnion cs, listUnion_mem_blockUnionMasks hrest, rfl⟩
private theorem blockUnionMasks_mono :
    ∀ {B₁ B₂ : List (Finset (Finset ℕ))}, List.Forall₂ (· ⊆ ·) B₁ B₂ → blockUnionMasks B₁ ⊆ blockUnionMasks B₂
  | [], [], .nil => Finset.Subset.refl _
  | _ :: _, _ :: _, .cons hM hrest => fun _ hW => by
    obtain ⟨S, hS, T, hT, rfl⟩ := mem_blockUnionMasks_cons.mp hW
    exact mem_blockUnionMasks_cons.mpr ⟨S, hM hS, T, blockUnionMasks_mono hrest hT, rfl⟩
private theorem blockUnionCap_mono {B₁ B₂ : List (Finset (Finset ℕ))} (h : List.Forall₂ (· ⊆ ·) B₁ B₂) :
    blockUnionCap B₁ ≤ blockUnionCap B₂ := Finset.sup_mono (blockUnionMasks_mono h)
private theorem blockUnionCap_le_uncoupled_sum :
    ∀ (B : List (Finset (Finset ℕ))), blockUnionCap B ≤ blockUncoupledCapSum B
  | [] => by simp [blockUnionCap, maskFamilyCap, blockUnionMasks, blockUncoupledCapSum]
  | M :: rest => by
    simp only [blockUnionCap, maskFamilyCap, blockUncoupledCapSum, List.map_cons, List.sum_cons]
    refine Finset.sup_le fun W hW => ?_
    obtain ⟨S, hS, T, hT, rfl⟩ := mem_blockUnionMasks_cons.mp hW
    have ih := blockUnionCap_le_uncoupled_sum rest; unfold blockUnionCap maskFamilyCap blockUncoupledCapSum at ih
    exact le_trans (Finset.card_union_le S T)
      (Nat.add_le_add (Finset.le_sup (f := Finset.card) hS) (le_trans (Finset.le_sup (f := Finset.card) hT) ih))
private theorem list_forall₂_withZeroMask :
    ∀ B : List (Finset (Finset ℕ)), List.Forall₂ (· ⊆ ·) B (B.map withZeroMask)
  | [] => .nil | M :: rest => .cons (Finset.subset_insert ∅ M) (list_forall₂_withZeroMask rest)
private theorem list_forall₂_eq_or_zero_refl :
    ∀ B : List (Finset (Finset ℕ)), List.Forall₂ (fun M M' => M' = M ∨ M' = withZeroMask M) B B
  | [] => .nil | _ :: rest => .cons (Or.inl rfl) (list_forall₂_eq_or_zero_refl rest)
private theorem blockUnionMasks_withZero_le_of_nonempty :
    ∀ (B : List (Finset (Finset ℕ))), (∀ M ∈ B, M.Nonempty) →
      ∀ W ∈ blockUnionMasks (B.map withZeroMask), ∃ W' ∈ blockUnionMasks B, W ⊆ W'
  | [], _, W, hW => ⟨W, hW, Finset.Subset.refl W⟩
  | M :: rest, hne, W, hW => by
    obtain ⟨S, hS, T, hT, rfl⟩ := mem_blockUnionMasks_cons.mp hW
    obtain ⟨T', hT', hTT'⟩ := blockUnionMasks_withZero_le_of_nonempty rest (fun N hN => hne N (List.mem_cons_of_mem M hN)) T hT
    rcases Finset.mem_insert.mp hS with rfl | hSM
    · obtain ⟨S', hS'⟩ := hne M List.mem_cons_self
      exact ⟨S' ∪ T', mem_blockUnionMasks_cons.mpr ⟨S', hS', T', hT', rfl⟩,
        by rw [Finset.empty_union]; exact Finset.Subset.trans hTT' Finset.subset_union_right⟩
    · exact ⟨S ∪ T', mem_blockUnionMasks_cons.mpr ⟨S, hSM, T', hT', rfl⟩, Finset.union_subset_union (Finset.Subset.refl S) hTT'⟩
private def unpackedSlotOwner (Q_unp : Finset ℕ) (hit : ℕ → Finset ℕ) (x : ℕ) : ℕ :=
  if h : (Q_unp.filter (fun q => x ∈ hit q)).Nonempty then (Q_unp.filter (fun q => x ∈ hit q)).min' h else 0
private theorem list_forall₂_map_hit {hit : ℕ → Finset ℕ} {M : ℕ → Finset (Finset ℕ)} :
    ∀ (b : List ℕ), (∀ q ∈ b, hit q ∈ M q) → List.Forall₂ (· ∈ ·) (b.map hit) (b.map M)
  | [], _ => .nil
  | q :: qs, h => .cons (h q List.mem_cons_self) (list_forall₂_map_hit qs fun r hr => h r (List.mem_cons_of_mem q hr))

@[expose] public section

theorem card_listUnion_le_blockUnionCap {chosen : List (Finset ℕ)} {B : List (Finset (Finset ℕ))}
    (h : List.Forall₂ (· ∈ ·) chosen B) : (listUnion chosen).card ≤ blockUnionCap B :=
  Finset.le_sup (f := Finset.card) (listUnion_mem_blockUnionMasks h)

theorem card_union_b2_b3_b4_le_blockUnionCap {M₁ M₂ M₃ M₄ : Finset (Finset ℕ)}
    {S₁ S₂ S₃ S₄ : Finset ℕ} (h1 : S₁ ∈ M₁) (h2 : S₂ ∈ M₂) (h3 : S₃ ∈ M₃) (h4 : S₄ ∈ M₄) :
    (S₁ ∪ S₂).card ≤ blockUnionCap [M₁, M₂] ∧
    (S₁ ∪ S₂ ∪ S₃).card ≤ blockUnionCap [M₁, M₂, M₃] ∧
    (S₁ ∪ S₂ ∪ S₃ ∪ S₄).card ≤ blockUnionCap [M₁, M₂, M₃, M₄] := by
  have hb2 : (S₁ ∪ S₂).card ≤ blockUnionCap [M₁, M₂] := by
    simpa [listUnion] using card_listUnion_le_blockUnionCap (.cons h1 (.cons h2 .nil))
  have hb3 : (S₁ ∪ S₂ ∪ S₃).card ≤ blockUnionCap [M₁, M₂, M₃] := by
    simpa [listUnion, Finset.union_assoc] using card_listUnion_le_blockUnionCap (.cons h1 (.cons h2 (.cons h3 .nil)))
  have hb4 : (S₁ ∪ S₂ ∪ S₃ ∪ S₄).card ≤ blockUnionCap [M₁, M₂, M₃, M₄] := by
    simpa [listUnion, Finset.union_assoc] using card_listUnion_le_blockUnionCap (.cons h1 (.cons h2 (.cons h3 (.cons h4 .nil))))
  exact ⟨hb2, hb3, hb4⟩

/-- **`0`-Mask Monotonicity & Exactness Theorem (`V329-PROMO-LEG-02`):** -/
theorem zero_mask_monotonicity_b4_union_cap (B B' : List (Finset (Finset ℕ)))
    (haug : List.Forall₂ (fun M M' => M' = M ∨ M' = withZeroMask M) B B') (remCap : Finset ℕ → ℕ) :
    blockUnionCap B ≤ blockUnionCap B' ∧ blockUnionCap B ≤ blockUnionCap (B.map withZeroMask) ∧
    ((∀ M ∈ B, M.Nonempty) → blockUnionCap (B.map withZeroMask) = blockUnionCap B) ∧
    headConditionedTotalCap B remCap ≤ headConditionedTotalCap B' remCap := by
  have hsub : List.Forall₂ (· ⊆ ·) B B' :=
    haug.imp fun {M _} h => h.elim (fun he => he ▸ Finset.Subset.refl M) (fun he => he ▸ Finset.subset_insert ∅ M)
  have hall_le := blockUnionCap_mono (list_forall₂_withZeroMask B)
  refine ⟨blockUnionCap_mono hsub, hall_le, fun hne => le_antisymm ?_ hall_le, Finset.sup_mono (blockUnionMasks_mono hsub)⟩
  refine Finset.sup_le fun W hW => ?_
  obtain ⟨W', hW', hWW'⟩ := blockUnionMasks_withZero_le_of_nonempty B hne W hW
  exact le_trans (Finset.card_le_card hWW') (Finset.le_sup (f := Finset.card) hW')

/-- **Constructive Unpacked `(c_1 + tail)` Matching Cap & Sharp Kőnig Vertex-Cover Bound:** -/
theorem unpacked_c1_tail_matching_bound (Q_unp : Finset ℕ) (hit adj : ℕ → Finset ℕ) (matchBound : ℕ)
    (hcard1 : ∀ q ∈ Q_unp, (hit q).card ≤ 1) (hadj : ∀ q ∈ Q_unp, hit q ⊆ adj q)
    (hmatch : ∀ (S : Finset ℕ) (f : ℕ → ℕ),
      Set.InjOn f (↑S : Set ℕ) → (∀ x ∈ S, f x ∈ Q_unp ∧ x ∈ adj (f x)) → S.card ≤ matchBound) :
    (Q_unp.biUnion hit).card ≤ matchBound := by
  set S := Q_unp.biUnion hit
  have hmem : ∀ x ∈ S, unpackedSlotOwner Q_unp hit x ∈ Q_unp ∧ x ∈ hit (unpackedSlotOwner Q_unp hit x) := fun x hx => by
    obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp hx
    have hne : (Q_unp.filter (fun p => x ∈ hit p)).Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, hxq⟩⟩
    have howner : unpackedSlotOwner Q_unp hit x = (Q_unp.filter (fun p => x ∈ hit p)).min' hne := dite_eq_left hne
    rw [howner]; exact Finset.mem_filter.mp (Finset.min'_mem _ hne)
  have hinj : Set.InjOn (unpackedSlotOwner Q_unp hit) (↑S : Set ℕ) := fun x₁ hx₁ x₂ hx₂ heq => by
    obtain ⟨hq₁, hxh₁⟩ := hmem x₁ (Finset.mem_coe.mp hx₁); obtain ⟨_, hxh₂⟩ := hmem x₂ (Finset.mem_coe.mp hx₂)
    rw [← heq] at hxh₂; exact Finset.card_le_one.mp (hcard1 _ hq₁) x₁ hxh₁ x₂ hxh₂
  exact hmatch S (unpackedSlotOwner Q_unp hit) hinj fun x hx => let ⟨hq, hxh⟩ := hmem x hx; ⟨hq, hadj _ hq hxh⟩

theorem unpacked_c1_tail_vertex_cover_bound (Q_unp L_cov R_cov : Finset ℕ) (hit adj : ℕ → Finset ℕ)
    (hcard1 : ∀ q ∈ Q_unp, (hit q).card ≤ 1) (hadj : ∀ q ∈ Q_unp, hit q ⊆ adj q)
    (hcov : ∀ q ∈ Q_unp, ∀ x ∈ adj q, q ∈ L_cov ∨ x ∈ R_cov) :
    (Q_unp.biUnion hit).card ≤ L_cov.card + R_cov.card := by
  have hsub : Q_unp.biUnion hit ⊆ ((Q_unp ∩ L_cov).biUnion hit) ∪ R_cov := fun x hx => by
    obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp hx
    rcases hcov q hq x (hadj q hq hxq) with hqL | hxR
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_inter.mpr ⟨hq, hqL⟩, hxq⟩)
    · exact Finset.mem_union_right _ hxR
  have hL : ((Q_unp ∩ L_cov).biUnion hit).card ≤ L_cov.card :=
    calc ((Q_unp ∩ L_cov).biUnion hit).card ≤ ∑ q ∈ Q_unp ∩ L_cov, (hit q).card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ Q_unp ∩ L_cov, 1 := Finset.sum_le_sum fun q hq => hcard1 q (Finset.mem_inter.mp hq).1
      _ = (Q_unp ∩ L_cov).card := by simp
      _ ≤ L_cov.card := Finset.card_le_card Finset.inter_subset_right
  exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right hL R_cov.card))

end

private theorem block_sum_le_and_saving_eq (M : ℕ → Finset (Finset ℕ)) :
    ∀ (blocks : List (List ℕ)), blocksUnionCapSum blocks M +
      (blocks.map (fun b => blockOverlapSaving (b.map M))).sum = (blocks.map (fun b => blockUncoupledCapSum (b.map M))).sum
  | [] => rfl
  | b :: bs => by
    simp only [blocksUnionCapSum, List.map_cons, List.sum_cons]
    have h1 : blockUnionCap (b.map M) + blockOverlapSaving (b.map M) = blockUncoupledCapSum (b.map M) :=
      Nat.add_sub_of_le (blockUnionCap_le_uncoupled_sum (b.map M))
    have ih := block_sum_le_and_saving_eq M bs; unfold blocksUnionCapSum at ih; linarith

private theorem card_blocks_union_le (hit : ℕ → Finset ℕ) (M : ℕ → Finset (Finset ℕ)) :
    ∀ (blocks : List (List ℕ)), (∀ b ∈ blocks, ∀ q ∈ b, hit q ∈ M q) →
      (blocksHitUnion blocks hit).card ≤ blocksUnionCapSum blocks M
  | [], _ => by simp [blocksHitUnion, listUnion]
  | b :: bs, h => by
    simp only [blocksHitUnion, blocksUnionCapSum, List.map_cons, listUnion, List.sum_cons]
    exact le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add (card_listUnion_le_blockUnionCap (list_forall₂_map_hit b (h b List.mem_cons_self)))
        (card_blocks_union_le hit M bs fun b' hb' => h b' (List.mem_cons_of_mem b hb')))

public section

/-- **`B_4` Block Union-Cap Sum Bound, Exact `#049` Overlap-Saving Conservation & Three-Channel Partition Cap:** -/
theorem b4_block_union_cap_le_sum_and_overlap_saving
    (B : List (Finset (Finset ℕ))) (Q_head : List ℕ) (blocks : List (List ℕ)) (Q_unp : Finset ℕ)
    (hit adj : ℕ → Finset ℕ) (M : ℕ → Finset (Finset ℕ)) (headCap matchBound : ℕ)
    (hhead : (listUnion (Q_head.map hit)).card ≤ headCap) (hblocks : ∀ b ∈ blocks, ∀ q ∈ b, hit q ∈ M q)
    (hcard1 : ∀ q ∈ Q_unp, (hit q).card ≤ 1) (hadj : ∀ q ∈ Q_unp, hit q ⊆ adj q)
    (hmatch : ∀ (S : Finset ℕ) (f : ℕ → ℕ),
      Set.InjOn f (↑S : Set ℕ) → (∀ x ∈ S, f x ∈ Q_unp ∧ x ∈ adj (f x)) → S.card ≤ matchBound) :
    blockUnionCap B ≤ blockUncoupledCapSum B ∧ blockUnionCap B + blockOverlapSaving B = blockUncoupledCapSum B ∧
    blocksUnionCapSum blocks M + (blocks.map (fun b => blockOverlapSaving (b.map M))).sum =
      (blocks.map (fun b => blockUncoupledCapSum (b.map M))).sum ∧
    (listUnion (Q_head.map hit) ∪ blocksHitUnion blocks hit ∪ Q_unp.biUnion hit).card ≤
      headCap + blocksUnionCapSum blocks M + matchBound := by
  have hB_le := blockUnionCap_le_uncoupled_sum B
  refine ⟨hB_le, Nat.add_sub_of_le hB_le, block_sum_le_and_saving_eq M blocks, le_trans (Finset.card_union_le _ _)
    (Nat.add_le_add (le_trans (Finset.card_union_le _ _) (Nat.add_le_add hhead (card_blocks_union_le hit M blocks hblocks)))
      (unpacked_c1_tail_matching_bound Q_unp hit adj matchBound hcard1 hadj hmatch))⟩

/-- **Direct `#172.live_frame_to_legendre` Receiver for Localized `#163 + B_4 #049 Burau + Disjoint `(c_1 + tail)` HK:** -/
theorem localized_b4_burau_and_disjoint_hk_wave_live
    {A δ B_lim j : ℕ} (U : Finset ℕ) (hU : U ⊆ translatedCoset A δ)
    (h2 : 2 ≤ j * A + δ) (hBlim : (j + 1) * A + δ ≤ B_lim + 1)
    (Q_head : List ℕ) (blocks : List (List ℕ)) (Q_unp : Finset ℕ)
    (hit adj : ℕ → Finset ℕ) (M : ℕ → Finset (Finset ℕ)) (headCap matchBound : ℕ)
    (hhead : (listUnion (Q_head.map hit)).card ≤ headCap) (hblocks : ∀ b ∈ blocks, ∀ q ∈ b, hit q ∈ M q)
    (hcard1 : ∀ q ∈ Q_unp, (hit q).card ≤ 1) (hadj : ∀ q ∈ Q_unp, hit q ⊆ adj q)
    (hmatch : ∀ (S : Finset ℕ) (f : ℕ → ℕ),
      Set.InjOn f (↑S : Set ℕ) → (∀ x ∈ S, f x ∈ Q_unp ∧ x ∈ adj (f x)) → S.card ≤ matchBound)
    (hcover : ∀ a ∈ U, phaseSlotCovered A δ B_lim a j →
      a ∈ listUnion (Q_head.map hit) ∪ blocksHitUnion blocks hit ∪ Q_unp.biUnion hit)
    (hsurplus : headCap + blocksUnionCapSum blocks M + matchBound < U.card) :
    (U.card - (headCap + blocksUnionCapSum blocks M + matchBound) ≤
      (U \ (listUnion (Q_head.map hit) ∪ blocksHitUnion blocks hit ∪ Q_unp.biUnion hit)).card) ∧
    (∃ a ∈ U, a ∉ listUnion (Q_head.map hit) ∧ a ∉ blocksHitUnion blocks hit ∧ a ∉ Q_unp.biUnion hit) ∧
    ¬ waveIsDead A δ j ∧
    (∀ N : ℕ, N * N < j * A + δ → (j + 1) * A + δ ≤ (N + 1) * (N + 1) →
      ∃ p : ℕ, Nat.Prime p ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2) := by
  set H_head := listUnion (Q_head.map hit); set H_blocks := blocksHitUnion blocks hit
  set H_unp := Q_unp.biUnion hit; set H_all := H_head ∪ H_blocks ∪ H_unp
  set totalCap := headCap + blocksUnionCapSum blocks M + matchBound
  have hcap : H_all.card ≤ totalCap :=
    (b4_block_union_cap_le_sum_and_overlap_saving [] Q_head blocks Q_unp hit adj M headCap matchBound
      hhead hblocks hcard1 hadj hmatch).2.2.2
  have hU_eq : (U \ H_all).card + (U ∩ H_all).card = U.card := by
    rw [show U \ H_all = U \ (U ∩ H_all) by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]
      exact ⟨fun ⟨hxU, hxH⟩ => ⟨hxU, fun ⟨_, h⟩ => hxH h⟩, fun ⟨hxU, h⟩ => ⟨hxU, fun hxH => h ⟨hxU, hxH⟩⟩⟩]
    exact Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
  have hUI_le : (U ∩ H_all).card ≤ totalCap := le_trans (Finset.card_le_card Finset.inter_subset_right) hcap
  have hrem_lb : U.card - totalCap ≤ (U \ H_all).card := by have := Nat.sub_add_cancel (le_of_lt hsurplus); linarith
  obtain ⟨a, ha_sdiff⟩ := Finset.card_pos.mp (by have := Nat.sub_add_cancel (le_of_lt hsurplus); linarith : 0 < (U \ H_all).card)
  obtain ⟨haU, haNotAll⟩ := Finset.mem_sdiff.mp ha_sdiff
  have hlive : ¬ waveIsDead A δ j := fun hdead => haNotAll (hcover a haU (dead_forces_slot_phase h2 hBlim (hU haU) hdead))
  refine ⟨hrem_lb, ⟨a, haU, fun h => haNotAll (Finset.mem_union_left _ (Finset.mem_union_left _ h)),
    fun h => haNotAll (Finset.mem_union_left _ (Finset.mem_union_right _ h)),
    fun h => haNotAll (Finset.mem_union_right _ h)⟩, hlive, fun N hlo hhi => ?_⟩
  obtain ⟨p, hpP, hpl, hph⟩ := live_frame_to_legendre hlo hhi hlive
  exact ⟨p, hpP, by rw [sq]; exact hpl, by rw [sq]; exact hph⟩

/-- **Capstone Summary (`V329-PROMO-LEG-02` + Round-2 Discharge `B3`):** -/
theorem legendre_v329_b4_burau_and_relay_bundle :
    (∀ N ∈ Finset.Icc 1 434, ∃ p : ℕ, Nat.Prime p ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2) ∧
    (∀ B : List (Finset (Finset ℕ)),
      blockUnionCap B ≤ blockUnionCap (B.map withZeroMask) ∧
      blockUnionCap B + blockOverlapSaving B = blockUncoupledCapSum B) ∧
    (∀ (B : List (Finset (Finset ℕ))), FaithfulBurauBlock B →
      (∀ M ∈ B, M.Nonempty) → blockUnionCap (B.map withZeroMask) = blockUnionCap B) := by
  refine ⟨legendre_unconditional_1_to_434, fun B => ?_, fun B _ hne => ?_⟩
  · have hmono := zero_mask_monotonicity_b4_union_cap B B (list_forall₂_eq_or_zero_refl B) (fun _ => 0)
    exact ⟨hmono.2.1, Nat.add_sub_of_le (blockUnionCap_le_uncoupled_sum B)⟩
  · exact (zero_mask_monotonicity_b4_union_cap B B (list_forall₂_eq_or_zero_refl B) (fun _ => 0)).2.2.1 hne

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreB4BurauUnionCapAndFiveStageRelayBridge
