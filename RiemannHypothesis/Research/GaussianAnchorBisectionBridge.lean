module
public import RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge
public import RiemannHypothesis.Research.ImaginaryCoordinateGridAndWaveShearBridge
public import RiemannHypothesis.Research.ImaginaryCubePhaseFTDMAndExactFlickerBridge
public import RiemannHypothesis.Research.ImaginaryPrimePulseGeneratorBridge
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Tactic.Linarith
set_option autoImplicit false
namespace ExactFlickerTheorem.RiemannHypothesis.Research.GaussianAnchorBisectionBridge
@[expose] public section
open scoped Classical
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryCoordinateGridAndWaveShearBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryPrimePulseGeneratorBridge
-- SECTION 1: PLACEMENT PRIMARY `V = (1 + i) W`, VORONOI LIFT & HALF-STEP LAW
def gaussAnchorDouble (W : GaussInt) : GaussInt := ⟨1, 1⟩ * W
theorem gaussAnchorDouble_normSq (W : GaussInt) : gaussNormSq (gaussAnchorDouble W) = 2 * gaussNormSq W := by
  unfold gaussAnchorDouble; rw [gaussNormSq_mul]; unfold gaussNormSq; dsimp only; ring
private lemma one_plus_i_ne_zero : (⟨1, 1⟩ : GaussInt) ≠ 0 := fun h => by have := congrArg GaussInt.re h; norm_num at this
theorem gaussAnchorDouble_ne_zero {W : GaussInt} (hW : W ≠ 0) : gaussAnchorDouble W ≠ 0 := mul_ne_zero one_plus_i_ne_zero hW
def gaussDoubleLiftSlot (W a : GaussInt) (b : Bool) : GaussInt := voronoiResidue (gaussAnchorDouble W) (if b then a + W else a)
def gaussDoubleLiftCoord (W a : GaussInt) (b : Bool) : GaussGridCoord (gaussAnchorDouble W) := toGaussGridCoord (gaussAnchorDouble W) (if b then a + W else a)
theorem gaussDoubleLiftCoord_reconstruct {W : GaussInt} (hW : W ≠ 0) (a : GaussInt) (b : Bool) :
    ofGaussGridCoord (gaussDoubleLiftCoord W a b) = if b then a + W else a := ofGaussGridCoord_toGaussGridCoord (gaussAnchorDouble_ne_zero hW) _
theorem gaussDoubleLiftCoord_slot_eq {W : GaussInt} (hW : W ≠ 0) (a : GaussInt) (b : Bool) :
    (gaussDoubleLiftCoord W a b).r_slot = gaussDoubleLiftSlot W a b := by
  unfold gaussDoubleLiftCoord gaussDoubleLiftSlot toGaussGridCoord voronoiResidue; rw [dite_eq_right (gaussAnchorDouble_ne_zero hW)]
private lemma int_mod_two_cases (x : ℤ) : x % 2 = 0 ∨ x % 2 = 1 := by
  have h0 := Int.emod_nonneg x (by norm_num : (2 : ℤ) ≠ 0); have h1 := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 2)
  rcases lt_or_eq_of_le h0 with hgt | heq <;> [exact Or.inr (le_antisymm (by linarith) (Int.add_one_le_of_lt hgt)); exact Or.inl heq.symm]
private lemma bPulseGauss_eq_of_dvd_iff {π₁ π₂ α₁ α₂ : GaussInt} (h₁ : π₁ ≠ 0) (h₂ : π₂ ≠ 0) (hiff : π₁ ∣ α₁ ↔ π₂ ∣ α₂) :
    bPulseGauss π₁ α₁ = bPulseGauss π₂ α₂ := by
  rcases bPulseGauss_eq_zero_or_one h₁ (α := α₁) with h0 | h1
  · rw [h0, eq_comm, bPulseGauss_eq_zero_iff_not_dvd h₂]; exact fun hd => (bPulseGauss_eq_zero_iff_not_dvd h₁).mp h0 (hiff.mpr hd)
  · rw [h1, eq_comm, bPulseGauss_eq_one_iff_dvd h₂]; exact hiff.mp ((bPulseGauss_eq_one_iff_dvd h₁).mp h1)
private lemma bPulseGauss_shift_dvd {π α β : GaussInt} (hπ : π ≠ 0) (hd : π ∣ α - β) : bPulseGauss π α = bPulseGauss π β := by
  rcases hd with ⟨c, hc⟩; exact bPulseGauss_eq_of_dvd_iff hπ hπ ⟨fun ⟨k, hk⟩ => ⟨k - c, by linear_combination hk - hc⟩, fun ⟨k, hk⟩ => ⟨k + c, by linear_combination hk + hc⟩⟩
private lemma dvd_one_plus_i_iff (z : GaussInt) : (⟨1, 1⟩ : GaussInt) ∣ z ↔ 2 ∣ (z.re + z.im) :=
  ⟨fun ⟨⟨u, v⟩, hq⟩ => ⟨u, by have hre := congrArg GaussInt.re hq; have him := congrArg GaussInt.im hq; simp only [gauss_mul_re, gauss_mul_im] at hre him; linarith⟩,
   fun ⟨u, hu⟩ => ⟨⟨u, z.im - u⟩, by ext <;> [ (simp only [gauss_mul_re]; linarith); (simp only [gauss_mul_im]; linarith) ]⟩⟩
theorem bPulseGauss_ramified_iff_even (z : GaussInt) : bPulseGauss ⟨1, 1⟩ z = 1 ↔ (z.re + z.im) % 2 = 0 := by
  rw [bPulseGauss_eq_one_iff_dvd one_plus_i_ne_zero, dvd_one_plus_i_iff, Int.dvd_iff_emod_eq_zero]
private lemma bPulseGauss_ramified_add_eq_one {z w : GaussInt} (hnd : ¬ ((⟨1, 1⟩ : GaussInt) ∣ w)) :
    bPulseGauss ⟨1, 1⟩ z + bPulseGauss ⟨1, 1⟩ (z + w) = 1 := by
  have hw2 : (w.re + w.im) % 2 = 1 := by rcases int_mod_two_cases (w.re + w.im) with h0 | h1 <;> [exact False.elim (hnd ((dvd_one_plus_i_iff w).mpr (Int.dvd_of_emod_eq_zero h0))); exact h1]
  have heq : (z + w).re + (z + w).im = (z.re + z.im) + (w.re + w.im) := by simp only [gauss_add_re, gauss_add_im]; ring
  rcases int_mod_two_cases (z.re + z.im) with hz0 | hz1
  · have hzw : ((z + w).re + (z + w).im) % 2 = 1 := by rw [heq, Int.add_emod, hz0, hw2]; norm_num
    rw [(bPulseGauss_ramified_iff_even z).mpr hz0, (bPulseGauss_eq_zero_iff_not_dvd one_plus_i_ne_zero).mpr fun hd => by
      have := (bPulseGauss_ramified_iff_even (z + w)).mp ((bPulseGauss_eq_one_iff_dvd one_plus_i_ne_zero).mpr hd); linarith]; norm_num
  · have hzw : ((z + w).re + (z + w).im) % 2 = 0 := by rw [heq, Int.add_emod, hz1, hw2]; norm_num
    rw [(bPulseGauss_ramified_iff_even (z + w)).mpr hzw, (bPulseGauss_eq_zero_iff_not_dvd one_plus_i_ne_zero).mpr fun hd => by
      have := (bPulseGauss_ramified_iff_even z).mp ((bPulseGauss_eq_one_iff_dvd one_plus_i_ne_zero).mpr hd); linarith]; norm_num

theorem gaussDoubleLiftSlot_injOn {W : GaussInt} (hW : W ≠ 0) :
    ∀ p₁ ∈ (voronoiTileFinset W) ×ˢ ({false, true} : Finset Bool), ∀ p₂ ∈ (voronoiTileFinset W) ×ˢ ({false, true} : Finset Bool),
    gaussDoubleLiftSlot W p₁.1 p₁.2 = gaussDoubleLiftSlot W p₂.1 p₂.2 → p₁ = p₂ := by
  rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq; dsimp only at heq; rw [Finset.mem_product] at hp₁ hp₂
  rcases (voronoiResidue_eq_iff_dvd_sub (gaussAnchorDouble_ne_zero hW)).mp heq with ⟨q, hq⟩; unfold gaussAnchorDouble at hq
  have hW_diff : W ∣ a₁ - a₂ := by
    have h1 : W ∣ (if b₁ then a₁ + W else a₁) - a₁ := by cases b₁ <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp only [↓reduceIte]; ring⟩]
    have h2 : W ∣ (if b₂ then a₂ + W else a₂) - a₂ := by cases b₂ <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp only [↓reduceIte]; ring⟩]
    rcases h1 with ⟨k1, hk1⟩; rcases h2 with ⟨k2, hk2⟩; exact ⟨⟨1, 1⟩ * q - k1 + k2, by linear_combination hq - hk1 + hk2⟩
  have ha_eq : a₁ = a₂ := by have hv := (voronoiResidue_eq_iff_dvd_sub hW).mpr hW_diff; rwa [voronoiResidue_eq_self_of_mem hW hp₁.1, voronoiResidue_eq_self_of_mem hW hp₂.1] at hv
  subst ha_eq
  have hno21 : ∀ s : GaussInt, gaussNormSq s = 1 → (⟨1, 1⟩ : GaussInt) * q = s → False := fun s hs hqs => by
    have hns := congrArg gaussNormSq hqs; rw [gaussNormSq_mul] at hns; have h11 : gaussNormSq ⟨1, 1⟩ = 2 := by unfold gaussNormSq; norm_num
    exact absurd (Int.le_of_dvd (by norm_num : (0 : ℤ) < 1) ⟨gaussNormSq q, by rw [h11, hs] at hns; exact hns.symm⟩) (by norm_num)
  cases b₁ <;> cases b₂
  · rfl
  · exact False.elim (hno21 (-1) (by unfold gaussNormSq; norm_num) (mul_left_cancel₀ hW (by
      have hsub : (if false then a₁ + W else a₁) - (if true then a₁ + W else a₁) = -W := by simp only [Bool.false_eq_true, ↓reduceIte]; ring
      linear_combination -hq + hsub)))
  · exact False.elim (hno21 1 (by unfold gaussNormSq; norm_num) (mul_left_cancel₀ hW (by
      have hsub : (if true then a₁ + W else a₁) - (if false then a₁ + W else a₁) = W := by simp only [Bool.false_eq_true, ↓reduceIte]; ring
      linear_combination -hq + hsub)))
  · rfl
theorem voronoiTileFinset_anchorDouble_eq {W : GaussInt} (hW : W ≠ 0) :
    voronoiTileFinset (gaussAnchorDouble W) = ((voronoiTileFinset W) ×ˢ ({false, true} : Finset Bool)).image (fun p => gaussDoubleLiftSlot W p.1 p.2) := by
  have hV := gaussAnchorDouble_ne_zero hW; ext z; constructor
  · intro hz; rw [Finset.mem_image]; set a := voronoiResidue W z; have ha := voronoiResidue_mem_voronoiTileFinset hW z
    rcases (voronoiResidue_eq_iff_dvd_sub hW).mp (voronoiResidue_self hW) with ⟨q0, hq0⟩; set q := -q0; have hza : z - a = W * q := by dsimp only [q]; linear_combination -hq0
    rcases int_mod_two_cases (q.re + q.im) with h0 | h1
    · refine ⟨(a, false), Finset.mem_product.mpr ⟨ha, by simp⟩, ?_⟩; unfold gaussDoubleLiftSlot; simp only [Bool.false_eq_true, ↓reduceIte]
      rcases (dvd_one_plus_i_iff q).mpr (Int.dvd_of_emod_eq_zero h0) with ⟨k, hk⟩
      have heq := (voronoiResidue_eq_iff_dvd_sub hV).mpr ⟨-k, by unfold gaussAnchorDouble; calc a - z = -(W * q) := by linear_combination -hza
        _ = ⟨1, 1⟩ * W * (-k) := by rw [hk]; ring⟩; rwa [voronoiResidue_eq_self_of_mem hV hz] at heq
    · refine ⟨(a, true), Finset.mem_product.mpr ⟨ha, by simp⟩, ?_⟩; unfold gaussDoubleLiftSlot; simp only [↓reduceIte]
      have h2q : 2 ∣ ((q - 1).re + (q - 1).im) := ⟨(q.re + q.im) / 2, by have := Int.mul_ediv_add_emod (q.re + q.im) 2; simp only [gauss_sub_re, gauss_one_re, gauss_sub_im, gauss_one_im, sub_zero]; linarith⟩
      rcases (dvd_one_plus_i_iff (q - 1)).mpr h2q with ⟨k, hk⟩
      have heq := (voronoiResidue_eq_iff_dvd_sub hV).mpr ⟨-k, by unfold gaussAnchorDouble; calc (a + W) - z = -(W * (q - 1)) := by linear_combination -hza
        _ = ⟨1, 1⟩ * W * (-k) := by rw [hk]; ring⟩; rwa [voronoiResidue_eq_self_of_mem hV hz] at heq
  · intro hz; rcases Finset.mem_image.mp hz with ⟨⟨a, b⟩, _, rfl⟩; exact voronoiResidue_mem_voronoiTileFinset hV _
theorem sum_voronoiTile_anchorDouble {W : GaussInt} (hW : W ≠ 0) (f : GaussInt → ℤ) :
    ∑ z ∈ voronoiTileFinset (gaussAnchorDouble W), f z = ∑ a ∈ voronoiTileFinset W, (f (gaussDoubleLiftSlot W a false) + f (gaussDoubleLiftSlot W a true)) := by
  rw [voronoiTileFinset_anchorDouble_eq hW, Finset.sum_image (gaussDoubleLiftSlot_injOn hW), Finset.sum_product]
  exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_insert (by simp), Finset.sum_singleton]
def gaussCharPhaseNum (V k z : GaussInt) : ℤ := (k * gaussConj V * z).re
theorem gaussCharPhaseNum_halfStep {W : GaussInt} (hW : W ≠ 0) (k a : GaussInt) :
    ∃ m : ℤ, gaussCharPhaseNum (gaussAnchorDouble W) k (gaussDoubleLiftSlot W a true) - gaussCharPhaseNum (gaussAnchorDouble W) k (gaussDoubleLiftSlot W a false) =
      (k.re + k.im) * gaussNormSq W + m * gaussNormSq (gaussAnchorDouble W) := by
  set V := gaussAnchorDouble W; have hV := gaussAnchorDouble_ne_zero hW; unfold gaussDoubleLiftSlot; simp only [↓reduceIte, Bool.false_eq_true]
  rcases (voronoiResidue_eq_iff_dvd_sub hV).mp (voronoiResidue_self (α := a + W) hV) with ⟨q1, hq1⟩
  rcases (voronoiResidue_eq_iff_dvd_sub hV).mp (voronoiResidue_self (α := a) hV) with ⟨q2, hq2⟩
  have hdiff : voronoiResidue V (a + W) - voronoiResidue V a = W + V * (q1 - q2) := by linear_combination hq1 - hq2
  have hVV : V * gaussConj V = ⟨gaussNormSq V, 0⟩ := by ext <;> (simp only [gauss_mul_re, gauss_mul_im, gaussConj, gaussNormSq]; ring)
  have hWW : W * gaussConj W = ⟨gaussNormSq W, 0⟩ := by ext <;> (simp only [gauss_mul_re, gauss_mul_im, gaussConj, gaussNormSq]; ring)
  have hCV : gaussConj V = ⟨1, -1⟩ * gaussConj W := by dsimp only [V]; unfold gaussAnchorDouble; rw [gaussConj_mul]; congr 1
  refine ⟨(k * (q1 - q2)).re, ?_⟩; unfold gaussCharPhaseNum
  rw [show (k * gaussConj V * voronoiResidue V (a + W)).re - (k * gaussConj V * voronoiResidue V a).re =
      (k * gaussConj V * (voronoiResidue V (a + W) - voronoiResidue V a)).re by simp only [gauss_mul_re, gauss_sub_re, gauss_sub_im]; ring, hdiff, mul_add]
  have h1 : (k * gaussConj V * W).re = (k.re + k.im) * gaussNormSq W := by rw [hCV, show k * (⟨1, -1⟩ * gaussConj W) * W = (k * ⟨1, -1⟩) * (W * gaussConj W) by ring, hWW]; simp only [gauss_mul_re, gauss_mul_im]; ring
  have h2 : (k * gaussConj V * (V * (q1 - q2))).re = (k * (q1 - q2)).re * gaussNormSq V := by rw [show k * gaussConj V * (V * (q1 - q2)) = (k * (q1 - q2)) * (V * gaussConj V) by ring, hVV]; simp only [gauss_mul_re, gauss_mul_im]; ring
  simp only [gauss_add_re]; rw [h1, h2]
noncomputable def gaussModeSpectrum (V : GaussInt) (f : GaussInt → ℤ) (k : GaussInt) : ZMod (gaussNormSq V).toNat →₀ ℤ :=
  ∑ z ∈ voronoiTileFinset V, Finsupp.single ((gaussCharPhaseNum V k z : ℤ) : ZMod (gaussNormSq V).toNat) (f z)
private lemma finsupp_sum_apply {α ι : Type} (s : Finset ι) (f : ι → (α →₀ ℤ)) (m : α) : (∑ i ∈ s, f i) m = ∑ i ∈ s, f i m := by
  induction s using Finset.induction_on with | empty => simp | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
private lemma gaussModeSpectrum_cast_halfStep {W : GaussInt} (hW : W ≠ 0) (k a : GaussInt) :
    let V := gaussAnchorDouble W; let N := (gaussNormSq V).toNat; let M := (gaussNormSq W).toNat
    ((k.re + k.im) % 2 = 0 → ((gaussCharPhaseNum V k (gaussDoubleLiftSlot W a true) : ℤ) : ZMod N) = ((gaussCharPhaseNum V k (gaussDoubleLiftSlot W a false) : ℤ) : ZMod N)) ∧
    ((k.re + k.im) % 2 ≠ 0 → ((gaussCharPhaseNum V k (gaussDoubleLiftSlot W a true) : ℤ) : ZMod N) = ((gaussCharPhaseNum V k (gaussDoubleLiftSlot W a false) : ℤ) : ZMod N) + (M : ZMod N)) ∧
    (M : ZMod N) + (M : ZMod N) = 0 := by
  dsimp only; have hW_pos := (gaussNormSq_pos_iff W).mpr hW; have hV_ns := gaussAnchorDouble_normSq W
  have hN_cast : ((gaussNormSq (gaussAnchorDouble W)).toNat : ℤ) = gaussNormSq (gaussAnchorDouble W) := Int.toNat_of_nonneg (by linarith)
  have hM_cast : ((gaussNormSq W).toNat : ℤ) = gaussNormSq W := Int.toNat_of_nonneg hW_pos.le
  have hNM : (gaussNormSq (gaussAnchorDouble W)).toNat = 2 * (gaussNormSq W).toNat := by exact_mod_cast (by linarith : ((gaussNormSq (gaussAnchorDouble W)).toNat : ℤ) = 2 * ((gaussNormSq W).toNat : ℤ))
  have hZ0 : (gaussNormSq (gaussAnchorDouble W) : ZMod (gaussNormSq (gaussAnchorDouble W)).toNat) = 0 := by rw [← hN_cast]; exact_mod_cast ZMod.natCast_self (gaussNormSq (gaussAnchorDouble W)).toNat
  obtain ⟨m, hm⟩ := gaussCharPhaseNum_halfStep hW k a
  have hdz : ((gaussCharPhaseNum (gaussAnchorDouble W) k (gaussDoubleLiftSlot W a true) : ℤ) : ZMod (gaussNormSq (gaussAnchorDouble W)).toNat) -
      ((gaussCharPhaseNum (gaussAnchorDouble W) k (gaussDoubleLiftSlot W a false) : ℤ) : ZMod (gaussNormSq (gaussAnchorDouble W)).toNat) =
      (((k.re + k.im) * gaussNormSq W : ℤ) : ZMod (gaussNormSq (gaussAnchorDouble W)).toNat) := by
    rw [← Int.cast_sub, hm]; push_cast; rw [hZ0, mul_zero, add_zero]
  refine ⟨fun hev => ?_, fun hodd => ?_, by rw [← Nat.cast_add, ← two_mul, ← hNM, ZMod.natCast_self]⟩
  · rcases Int.dvd_of_emod_eq_zero hev with ⟨c, hc⟩; rw [show (k.re + k.im) * gaussNormSq W = c * gaussNormSq (gaussAnchorDouble W) by rw [hc, hV_ns]; ring, Int.cast_mul, hZ0, mul_zero] at hdz; exact sub_eq_zero.mp hdz
  · rcases int_mod_two_cases (k.re + k.im) with h0 | h1
    · exact False.elim (hodd h0)
    · have hdm := Int.mul_ediv_add_emod (k.re + k.im) 2; rw [h1] at hdm
      rw [show (k.re + k.im) * gaussNormSq W = ((gaussNormSq W).toNat : ℤ) + ((k.re + k.im) / 2) * gaussNormSq (gaussAnchorDouble W) by rw [hM_cast, hV_ns]; linear_combination -gaussNormSq W * hdm,
        Int.cast_add, Int.cast_mul, hZ0, mul_zero, add_zero, Int.cast_natCast, sub_eq_iff_eq_add] at hdz; rw [hdz, add_comm]
theorem gaussModeSpectrum_equal_fold {W : GaussInt} (hW : W ≠ 0) (f : GaussInt → ℤ) {k : GaussInt} (hk : (k.re + k.im) % 2 = 0) :
    gaussModeSpectrum (gaussAnchorDouble W) f k = ∑ a ∈ voronoiTileFinset W,
      Finsupp.single ((gaussCharPhaseNum (gaussAnchorDouble W) k (gaussDoubleLiftSlot W a false) : ℤ) : ZMod (gaussNormSq (gaussAnchorDouble W)).toNat)
        (f (gaussDoubleLiftSlot W a false) + f (gaussDoubleLiftSlot W a true)) := by
  unfold gaussModeSpectrum; rw [voronoiTileFinset_anchorDouble_eq hW, Finset.sum_image (gaussDoubleLiftSlot_injOn hW), Finset.sum_product]
  exact Finset.sum_congr rfl fun a _ => by dsimp only; rw [Finset.sum_insert (by simp), Finset.sum_singleton, (gaussModeSpectrum_cast_halfStep hW k a).1 hk, ← Finsupp.single_add]
theorem gaussModeSpectrum_opposite_zero_of_pair_invariant {W : GaussInt} (hW : W ≠ 0) {f : GaussInt → ℤ}
    (hinv : ∀ a ∈ voronoiTileFinset W, f (gaussDoubleLiftSlot W a false) = f (gaussDoubleLiftSlot W a true))
    {k : GaussInt} (hk : (k.re + k.im) % 2 ≠ 0) (m : ZMod (gaussNormSq (gaussAnchorDouble W)).toNat) :
    gaussModeSpectrum (gaussAnchorDouble W) f k m = gaussModeSpectrum (gaussAnchorDouble W) f k (m + ((gaussNormSq W).toNat : ZMod (gaussNormSq (gaussAnchorDouble W)).toNat)) := by
  unfold gaussModeSpectrum
  let N := (gaussNormSq (gaussAnchorDouble W)).toNat; let M := (gaussNormSq W).toNat
  have hpair : ∑ a ∈ voronoiTileFinset W, ∑ b ∈ ({false, true} : Finset Bool), Finsupp.single ((gaussCharPhaseNum (gaussAnchorDouble W) k (gaussDoubleLiftSlot W a b) : ℤ) : ZMod N) (f (gaussDoubleLiftSlot W a b)) =
      ∑ a ∈ voronoiTileFinset W, (Finsupp.single ((gaussCharPhaseNum (gaussAnchorDouble W) k (gaussDoubleLiftSlot W a false) : ℤ) : ZMod N) (f (gaussDoubleLiftSlot W a false)) +
        Finsupp.single (((gaussCharPhaseNum (gaussAnchorDouble W) k (gaussDoubleLiftSlot W a false) : ℤ) : ZMod N) + (M : ZMod N)) (f (gaussDoubleLiftSlot W a false))) :=
    Finset.sum_congr rfl fun a ha => by
      rw [Finset.sum_insert (by simp : (false : Bool) ∉ ({true} : Finset Bool)), Finset.sum_singleton, (gaussModeSpectrum_cast_halfStep hW k a).2.1 hk, hinv a ha]
  have hfold : ∀ m' : ZMod N, (∑ z ∈ voronoiTileFinset (gaussAnchorDouble W), Finsupp.single ((gaussCharPhaseNum (gaussAnchorDouble W) k z : ℤ) : ZMod N) (f z)) m' =
      ∑ a ∈ voronoiTileFinset W, (Finsupp.single ((gaussCharPhaseNum (gaussAnchorDouble W) k (gaussDoubleLiftSlot W a false) : ℤ) : ZMod N) (f (gaussDoubleLiftSlot W a false)) m' +
        Finsupp.single (((gaussCharPhaseNum (gaussAnchorDouble W) k (gaussDoubleLiftSlot W a false) : ℤ) : ZMod N) + (M : ZMod N)) (f (gaussDoubleLiftSlot W a false)) m') := fun m' => by
    rw [voronoiTileFinset_anchorDouble_eq hW, Finset.sum_image (gaussDoubleLiftSlot_injOn hW), Finset.sum_product]; dsimp only
    rw [hpair, finsupp_sum_apply]; exact Finset.sum_congr rfl fun _ _ => Finsupp.add_apply _ _ m'
  rw [hfold m, hfold (m + (M : ZMod N))]; refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finsupp.single_apply]; set φ : ZMod N := ((gaussCharPhaseNum (gaussAnchorDouble W) k (gaussDoubleLiftSlot W a false) : ℤ) : ZMod N)
  have hMM : (M : ZMod N) + (M : ZMod N) = 0 := (gaussModeSpectrum_cast_halfStep hW k a).2.2
  have heq1 : (φ + (M : ZMod N) = m) ↔ (φ = m + (M : ZMod N)) := ⟨fun h => by rw [← h, add_assoc, hMM, add_zero], fun h => by rw [h, add_assoc, hMM, add_zero]⟩
  have heq2 : (φ + (M : ZMod N) = m + (M : ZMod N)) ↔ (φ = m) := add_right_cancel_iff
  simp only [heq1, heq2]; ring
theorem bPulseGauss_doubleLift_invariant_of_dvd {W π : GaussInt} (hW : W ≠ 0) (hπ : π ≠ 0) (hπW : π ∣ W) (a : GaussInt) :
    bPulseGauss π (gaussDoubleLiftSlot W a false) = bPulseGauss π (gaussDoubleLiftSlot W a true) := by
  have hV := gaussAnchorDouble_ne_zero hW; unfold gaussDoubleLiftSlot; simp only [Bool.false_eq_true, ↓reduceIte]
  rcases (voronoiResidue_eq_iff_dvd_sub hV).mp (voronoiResidue_self (α := a) hV) with ⟨q1, hq1⟩
  rcases (voronoiResidue_eq_iff_dvd_sub hV).mp (voronoiResidue_self (α := a + W) hV) with ⟨q2, hq2⟩
  rcases hπW with ⟨kW, hkW⟩
  exact bPulseGauss_shift_dvd hπ ⟨-kW - ⟨1, 1⟩ * kW * (q2 - q1), by calc voronoiResidue (gaussAnchorDouble W) a - voronoiResidue (gaussAnchorDouble W) (a + W) = -W - (⟨1, 1⟩ * W) * (q2 - q1) := by unfold gaussAnchorDouble at hq1 hq2 ⊢; linear_combination hq1 - hq2
    _ = -(π * kW) - (⟨1, 1⟩ * (π * kW)) * (q2 - q1) := by rw [hkW]
    _ = π * (-kW - ⟨1, 1⟩ * kW * (q2 - q1)) := by ring⟩
theorem bPulseGauss_ramified_power_single_arm {W : GaussInt} (hW : W ≠ 0) (k : ℕ)
    (hdvd : (⟨1, 1⟩ : GaussInt) ^ k ∣ W) (hnd : ¬ ((⟨1, 1⟩ : GaussInt) ^ (k + 1) ∣ W)) (a : GaussInt) :
    bPulseGauss ((⟨1, 1⟩ : GaussInt) ^ (k + 1)) (gaussDoubleLiftSlot W a false) + bPulseGauss ((⟨1, 1⟩ : GaussInt) ^ (k + 1)) (gaussDoubleLiftSlot W a true) =
    bPulseGauss ((⟨1, 1⟩ : GaussInt) ^ k) (gaussDoubleLiftSlot W a false) := by
  set R : GaussInt := ⟨1, 1⟩; have hV := gaussAnchorDouble_ne_zero hW; have hRk_ne := pow_ne_zero k one_plus_i_ne_zero; have hRk1_ne := pow_ne_zero (k + 1) one_plus_i_ne_zero
  have hRk1_V : R ^ (k + 1) ∣ gaussAnchorDouble W := by rcases hdvd with ⟨qW, hqW⟩; exact ⟨qW, by unfold gaussAnchorDouble; rw [pow_succ, hqW]; ring⟩
  have hRk_V : R ^ k ∣ gaussAnchorDouble W := dvd_trans ⟨R, pow_succ R k⟩ hRk1_V
  have hx_diff : gaussAnchorDouble W ∣ gaussDoubleLiftSlot W a false - a := by unfold gaussDoubleLiftSlot; simp only [Bool.false_eq_true, ↓reduceIte]; exact (voronoiResidue_eq_iff_dvd_sub hV).mp (voronoiResidue_self hV)
  have hy_diff : gaussAnchorDouble W ∣ gaussDoubleLiftSlot W a true - (a + W) := by unfold gaussDoubleLiftSlot; simp only [↓reduceIte]; exact (voronoiResidue_eq_iff_dvd_sub hV).mp (voronoiResidue_self hV)
  rw [bPulseGauss_shift_dvd hRk_ne (dvd_trans hRk_V hx_diff), bPulseGauss_shift_dvd hRk1_ne (dvd_trans hRk1_V hx_diff), bPulseGauss_shift_dvd hRk1_ne (dvd_trans hRk1_V hy_diff)]
  by_cases hka : R ^ k ∣ a
  · rcases hka with ⟨qa, rfl⟩; rcases hdvd with ⟨qW, hqW⟩
    have hqW_nd : ¬ (R ∣ qW) := fun ⟨t, ht⟩ => hnd ⟨t, by rw [hqW, ht, pow_succ]; ring⟩
    have hmul_iff : ∀ u : GaussInt, R ^ (k + 1) ∣ R ^ k * u ↔ R ∣ u := fun u => by rw [pow_succ]; exact ⟨fun ⟨t, ht⟩ => ⟨t, mul_left_cancel₀ hRk_ne (by linear_combination ht)⟩, fun ⟨t, ht⟩ => ⟨t, by rw [ht]; ring⟩⟩
    rw [bPulseGauss_eq_of_dvd_iff hRk1_ne one_plus_i_ne_zero (hmul_iff qa), show R ^ k * qa + W = R ^ k * (qa + qW) by rw [hqW]; ring,
      bPulseGauss_eq_of_dvd_iff hRk1_ne one_plus_i_ne_zero (hmul_iff (qa + qW)), (bPulseGauss_eq_one_iff_dvd hRk_ne).mpr (dvd_mul_right _ _)]
    exact bPulseGauss_ramified_add_eq_one hqW_nd
  · have hnd1 : ¬ (R ^ (k + 1) ∣ a) := fun h => hka (dvd_trans ⟨R, pow_succ R k⟩ h)
    have hnd2 : ¬ (R ^ (k + 1) ∣ a + W) := fun h => hka (by rcases dvd_trans ⟨R, pow_succ R k⟩ h with ⟨c1, hc1⟩; rcases hdvd with ⟨c2, hc2⟩; exact ⟨c1 - c2, by linear_combination hc1 - hc2⟩)
    rw [(bPulseGauss_eq_zero_iff_not_dvd hRk1_ne).mpr hnd1, (bPulseGauss_eq_zero_iff_not_dvd hRk1_ne).mpr hnd2, (bPulseGauss_eq_zero_iff_not_dvd hRk_ne).mpr hka]; norm_num

-- SECTION 2: DERIVED WEIGHTED PAIR IDENTITY, CLIP LEDGER & `V = ⟨-5, 5⟩`
def gaussCheckerSign (z : GaussInt) : ℤ := if (z.re + z.im) % 2 = 0 then 1 else -1
theorem gaussCheckerSign_eq_two_mul_bPulse_sub_one (z : GaussInt) : gaussCheckerSign z = 2 * bPulseGauss ⟨1, 1⟩ z - 1 := by
  unfold gaussCheckerSign; rcases int_mod_two_cases (z.re + z.im) with h0 | h1
  · rw [ite_eq_left h0, (bPulseGauss_ramified_iff_even z).mpr h0]; norm_num
  · have hne : (z.re + z.im) % 2 ≠ 0 := by linarith
    rw [ite_eq_right hne, (bPulseGauss_eq_zero_iff_not_dvd one_plus_i_ne_zero).mpr fun hd => hne ((bPulseGauss_ramified_iff_even z).mp ((bPulseGauss_eq_one_iff_dvd one_plus_i_ne_zero).mpr hd))]; norm_num
theorem gaussCheckerSign_doubleLift_opp {W : GaussInt} (hW : W ≠ 0) (hnd : ¬ ((⟨1, 1⟩ : GaussInt) ∣ W)) (a : GaussInt) :
    gaussCheckerSign (gaussDoubleLiftSlot W a true) = -gaussCheckerSign (gaussDoubleLiftSlot W a false) := by
  rw [gaussCheckerSign_eq_two_mul_bPulse_sub_one, gaussCheckerSign_eq_two_mul_bPulse_sub_one]
  have hsum := bPulseGauss_ramified_power_single_arm hW 0 (by simp) (by simpa using hnd) a; simp only [zero_add, pow_zero, pow_one] at hsum
  have hb1 : bPulseGauss 1 (gaussDoubleLiftSlot W a false) = 1 := (bPulseGauss_eq_one_iff_dvd (by intro h; have := congrArg GaussInt.re h; norm_num at this)).mpr (one_dvd _)
  linarith
theorem derived_weighted_pair_identity {W : GaussInt} (hW : W ≠ 0) (χ f : GaussInt → ℤ) (eps : ℤ)
    (hχ : ∀ a ∈ voronoiTileFinset W, χ (gaussDoubleLiftSlot W a true) = eps * χ (gaussDoubleLiftSlot W a false)) :
    ∑ z ∈ voronoiTileFinset (gaussAnchorDouble W), χ z * f z =
      ∑ a ∈ voronoiTileFinset W, χ (gaussDoubleLiftSlot W a false) * (f (gaussDoubleLiftSlot W a false) + eps * f (gaussDoubleLiftSlot W a true)) := by
  rw [sum_voronoiTile_anchorDouble hW]; exact Finset.sum_congr rfl fun a ha => by rw [hχ a ha]; ring
@[ext] structure PairClipLedger where
  equalPairs : ℕ
  oppositeUnmatched : ℕ
  unmatchedClipSum : ℤ
  deriving DecidableEq, Repr
def clipPairLedger (W : GaussInt) (P : GaussInt → Prop) [DecidablePred P] (χ : GaussInt → ℤ) : PairClipLedger :=
  let x := fun a => gaussDoubleLiftSlot W a false; let y := fun a => gaussDoubleLiftSlot W a true
  { equalPairs := ((voronoiTileFinset W).filter (fun a => P (x a) ∧ P (y a))).card
    oppositeUnmatched := ((voronoiTileFinset W).filter (fun a => (P (x a) ∧ ¬ P (y a)) ∨ (¬ P (x a) ∧ P (y a)))).card
    unmatchedClipSum := ∑ a ∈ (voronoiTileFinset W).filter (fun a => (P (x a) ∧ ¬ P (y a)) ∨ (¬ P (x a) ∧ P (y a))), if P (x a) then χ (x a) else χ (y a) }
theorem clipPairLedger_conservation {W : GaussInt} (hW : W ≠ 0) (P : GaussInt → Prop) [DecidablePred P] (χ : GaussInt → ℤ)
    (hopp : ∀ a ∈ voronoiTileFinset W, χ (gaussDoubleLiftSlot W a true) = -χ (gaussDoubleLiftSlot W a false)) :
    (∑ z ∈ voronoiTileFinset (gaussAnchorDouble W), χ z * (if P z then 1 else 0) = (clipPairLedger W P χ).unmatchedClipSum) ∧
    (∑ z ∈ voronoiTileFinset (gaussAnchorDouble W), (if P z then (1 : ℤ) else 0) = 2 * ((clipPairLedger W P χ).equalPairs : ℤ) + ((clipPairLedger W P χ).oppositeUnmatched : ℤ)) := by
  unfold clipPairLedger; dsimp only; constructor
  · rw [derived_weighted_pair_identity hW χ (fun z => if P z then 1 else 0) (-1) (fun a ha => by rw [hopp a ha]; ring), Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha => ?_; by_cases hx : P (gaussDoubleLiftSlot W a false) <;> by_cases hy : P (gaussDoubleLiftSlot W a true) <;> simp [hx, hy, hopp a ha]
  · rw [sum_voronoiTile_anchorDouble hW, Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_; by_cases hx : P (gaussDoubleLiftSlot W a false) <;> by_cases hy : P (gaussDoubleLiftSlot W a true) <;> simp [hx, hy]
private def box2Finset : Finset ℤ := {-2, -1, 0, 1, 2}
private lemma w05_ne_zero : (⟨0, 5⟩ : GaussInt) ≠ 0 := by intro h; have := congrArg GaussInt.im h; norm_num at this
private lemma w05_not_dvd_11 : ¬ ((⟨1, 1⟩ : GaussInt) ∣ ⟨0, 5⟩) := fun h => by
  have h5 : (5 : ℤ) % 2 = 0 := Int.emod_eq_zero_of_dvd (by simpa using (dvd_one_plus_i_iff ⟨0, 5⟩).mp h); norm_num at h5
private lemma gaussAnchorDouble_0_5 : gaussAnchorDouble ⟨0, 5⟩ = ⟨-5, 5⟩ := by unfold gaussAnchorDouble; ext <;> simp

private lemma voronoiTileFinset_0_5_eq : voronoiTileFinset ⟨0, 5⟩ = (box2Finset ×ˢ box2Finset).image (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GaussInt)) := by
  have hbd : ∀ z : GaussInt, -2 ≤ (voronoiResidue ⟨0, 5⟩ z).re ∧ (voronoiResidue ⟨0, 5⟩ z).re ≤ 2 ∧ -2 ≤ (voronoiResidue ⟨0, 5⟩ z).im ∧ (voronoiResidue ⟨0, 5⟩ z).im ≤ 2 := fun z => by
    unfold voronoiResidue gaussQRSignature roundHalfOpenZ gaussNormSq gaussConj; rw [ite_eq_right w05_ne_zero]; dsimp only
    simp only [gauss_sub_re, gauss_sub_im, gauss_mul_re, gauss_mul_im]
    have h1 := Int.mul_ediv_add_emod (2 * (z.re * 0 - z.im * (-5)) + (0 * 0 + 5 * 5)) (2 * (0 * 0 + 5 * 5))
    have h1a := Int.emod_nonneg (2 * (z.re * 0 - z.im * (-5)) + (0 * 0 + 5 * 5)) (by norm_num : (2 * (0 * 0 + 5 * 5) : ℤ) ≠ 0)
    have h1b := Int.emod_lt_of_pos (2 * (z.re * 0 - z.im * (-5)) + (0 * 0 + 5 * 5)) (by norm_num : (0 : ℤ) < 2 * (0 * 0 + 5 * 5))
    have h2 := Int.mul_ediv_add_emod (2 * (z.re * (-5) + z.im * 0) + (0 * 0 + 5 * 5)) (2 * (0 * 0 + 5 * 5))
    have h2a := Int.emod_nonneg (2 * (z.re * (-5) + z.im * 0) + (0 * 0 + 5 * 5)) (by norm_num : (2 * (0 * 0 + 5 * 5) : ℤ) ≠ 0)
    have h2b := Int.emod_lt_of_pos (2 * (z.re * (-5) + z.im * 0) + (0 * 0 + 5 * 5)) (by norm_num : (0 : ℤ) < 2 * (0 * 0 + 5 * 5))
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hself : ∀ i j : ℤ, -2 ≤ i ∧ i ≤ 2 → -2 ≤ j ∧ j ≤ 2 → voronoiResidue ⟨0, 5⟩ ⟨i, j⟩ = ⟨i, j⟩ := fun i j hi hj => by
    unfold voronoiResidue gaussQRSignature roundHalfOpenZ gaussNormSq gaussConj; rw [ite_eq_right w05_ne_zero]; dsimp only
    simp only [gauss_mul_re, gauss_mul_im]
    rw [Int.ediv_eq_zero_of_lt (by linarith) (by linarith), Int.ediv_eq_zero_of_lt (by linarith) (by linarith)]; ext <;> simp
  refine Finset.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · have hr := @voronoiResidue_eq_self_of_mem ⟨0, 5⟩ z w05_ne_zero hz; have hb := hbd z; rw [hr] at hb
    have hmem : ∀ x : ℤ, -2 ≤ x → x ≤ 2 → x ∈ box2Finset := fun x hx1 hx2 => by
      rcases lt_or_eq_of_le hx1 with hgt1 | rfl; swap; simp [box2Finset]
      rcases lt_or_eq_of_le (Int.add_one_le_of_lt hgt1) with hgt2 | h1; swap; rw [show x = -1 by linarith]; simp [box2Finset]
      rcases lt_or_eq_of_le (Int.add_one_le_of_lt hgt2) with hgt3 | h2; swap; rw [show x = 0 by linarith]; simp [box2Finset]
      rcases lt_or_eq_of_le (Int.add_one_le_of_lt hgt3) with hgt4 | h3; swap; rw [show x = 1 by linarith]; simp [box2Finset]
      rw [show x = 2 by linarith [Int.add_one_le_of_lt hgt4]]; simp [box2Finset]
    exact Finset.mem_image.mpr ⟨(z.re, z.im), Finset.mem_product.mpr ⟨hmem z.re hb.1 hb.2.1, hmem z.im hb.2.2.1 hb.2.2.2⟩, rfl⟩
  · rcases Finset.mem_image.mp hz with ⟨⟨i, j⟩, hij, rfl⟩; rw [Finset.mem_product] at hij
    have hbox : ∀ x ∈ box2Finset, -2 ≤ x ∧ x ≤ 2 := fun x hx => by simp only [box2Finset, Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hmem_res := @voronoiResidue_mem_voronoiTileFinset ⟨0, 5⟩ w05_ne_zero ⟨i, j⟩
    rwa [hself i j (hbox i hij.1) (hbox j hij.2)] at hmem_res

private lemma box2_mem_bounds {x : ℤ} (hx : x ∈ box2Finset) : -2 ≤ x ∧ x ≤ 2 := by
  simp only [box2Finset, Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num
private lemma sum_box2Finset (f : ℤ → ℤ) : ∑ i ∈ box2Finset, f i = f (-2) + (f (-1) + (f 0 + (f 1 + f 2))) := by
  unfold box2Finset
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num), Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num), Finset.sum_insert (by simp only [Finset.mem_singleton]; norm_num), Finset.sum_singleton]
private lemma sum_voronoiTile_0_5 (g : GaussInt → ℤ) : ∑ a ∈ voronoiTileFinset ⟨0, 5⟩, g a = ∑ i ∈ box2Finset, ∑ j ∈ box2Finset, g ⟨i, j⟩ := by
  rw [voronoiTileFinset_0_5_eq, Finset.sum_image (fun ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h => Prod.ext (congrArg GaussInt.re h) (congrArg GaussInt.im h)), Finset.sum_product]
private lemma doubleLift_0_5_false {i j : ℤ} (hi : -2 ≤ i ∧ i ≤ 2) (hj : -2 ≤ j ∧ j ≤ 2) : gaussDoubleLiftSlot ⟨0, 5⟩ ⟨i, j⟩ false = ⟨i, j⟩ := by
  unfold gaussDoubleLiftSlot; rw [gaussAnchorDouble_0_5]; simp only [Bool.false_eq_true, ↓reduceIte]; unfold voronoiResidue gaussQRSignature roundHalfOpenZ gaussNormSq gaussConj
  have h55 : (⟨-5, 5⟩ : GaussInt) ≠ 0 := by intro h; have := congrArg GaussInt.re h; norm_num at this
  rw [ite_eq_right h55]; dsimp only; simp only [gauss_mul_re, gauss_mul_im]
  rw [Int.ediv_eq_zero_of_lt (by linarith) (by linarith), Int.ediv_eq_zero_of_lt (by linarith) (by linarith)]; ext <;> simp

private lemma doubleLift_0_5_true {i j : ℤ} (hi : -2 ≤ i ∧ i ≤ 2) (hj : -2 ≤ j ∧ j ≤ 2) :
    gaussDoubleLiftSlot ⟨0, 5⟩ ⟨i, j⟩ true = ⟨i + 5 * (if i ≤ j then 1 else 0) + 5 * (if i + j ≤ 0 then 0 else -1), j + 5 - 5 * (if i ≤ j then 1 else 0) + 5 * (if i + j ≤ 0 then 0 else -1)⟩ := by
  unfold gaussDoubleLiftSlot; rw [gaussAnchorDouble_0_5]; simp only [↓reduceIte]; unfold voronoiResidue gaussQRSignature roundHalfOpenZ gaussNormSq gaussConj
  have h55 : (⟨-5, 5⟩ : GaussInt) ≠ 0 := by intro h; have := congrArg GaussInt.re h; norm_num at this
  rw [ite_eq_right h55]; dsimp only; simp only [gauss_add_re, gauss_add_im, gauss_mul_re, gauss_mul_im]
  have hq1 : (2 * ((i + 0) * (-5) - (j + 5) * (-5)) + ((-5) * (-5) + 5 * 5)) / (2 * ((-5) * (-5) + 5 * 5)) = if i ≤ j then 1 else 0 := by
    by_cases hij : i ≤ j
    · rw [ite_eq_left hij, show 2 * ((i + 0) * (-5) - (j + 5) * (-5)) + ((-5) * (-5) + 5 * 5) = 10 * (j - i) + 1 * (2 * ((-5) * (-5) + 5 * 5)) by ring, Int.add_mul_ediv_right _ _ (by norm_num), Int.ediv_eq_zero_of_lt (by linarith) (by linarith), zero_add]
    · rw [ite_eq_right hij]; exact Int.ediv_eq_zero_of_lt (by linarith) (by linarith)
  have hq2 : (2 * ((i + 0) * (-5) + (j + 5) * (-5)) + ((-5) * (-5) + 5 * 5)) / (2 * ((-5) * (-5) + 5 * 5)) = if i + j ≤ 0 then 0 else -1 := by
    by_cases hij : i + j ≤ 0
    · rw [ite_eq_left hij]; exact Int.ediv_eq_zero_of_lt (by linarith) (by linarith)
    · rw [ite_eq_right hij, show 2 * ((i + 0) * (-5) + (j + 5) * (-5)) + ((-5) * (-5) + 5 * 5) = 10 * (10 - i - j) + (-1) * (2 * ((-5) * (-5) + 5 * 5)) by ring, Int.add_mul_ediv_right _ _ (by norm_num), Int.ediv_eq_zero_of_lt (by linarith) (by linarith), zero_add]
  rw [hq1, hq2]; ext <;> simp <;> ring

private lemma ledger_box2_eval {P : GaussInt → Prop} [DecidablePred P] (χ : GaussInt → ℤ) (e o : ℕ) (u : ℤ)
    (he : ∑ i ∈ box2Finset, ∑ j ∈ box2Finset, (if P (gaussDoubleLiftSlot ⟨0, 5⟩ ⟨i, j⟩ false) ∧ P (gaussDoubleLiftSlot ⟨0, 5⟩ ⟨i, j⟩ true) then (1 : ℤ) else 0) = (e : ℤ))
    (ho : ∑ i ∈ box2Finset, ∑ j ∈ box2Finset, (if (P (gaussDoubleLiftSlot ⟨0, 5⟩ ⟨i, j⟩ false) ∧ ¬ P (gaussDoubleLiftSlot ⟨0, 5⟩ ⟨i, j⟩ true)) ∨ (¬ P (gaussDoubleLiftSlot ⟨0, 5⟩ ⟨i, j⟩ false) ∧ P (gaussDoubleLiftSlot ⟨0, 5⟩ ⟨i, j⟩ true)) then (1 : ℤ) else 0) = (o : ℤ))
    (hu : ∑ i ∈ box2Finset, ∑ j ∈ box2Finset, (if (P (gaussDoubleLiftSlot ⟨0, 5⟩ ⟨i, j⟩ false) ∧ ¬ P (gaussDoubleLiftSlot ⟨0, 5⟩ ⟨i, j⟩ true)) ∨ (¬ P (gaussDoubleLiftSlot ⟨0, 5⟩ ⟨i, j⟩ false) ∧ P (gaussDoubleLiftSlot ⟨0, 5⟩ ⟨i, j⟩ true)) then (if P (gaussDoubleLiftSlot ⟨0, 5⟩ ⟨i, j⟩ false) then χ (gaussDoubleLiftSlot ⟨0, 5⟩ ⟨i, j⟩ false) else χ (gaussDoubleLiftSlot ⟨0, 5⟩ ⟨i, j⟩ true)) else 0) = u) :
    clipPairLedger ⟨0, 5⟩ P χ = ⟨e, o, u⟩ := by
  unfold clipPairLedger; ext <;> dsimp only
  · exact Int.ofNat.inj (by change (((voronoiTileFinset ⟨0, 5⟩).filter _).card : ℤ) = (e : ℤ); rw [Finset.card_filter, Nat.cast_sum, sum_voronoiTile_0_5]; simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; exact he)
  · exact Int.ofNat.inj (by change (((voronoiTileFinset ⟨0, 5⟩).filter _).card : ℤ) = (o : ℤ); rw [Finset.card_filter, Nat.cast_sum, sum_voronoiTile_0_5]; simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; exact ho)
  · rw [Finset.sum_filter, sum_voronoiTile_0_5]; exact hu

theorem v_neg5_5_norm_le_4_ledger_witness : clipPairLedger ⟨0, 5⟩ (fun z => gaussNormSq z ≤ 4) gaussCheckerSign = ⟨0, 13, 5⟩ := by
  have hy_not4 : ∀ (i j : ℤ), -2 ≤ i ∧ i ≤ 2 → -2 ≤ j ∧ j ≤ 2 → ¬ (gaussNormSq (gaussDoubleLiftSlot ⟨0, 5⟩ ⟨i, j⟩ true) ≤ 4) := fun i j hi hj => by
    rw [doubleLift_0_5_true hi hj]; unfold gaussNormSq; dsimp only
    by_cases h1 : i ≤ j <;> by_cases h2 : i + j ≤ 0 <;> [rw [ite_eq_left h1, ite_eq_left h2]; rw [ite_eq_left h1, ite_eq_right h2]; rw [ite_eq_right h1, ite_eq_left h2]; rw [ite_eq_right h1, ite_eq_right h2]] <;> nlinarith
  refine ledger_box2_eval gaussCheckerSign 0 13 5 ?_ ?_ ?_
  · trans (∑ _i ∈ box2Finset, ∑ _j ∈ box2Finset, (0 : ℤ))
    · exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by simp [hy_not4 i j (box2_mem_bounds hi) (box2_mem_bounds hj)]
    · simp
  · trans (∑ i ∈ box2Finset, ∑ j ∈ box2Finset, if i * i + j * j ≤ 4 then (1 : ℤ) else 0)
    · exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by have hbi := box2_mem_bounds hi; have hbj := box2_mem_bounds hj; rw [doubleLift_0_5_false hbi hbj]; simp [hy_not4 i j hbi hbj]; unfold gaussNormSq; rfl
    · simp only [sum_box2Finset]; norm_num
  · trans (∑ i ∈ box2Finset, ∑ j ∈ box2Finset, if i * i + j * j ≤ 4 then gaussCheckerSign ⟨i, j⟩ else 0)
    · exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
        have hbi := box2_mem_bounds hi; have hbj := box2_mem_bounds hj; rw [doubleLift_0_5_false hbi hbj]
        simp only [hy_not4 i j hbi hbj, not_false_eq_true, and_true, and_false, or_false]; unfold gaussNormSq; dsimp only
        by_cases hc : i * i + j * j ≤ 4 <;> simp [hc]
    · simp only [sum_box2Finset]; norm_num [gaussCheckerSign]

theorem v_neg5_5_norm_le_9_ledger_witness : clipPairLedger ⟨0, 5⟩ (fun z => gaussNormSq z ≤ 9) gaussCheckerSign = ⟨4, 21, -3⟩ := by
  have hx9 : ∀ (i j : ℤ), -2 ≤ i ∧ i ≤ 2 → -2 ≤ j ∧ j ≤ 2 → gaussNormSq (gaussDoubleLiftSlot ⟨0, 5⟩ ⟨i, j⟩ false) ≤ 9 := fun i j hi hj => by rw [doubleLift_0_5_false hi hj]; unfold gaussNormSq; nlinarith [hi.1, hi.2, hj.1, hj.2]
  have hy9 : ∀ (i j : ℤ), -2 ≤ i ∧ i ≤ 2 → -2 ≤ j ∧ j ≤ 2 → (gaussNormSq (gaussDoubleLiftSlot ⟨0, 5⟩ ⟨i, j⟩ true) ≤ 9 ↔ ((i = -2 ∧ j = 0) ∨ (i = 0 ∧ j = -2) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0))) := fun i j hi hj => by
    rw [doubleLift_0_5_true hi hj]; unfold gaussNormSq; dsimp only; constructor
    · intro hle; by_cases h1 : i ≤ j <;> by_cases h2 : i + j ≤ 0
      · rw [ite_eq_left h1, ite_eq_left h2] at hle; have hj0 : j = 0 := (by nlinarith [hi.1, hi.2, hj.1, hj.2]); exact Or.inl ⟨by nlinarith [hi.1, hi.2, hj0], hj0⟩
      · rw [ite_eq_left h1, ite_eq_right h2] at hle; have hi0 : i = 0 := (by nlinarith [hi.1, hi.2, hj.1, hj.2]); exact Or.inr (Or.inr (Or.inl ⟨hi0, by nlinarith [hi0, hj.1, hj.2]⟩))
      · rw [ite_eq_right h1, ite_eq_left h2] at hle; have hi0 : i = 0 := (by nlinarith [hi.1, hi.2, hj.1, hj.2]); exact Or.inr (Or.inl ⟨hi0, by nlinarith [hi0, hj.1, hj.2]⟩)
      · rw [ite_eq_right h1, ite_eq_right h2] at hle; have hj0 : j = 0 := (by nlinarith [hi.1, hi.2, hj.1, hj.2]); exact Or.inr (Or.inr (Or.inr ⟨by nlinarith [hi.1, hi.2, hj0], hj0⟩))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  refine ledger_box2_eval gaussCheckerSign 4 21 (-3) ?_ ?_ ?_
  · trans (∑ i ∈ box2Finset, ∑ j ∈ box2Finset, if (i = -2 ∧ j = 0) ∨ (i = 0 ∧ j = -2) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then (1 : ℤ) else 0)
    · exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by have hbi := box2_mem_bounds hi; have hbj := box2_mem_bounds hj; simp [hx9 i j hbi hbj, hy9 i j hbi hbj]
    · simp only [sum_box2Finset]; norm_num
  · trans (∑ i ∈ box2Finset, ∑ j ∈ box2Finset, if ¬((i = -2 ∧ j = 0) ∨ (i = 0 ∧ j = -2) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)) then (1 : ℤ) else 0)
    · exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by have hbi := box2_mem_bounds hi; have hbj := box2_mem_bounds hj; simp [hx9 i j hbi hbj, hy9 i j hbi hbj]
    · simp only [sum_box2Finset]; norm_num
  · trans (∑ i ∈ box2Finset, ∑ j ∈ box2Finset, if ¬((i = -2 ∧ j = 0) ∨ (i = 0 ∧ j = -2) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)) then gaussCheckerSign ⟨i, j⟩ else 0)
    · exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
        have hbi := box2_mem_bounds hi; have hbj := box2_mem_bounds hj
        have h1 : gaussNormSq ⟨i, j⟩ ≤ 9 := by unfold gaussNormSq; nlinarith [hbi.1, hbi.2, hbj.1, hbj.2]
        rw [doubleLift_0_5_false hbi hbj]; simp [h1, hy9 i j hbi hbj]
    · simp only [sum_box2Finset]; norm_num [gaussCheckerSign]

theorem v_neg5_5_ramified_pulse_transition_witness :
    (∑ z ∈ voronoiTileFinset ⟨-5, 5⟩, gaussCheckerSign z = 0) ∧ (∑ z ∈ voronoiTileFinset ⟨-5, 5⟩, gaussCheckerSign z * bPulseGauss ⟨1, 1⟩ z = 25) := by
  rw [← gaussAnchorDouble_0_5]; constructor
  · have hc := (clipPairLedger_conservation w05_ne_zero (fun _ => True) gaussCheckerSign (fun a _ => gaussCheckerSign_doubleLift_opp w05_ne_zero w05_not_dvd_11 a)).1
    have hc0 : (clipPairLedger ⟨0, 5⟩ (fun _ => True) gaussCheckerSign).unmatchedClipSum = 0 := by unfold clipPairLedger; simp
    simpa using hc.trans hc0
  · rw [sum_voronoiTile_anchorDouble w05_ne_zero]
    have hterm : ∀ z : GaussInt, gaussCheckerSign z * bPulseGauss ⟨1, 1⟩ z = bPulseGauss ⟨1, 1⟩ z := fun z => by
      rcases bPulseGauss_eq_zero_or_one one_plus_i_ne_zero (α := z) with h0 | h1 <;> [rw [h0, mul_zero]; (rw [h1, mul_one, gaussCheckerSign_eq_two_mul_bPulse_sub_one, h1]; norm_num)]
    have hpair : ∀ a : GaussInt, bPulseGauss ⟨1, 1⟩ (gaussDoubleLiftSlot ⟨0, 5⟩ a false) + bPulseGauss ⟨1, 1⟩ (gaussDoubleLiftSlot ⟨0, 5⟩ a true) = 1 := fun a => by
      have h := bPulseGauss_ramified_power_single_arm w05_ne_zero 0 (by simp) (by simpa using w05_not_dvd_11) a; simp only [zero_add, pow_zero, pow_one] at h
      have hb1 : bPulseGauss 1 (gaussDoubleLiftSlot ⟨0, 5⟩ a false) = 1 := (bPulseGauss_eq_one_iff_dvd (by intro h0; have := congrArg GaussInt.re h0; norm_num at this)).mpr (one_dvd _)
      linarith
    simp_rw [hterm, hpair]; rw [Finset.sum_const, nsmul_eq_mul, mul_one, voronoiTileFinset_card w05_ne_zero]; unfold gaussNormSq; norm_num

-- SECTION 3: 2D BILATERAL ANCHOR REFLECTION (`d ∣ 2 A`) & `A = ⟨1, 2⟩`
theorem bilateral_reflection_dvd_iff {d A r : GaussInt} : (d ∣ A - r ∧ d ∣ A + r) ↔ (d ∣ 2 * A ∧ d ∣ A - r) :=
  ⟨fun ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ => ⟨⟨k1 + k2, by linear_combination hk1 + hk2⟩, ⟨k1, hk1⟩⟩, fun ⟨⟨k2A, hk2A⟩, ⟨k1, hk1⟩⟩ => ⟨⟨k1, hk1⟩, ⟨k2A - k1, by linear_combination hk2A - hk1⟩⟩⟩
theorem bilateral_reflection_of_dvd_two_mul {d A r : GaussInt} (hd : d ≠ 0) (h2A : d ∣ 2 * A) : (d ∣ A - r ↔ d ∣ A + r) ∧ bPulseGauss d (A - r) = bPulseGauss d (A + r) := by
  have hiff : d ∣ A - r ↔ d ∣ A + r := ⟨fun h => (bilateral_reflection_dvd_iff.mpr ⟨h2A, h⟩).2, fun ⟨k1, hk1⟩ => by rcases h2A with ⟨k2, hk2⟩; exact ⟨k2 - k1, by linear_combination hk2 - hk1⟩⟩
  exact ⟨hiff, bPulseGauss_eq_of_dvd_iff hd hd hiff⟩
theorem bilateral_reflection_disjoint_of_not_dvd_two_mul {d A r : GaussInt} (hd : d ≠ 0) (hnd : ¬ (d ∣ 2 * A)) :
    ¬ (d ∣ A - r ∧ d ∣ A + r) ∧ bPulseGauss d (A - r) * bPulseGauss d (A + r) = 0 := by
  have hdisj : ¬ (d ∣ A - r ∧ d ∣ A + r) := fun h => hnd (bilateral_reflection_dvd_iff.mp h).1; refine ⟨hdisj, ?_⟩
  rcases bPulseGauss_eq_zero_or_one hd (α := A - r) with h0 | h1 <;> rcases bPulseGauss_eq_zero_or_one hd (α := A + r) with h0' | h1'
  · simp [h0, h0']
  · simp [h0, h1']
  · simp [h1, h0']
  · exact False.elim (hdisj ⟨(bPulseGauss_eq_one_iff_dvd hd).mp h1, (bPulseGauss_eq_one_iff_dvd hd).mp h1'⟩)

theorem bilateral_waveShear_carry_law {V d : GaussInt} (hV : V ≠ 0) (hd : d ≠ 0) (A r : GaussInt) :
    ∃ Wm Wp : GaussWaveShearQuotientWitness, Wm.A = V ∧ Wm.δ = d ∧ Wm.cardinal = A - r ∧ Wp.A = V ∧ Wp.δ = d ∧ Wp.cardinal = A + r ∧
      (d ∣ 2 * A → (Wm.isZeroFiberHit ↔ Wp.isZeroFiberHit) ∧ (∀ k : GaussInt, 2 * A = d * k → Wm.isZeroFiberHit → Wm.u_cof + Wp.u_cof = k)) ∧
      (¬ (d ∣ 2 * A) → ¬ (Wm.isZeroFiberHit ∧ Wp.isZeroFiberHit)) := by
  obtain ⟨Wm, hmA, hmd, hmcard, _⟩ := mkGaussWaveShearQuotientWitness V hV d hd (A - r); obtain ⟨Wp, hpA, hpd, hpcard, _⟩ := mkGaussWaveShearQuotientWitness V hV d hd (A + r)
  refine ⟨Wm, Wp, hmA, hmd, hmcard, hpA, hpd, hpcard, fun h2A => ?_, fun hnd ⟨hmh, hph⟩ => ?_⟩
  · have hiff : Wm.isZeroFiberHit ↔ Wp.isZeroFiberHit := by rw [gauss_zeroFiberHit_iff_dvd, gauss_zeroFiberHit_iff_dvd, hmd, hpd, hmcard, hpcard]; exact (bilateral_reflection_of_dvd_two_mul hd h2A).1
    refine ⟨hiff, fun k hk hmh => ?_⟩; have hph := hiff.mp hmh; apply mul_left_cancel₀ hd
    calc d * (Wm.u_cof + Wp.u_cof) = Wm.δ * Wm.u_cof + Wp.δ * Wp.u_cof := by rw [hmd, hpd]; ring
      _ = Wm.cardinal + Wp.cardinal := by rw [← hmh.2, ← hph.2]
      _ = d * k := by rw [hmcard, hpcard, ← hk]; ring
  · rw [gauss_zeroFiberHit_iff_dvd, hmd, hmcard] at hmh; rw [gauss_zeroFiberHit_iff_dvd, hpd, hpcard] at hph; exact (bilateral_reflection_disjoint_of_not_dvd_two_mul hd hnd).1 ⟨hmh, hph⟩

def gaussClosedCosetPrefix : List GaussInt := [⟨1, 1⟩, ⟨1, 2⟩, ⟨2, 1⟩, ⟨3, 0⟩]
private lemma bPulseGauss_unit_mul_left {u π α : GaussInt} (hu : gaussNormSq u = 1) (hπ : π ≠ 0) : bPulseGauss (u * π) α = bPulseGauss π α := by
  have hu_ne : u ≠ 0 := (gaussNormSq_pos_iff u).mp (by linarith)
  have huc : u * gaussConj u = 1 := by ext; { unfold gaussNormSq at hu; simp only [gauss_mul_re, gaussConj, gauss_one_re]; linarith }; { simp only [gauss_mul_im, gaussConj, gauss_one_im]; ring }
  exact bPulseGauss_eq_of_dvd_iff (mul_ne_zero hu_ne hπ) hπ ⟨fun ⟨q, hq⟩ => ⟨u * q, by rw [hq]; ring⟩, fun ⟨q, hq⟩ => ⟨gaussConj u * q, by
    calc α = (u * gaussConj u) * (π * q) := by rw [huc, one_mul, hq]
      _ = (u * π) * (gaussConj u * q) := by ring⟩⟩
theorem gam_guard_3_closed_vs_asymmetric_conjugation (v : ℤ) (α : GaussInt) :
    gaussLocalOrderSum v gaussClosedCosetPrefix (gaussConj α) = gaussLocalOrderSum v gaussClosedCosetPrefix α ∧
    gaussLocalOrderSum 0 [⟨1, 2⟩] ⟨1, 2⟩ = 0 ∧ gaussLocalOrderSum 0 [⟨1, 2⟩] (gaussConj ⟨1, 2⟩) = 1 := by
  have h5 := gauss_five_way_law1_single_carrier_lock.2.2.2.2
  have hpr : ∀ π ∈ gaussClosedCosetPrefix, isGaussPrimaryPrime π := fun π hπ => by
    have hmem : π ∈ ({x : GaussInt | isGaussPrimaryPrime x} : Set GaussInt) := by
      rw [← h5]; simp only [gaussClosedCosetPrefix, List.mem_cons, List.not_mem_nil, or_false] at hπ
      rcases hπ with rfl | rfl | rfl | rfl <;> [exact ⟨⟨by norm_num, by norm_num⟩, Or.inl rfl⟩;
        exact ⟨⟨by norm_num, by norm_num⟩, Or.inr (Or.inr ⟨5, by norm_num, by norm_num, by norm_num [gaussNormSq]⟩)⟩;
        exact ⟨⟨by norm_num, by norm_num⟩, Or.inr (Or.inr ⟨5, by norm_num, by norm_num, by norm_num [gaussNormSq]⟩)⟩;
        exact ⟨⟨by norm_num, by norm_num⟩, Or.inr (Or.inl ⟨3, by norm_num, by norm_num, rfl⟩)⟩]
    exact hmem
  have hpw : gaussClosedCosetPrefix.Pairwise (· ≠ ·) := by
    simp only [gaussClosedCosetPrefix, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
    refine ⟨?_, ?_, ?_, fun _ h => False.elim h⟩
    · rintro p (rfl | rfl | rfl) h
      · exact absurd (congrArg GaussInt.im h) (by norm_num)
      · exact absurd (congrArg GaussInt.re h) (by norm_num)
      · exact absurd (congrArg GaussInt.re h) (by norm_num)
    · rintro p (rfl | rfl) h <;> exact absurd (congrArg GaussInt.re h) (by norm_num)
    · rintro p rfl h; exact absurd (congrArg GaussInt.re h) (by norm_num)
  refine ⟨?_, gaussLocalOrder_1p2i_vs_2pi_witness.1, by simp only [gaussLocalOrderSum, gaussStepList, bPulseGauss, bPulseℤ, gaussNormSq, gaussConj, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil]; norm_num⟩
  rw [gaussLocalOrderSum_eq_spec v hpw hpr (gaussConj α), gaussLocalOrderSum_eq_spec v hpw hpr α]
  have h11_c : gaussConj ⟨1, 1⟩ = (-gaussI) * ⟨1, 1⟩ := by ext <;> simp [gaussConj, gaussI]
  have h12_c : gaussConj ⟨1, 2⟩ = (-gaussI) * ⟨2, 1⟩ := by ext <;> simp [gaussConj, gaussI]
  have h21_c : gaussConj ⟨2, 1⟩ = (-gaussI) * ⟨1, 2⟩ := by ext <;> simp [gaussConj, gaussI]
  have h30_c : gaussConj ⟨3, 0⟩ = ⟨3, 0⟩ := by ext <;> simp [gaussConj]
  have h_uni : gaussNormSq (-gaussI) = 1 := by unfold gaussNormSq gaussI; norm_num
  have h_bp : ∀ π : GaussInt, bPulseGauss π (gaussConj α) = bPulseGauss (gaussConj π) α := fun π => by rw [← bPulseGauss_conj_symm π (gaussConj α), gaussConj_involutive]
  have hb11 := h_bp ⟨1, 1⟩; have hb12 := h_bp ⟨1, 2⟩; have hb21 := h_bp ⟨2, 1⟩; have hb30 := h_bp ⟨3, 0⟩
  rw [h11_c, bPulseGauss_unit_mul_left h_uni one_plus_i_ne_zero] at hb11; rw [h12_c, bPulseGauss_unit_mul_left h_uni (by intro h; have := congrArg GaussInt.re h; norm_num at this)] at hb12
  rw [h21_c, bPulseGauss_unit_mul_left h_uni (by intro h; have := congrArg GaussInt.re h; norm_num at this)] at hb21; rw [h30_c] at hb30
  have hsq_dvd : (∃ π ∈ gaussClosedCosetPrefix, π * π ∣ gaussConj α) ↔ (∃ π ∈ gaussClosedCosetPrefix, π * π ∣ α) := by
    have hdvd_conj : ∀ π : GaussInt, π * π ∣ gaussConj α ↔ gaussConj π * gaussConj π ∣ α := fun π => by
      rw [← gaussConj_mul]; exact ⟨fun ⟨q, hq⟩ => ⟨gaussConj q, by rw [← gaussConj_involutive α, hq, gaussConj_mul]⟩, fun ⟨q, hq⟩ => ⟨gaussConj q, by rw [← gaussConj_involutive (π * π), ← gaussConj_mul, ← hq]⟩⟩
    have hsq_assoc : ∀ π1 π2 : GaussInt, gaussConj π1 = (-gaussI) * π2 → (gaussConj π1 * gaussConj π1 ∣ α ↔ π2 * π2 ∣ α) := fun π1 π2 heq => by
      rw [heq, show (-gaussI) * π2 * ((-gaussI) * π2) = -(π2 * π2) by rw [show (-gaussI) * π2 * ((-gaussI) * π2) = (gaussI * gaussI) * (π2 * π2) by ring, gaussI_sq]; ring]
      exact ⟨fun ⟨q, hq⟩ => ⟨-q, by linear_combination hq⟩, fun ⟨q, hq⟩ => ⟨-q, by linear_combination hq⟩⟩
    simp only [gaussClosedCosetPrefix, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    rw [hdvd_conj ⟨1, 1⟩, hdvd_conj ⟨1, 2⟩, hdvd_conj ⟨2, 1⟩, hdvd_conj ⟨3, 0⟩, hsq_assoc ⟨1, 1⟩ ⟨1, 1⟩ h11_c, hsq_assoc ⟨1, 2⟩ ⟨2, 1⟩ h12_c, hsq_assoc ⟨2, 1⟩ ⟨1, 2⟩ h21_c, h30_c]
    exact ⟨fun h => h.elim Or.inl (fun h => h.elim (fun x => Or.inr (Or.inr (Or.inl x))) (fun h => h.elim (fun x => Or.inr (Or.inl x)) (fun x => Or.inr (Or.inr (Or.inr x))))),
      fun h => h.elim Or.inl (fun h => h.elim (fun x => Or.inr (Or.inr (Or.inl x))) (fun h => h.elim (fun x => Or.inr (Or.inl x)) (fun x => Or.inr (Or.inr (Or.inr x)))))⟩
  have hsum_eq : (gaussClosedCosetPrefix.map (fun π => if bPulseGauss π (gaussConj α) = 1 then 1 else 0)).sum = (gaussClosedCosetPrefix.map (fun π => if bPulseGauss π α = 1 then 1 else 0)).sum := by
    simp only [gaussClosedCosetPrefix, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hb11, hb12, hb21, hb30]; ring
  rw [hsum_eq]; by_cases hex : ∃ π ∈ gaussClosedCosetPrefix, π * π ∣ α <;> [rw [ite_eq_left (hsq_dvd.mpr hex), ite_eq_left hex]; rw [ite_eq_right (fun h => hex (hsq_dvd.mp h)), ite_eq_right hex]]
def bilateralBothStrikes (W π A : GaussInt) : ℤ := ∑ r ∈ voronoiTileFinset (gaussAnchorDouble W), bPulseGauss π (A - r) * bPulseGauss π (A + r)
def bilateralLowerOnlyStrikes (W π A : GaussInt) : ℤ := ∑ r ∈ voronoiTileFinset (gaussAnchorDouble W), bPulseGauss π (A - r) * (1 - bPulseGauss π (A + r))
def bilateralUpperOnlyStrikes (W π A : GaussInt) : ℤ := ∑ r ∈ voronoiTileFinset (gaussAnchorDouble W), (1 - bPulseGauss π (A - r)) * bPulseGauss π (A + r)
def bilateralNeitherStrikes (W π A : GaussInt) : ℤ := ∑ r ∈ voronoiTileFinset (gaussAnchorDouble W), (1 - bPulseGauss π (A - r)) * (1 - bPulseGauss π (A + r))
theorem a1p2i_bilateral_separation_witness :
    gaussNormSq (2 * (⟨1, 2⟩ : GaussInt)) = 20 ∧ gaussNormSq (⟨1, 2⟩ * gaussConj ⟨1, 2⟩) = 25 ∧
    (⟨1, 2⟩ : GaussInt) ∣ 2 * ⟨1, 2⟩ ∧ (⟨1, 2⟩ : GaussInt) ∣ ⟨1, 2⟩ * gaussConj ⟨1, 2⟩ ∧
    ¬ ((⟨2, 1⟩ : GaussInt) ∣ 2 * ⟨1, 2⟩) ∧ (⟨2, 1⟩ : GaussInt) ∣ ⟨1, 2⟩ * gaussConj ⟨1, 2⟩ ∧
    bilateralBothStrikes ⟨0, 5⟩ ⟨1, 2⟩ ⟨1, 2⟩ = 10 ∧ bilateralLowerOnlyStrikes ⟨0, 5⟩ ⟨1, 2⟩ ⟨1, 2⟩ = 0 ∧
    bilateralUpperOnlyStrikes ⟨0, 5⟩ ⟨1, 2⟩ ⟨1, 2⟩ = 0 ∧ bilateralNeitherStrikes ⟨0, 5⟩ ⟨1, 2⟩ ⟨1, 2⟩ = 40 ∧
    bilateralBothStrikes ⟨0, 5⟩ ⟨2, 1⟩ ⟨1, 2⟩ = 0 ∧ bilateralLowerOnlyStrikes ⟨0, 5⟩ ⟨2, 1⟩ ⟨1, 2⟩ = 10 ∧
    bilateralUpperOnlyStrikes ⟨0, 5⟩ ⟨2, 1⟩ ⟨1, 2⟩ = 10 ∧ bilateralNeitherStrikes ⟨0, 5⟩ ⟨2, 1⟩ ⟨1, 2⟩ = 30 := by
  have h12_ne : (⟨1, 2⟩ : GaussInt) ≠ 0 := by intro h; have := congrArg GaussInt.re h; norm_num at this
  have h21_ne : (⟨2, 1⟩ : GaussInt) ≠ 0 := by intro h; have := congrArg GaussInt.re h; norm_num at this
  have h12_W : (⟨1, 2⟩ : GaussInt) ∣ ⟨0, 5⟩ := ⟨⟨2, 1⟩, by ext <;> simp⟩; have h21_W : (⟨2, 1⟩ : GaussInt) ∣ ⟨0, 5⟩ := ⟨⟨1, 2⟩, by ext <;> simp⟩
  have h12_2A : (⟨1, 2⟩ : GaussInt) ∣ 2 * ⟨1, 2⟩ := ⟨2, by ring⟩
  have h2_12 : (2 : GaussInt) * ⟨1, 2⟩ = ⟨2, 4⟩ := by ext <;> simp [show (2 : GaussInt) = 1 + 1 from rfl]
  have h21_not_2A : ¬ ((⟨2, 1⟩ : GaussInt) ∣ 2 * ⟨1, 2⟩) := by rw [h2_12, ← bPulseGauss_eq_zero_iff_not_dvd h21_ne]; unfold bPulseGauss bPulseℤ gaussNormSq gaussConj; norm_num
  have hsum10 : ∀ (π : GaussInt), π ≠ 0 → π ∣ ⟨0, 5⟩ → ∀ sg : GaussInt, (∑ a ∈ voronoiTileFinset ⟨0, 5⟩, bPulseGauss π (⟨1, 2⟩ + sg * a) = 5) →
      ∑ r ∈ voronoiTileFinset (gaussAnchorDouble ⟨0, 5⟩), bPulseGauss π (⟨1, 2⟩ + sg * r) = 10 := by
    intro π hπ hπW sg h5; have hV := gaussAnchorDouble_ne_zero w05_ne_zero; have hπV := dvd_trans hπW (dvd_mul_left (⟨0, 5⟩ : GaussInt) (⟨1, 1⟩ : GaussInt))
    have hdiff : ∀ a : GaussInt, ∀ s : Bool, π ∣ gaussDoubleLiftSlot ⟨0, 5⟩ a s - a := fun a s => by
      unfold gaussDoubleLiftSlot; rcases dvd_trans hπV ((voronoiResidue_eq_iff_dvd_sub hV).mp (voronoiResidue_self (α := if s then a + ⟨0, 5⟩ else a) hV)) with ⟨c, hc⟩
      cases s with | false => exact ⟨c, by simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢; exact hc⟩ | true => rcases hπW with ⟨kW, hkW⟩; exact ⟨c + kW, by simp only [↓reduceIte] at hc ⊢; linear_combination hc + hkW⟩
    have h_inv : ∀ a : GaussInt, ∀ s : Bool, bPulseGauss π (⟨1, 2⟩ + sg * gaussDoubleLiftSlot ⟨0, 5⟩ a s) = bPulseGauss π (⟨1, 2⟩ + sg * a) := fun a s => by
      rcases hdiff a s with ⟨c, hc⟩; exact bPulseGauss_shift_dvd hπ ⟨sg * c, by linear_combination sg * hc⟩
    rw [sum_voronoiTile_anchorDouble w05_ne_zero, Finset.sum_congr rfl fun a _ => by rw [h_inv a false, h_inv a true]]; simp_rw [← two_mul, ← Finset.mul_sum, h5]; norm_num
  have h12_sum10 : ∑ r ∈ voronoiTileFinset (gaussAnchorDouble ⟨0, 5⟩), bPulseGauss ⟨1, 2⟩ (⟨1, 2⟩ - r) = 10 := by simpa [neg_one_mul, ← sub_eq_add_neg] using hsum10 ⟨1, 2⟩ h12_ne h12_W (-1) (by rw [sum_voronoiTile_0_5]; simp only [sum_box2Finset]; unfold bPulseGauss bPulseℤ gaussNormSq gaussConj; norm_num)
  have h21_sum10_sub : ∑ r ∈ voronoiTileFinset (gaussAnchorDouble ⟨0, 5⟩), bPulseGauss ⟨2, 1⟩ (⟨1, 2⟩ - r) = 10 := by simpa [neg_one_mul, ← sub_eq_add_neg] using hsum10 ⟨2, 1⟩ h21_ne h21_W (-1) (by rw [sum_voronoiTile_0_5]; simp only [sum_box2Finset]; unfold bPulseGauss bPulseℤ gaussNormSq gaussConj; norm_num)
  have h21_sum10_add : ∑ r ∈ voronoiTileFinset (gaussAnchorDouble ⟨0, 5⟩), bPulseGauss ⟨2, 1⟩ (⟨1, 2⟩ + r) = 10 := by simpa [one_mul] using hsum10 ⟨2, 1⟩ h21_ne h21_W 1 (by rw [sum_voronoiTile_0_5]; simp only [sum_box2Finset]; unfold bPulseGauss bPulseℤ gaussNormSq gaussConj; norm_num)
  have h12_eq : ∀ r : GaussInt, bPulseGauss ⟨1, 2⟩ (⟨1, 2⟩ + r) = bPulseGauss ⟨1, 2⟩ (⟨1, 2⟩ - r) := fun r => (bilateral_reflection_of_dvd_two_mul h12_ne h12_2A).2.symm
  have h12_sq : ∀ r : GaussInt, bPulseGauss ⟨1, 2⟩ (⟨1, 2⟩ - r) * bPulseGauss ⟨1, 2⟩ (⟨1, 2⟩ - r) = bPulseGauss ⟨1, 2⟩ (⟨1, 2⟩ - r) := fun r => by rcases bPulseGauss_eq_zero_or_one h12_ne (α := ⟨1, 2⟩ - r) with h | h <;> simp [h]
  have h21_disj : ∀ r : GaussInt, bPulseGauss ⟨2, 1⟩ (⟨1, 2⟩ - r) * bPulseGauss ⟨2, 1⟩ (⟨1, 2⟩ + r) = 0 := fun r => (bilateral_reflection_disjoint_of_not_dvd_two_mul h21_ne h21_not_2A).2
  have htile50 : ((voronoiTileFinset (gaussAnchorDouble ⟨0, 5⟩)).card : ℤ) = 50 := by rw [voronoiTileFinset_card (gaussAnchorDouble_ne_zero w05_ne_zero), gaussAnchorDouble_normSq]; unfold gaussNormSq; norm_num
  refine ⟨by rw [h2_12]; unfold gaussNormSq; norm_num, by unfold gaussNormSq gaussConj; norm_num, h12_2A, ⟨gaussConj ⟨1, 2⟩, rfl⟩, h21_not_2A, ⟨⟨2, -1⟩, by ext <;> simp [gaussConj]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold bilateralBothStrikes; simp_rw [h12_eq, h12_sq]; exact h12_sum10
  · unfold bilateralLowerOnlyStrikes; simp_rw [h12_eq, mul_sub, mul_one, h12_sq, sub_self, Finset.sum_const_zero]
  · unfold bilateralUpperOnlyStrikes; simp_rw [h12_eq, sub_mul, one_mul, h12_sq, sub_self, Finset.sum_const_zero]
  · unfold bilateralNeitherStrikes; simp_rw [h12_eq, show ∀ r : GaussInt, (1 - bPulseGauss ⟨1, 2⟩ (⟨1, 2⟩ - r)) * (1 - bPulseGauss ⟨1, 2⟩ (⟨1, 2⟩ - r)) = 1 - bPulseGauss ⟨1, 2⟩ (⟨1, 2⟩ - r) by intro r; linarith [h12_sq r], Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, htile50, h12_sum10]; norm_num
  · unfold bilateralBothStrikes; simp_rw [h21_disj, Finset.sum_const_zero]
  · unfold bilateralLowerOnlyStrikes; simp_rw [mul_sub, mul_one, h21_disj, sub_zero]; exact h21_sum10_sub
  · unfold bilateralUpperOnlyStrikes; simp_rw [sub_mul, one_mul, h21_disj, sub_zero]; exact h21_sum10_add
  · unfold bilateralNeitherStrikes; simp_rw [show ∀ r : GaussInt, (1 - bPulseGauss ⟨2, 1⟩ (⟨1, 2⟩ - r)) * (1 - bPulseGauss ⟨2, 1⟩ (⟨1, 2⟩ + r)) = 1 - bPulseGauss ⟨2, 1⟩ (⟨1, 2⟩ - r) - bPulseGauss ⟨2, 1⟩ (⟨1, 2⟩ + r) + bPulseGauss ⟨2, 1⟩ (⟨1, 2⟩ - r) * bPulseGauss ⟨2, 1⟩ (⟨1, 2⟩ + r) by intro r; ring, h21_disj, add_zero, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, htile50, h21_sum10_sub, h21_sum10_add]; norm_num
end
end ExactFlickerTheorem.RiemannHypothesis.Research.GaussianAnchorBisectionBridge
