import Goldbach.Research.ProofPathChecks.TranslatedRowCover
import Goldbach.Research.ProofPathChecks.SegmentedRailCoverage

/-! Finite translated prime receipts for each active square source.
A dyadic multiple of the existing stride selects a reduced residue whose
first prime already lies above the original window. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.SquareSourceReturns

open Goldbach.Research.ProofPathChecks.TranslatedRowCover
  (phaseRows translated_subset_phase phase_iff_arbitrarily_late)
open Goldbach.Research.ProofPathChecks.RailCellMoments (placedRows mem_placed)
open Goldbach.Research.ProofPathChecks.ProgressionTargetMoments (mem_primeWindow)

/-- B bounds the first prime in every reduced class of every positive modulus at most X. -/
def CoversReduced (X B : ℕ) : Prop := ∀ m, 0<m → m≤X → ∀ r, r<m → r.Coprime m →
  ∃ q : ℕ, q≤B ∧ q.Prime ∧ q ≡ r [MOD m]

private noncomputable def firstInClass (m r : ℕ) : ℕ :=
  if h : 0<m ∧ r.Coprime m then Nat.find (Nat.forall_exists_prime_gt_and_modEq 0 h.1.ne' h.2)
  else 0

noncomputable def firstPrimeCeiling (X : ℕ) : ℕ :=
  ((Finset.range (X+1)) ×ˢ (Finset.range (X+1))).sup fun v => firstInClass v.1 v.2

theorem firstPrimeCeiling_spec (X : ℕ) : CoversReduced X (firstPrimeCeiling X) := by
  intro m hm hmX r hr hunit
  refine ⟨firstInClass m r,?_,?_⟩
  · exact Finset.le_sup (s := (Finset.range (X+1)) ×ˢ (Finset.range (X+1)))
      (f := fun v => firstInClass v.1 v.2) (b := (m,r))
      (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩)
  · rw [firstInClass,dite_eq_left ⟨hm,hunit⟩]
    exact (Nat.find_spec (Nat.forall_exists_prime_gt_and_modEq 0 hm.ne' hunit)).2

/-- For every even physical stride Q up to X, lifting to a modulus at most 4X
forces the next prime receipt beyond X while preserving the physical Q-residue. -/
theorem bounded_return {g Q X B : ℕ} (hg : g≤X) (hQ : 0<Q) (hle : Q≤X)
    (heven : 2∣Q) (hu : g.Coprime Q) (hB : CoversReduced (4*X) B) :
    ∃ j : ℕ, 0<j ∧ X<g+Q*j ∧ g+Q*j≤B ∧ (g+Q*j).Prime := by
  let h := (X/Q).log2
  let N := Q*2^(h+1)
  have hsmall : Q*2^h≤X :=
    (Nat.mul_le_mul_left Q (Nat.log2_self_le (Nat.div_pos hle hQ).ne')).trans (Nat.mul_div_le X Q)
  have hlarge : X<N := by
    have := (Nat.div_lt_iff_lt_mul hQ).mp (Nat.lt_log2_self (n := X/Q))
    simpa [N,h,Nat.mul_comm] using this
  have hhigh : N≤2*X := by
    dsimp only [N]
    rw [pow_succ,←Nat.mul_assoc]
    omega
  have hdiv : Q∣N := dvd_mul_right Q _
  have htwo := hu.coprime_dvd_right heven
  have huN : g.Coprime N := Nat.coprime_mul_iff_right.mpr ⟨hu,htwo.pow_right _⟩
  have hclass : (g+N).Coprime (2*N) := by
    apply Nat.coprime_mul_iff_right.mpr
    exact ⟨(Nat.add_coprime_iff_left (heven.trans hdiv)).mpr htwo,
      (Nat.add_coprime_iff_left (dvd_refl N)).mpr huN⟩
  have hr : g+N<2*N := by omega
  obtain ⟨q,hceil,hpr,hmod⟩ := hB (2*N) (by omega) (by omega) (g+N) hr hclass
  have hrepr : q%(2*N)=g+N := Eq.trans hmod (Nat.mod_eq_of_lt hr)
  have hq := Nat.mod_le q (2*N)
  have hback := (hmod.of_dvd (hdiv.trans (dvd_mul_left N 2))).trans
    (Nat.add_modEq_left_iff.mpr hdiv)
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (show g≤q by omega)).mp hback.symm
  have heq : g+Q*j=q := by omega
  exact ⟨j,by by_contra! hz; simp [show j=0 by omega] at heq; omega,
    by omega,by rwa [heq],by rwa [heq]⟩

private theorem received_upper {Y k a : ℕ} (hk : Y≤k) (ha : a<10*Y) (c D p j : ℕ) :
    60*(k+D*p*j)+c-a = (60*k+c-a)+(60*D*p)*j := by
  rw [Nat.mul_add]
  simp only [Nat.mul_assoc]
  omega

/-- A prime source has a finite translated receipt on this row exactly when it does
not divide the original upper address. All requested rows may use the same X and B. -/
theorem source_return_iff {A Y k c a D p X B : ℕ} (hA : 0<A) (hk : Y≤k) (hD : 0<D)
    (ha : a ∈ phaseRows Y k c D) (hp : p.Prime) (hg : 60*k+c-a≤X)
    (hQ : 60*D*p≤X) (hB : CoversReduced (4*X) B) :
    (∃ j : ℕ, 0<j ∧ X<60*(k+D*p*j)+c-a ∧ 60*(k+D*p*j)+c-a≤B ∧
      a ∈ placedRows A Y (k+D*p*j) c) ↔ ¬p∣60*k+c-a := by
  obtain ⟨hw,hu⟩ := Finset.mem_filter.mp ha
  obtain ⟨hal,hah,hpr⟩ := mem_primeWindow.mp hw
  constructor
  · rintro ⟨j,hj,_,_,hrow⟩
    have hphase := translated_subset_phase hA hk (Nat.mul_pos hD hp.pos) hj c hrow
    have hc := (Finset.mem_filter.mp hphase).2
    rw [←Nat.mul_assoc,Nat.coprime_mul_iff_right] at hc
    exact hp.coprime_iff_not_dvd.mp hc.2.symm
  · intro hclear
    have hunit := Nat.coprime_mul_iff_right.mpr ⟨hu,(hp.coprime_iff_not_dvd.mpr hclear).symm⟩
    have he : 2∣60*D*p := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2∣60) D) p)
    obtain ⟨j,hj,hlo,hhi,hprime⟩ := bounded_return hg (Nat.mul_pos (by omega : 0<60*D) hp.pos)
      hQ he hunit hB
    have hr := received_upper hk hah c D p j
    rw [←hr] at hlo hhi hprime
    exact ⟨j,hj,hlo,hhi,(mem_placed hA (by omega : Y≤k+D*p*j)).mpr
      ⟨Finset.mem_Ico.mpr ⟨hal,hah⟩,hpr,hprime⟩⟩

/-- For all active square sources the same ceiling suffices. A prime seed omits
its own source since its square lies beyond the actual upper address. -/
theorem placed_iff_bounded_square_returns {A Y k c a D X B : ℕ} (hA : 0<A) (hk : Y≤k)
    (hD : 0<D) (ha : a ∈ phaseRows Y k c D) (hE : 60*k+c≤X)
    (hs : 60*D*(60*k+c).sqrt≤X) (hB : CoversReduced (4*X) B) :
    a ∈ placedRows A Y k c ↔ ∀ p : ℕ, p.Prime → p^2≤60*k+c-a →
      ∃ j : ℕ, 0<j ∧ X<60*(k+D*p*j)+c-a ∧ 60*(k+D*p*j)+c-a≤B ∧
        a ∈ placedRows A Y (k+D*p*j) c := by
  obtain ⟨hal,hah,hpr⟩ := mem_primeWindow.mp (Finset.mem_filter.mp ha).1
  let g := 60*k+c-a
  have h2 : 2≤g := by dsimp [g]; omega
  have ret (p : ℕ) (hp : p.Prime) (hp2 : p^2≤g) :=
    source_return_iff hA hk hD ha hp ((Nat.sub_le _ _).trans hE)
      ((Nat.mul_le_mul_left (60*D) (Nat.le_sqrt.mpr
        (by simpa only [←sq] using hp2.trans (Nat.sub_le (60*k+c) a)))).trans hs) hB
  constructor
  · intro hw p hp hsq
    apply (ret p hp hsq).mpr
    have hpG := ((mem_placed hA hk).mp hw).2.2
    intro hd
    have he := (Nat.prime_dvd_prime_iff_eq hp hpG).mp hd
    nlinarith [hp.two_le]
  · intro h
    refine (mem_placed hA hk).mpr ⟨Finset.mem_Ico.mpr ⟨hal,hah⟩,hpr,?_⟩
    change g.Prime
    by_contra hc
    have hp := Nat.minFac_prime (show g≠1 by omega)
    have hsq := Nat.minFac_sq_le_self (show 0<g by omega) hc
    exact (ret g.minFac hp hsq).mp (h g.minFac hp hsq) (Nat.minFac_dvd g)

open LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover (ResidualMidpoint)
open Goldbach.Research.ProofPathChecks.SegmentedRailCoverage
  (binary_goldbach_from_activation_above_5999999)
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)

/-- The unresolved hypothesis here asks for one physical lower row carrying all
finite square-source receipts at each remaining midpoint. -/
theorem binary_goldbach_of_residual_square_returns (A : ℕ) (hA : 0<A)
    (h : ∀ M, 6000000≤M → ResidualMidpoint M → ∃ Y k c a D X B : ℕ,
      60*k+c=2*M ∧ Y≤k ∧ 0<D ∧ a ∈ phaseRows Y k c D ∧ 60*k+c≤X ∧
      60*D*(60*k+c).sqrt≤X ∧ CoversReduced (4*X) B ∧
      ∀ p : ℕ, p.Prime → p^2≤60*k+c-a →
        ∃ j : ℕ, 0<j ∧ X<60*(k+D*p*j)+c-a ∧ 60*(k+D*p*j)+c-a≤B ∧
          a ∈ placedRows A Y (k+D*p*j) c) :
    ∀ E : ℕ, 4≤E → E%2=0 → Nonempty (GoldbachPrimePair E) := by
  apply binary_goldbach_from_activation_above_5999999
  intro M hM hr
  obtain ⟨Y,k,c,a,D,X,B,he,hk,hD,ha,hE,hs,hB,hw⟩ := h M (by omega) hr
  have hp := (placed_iff_bounded_square_returns hA hk hD ha hE hs hB).mpr hw
  have hf := (Finset.mem_inter.mp hp).1
  rw [he] at hf
  apply (Goldbach.Research.WaveActivation.midpointWaveActivation_iff_goldbachPrimePair (by omega)).mpr
  exact (Goldbach.Research.FlickerFTDMTransmission.frameWinners_nonempty_iff_goldbach hA (2*M)).mp ⟨a,hf⟩

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.SquareSourceReturns
