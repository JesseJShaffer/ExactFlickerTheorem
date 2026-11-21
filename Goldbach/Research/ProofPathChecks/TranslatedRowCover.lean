import Goldbach.Research.ProofPathChecks.RailCellMoments
import Mathlib.Data.Fintype.BigOperators

/-! Later cells keep the lower FTDM address fixed. This file characterizes the
rows that can reappear on a specified stride, including a separate square-root
test at each source. The same translated cell can supply more than one row. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.TranslatedRowCover

open Goldbach.Research.ProofPathChecks.RailCellMoments
  (placedRows mem_placed upperOwner upperOwner_eq lostFromLater lost_owner_on_translation
    transferSources)
open Goldbach.Research.ProofPathChecks.ProgressionTargetMoments (primeWindow mem_primeWindow)

def phaseRows (Y k c D : ℕ) : Finset ℕ :=
  (primeWindow (9*Y) (10*Y)).filter fun a => (60*k+c-a).Coprime (60*D)

def bankRows (A Y k c D : ℕ) (J : Finset ℕ) : Finset ℕ :=
  J.biUnion fun j => placedRows A Y (k+D*j) c

private theorem translated_upper {Y k a : ℕ} (hk : Y≤k) (ha : a<10*Y) (c D j : ℕ) :
    60*(k+D*j)+c-a = (60*k+c-a)+(60*D)*j := by
  rw [Nat.mul_add, Nat.mul_assoc]
  omega

/-- A later prime on even one positive translation certifies the original upper address
as a unit of the whole stride. This applies also when the original address is composite. -/
theorem translated_subset_phase {A Y k D j : ℕ} (hA : 0<A) (hk : Y≤k)
    (hD : 0<D) (hj : 0<j) (c : ℕ) : placedRows A Y (k+D*j) c ⊆ phaseRows Y k c D := by
  intro a ha
  obtain ⟨hi,hp,hq⟩ := (mem_placed hA (by omega : Y≤k+D*j)).mp ha
  obtain ⟨hal,hah⟩ := Finset.mem_Ico.mp hi
  rw [translated_upper hk hah] at hq
  refine Finset.mem_filter.mpr ⟨mem_primeWindow.mpr ⟨hal,hah,hp⟩,?_⟩
  apply (Nat.coprime_add_mul_left_left _ _ j).mp
  apply hq.coprime_iff_not_dvd.mpr
  have hm := Nat.le_mul_of_pos_right (60*D) hj
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

/-- Dirichlet supplies the same lower address at arbitrarily late translated cells
exactly when its actual upper address is a unit of the stride. -/
theorem phase_iff_arbitrarily_late {A Y k D : ℕ} (hA : 0<A) (hk : Y≤k)
    (hD : 0<D) (c a : ℕ) :
    a ∈ phaseRows Y k c D ↔
      ∀ H : ℕ, ∃ j : ℕ, H<j ∧ a ∈ placedRows A Y (k+D*j) c := by
  constructor
  · intro ha H
    obtain ⟨hw,hu⟩ := Finset.mem_filter.mp ha
    obtain ⟨hal,hah,hp⟩ := mem_primeWindow.mp hw
    let g := 60*k+c-a
    obtain ⟨q,hbig,hq,he⟩ := Nat.forall_exists_prime_gt_and_modEq
      (g+(60*D)*H) (by omega : 60*D≠0) hu
    obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (show g≤q by omega)).mp he.symm
    have heq : q=g+(60*D)*j := by omega
    have hjH : H<j := by
      by_contra! h
      have := Nat.mul_le_mul_left (60*D) h
      omega
    refine ⟨j,hjH,(mem_placed hA (by omega : Y≤k+D*j)).mpr
      ⟨Finset.mem_Ico.mpr ⟨hal,hah⟩,hp,?_⟩⟩
    rwa [translated_upper hk hah, ←heq]
  · intro h
    obtain ⟨j,hj,ha⟩ := h 0
    exact translated_subset_phase hA hk hD hj c ha

/-- A common finite bank supplies the complete phase set on any finite set of offsets,
including all six rails of five. Every chosen translation can exceed a specified bound. -/
theorem finite_bank_all_offsets {A Y k D : ℕ} (hA : 0<A) (hk : Y≤k) (hD : 0<D)
    (C : Finset ℕ) (H : ℕ) :
    ∃ J : Finset ℕ, (∀ j∈J, H<j) ∧ ∀ c∈C, bankRows A Y k c D J = phaseRows Y k c D := by
  classical
  let rows := C.biUnion fun c => (phaseRows Y k c D).image fun a => (c,a)
  have supply (r : ↥rows) : ∃ j, H<j ∧ r.val.2 ∈ placedRows A Y (k+D*j) r.val.1 := by
    obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp r.property
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hc
    rw [←he]
    exact (phase_iff_arbitrarily_late hA hk hD c a).mp ha H
  choose pick good using supply
  let J := Finset.univ.image pick
  refine ⟨J,?_,?_⟩
  · intro j hj
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hj
    exact (good r).1
  · intro c hc
    apply Finset.Subset.antisymm
    · intro a ha
      obtain ⟨j,hj,hd⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hj
      exact translated_subset_phase hA hk hD (by have := (good r).1; omega) c hd
    · intro a ha
      have hr : (c,a) ∈ rows := Finset.mem_biUnion.mpr
        ⟨c,hc,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩
      let r : ↥rows := ⟨(c,a),hr⟩
      exact Finset.mem_biUnion.mpr ⟨pick r,Finset.mem_image_of_mem _ (Finset.mem_univ r),(good r).2⟩

/-- On a phase row, the original pair is prime exactly when every square-onset
source can be included in a stride on which this same lower row returns. -/
theorem placed_iff_square_source_replays {A Y k c a D : ℕ} (hA : 0<A) (hk : Y≤k)
    (hD : 0<D) (ha : a ∈ phaseRows Y k c D) :
    a ∈ placedRows A Y k c ↔ ∀ p : ℕ, p.Prime → p^2≤60*k+c-a →
      ∀ H : ℕ, ∃ j : ℕ, H<j ∧ a ∈ placedRows A Y (k+(D*p)*j) c := by
  obtain ⟨hw,hu⟩ := Finset.mem_filter.mp ha
  obtain ⟨hal,hah,hp⟩ := mem_primeWindow.mp hw
  let g := 60*k+c-a
  have hg : 2≤g := by dsimp [g]; omega
  constructor
  · intro h p hpr hs
    have hgp := ((mem_placed hA hk).mp h).2.2
    have hlt : p<g := by
      change p^2≤g at hs
      nlinarith [hpr.two_le]
    apply (phase_iff_arbitrarily_late hA hk (Nat.mul_pos hD hpr.pos) c a).mp
    refine Finset.mem_filter.mpr ⟨hw,?_⟩
    rw [←Nat.mul_assoc,Nat.coprime_mul_iff_right]
    exact ⟨hu,hgp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpr.pos hlt)⟩
  · intro h
    refine (mem_placed hA hk).mpr ⟨Finset.mem_Ico.mpr ⟨hal,hah⟩,hp,?_⟩
    change g.Prime
    by_contra hc
    let p := g.minFac
    have hpr : p.Prime := Nat.minFac_prime (by omega)
    have hs : p^2≤g := Nat.minFac_sq_le_self (by omega) hc
    have hphase := (phase_iff_arbitrarily_late hA hk (Nat.mul_pos hD hpr.pos) c a).mpr (h p hpr hs)
    have hunit := (Finset.mem_filter.mp hphase).2
    have hd : p ∣ 60*(D*p) := dvd_mul_of_dvd_right (dvd_mul_left p D) 60
    have hone := Nat.eq_one_of_dvd_coprimes hunit (Nat.minFac_dvd g) hd
    exact hpr.ne_one hone

def bankLosses (A Y k c D : ℕ) (J : Finset ℕ) : Finset ℕ :=
  (bankRows A Y k c D J).filter fun a => upperOwner A (60*k+c) a ≠ 60*k+c-a

/-- The one proper owner on a lost row avoids every translation that supplied
that particular row. -/
theorem bank_lost_owner {A Y k c D a : ℕ} {J : Finset ℕ} (hA : 0<A) (hk : Y≤k)
    (ha : a ∈ bankLosses A Y k c D J) :
    let p := upperOwner A (60*k+c) a
    p ∈ (Goldbach.Research.SquareTailCoverage.sources (60*k+c).sqrt).toFinset ∧
    p^2≤60*k+c-a ∧ p∣60*k+c-a ∧
    ∀ j∈J, a ∈ placedRows A Y (k+D*j) c → ¬p∣(60*D)*j := by
  intro p
  obtain ⟨hb,hl⟩ := Finset.mem_filter.mp ha
  have read (j : ℕ) (hj : a ∈ placedRows A Y (k+D*j) c) :=
    lost_owner_on_translation hA hk (Nat.le_add_right k (D*j))
      (show a ∈ lostFromLater A Y k (k+D*j) c from Finset.mem_filter.mpr ⟨hj,hl⟩)
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hb
  have h := read j hj
  refine ⟨(Finset.mem_filter.mp h.1).1,h.2.1,h.2.2,?_⟩
  intro i _ hi
  simpa [Nat.mul_assoc] using (Finset.mem_filter.mp (read i hi).1).2

/-- A lower address that wins in several later cells is charged just once at
the original target. Each summand is a fiber of the native received upper LPF. -/
theorem bank_owner_partition {A Y k : ℕ} (hA : 0<A) (hk : Y≤k) (c D : ℕ) (J : Finset ℕ) :
    let B := bankRows A Y k c D J
    let L := bankLosses A Y k c D J
    B.card = (B ∩ placedRows A Y k c).card +
      ∑ p ∈ (Goldbach.Research.SquareTailCoverage.sources (60*k+c).sqrt).toFinset,
        (L.filter fun a => upperOwner A (60*k+c) a=p).card := by
  intro B L
  have he : B.filter (fun a => upperOwner A (60*k+c) a=60*k+c-a) = B ∩ placedRows A Y k c := by
    ext a
    rw [Finset.mem_filter,Finset.mem_inter]
    apply and_congr_right
    intro ha
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨hi,hp,_⟩ := (mem_placed hA (by omega : Y≤k+D*j)).mp hj
    have := (Finset.mem_Ico.mp hi).2
    rw [upperOwner_eq hA (by omega),mem_placed hA hk]
    exact ⟨fun h => ⟨hi,hp,h ▸ Nat.minFac_prime (by omega)⟩,fun h => h.2.2.minFac_eq⟩
  have h := Finset.card_filter_add_card_filter_not (s := B)
    (fun a => upperOwner A (60*k+c) a=60*k+c-a)
  rw [he] at h
  have hf := Finset.card_eq_sum_card_fiberwise (s := L) (f := upperOwner A (60*k+c))
    (fun a (ha : a ∈ L) => (bank_lost_owner hA hk ha).1)
  change _ + L.card = B.card at h
  rwa [←hf,eq_comm]

/-- Finite set cover by counting ordered donor samples with replacement.
Each lower address may miss at most d candidate cells. -/
theorem small_bank_of_miss_bound {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (hit : α → Finset β) (d m : ℕ) (hd : ∀ a, (Finset.univ \ hit a).card≤d)
    (hs : Fintype.card α*d^m<(Fintype.card β)^m) :
    ∃ J : Finset β, J.card≤m ∧ ∀ a, ∃ j∈J, j∈hit a := by
  classical
  let miss := fun a => Fintype.piFinset fun _ : Fin m => Finset.univ \ hit a
  let bad := Finset.univ.biUnion miss
  have hbad : bad.card < (Finset.univ : Finset (Fin m → β)).card := by
    calc
      bad.card ≤ ∑ a, (miss a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a : α, d^m := Finset.sum_le_sum (fun a _ => by
        dsimp only [miss]
        rw [Fintype.card_piFinset_const]
        exact Nat.pow_le_pow_left (hd a) m)
      _ = Fintype.card α*d^m := by simp
      _ < _ := by simpa [Fintype.card_pi_const] using hs
  obtain ⟨f,_,hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  refine ⟨Finset.univ.image f, by simpa using (Finset.card_image_le (s := Finset.univ) (f := f)),?_⟩
  intro a
  by_contra! h
  apply hf
  refine Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ a,Fintype.mem_piFinset.mpr ?_⟩
  intro i
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h (f i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩

/-- Given a focal later prime, a free source p excludes exactly one target
residue. When that residue is nonzero the remaining p-1 choices yield these moments.
If zero is excluded the local factor is constant. -/
theorem focal_source_moments {l : ℚ} (hl : 1<l) :
    let d := (l+1)/l
    let u := (l+1)*(l-1)/l^2
    let m := (d+(l-1)*u)/l
    m=1+1/l^3 ∧ (d^2+(l-1)*u^2)/l=m^2*(1+(l-1)/(l^2-l+1)^2) := by
  have hn : l≠0 := by linarith
  have hf : l^2-l+1≠0 := by nlinarith [sq_nonneg (l-1)]
  dsimp only
  constructor <;> field_simp <;> ring

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.TranslatedRowCover
