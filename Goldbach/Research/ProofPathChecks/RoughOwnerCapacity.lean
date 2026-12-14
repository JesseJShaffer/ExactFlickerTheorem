import Goldbach.Research.ProofPathChecks.SemiprimeOwnerMatching

/-! Distinct prime labels in the procession areas a(E-a) at one fixed target.
The input set S may be any physical window or phase of the paired receiver. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.RoughOwnerCapacity

open Goldbach.Research.SquareTailCoverage (sources mem_sources)
open Goldbach.Research.ProofPathChecks.SemiprimeOwnerMatching
  (received_semiprime squareStrikes mem_squareStrikes)
open Goldbach.Research.FlickerFTDMTransmission (pairedRead)
open FTDM_Orthogonal_WaveModulator.BurauGapRepresentation (readTDMBurauState)

/-- An oriented prime input and a squarefree two-factor complement. -/
structure Row (E Z a q r : ℕ) : Prop where
  input : a.Prime
  unit : ¬ a ∣ E
  least : q.Prime
  greatest : r.Prime
  rough : Z ≤ q
  distinct : q < r
  target : a + q*r = E

def labels (q r : ℕ → ℕ) (a : ℕ) : Finset ℕ := {a, q a, r a}

def factors (q r : ℕ → ℕ) (a : ℕ) : Finset ℕ := {q a, r a}

theorem Row.input_distinct {E Z a q r : ℕ} (h : Row E Z a q r) : a ≠ q ∧ a ≠ r := by
  constructor
  · intro he
    subst a
    apply h.unit
    rw [← h.target]
    exact dvd_add (dvd_refl _) (dvd_mul_right q r)
  · intro he
    subst a
    apply h.unit
    rw [← h.target]
    exact dvd_add (dvd_refl _) (dvd_mul_left r q)

theorem Row.received {E Z a q r A : ℕ} (h : Row E Z a q r) (hA : 0<A) :
    let s := (pairedRead A E (readTDMBurauState A a)).2
    s.lpfDivisor=q ∧ s.lpfCofactor=r ∧ s.gpfDivisor=r ∧ s.gpfCofactor=q := by
  exact received_semiprime hA (h.target ▸ Nat.le_add_right a (q*r))
    (h.target ▸ Nat.add_sub_cancel_left a (q*r)) h.least h.greatest h.distinct.le

private def other (q r : ℕ → ℕ) (p a : ℕ) := if q a=p then r a else q a

private theorem unique_partner {E Z a p : ℕ} {q r : ℕ → ℕ}
    (h : Row E Z a (q a) (r a)) (hm : p ∈ factors q r a) :
    a+p*other q r p a=E ∧ (other q r p a).Prime ∧ Z≤p := by
  have ho := h.distinct
  have hz := h.rough
  by_cases hl : q a=p
  · rw [show other q r p a = r a by simp [other,hl],← hl]
    exact ⟨h.target,h.greatest,hz⟩
  · have hr : p=r a := by simpa [factors,Ne.symm hl] using hm
    rw [show other q r p a = q a by simp [other,hl],hr]
    simpa [Nat.mul_comm] using And.intro h.target (And.intro h.least (hz.trans ho.le))

/-- Each prime can occur as a factor at most once per eligible prime cofactor.
The set C can impose a physical clip and a primorial phase for each p. -/
theorem factor_degree {E Z : ℕ} {S C : Finset ℕ} {q r : ℕ → ℕ} (p : ℕ)
    (rows : ∀ a∈S, Row E Z a (q a) (r a))
    (clip : ∀ a∈S, ∀ b : ℕ, b.Prime → a+p*b=E → b∈C) :
    (S.filter (fun a => p∈factors q r a)).card ≤ C.card := by
  apply Finset.card_le_card_of_injOn (other q r p)
  · intro a ha
    obtain ⟨hs,hp⟩ := Finset.mem_filter.mp ha
    obtain ⟨he,hb,_⟩ := unique_partner (rows a hs) hp
    exact clip a hs _ hb he
  · intro a ha b hb hab
    obtain ⟨hs,hp⟩ := Finset.mem_filter.mp ha
    obtain ⟨ht,hr⟩ := Finset.mem_filter.mp hb
    have h1 := (unique_partner (rows a hs) hp).1
    have h2 := (unique_partner (rows b ht) hr).1
    rw [hab] at h1
    exact Nat.add_right_cancel (h1.trans h2.symm)

theorem label_degree {E Z : ℕ} {S : Finset ℕ} {q r : ℕ → ℕ} (p : ℕ) (hz : 0<Z)
    (rows : ∀ a∈S, Row E Z a (q a) (r a)) :
    (S.filter (fun a => p∈labels q r a)).card ≤ (sources (E/Z)).toFinset.card+1 := by
  let F := S.filter (fun a => p∈factors q r a)
  have hc : F.card ≤ (sources (E/Z)).toFinset.card := by
    by_cases hZ : Z≤p
    · apply factor_degree (E := E) (Z := Z) p rows
      intro a _ b hb he
      apply List.mem_toFinset.mpr
      apply mem_sources.mpr
      exact ⟨(Nat.le_div_iff_mul_le hz).mpr (by
        have := Nat.mul_le_mul_right b hZ
        rw [Nat.mul_comm b Z]
        exact this.trans ((Nat.le_add_left (p*b) a).trans he.le)),hb⟩
    · have empty : F=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        obtain ⟨hs,hp⟩ := Finset.mem_filter.mp ha
        exact hZ (unique_partner (rows a hs) hp).2.2
      simp [empty]
  have sub : S.filter (fun a => p∈labels q r a) ⊆ insert p F := by
    intro a ha
    obtain ⟨hs,hp⟩ := Finset.mem_filter.mp ha
    rcases Finset.mem_insert.mp hp with he|hf
    · simp [he]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hs,hf⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le ..).trans (Nat.add_le_add_right hc 1))

def Separated (T : Finset ℕ) (q r : ℕ → ℕ) : Prop := (T : Set ℕ).PairwiseDisjoint (labels q r)

private theorem maximal_selection (S : Finset ℕ) (q r : ℕ → ℕ) :
    ∃ T ⊆ S, Separated T q r ∧
      ∀ a∈S, ∃ p∈T.biUnion (labels q r), p∈labels q r a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp [Separated],by simp⟩
  | @insert a S fresh ih =>
    obtain ⟨T,hsub,hdis,hcover⟩ := ih
    by_cases h : ∃ p∈T.biUnion (labels q r), p∈labels q r a
    · exact ⟨T,hsub.trans (Finset.subset_insert ..),hdis,by simpa using And.intro h hcover⟩
    · have hd : Disjoint (labels q r a) (T.biUnion (labels q r)) :=
        Finset.disjoint_left.mpr (fun {_} hp hu => h ⟨_,hu,hp⟩)
      refine ⟨insert a T,Finset.insert_subset_insert _ hsub,?_,?_⟩
      · intro b hb c hc hbc
        rcases Finset.mem_insert.mp hb with rfl|hbt
        · rcases Finset.mem_insert.mp hc with rfl|hct
          · exact (hbc rfl).elim
          · exact hd.mono_right (Finset.subset_biUnion_of_mem _ hct)
        · rcases Finset.mem_insert.mp hc with rfl|hct
          · exact (hd.mono_right (Finset.subset_biUnion_of_mem _ hbt)).symm
          · exact hdis hbt hct hbc
      · intro b hb
        rw [Finset.biUnion_insert]
        rcases Finset.mem_insert.mp hb with hab|hbs
        · subst b
          have ha : a ∈ labels q r a := by simp [labels]
          exact ⟨a,Finset.mem_union_left _ ha,ha⟩
        · obtain ⟨p,hp,hb⟩ := hcover b hbs
          exact ⟨p,Finset.mem_union_right _ hp,hb⟩

/-- A maximal matching of disjoint procession areas covers the entire supplied
window with at most three prime labels per selected row. -/
theorem select_areas {E Z : ℕ} (S : Finset ℕ) (q r : ℕ → ℕ) (hz : 0<Z)
    (rows : ∀ a∈S, Row E Z a (q a) (r a)) :
    ∃ T ⊆ S, Separated T q r ∧
      S.card ≤ 3*T.card*((sources (E/Z)).toFinset.card+1) := by
  classical
  obtain ⟨T,hsub,hdis,hcover⟩ := maximal_selection S q r
  let U := T.biUnion (labels q r)
  have hcard : U.card≤3*T.card := calc
    U.card ≤ ∑ a ∈ T, (labels q r a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ T, 3 := Finset.sum_le_sum (fun _ _ => Finset.card_le_three)
    _ = 3*T.card := by simp [Nat.mul_comm]
  let touched := fun p => S.filter (fun a => p∈labels q r a)
  have hs : S ⊆ U.biUnion touched := by
    intro a ha
    obtain ⟨p,hp,hpa⟩ := hcover a ha
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨ha,hpa⟩⟩
  refine ⟨T,hsub,hdis,?_⟩
  calc
    S.card ≤ (U.biUnion touched).card := Finset.card_le_card hs
    _ ≤ ∑ p ∈ U, (touched p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ U, ((sources (E/Z)).toFinset.card+1) :=
      Finset.sum_le_sum (fun p _ => label_degree p hz rows)
    _ ≤ 3*T.card*((sources (E/Z)).toFinset.card+1) := by
      simpa using Nat.mul_le_mul_right ((sources (E/Z)).toFinset.card+1) hcard

theorem transfer_count {E Z : ℕ} {T : Finset ℕ} {q r : ℕ → ℕ}
    (rows : ∀ a∈T, Row E Z a (q a) (r a)) (hd : Separated T q r) :
    (T.biUnion (factors q r)).card=2*T.card := by
  have sub (a : ℕ) : factors q r a ⊆ labels q r a := Finset.subset_insert ..
  rw [Finset.card_biUnion (fun a ha b hb h => (hd ha hb h).mono (sub a) (sub b))]
  calc
    ∑ a ∈ T, (factors q r a).card = ∑ _a ∈ T, 2 := Finset.sum_congr rfl
      (fun a ha => by simp [factors,(rows a ha).distinct.ne])
    _ = 2*T.card := by simp [Nat.mul_comm]

private theorem prime_label_iff {E Z a p : ℕ} {q r : ℕ → ℕ}
    (h : Row E Z a (q a) (r a)) (hp : p.Prime) :
    p∣a*(E-a) ↔ p∈labels q r a := by
  rw [show E-a=q a*r a from h.target ▸ Nat.add_sub_cancel_left a (q a*r a)]
  simp only [hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp h.input,
    Nat.prime_dvd_prime_iff_eq hp h.least,Nat.prime_dvd_prime_iff_eq hp h.greatest,
    labels,Finset.mem_insert,Finset.mem_singleton]

theorem coprime_areas {E Z a b : ℕ} {q r : ℕ → ℕ} (ha : Row E Z a (q a) (r a))
    (hb : Row E Z b (q b) (r b)) (hd : Disjoint (labels q r a) (labels q r b)) :
    (a*(E-a)).Coprime (b*(E-b)) := by
  by_contra hc
  obtain ⟨p,hp,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  exact Finset.disjoint_left.mp hd ((prime_label_iff ha hp).mp h1) ((prime_label_iff hb hp).mp h2)

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.RoughOwnerCapacity
