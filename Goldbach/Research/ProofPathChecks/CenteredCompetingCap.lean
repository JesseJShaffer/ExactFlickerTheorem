import Goldbach.Research.ProofPathChecks.ProgressionTargetMoments

/-! The competing sum has a bounded primorial residue window at every centered target.
At W = 3# the six constants depend only on the target rail.
Cleaned of executable decision gates, linear-arithmetic automation, and depth overrides. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.CenteredCompetingCap

open Goldbach.Research.ProofPathChecks.ProgressionTargetMoments
open Goldbach.Research.MURTargetSums (sumRows)
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover (ResidualMidpoint)

def edgeSlots (W c : ℕ) := (Finset.range (c + 1)).filter fun s =>
  s.Coprime W ∧ (c - s).Coprime W

/-- Each low-sum pair injects into an offset for which both primorial residues are units. -/
theorem competing_count_le_unit_slots {W X c : ℕ} (hW : 0 < W) (hX : W < X) (hd : W ∣ X) :
    (sumRows (primeWindow X (2 * X)) (primeWindow (8 * X) (9 * X)) (9 * X + c)).card ≤
      (edgeSlots W c).card := by
  have cop {n : ℕ} (hp : n.Prime) (hn : W < n) : n.Coprime W :=
    hp.coprime_iff_not_dvd.mpr (fun h => (not_le.mpr hn) (Nat.le_of_dvd hW h))
  apply Finset.card_le_card_of_injOn (fun v : ℕ × ℕ => v.1 - X)
  · intro v hv
    obtain ⟨hab, hs⟩ := Finset.mem_filter.mp hv
    obtain ⟨ha, hg⟩ := Finset.mem_product.mp hab
    obtain ⟨hal, _, hp⟩ := mem_primeWindow.mp ha
    obtain ⟨hgl, _, hq⟩ := mem_primeWindow.mp hg
    let s := v.1 - X
    have hb : v.1 = X + s := (Nat.add_sub_of_le hal).symm
    have hs_le_c : s ≤ c := by
      have h1 : X + s + v.2 = 9 * X + c := by rw [← hb]; exact hs
      linarith
    have ht : v.2 = 8 * X + (c - s) := by
      have h1 : X + s + v.2 = 9 * X + c := by rw [← hb]; exact hs
      have h2 := Nat.sub_add_cancel hs_le_c
      linarith
    have hlc := cop hp (lt_of_lt_of_le hX hal)
    have huc := cop hq (lt_of_lt_of_le (lt_of_lt_of_le hX (by linarith)) hgl)
    rw [hb] at hlc
    rw [ht] at huc
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hs_le_c),
      (Nat.add_coprime_iff_right hd).mp hlc,
      (Nat.add_coprime_iff_right (dvd_mul_of_dvd_right hd 8)).mp huc⟩
  · rintro ⟨a, g⟩ h ⟨b, j⟩ h' hsame
    obtain ⟨hab, hs⟩ := Finset.mem_filter.mp h
    obtain ⟨hbj, ht⟩ := Finset.mem_filter.mp h'
    have ha := (mem_primeWindow.mp (Finset.mem_product.mp hab).1).1
    have hb := (mem_primeWindow.mp (Finset.mem_product.mp hbj).1).1
    change X ≤ a at ha
    change X ≤ b at hb
    change a - X = b - X at hsame
    change a + g = 9 * X + c at hs
    change b + j = 9 * X + c at ht
    have hab_eq : a = b := by
      have h1 := Nat.sub_add_cancel ha
      have h2 := Nat.sub_add_cancel hb
      linarith
    exact Prod.ext hab_eq (by linarith)

def centeredMass (W E : ℕ) :=
  let X := centeredWidth W E
  phaseMass X (E - 10 * X) (primeWindow X (2 * X)) (primeWindow (8 * X) (9 * X))

theorem centered_margin_of_unit_cap {W E : ℕ} (hW : 0 < W) (he : 200 * W ≤ E)
    (hs : (edgeSlots W (E - 10 * centeredWidth W E)).card < centeredMass W E) :
    centeredMargin W E := by
  let X := centeredWidth W E
  let c := E - 10 * X
  let L := primeWindow X (2 * X)
  let U := primeWindow (8 * X) (9 * X)
  obtain ⟨hx, hc, _, _⟩ := centered_window_geometry hW he
  have hdiv : W ∣ X := dvd_mul_right W _
  have h10W : 0 < 10 * W := Nat.mul_pos (by norm_num) hW
  have hq : 20 ≤ E / (10 * W) := (Nat.le_div_iff_mul_le h10W).mpr (by linarith)
  have hw := Nat.mul_le_mul_left W hq
  change W * 20 ≤ X at hw
  have hcap := competing_count_le_unit_slots (c := c) hW (by linarith : W < X) hdiv
  have hlow : (sumRows L U (9 * X + c)).card < phaseMass X c L U := hcap.trans_lt hs
  have hc_lt_X : c < X := by dsimp only [c, X] at hc ⊢; linarith
  have hm := (window_moments (X := X) (c := c) hx hc_lt_X L U
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)).2
  change (9 * X + c) * phaseMass X c L U < firstMoment X c L U
  have hlt := Nat.mul_lt_mul_of_pos_left hlow hx
  have h10 : 10 * X + c = (9 * X + c) + X := by ring
  rw [h10, Nat.add_mul] at hm
  linarith

def railCap6 (E : ℕ) : ℕ :=
  match E % 12 with
  | 0 => 16
  | 2 => 9
  | 4 => 8
  | 6 => 18
  | 8 => 10
  | 10 => 9
  | _ => 0

private theorem coprime_six_mod_cases {s : ℕ} (hs : s.Coprime 6) : s % 6 = 1 ∨ s % 6 = 5 := by
  have hlt : s % 6 < 6 := Nat.mod_lt s (by norm_num)
  have h2 : ¬ (2 ∣ s) := fun h2 => by
    have hd : 2 ∣ Nat.gcd s 6 := Nat.dvd_gcd h2 ⟨3, rfl⟩
    rw [hs.gcd_eq_one] at hd; exact Nat.prime_two.not_dvd_one hd
  have h3 : ¬ (3 ∣ s) := fun h3 => by
    have hd : 3 ∣ Nat.gcd s 6 := Nat.dvd_gcd h3 ⟨2, rfl⟩
    rw [hs.gcd_eq_one] at hd; exact Nat.prime_three.not_dvd_one hd
  have hm2 : (s % 6) % 2 = s % 2 := Nat.mod_mod_of_dvd s ⟨3, rfl⟩
  have hm3 : (s % 6) % 3 = s % 3 := Nat.mod_mod_of_dvd s ⟨2, rfl⟩
  match hr : s % 6 with
  | 0 => rw [hr] at hm2; exact False.elim (h2 (Nat.dvd_of_mod_eq_zero hm2.symm))
  | 1 => exact Or.inl rfl
  | 2 => rw [hr] at hm2; exact False.elim (h2 (Nat.dvd_of_mod_eq_zero hm2.symm))
  | 3 => rw [hr] at hm3; exact False.elim (h3 (Nat.dvd_of_mod_eq_zero hm3.symm))
  | 4 => rw [hr] at hm2; exact False.elim (h2 (Nat.dvd_of_mod_eq_zero hm2.symm))
  | 5 => exact Or.inr rfl
  | n + 6 => exact False.elim (by rw [hr] at hlt; linarith)

private theorem card_filter_mod6_le {S : Finset ℕ} {r k : ℕ}
    (hmod : ∀ s ∈ S, s % 6 = r) (hbound : ∀ s ∈ S, s / 6 < k) : S.card ≤ k := by
  have hcard : S.card ≤ (Finset.range k).card := by
    apply Finset.card_le_card_of_injOn (fun s => s / 6)
    · intro s hs; exact Finset.mem_range.mpr (hbound s hs)
    · intro a ha b hb heq
      have h1 := Nat.div_add_mod a 6
      have h2 := Nat.div_add_mod b 6
      rw [hmod a ha] at h1
      rw [hmod b hb] at h2
      linarith
  rwa [Finset.card_range] at hcard

private theorem mod6_sub_of_le {c s : ℕ} (hsc : s ≤ c) :
    ((c - s) % 6 + s % 6) % 6 = c % 6 := by
  rw [← Nat.add_mod, Nat.sub_add_cancel hsc]

private theorem finite_rail_cap_direct {c : ℕ} (hc : c < 60) (he : c % 2 = 0) :
    (edgeSlots 6 c).card ≤ railCap6 c := by
  let S := edgeSlots 6 c
  let S1 := S.filter (fun s => s % 6 = 1)
  let S5 := S.filter (fun s => s % 6 = 5)
  have hS_sub : S ⊆ S1 ∪ S5 := by
    intro s hs
    have hcop := (Finset.mem_filter.mp hs).2.1
    rcases coprime_six_mod_cases hcop with h1 | h5
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, h5⟩)
  have hS_le : S.card ≤ S1.card + S5.card :=
    (Finset.card_le_card hS_sub).trans (Finset.card_union_le S1 S5)
  have hS1_bound : ∀ k : ℕ, c < 6 * k + 1 → S1.card ≤ k := fun k hk =>
    card_filter_mod6_le (fun _ h => (Finset.mem_filter.mp h).2) fun s hs => by
      have hsc : s ≤ c := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1)
      have hm1 : s % 6 = 1 := (Finset.mem_filter.mp hs).2
      have hdiv := Nat.div_add_mod s 6
      rw [hm1] at hdiv
      linarith
  have hS5_bound : ∀ k : ℕ, c < 6 * k + 5 → S5.card ≤ k := fun k hk =>
    card_filter_mod6_le (fun _ h => (Finset.mem_filter.mp h).2) fun s hs => by
      have hsc : s ≤ c := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1)
      have hm5 : s % 6 = 5 := (Finset.mem_filter.mp hs).2
      have hdiv := Nat.div_add_mod s 6
      rw [hm5] at hdiv
      linarith
  have hS5_empty_of_mod2 : c % 6 = 2 → S5 = ∅ := fun hc2 => by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    have hsS := (Finset.mem_filter.mp hs).1
    have hsc : s ≤ c := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hsS).1)
    have huc := (Finset.mem_filter.mp hsS).2.2
    have hsum := mod6_sub_of_le hsc
    rw [(Finset.mem_filter.mp hs).2, hc2] at hsum
    rcases coprime_six_mod_cases huc with hu1 | hu5
    · rw [hu1] at hsum; norm_num at hsum
    · rw [hu5] at hsum; norm_num at hsum
  have hS1_empty_of_mod4 : c % 6 = 4 → S1 = ∅ := fun hc4 => by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    have hsS := (Finset.mem_filter.mp hs).1
    have hsc : s ≤ c := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hsS).1)
    have huc := (Finset.mem_filter.mp hsS).2.2
    have hsum := mod6_sub_of_le hsc
    rw [(Finset.mem_filter.mp hs).2, hc4] at hsum
    rcases coprime_six_mod_cases huc with hu1 | hu5
    · rw [hu1] at hsum; norm_num at hsum
    · rw [hu5] at hsum; norm_num at hsum
  have hdiv12 := Nat.div_add_mod c 12
  have hlt12 : c % 12 < 12 := Nat.mod_lt c (by norm_num)
  have hm2 : (c % 12) % 2 = c % 2 := Nat.mod_mod_of_dvd c ⟨6, rfl⟩
  have hm6 : (c % 12) % 6 = c % 6 := Nat.mod_mod_of_dvd c ⟨2, rfl⟩
  have hq_le4 : c / 12 ≤ 4 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by linarith))
  unfold railCap6
  match hr : c % 12 with
  | 0 =>
    have hc48 : c ≤ 48 := by linarith
    have h1 := hS1_bound 8 (by linarith)
    have h5 := hS5_bound 8 (by linarith)
    change S.card ≤ 16; linarith
  | 1 | 3 | 5 | 7 | 9 | 11 =>
    rw [hr, he] at hm2; norm_num at hm2
  | 2 =>
    have hc50 : c ≤ 50 := by linarith
    have hc6 : c % 6 = 2 := by rw [← hm6, hr]
    have h5 : S5.card = 0 := by rw [hS5_empty_of_mod2 hc6, Finset.card_empty]
    have h1 := hS1_bound 9 (by linarith)
    change S.card ≤ 9; linarith
  | 4 =>
    have hc52 : c ≤ 52 := by linarith
    have hc6 : c % 6 = 4 := by rw [← hm6, hr]
    have h1 : S1.card = 0 := by rw [hS1_empty_of_mod4 hc6, Finset.card_empty]
    have h5 := hS5_bound 8 (by linarith)
    change S.card ≤ 8; linarith
  | 6 =>
    have hc54 : c ≤ 54 := by linarith
    have h1 := hS1_bound 9 (by linarith)
    have h5 := hS5_bound 9 (by linarith)
    change S.card ≤ 18; linarith
  | 8 =>
    have hc56 : c ≤ 56 := by linarith
    have hc6 : c % 6 = 2 := by rw [← hm6, hr]
    have h5 : S5.card = 0 := by rw [hS5_empty_of_mod2 hc6, Finset.card_empty]
    have h1 := hS1_bound 10 (by linarith)
    change S.card ≤ 10; linarith
  | 10 =>
    have hc58 : c ≤ 58 := by linarith
    have hc6 : c % 6 = 4 := by rw [← hm6, hr]
    have h1 : S1.card = 0 := by rw [hS1_empty_of_mod4 hc6, Finset.card_empty]
    have h5 := hS5_bound 9 (by linarith)
    change S.card ≤ 9; linarith
  | n + 12 => exact False.elim (by rw [hr] at hlt12; linarith)

theorem centered_six_rail_cap {E : ℕ} (he : E % 2 = 0) :
    (edgeSlots 6 (E - 10 * centeredWidth 6 E)).card ≤ railCap6 E := by
  let c := E - 10 * centeredWidth 6 E
  have hr : c = E % 60 := by
    dsimp [c, centeredWidth]
    have hmul : 10 * (6 * (E / (10 * 6))) = 60 * (E / 60) := by ring
    have hdiv := Nat.div_add_mod E 60
    rw [hmul]
    exact Nat.sub_eq_of_eq_add (by linarith)
  have hc : c < 60 := hr ▸ Nat.mod_lt E (by norm_num)
  have hrail : c % 12 = E % 12 := by rw [hr]; exact Nat.mod_mod_of_dvd E ⟨5, rfl⟩
  have hce : c % 2 = 0 := by rw [hr]; exact (Nat.mod_mod_of_dvd E ⟨30, rfl⟩).trans he
  change (edgeSlots 6 c).card ≤ railCap6 E
  have h := finite_rail_cap_direct hc hce
  simpa only [railCap6, hrail] using h

open Goldbach.OtherLocalLawsAndLimits (isPrimeSqrtExec isPrimeSqrtExec_eq_true_iff_prime)

private def noPairAt1616 (a : ℕ) : Bool :=
  if Nat.ble 312 a then true else !(isPrimeSqrtExec a && isPrimeSqrtExec (1616 - a))

private def noPairTree1616 : ℕ → ℕ → Bool
  | 0, a => noPairAt1616 a
  | d + 1, a => noPairTree1616 d a && noPairTree1616 d (a + 2 ^ d)

private theorem noPairTree1616_sound :
    ∀ d s a : ℕ, noPairTree1616 d s = true → s ≤ a → a < s + 2 ^ d → noPairAt1616 a = true
  | 0, s, a, h, hlo, hhi => by
    have heq : a = s := Nat.le_antisymm (Nat.le_of_lt_succ hhi) hlo
    rw [heq]; exact h
  | d + 1, s, a, h, hlo, hhi => by
    simp only [noPairTree1616, Bool.and_eq_true] at h
    cases Nat.lt_or_ge a (s + 2 ^ d) with
    | inl hlt => exact noPairTree1616_sound d s a h.1 hlo hlt
    | inr hge =>
      have hhi2 : a < (s + 2 ^ d) + 2 ^ d := by
        have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
        linarith
      exact noPairTree1616_sound d (s + 2 ^ d) a h.2 hge hhi2

private theorem empty_center_tree_1616 : noPairTree1616 7 213 = true := rfl

private theorem empty_center_1616_aux {X : ℕ} (hX : X = 156)
    (hne : (sumRows (primeWindow X (2 * X)) (primeWindow (8 * X) (9 * X)) 1616).Nonempty) :
    False := by
  obtain ⟨⟨a, g⟩, hh⟩ := hne
  obtain ⟨hab, hs⟩ := Finset.mem_filter.mp hh
  obtain ⟨ha, hg⟩ := Finset.mem_product.mp hab
  obtain ⟨_, ha', hp⟩ := mem_primeWindow.mp ha
  obtain ⟨hgl, hg', hq⟩ := mem_primeWindow.mp hg
  rw [hX] at ha' hgl hg'
  change a < 312 at ha'
  change 1248 ≤ g at hgl
  change g < 1404 at hg'
  change a + g = 1616 at hs
  have ha_lo : 213 ≤ a := by linarith
  have ha_hi : a < 213 + 2 ^ 7 := by norm_num; linarith
  have hchk := noPairTree1616_sound 7 213 a empty_center_tree_1616 ha_lo ha_hi
  unfold noPairAt1616 at hchk
  have hble : Nat.ble 312 a = false := by
    cases hb : Nat.ble 312 a with
    | false => rfl
    | true => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_ble_eq_true hb) ha')
  rw [hble] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hsub : 1616 - a = g := Nat.sub_eq_of_eq_add (by linarith)
  rw [hsub, (isPrimeSqrtExec_eq_true_iff_prime _).mpr hp,
    (isPrimeSqrtExec_eq_true_iff_prime _).mpr hq] at hchk
  exact Bool.noConfusion hchk

/-- The 3-seed settles an actual target where the centered prime windows are empty. -/
theorem centered_miss_and_seed_at_1616 :
    ¬ centeredMargin 6 1616 ∧ ∃ G : GoldbachPrimePair 1616, G.p₁ = 3 ∧ G.p₂ = 1613 := by
  constructor
  · intro hm
    exact empty_center_1616_aux rfl
      ((centered_margin_iff_window_pair (W := 6) (E := 1616) (by norm_num) (by norm_num)).mp hm)
  · exact ⟨⟨3, 1613, Nat.prime_three, (isPrimeSqrtExec_eq_true_iff_prime _).mp rfl, by norm_num, rfl⟩, rfl, rfl⟩

/-- An absolute rail-specific bound on the competing coefficient suffices at every residual E. -/
theorem binary_goldbach_of_six_rail_mass
    (h : ∀ M, 2097152 < M → ResidualMidpoint M → railCap6 (2 * M) < centeredMass 6 (2 * M)) :
    ∀ E : ℕ, 4 ≤ E → E % 2 = 0 → Nonempty (GoldbachPrimePair E) := by
  apply binary_goldbach_of_centered_margins
  intro M hM hres
  have he : 200 * 6 ≤ 2 * M := by linarith
  have hev : (2 * M) % 2 = 0 := Nat.mul_mod_right 2 M
  exact ⟨6, by norm_num, he, centered_margin_of_unit_cap (by norm_num) he
    ((centered_six_rail_cap (E := 2 * M) hev).trans_lt (h M hM hres))⟩

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.CenteredCompetingCap
