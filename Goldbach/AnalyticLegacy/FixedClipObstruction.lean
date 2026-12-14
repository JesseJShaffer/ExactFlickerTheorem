import Goldbach.Research.MirroredMUR.InwardContinuance
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.Prime.Factorial

/-! Fixed inward horizons fail on actual consecutive-prime shifts, including
composite offset nine on each of the two rails without upper squares. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.AnalyticLegacy.FixedClipObstruction

open Goldbach.Research
open Goldbach.Research.MirroredMUR
open ProofPathChecks.SixRailWaveSync (alignedQuarter)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (IsNextPrimeAboveCutoff exists_unique_nextPrimeAboveCutoff)

/-- Dirichlet in the negative of a prescribed unit class. -/
private theorem prime_opposite {m r : ℕ} (hm : 0<m) (unit : r.Coprime m) (B : ℕ) :
    ∃ c, B<c ∧ c.Prime ∧ m ∣ c+r := by
  have neg : ((m-1)*r).Coprime m :=
    Nat.Coprime.mul_left ((Nat.coprime_self_sub_left hm).mpr (Nat.coprime_one_left m)) unit
  obtain ⟨c,hc,hp,phase⟩ := Nat.forall_exists_prime_gt_and_modEq B hm.ne' neg
  have eq : (m-1)*r+r=m*r := by
    nlinarith [congrArg (·*r) (Nat.sub_add_cancel hm)]
  exact ⟨c,hc,hp,((phase.add_right r).dvd_iff (dvd_refl m)).mpr (eq ▸ dvd_mul_right m r)⟩

private theorem aligned_cut_phase {W P d : ℕ} (hW : 0<W) (phase : P%(4*W)=d)
    (fits : d+4<4*W) : 4*alignedQuarter W (P+9)+d=P := by
  let m := 4*W
  have hm : 0<m := Nat.mul_pos (by norm_num) hW
  have rep := Nat.div_add_mod P m
  change P%m=d at phase
  rw [phase] at rep
  have div : (P+4)/m=P/m := by
    rw [show P+4=m*(P/m)+(d+4) by rw [← Nat.add_assoc, rep], Nat.mul_add_div hm,
      Nat.div_eq_of_lt fits, Nat.add_zero]
  simp only [alignedQuarter, show P+9-5=P+4 by linarith [Nat.sub_add_cancel (by linarith : 5 ≤ P + 9)], ← Nat.mul_assoc]
  change m*((P+4)/m)+d=P
  rwa [div]

/-- For every fixed width and positive number of inward periods, there are
arbitrarily large genuine prime steps with offset 9 on which their entire
nonempty physical window has an empty bilateral head. The bound is on the
number of periods of this fixed width; the incoming prime may vary. -/
theorem fixed_inward_void {W d : ℕ} (hW : 0<W) (unit : d.Coprime (4*W))
    (fits : d+4<4*W) (k B : ℕ) (hk : 0<k) :
    ∃ P Q, B<P ∧ P.Prime ∧ 3≤P ∧ IsNextPrimeAboveCutoff P Q ∧
      P+9≤Q+1 ∧ P%(4*W)=d ∧
      (inwardWindow W (P+9) k).Nonempty ∧
      (∀ a ∈ inwardWindow W (P+9) k, ¬a.Prime) ∧
      ∀ A, headRows A (P+9) (inwardWindow W (P+9) k) = ∅ := by
  let m := 4*W
  let R := W*k
  have hm : 0<m := Nat.mul_pos (by norm_num) hW
  have hR : 0<R := Nat.mul_pos hW hk
  obtain ⟨c,hc,cp,cd⟩ := prime_opposite hm unit (m+4*(R+d+10)+120)
  let F := m*(c-1).factorial
  have hF : 0<F := Nat.mul_pos hm (Nat.factorial_pos _)
  have cm : c.Coprime m := cp.coprime_iff_not_dvd.mpr
    (fun hd => (show m<c by linarith).not_ge (Nat.le_of_dvd hm hd))
  have cf : c.Coprime F := cm.mul_right (cp.coprime_factorial_of_lt (Nat.sub_lt cp.pos Nat.one_pos))
  obtain ⟨P,hP,pp,pc⟩ := prime_opposite hF cf (B+12*c+4*R+4*d+100)
  have mF : m ∣ F := dvd_mul_right m _
  have phase : P%m=d := by
    have hpmod := Nat.modEq_zero_iff_dvd.mpr (mF.trans pc)
    have hdmod := Nat.modEq_zero_iff_dvd.mpr (show m ∣ d+c by rwa [Nat.add_comm])
    have eq := Nat.ModEq.add_right_cancel' c (hpmod.trans hdmod.symm)
    have hd : d < m := by change d < 4*W; linarith
    exact (show P%m = d%m from eq).trans (Nat.mod_eq_of_lt hd)
  have cut := aligned_cut_phase hW phase fits
  let T := alignedQuarter W (P+9)
  change 4*T+d=P at cut
  have four : 4 ∣ m := dvd_mul_right 4 W
  have fourCD : 4 ∣ c+d := four.trans cd
  have center := Nat.mul_div_cancel' fourCD
  have proper (t : ℕ) (ht : 0<t) (small : t<c) : t ∣ (P+c)/4 := by
    have fac := Nat.dvd_factorial ht (Nat.le_sub_one_of_lt small)
    obtain ⟨v,hv⟩ := (Nat.mul_dvd_mul four fac).trans pc
    rw [hv,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by norm_num : 0<4)]
    exact dvd_mul_right t v
  have after (n : ℕ) (lo : P<n) (hi : n≤P+7) : ¬n.Prime := by
    have hsub1 : n - P + P = n := Nat.sub_add_cancel (le_of_lt lo)
    have hsub2 : c - (n - P) + (n - P) = c := Nat.sub_add_cancel (by linarith)
    let t := c-(n-P)
    have hpos : 2≤t := by dsimp [t]; linarith
    have hsmall : t<c := by dsimp [t]; linarith
    have fac := Nat.dvd_factorial (by linarith : 0<t) (Nat.le_sub_one_of_lt hsmall)
    have div : t ∣ P+c := (fac.trans (dvd_mul_left _ m)).trans pc
    have eq : n+t=P+c := by dsimp [t]; linarith
    have dn := (Nat.dvd_add_left (dvd_refl t)).mp (eq ▸ div)
    intro hn
    rcases (Nat.dvd_prime hn).mp dn with one | self <;> linarith
  obtain ⟨Q,next,_⟩ := exists_unique_nextPrimeAboveCutoff P
  have gap : P+9≤Q+1 := by
    by_contra! h
    exact after Q next.2.1 (by linarith [Nat.add_one_le_iff.mpr h]) next.1
  have blocked (a : ℕ) (ha : a ∈ inwardWindow W (P+9) k) : ¬a.Prime := by
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp ha
    change max 5 (T-R) ≤ a at hl
    change a<T at hu
    have hTRa : T - R ≤ a := (le_max_right 5 (T - R)).trans hl
    have hTR : T - R + R = T := Nat.sub_add_cancel (by linarith)
    have hTa : T - a + a = T := Nat.sub_add_cancel (le_of_lt hu)
    let t := (c+d)/4+(T-a)
    have hlow : 2≤t := by dsimp [t]; linarith
    have hsmall : t<c := by dsimp [t]; linarith
    have hless : t<a := by dsimp [t]; linarith
    have eq : a+t=(P+c)/4 := by
      have hPc : P + c = 4 * (a + t) := by dsimp [t]; linarith
      rw [hPc, Nat.mul_div_cancel_left _ (by norm_num : 0 < 4)]
    have da := (Nat.dvd_add_left (dvd_refl t)).mp (eq ▸ proper t (by linarith) hsmall)
    intro hp
    rcases (Nat.dvd_prime hp).mp da with one | self <;> linarith
  refine ⟨P,Q,by linarith,pp,by linarith,next,gap,phase,?_,blocked,?_⟩
  · refine ⟨T-1,Finset.mem_Ico.mpr ?_⟩
    change max 5 (T-R)≤T-1 ∧ T-1<T
    have hR1 : 1 ≤ R := Nat.succ_le_of_lt hR
    have hT1 : T - 1 + 1 = T := Nat.sub_add_cancel (by linarith)
    have hTR : T - R + R = T := Nat.sub_add_cancel (by linarith)
    exact ⟨max_le (by linarith) (by linarith), by linarith⟩
  · intro A
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact blocked a (Finset.mem_sdiff.mp ha).1
      (quarter_row (A := A) (by linarith [Nat.sub_add_cancel (by linarith : 5 ≤ P + 9)] : 36≤P+9-5) (fun _ h => inwardWindow_fits h) ha).1

/-- On a width-30 primorial wave these obstructions occur on both hard rails,
with the very same offset 9 (shift s=3) in the old prime bitmap. -/
theorem fixed_clips_fail_on_both_rails {r : ℕ} (rail : r=4 ∨ r=10)
    (k B : ℕ) (hk : 0<k) :
    ∃ P Q, B<P ∧ P.Prime ∧ 3≤P ∧ IsNextPrimeAboveCutoff P Q ∧
      P+9≤Q+1 ∧ (P+9)%12=r ∧ (inwardWindow 30 (P+9) k).Nonempty ∧
      (∀ a ∈ inwardWindow 30 (P+9) k, ¬a.Prime) ∧
      ∀ A, headRows A (P+9) (inwardWindow 30 (P+9) k) = ∅ := by
  rcases rail with rfl | rfl
  · obtain ⟨P,Q,large,pp,h3,next,stop,phase,win,blocked,empty⟩ :=
      fixed_inward_void (W := 30) (d := 7) (by norm_num) (by rfl) (by norm_num) k B hk
    have hrail : (P + 9) % 12 = 4 := by
      have hdm := Nat.div_add_mod P 120
      rw [show P % 120 = 7 from phase] at hdm
      rw [show P + 9 = 12 * (10 * (P / 120) + 1) + 4 by linarith, Nat.mul_add_mod]
    exact ⟨P,Q,large,pp,h3,next,stop,hrail,win,blocked,empty⟩
  · obtain ⟨P,Q,large,pp,h3,next,stop,phase,win,blocked,empty⟩ :=
      fixed_inward_void (W := 30) (d := 1) (by norm_num) (by rfl) (by norm_num) k B hk
    have hrail : (P + 9) % 12 = 10 := by
      have hdm := Nat.div_add_mod P 120
      rw [show P % 120 = 1 from phase] at hdm
      rw [show P + 9 = 12 * (10 * (P / 120)) + 10 by linarith, Nat.mul_add_mod]
    exact ⟨P,Q,large,pp,h3,next,stop,hrail,win,blocked,empty⟩

end ExactFlickerTheorem.Goldbach.AnalyticLegacy.FixedClipObstruction
