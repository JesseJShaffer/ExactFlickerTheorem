import AxisSupports

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
variable {N P R g : ℕ}

theorem sparse_room (hg : 4 ≤ g) (hr : R=4^g) : 128 ≤ R ∧ g^2 ≤ R := by
  constructor
  · rw [hr]
    exact (show 128 ≤ (4:ℕ)^4 by norm_num).trans
      (Nat.pow_le_pow_right (by norm_num) hg)
  rw [hr,show (4:ℕ)=2^2 by norm_num,←pow_mul,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

theorem sparse_start (hg : 4 ≤ g) (hr : R=4^g) (hn : R^64 ≤ N) :
    N ≤ N/g^2 * (2*g^2) := by
  have ⟨h1,h2⟩ := sparse_room hg hr
  have h3 := h2.trans ((Nat.le_self_pow (by norm_num : 64≠0) R).trans hn)
  have h4 : 0 < g^2 := by
    have : 0 < g := by linarith
    positivity
  have h5 : 1 ≤ N/g^2 := (Nat.le_div_iff_mul_le h4).mpr (by simpa using h3)
  have hl := Nat.lt_mul_div_succ N h4
  nlinarith only [hl,Nat.mul_le_mul_left (g^2) h5]

theorem sparse_axis_width (hg : 4 ≤ g) (hr : R=4^g) (hn : R^64 ≤ N)
    (hl : N ≤ P*(2*g^2)) : R^2*g ≤ P := by
  have ⟨h1,h2⟩ := sparse_room hg hr
  have h0 : 0 < g := by linarith
  have gR := (Nat.le_self_pow (by norm_num : 2≠0) g).trans h2
  apply Nat.le_of_mul_le_mul_right _ (show 0<2*g^2 by positivity)
  calc
    _ ≤ R^2*R*(R*R) := Nat.mul_le_mul (Nat.mul_le_mul_left _ gR)
      (Nat.mul_le_mul (by linarith) h2)
    _ = R^5 := by ring
    _ ≤ R^64 := Nat.pow_le_pow_right (by linarith) (by norm_num)
    _ ≤ _ := hn.trans hl

theorem sparse_axis_room (hg : 4 ≤ g) (hr : R=4^g) (hn : R^64 ≤ N)
    (hl : N ≤ P*(2*g^2)) : 8*(R^6)^7*R^4*R^2*(N^2+2*N) ≤ P^3 := by
  have ⟨h1,h2⟩ := sparse_room hg hr
  have h0 : 0 < g := by linarith
  have hN : 2 ≤ N := (show 2≤R by linarith).trans
    ((Nat.le_self_pow (by norm_num : 64≠0) R).trans hn)
  apply Nat.le_of_mul_le_mul_right _ (show 0<(2*g^2)^3 by positivity)
  calc
    _ ≤ 8*(R^6)^7*R^4*R^2*(2*N^2)*(2*R)^3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by nlinarith only [hN]))
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h2) _)
    _ = 128*R^51*N^2 := by ring
    _ ≤ R*R^51*N^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
    _ = R^52*N^2 := by ring
    _ ≤ N*N^2 := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right
      (by linarith : 0<R) (by norm_num : 52≤64)).trans hn)
    _ = N^3 := by ring
    _ ≤ _ := by rw [←mul_pow]; exact Nat.pow_le_pow_left hl 3

theorem sparse_factorial_support (h : R^64 ≤ N) {d : ℕ}
    (hd : d ∈ axisSupport 0 R) : d ∣ N.sqrt.factorial := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (axis_subset _ _ hd)
  apply Nat.dvd_factorial hl
  apply hu.trans
  apply Nat.le_sqrt.mpr
  rw [←sq]
  exact (Nat.pow_le_pow_right (hl.trans hu) (by norm_num : 2 ≤ 64)).trans h

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
