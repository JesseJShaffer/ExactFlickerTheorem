import Goldbach.Research.LegendreVacantWindows.WindowGeometry

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset

def outerCut (N k : ℕ) := N-(N/k+1)

def windowOf (N k x : ℕ) := (x-N*N-1)/(2*k)

/-- Each full window has 2k consecutive addresses, starting just above the square.
    The terminal incomplete window is excluded here. -/
def vacantWindows (N k : ℕ) := range (N/k) \
  (outerAddresses N (outerCut N k)).image (windowOf N k)

variable {N k : ℕ}

theorem outer_room_scale (hk : 3 ≤ k) (hn : k ≤ N) :
    2*(k-1)*returnRoom N (outerCut N k) ≤ N/k+2 := by
  let f := N/k
  let c := outerCut N k
  have hf : 1 ≤ f := (Nat.le_div_iff_mul_le (by linarith : 0 < k)).mpr (by simpa)
  have hm : k*f ≤ N := Nat.mul_div_le ..
  have h3 : 3*f ≤ N := (Nat.mul_le_mul_right f hk).trans hm
  have he : c+(f+1) = N := Nat.sub_add_cancel (by linarith : f+1 ≤ N)
  have ht : N-c = f+1 := Nat.sub_eq_of_eq_add' he.symm
  have hc : (k-1)*f ≤ c+1 := by
    rw [Nat.sub_mul,one_mul]
    exact Nat.sub_le_iff_le_add.mpr (by linarith only [hm,he])
  have hr : returnRoom N c * (2*(c+1)) ≤ (N-c)^2-1 := Nat.div_mul_le_self ..
  rw [ht, show (f+1)^2-1=(f+2)*f from Nat.sub_eq_of_eq_add (by ring)] at hr
  apply Nat.le_of_mul_le_mul_right _ hf
  calc
    _ = returnRoom N c * (2*((k-1)*f)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hc)).trans hr

theorem vacant_window_bound (hk : 3 ≤ k) (hn : k ≤ N) :
    (k-2)*(N/k) ≤ 2*(k-1)*(vacantWindows N k).card + 2*k := by
  let c := outerCut N k
  let f := N/k
  have hc : N-c ≤ f+1 := by
    have hm : 3*f ≤ N := (Nat.mul_le_mul_right _ hk).trans (Nat.mul_div_le ..)
    have h0 : 1 ≤ f := (Nat.le_div_iff_mul_le (by linarith : 0 < k)).mpr (by simpa)
    exact (Nat.sub_eq_of_eq_add' (Nat.sub_add_cancel (by linarith : f+1 ≤ N)).symm).le
  have h1 : f ≤ (vacantWindows N k).card + (outerAddresses N c).card := by
    simpa only [card_range,vacantWindows,f,c] using
      (card_le_card_sdiff_add_card (s:=range f)
        (t:=(outerAddresses N c).image (windowOf N k))).trans (Nat.add_le_add_left card_image_le _)
  have h2 : 2*((N-c+1)/2) ≤ f+2 := (Nat.mul_div_le ..).trans (by linarith)
  have h3 : 2*(k-1)*returnRoom N c ≤ f+2 := outer_room_scale hk hn
  have hh := h1.trans (Nat.add_le_add_left (outer_address_price N c) _)
  have he : (k-2)*f + 2*f = k*f := by rw [←add_mul,Nat.sub_add_cancel (by linarith : 2 ≤ k)]
  have hg : (k-1)*f + f = k*f := by
    simpa only [Nat.add_mul,one_mul] using
      congrArg (fun r => r*f) (Nat.sub_add_cancel (by linarith : 1 ≤ k))
  have h4 := Nat.mul_le_mul_left (k-1) h2
  change (k-2)*f ≤ _
  linarith only [he,hg,Nat.mul_le_mul_left (2*(k-1)) hh,h3,h4,
    Nat.sub_add_cancel (by linarith : 1 ≤ k)]

theorem vacant_window_quarter (hk : 6 ≤ k) (hn : 8*k ≤ N) :
    N/k ≤ 4*(vacantWindows N k).card := by
  have hf : 8 ≤ N/k := (Nat.le_div_iff_mul_le (by linarith : 0 < k)).mpr hn
  have hw := vacant_window_bound (by linarith : 3 ≤ k) (by linarith : k ≤ N)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k-1 by exact Nat.sub_pos_of_lt (by linarith))
  rw [Nat.sub_mul] at hw
  have hmk := Nat.sub_add_cancel
    (show 2*(N/k) ≤ k*(N/k) from Nat.mul_le_mul_right _ (by linarith))
  have ha : 4*k ≤ 8*(k-3) := by linarith [Nat.sub_add_cancel (by linarith : 3 ≤ k)]
  have hb := Nat.mul_le_mul_right (k-3) hf
  have ht : k-3+2 = k-1 := by
    linarith [Nat.sub_add_cancel (by linarith : 3 ≤ k),Nat.sub_add_cancel (by linarith : 1 ≤ k)]
  nlinarith only [hmk,hw,ha,hb,congrArg (fun a => a*(N/k)) ht,
    congrArg (fun a => a*(N/k)) (Nat.sub_add_cancel (by linarith : 3 ≤ k))]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
