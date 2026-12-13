module

public import MatchedFloor

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



private theorem quad_loss {k t x e : ℚ} (ht : t ≤ k → k-t ≤ e) (hx : k+x ≥ t)
    (he : 0 ≤ e) (hx' : 0 ≤ x) :
    (t-k)^2 ≤ x^2+e^2 := by
  rcases le_total t k with h|h
  · linarith only [sq_nonneg x,mul_nonneg (sub_nonneg.mpr (ht h))
      (show 0 ≤ e+(k-t) by linarith)]
  linarith only [sq_nonneg e,mul_nonneg (show 0 ≤ x-(t-k) by linarith)
    (show 0 ≤ x+(t-k) by linarith)]

private theorem quad_first_loss {M k b c x : ℚ} (hk : 0 ≤ k) (hc : c ≤ M-k) (hb : 0 ≤ b)
    (hs : b+c ≤ M) (hx : k+x ≥ b) (hx' : 0 ≤ x) :
    (b-k)^2 ≤ x^2+k*(M-b-c) := by
  rcases le_total b k with h|h
  · have he := mul_nonneg (sub_nonneg.mpr h) hb
    have hf := mul_nonneg (hb.trans h) (show 0 ≤ M-b-c-(k-b) by linarith)
    linarith only [he,hf,sq_nonneg x]
  have hv := quad_loss (k:=k) (t:=b) (x:=x) (e:=0) (by intro; linarith) hx le_rfl hx'
  linarith only [hv,mul_nonneg hk (show 0 ≤ M-b-c by linarith)]

theorem quad_partial_star {M a b c d x y : ℚ}
    (ha : a ≤ M) (hb : b ≤ a) (hc : c ≤ b) (hd : d ≤ c) (hp : 0 ≤ d)
    (hs : b+c ≤ M) (ht : a+d ≤ M)
    (hx : a+b ≤ M+x) (hy : a+c ≤ M+y) (hx' : 0 ≤ x) (hy' : 0 ≤ y) :
    a^2+b^2+c^2+d^2 ≤ M^2+x^2+y^2 := by
  have h1 := quad_first_loss (k:=M-a) (b:=b) (c:=c) (M:=M) (sub_nonneg.mpr ha) (by linarith)
    (by linarith) hs (by linarith) hx'
  have h2 := quad_loss (k:=M-a) (t:=c) (e:=M-a-d) (by intro; linarith)
    (by linarith) (by linarith) hy'
  linarith only [h1,h2,mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ M-b-c by linarith),
    mul_nonneg (show 0 ≤ M-a-d by linarith) hp]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
