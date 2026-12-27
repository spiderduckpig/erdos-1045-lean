module

public import Diameter.Defs
public import Diameter.IntervalPairError
import Diameter.BuildGroup0024

@[expose] public section

namespace Erdos1045.SecantMatrix.LogPair

open Secant.Price

theorem center_inv (d : Tick) :
    (center d)⁻¹.re = (d.x:ℝ) * 10000000000000000000 / (d.x * (d.x:ℝ) + d.y * (d.y:ℝ)) ∧
    (center d)⁻¹.im = -((d.y:ℝ) * 10000000000000000000 / (d.x * (d.x:ℝ) + d.y * (d.y:ℝ))) := by
  have hn : Complex.normSq (center d) =
      (d.x * (d.x:ℝ) + d.y * (d.y:ℝ)) / 100000000000000000000000000000000000000 := by
    rw [Complex.normSq_apply]
    simp only [center]
    ring
  rw [Complex.inv_re, Complex.inv_im, hn]
  simp only [center, div_div_eq_mul_div]
  constructor <;> ring

set_option maxHeartbeats 1000000 in
theorem sound {d : Tick} {l k : ℤ} {z : ℂ}
    (hz : d.Near (10000000000000000000 * z) 2) (h : Safe d l k) :
    (record d l k).Covers z ((l:ℝ)/1000000000000000) ((k:ℝ)/1000000000000000) := by
  obtain ⟨hx,hy,hp⟩ := stability hz h
  obtain ⟨ex,ey⟩ := center_inv d
  have hd : 0 < d.x*d.x + d.y*d.y := by linarith only [h.1]
  have hd₂ := mul_pos hd hd
  let A : ℝ := (l:ℝ)/1000000000000000
  let B : ℝ := (k:ℝ)/1000000000000000
  let X := (center d)⁻¹.re
  let Y := (center d)⁻¹.im
  constructor
  · apply round_near (y := B*(Y*Y)-A*(X*X)) hd₂
    · unfold A B X Y
      rw [ex, ey]
      push_cast
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · rw [neg_mul, neg_mul, neg_add_eq_sub, mul_assoc, mul_assoc]
      exact combine hp (hy.mul hy) (hx.mul hx)
  · apply round_near (y := (A+B)*(X*Y)) hd₂
    · unfold A B X Y
      rw [ex, ey]
      push_cast
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · rw [mul_assoc]
      exact cross hp (hx.mul hy)
  · apply round_near (y := B*(X*X)-A*(Y*Y)) hd₂
    · unfold A B X Y
      rw [ex, ey]
      push_cast
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · rw [mul_assoc, mul_assoc]
      exact combine hp (hx.mul hx) (hy.mul hy)
  · apply round_near (y := X) hd
    · unfold X
      rw [ex]
      push_cast
      ring
    · exact hx.close.trans (by norm_num)
  · apply round_near (y := -Y) hd
    · unfold Y
      rw [ey]
      push_cast
      ring
    · rw [neg_sub_neg, abs_sub_comm]
      exact hy.close.trans (by norm_num)

end Erdos1045.SecantMatrix.LogPair
