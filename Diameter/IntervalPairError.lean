module

public import Diameter.Defs
public import Diameter.IntervalPairBounds

@[expose] public section

namespace Erdos1045.SecantMatrix.LogPair

open Secant.Price

/-- Coordinate projections preserve the perturbation estimate for a reciprocal. -/
structure Stable (x X : ℝ) : Prop where
  left : |x| ≤ 25
  right : |X| ≤ 25
  close : |x - X| ≤ 1/5000000000000000

theorem Stable.mul {x X y Y : ℝ} (hx : Stable x X) (hy : Stable y Y) :
    |x*y-X*Y| ≤ 1/100000000000000 := by
  rw [show x*y-X*Y = x*(y-Y)+(x-X)*Y by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact (add_le_add
    (mul_le_mul hx.left hy.close (abs_nonneg _) (by norm_num))
    (mul_le_mul hx.close hy.right (abs_nonneg _) (by norm_num))).trans (by norm_num)

theorem combine {x X y Y l k : ℝ} (h : |l|+|k| ≤ 5)
    (hx : |x-X| ≤ 1/100000000000000) (hy : |y-Y| ≤ 1/100000000000000) :
    |k*x-l*y - (k*X-l*Y)| ≤ 1/20000000000000 := by
  rw [sub_sub_sub_comm, ← mul_sub, ← mul_sub]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul]
  have ha := add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg k))
    (mul_le_mul_of_nonneg_left hy (abs_nonneg l))
  linarith only [ha, h]

theorem cross {x X l k : ℝ} (h : |l|+|k| ≤ 5) (hx : |x-X| ≤ 1/100000000000000) :
    |(l+k)*x - (l+k)*X| ≤ 1/20000000000000 := by
  rw [← mul_sub, abs_mul]
  exact (mul_le_mul ((abs_add_le _ _).trans h) hx (abs_nonneg _) (by norm_num)).trans
    (by norm_num)

theorem stability {d : Tick} {l k : ℤ} {z : ℂ}
    (hz : d.Near (10000000000000000000 * z) 2) (h : Safe d l k) :
    Stable z⁻¹.re (center d)⁻¹.re ∧ Stable z⁻¹.im (center d)⁻¹.im ∧
      |(l:ℝ)/1000000000000000| + |(k:ℝ)/1000000000000000| ≤ 5 := by
  obtain ⟨ha,hb,hc⟩ := inverse_bounds hz h
  refine ⟨⟨(Complex.abs_re_le_norm _).trans ha, (Complex.abs_re_le_norm _).trans hb, ?_⟩,
    ⟨(Complex.abs_im_le_norm _).trans ha, (Complex.abs_im_le_norm _).trans hb, ?_⟩, ?_⟩
  · rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hc
  · rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans hc
  · rw [abs_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 1000000000000000)]
    have hh : |(l:ℝ)| + |(k:ℝ)| ≤ 5000000000000000 := by exact_mod_cast h.2
    linarith only [hh]

end Erdos1045.SecantMatrix.LogPair
