module

public import Diameter.MatrixSparse

@[expose] public section

namespace Erdos1045.SecantMatrix.Fixed

/-- Divide a value at scale s by a positive value at scale s², returning
a value at scale s. The distance of the product from the numerator
controls the rounding error, including error in both operands. -/
def ratio (a d : Ball) : Ball :=
  let c := a.c * (scale : ℤ) * scale / d.c
  let e := a.r * (scale : ℤ) * scale + |c| * d.r +
    |a.c * (scale : ℤ) * scale - c * d.c|
  ⟨c, e / (d.c - d.r) + 1⟩

private theorem ediv_lt {a b : ℤ} (hb : 0 < b) : a ≤ (a / b + 1) * b := by
  exact le_of_lt ((Int.ediv_lt_iff_lt_mul hb).mp (by omega))

private theorem scaled_error {a d : Ball} {x y s : ℝ}
    (ha : Holds a s x) (hd : Holds d (s*s) y) (hs : 0 ≤ s) (c : ℤ) :
    |s*s * (s*x) - c * (s*s*y)| ≤
      a.r * s * s + |(c : ℝ)| * d.r + |a.c * s * s - c * d.c| := by
  have he : s*s * (s*x) - c * (s*s*y) =
      ((s*x-a.c)*s*s - c * (s*s*y-d.c)) + (a.c*s*s-c*d.c) := by ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) le_rfl)
  · rw [abs_mul, abs_mul, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hs) hs
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)

theorem ratio_holds {a d : Ball} {x y : ℝ}
    (ha : Holds a scale x) (hd : Holds d ((scale : ℝ)*scale) y) (h : d.r < d.c) :
    Holds (ratio a d) scale (x / y) := by
  let c := a.c * (scale : ℤ) * scale / d.c
  let e := a.r * (scale : ℤ) * scale + |c| * d.r + |a.c * (scale : ℤ) * scale - c * d.c|
  let r := e / (d.c - d.r) + 1
  have hk : (0 : ℝ) < d.c - (d.r : ℝ) := sub_pos.mpr (by exact_mod_cast h)
  have hlow : (d.c : ℝ) - d.r ≤ (scale : ℝ)*scale*y := by
    linarith only [(abs_le.mp hd).1]
  have hy : 0 < (scale : ℝ)*scale*y := hk.trans_le hlow
  have hne : y ≠ 0 := right_ne_zero_of_mul (ne_of_gt hy)
  have hb : |(scale : ℝ)*scale * (scale*x) - c * (scale*scale*y)| ≤ (e : ℝ) := by
    dsimp only [e]
    push_cast
    exact scaled_error ha hd (by positivity) _
  have hr : (e : ℝ) ≤ r * ((d.c : ℝ) - d.r) := by
    exact_mod_cast ediv_lt (a := e) (sub_pos.mpr h)
  change |(scale : ℝ) * (x/y) - c| ≤ (r : ℝ)
  apply le_of_mul_le_mul_right _ hk
  refine (mul_le_mul_of_nonneg_left hlow (abs_nonneg _)).trans ?_
  rw [← abs_of_pos hy, ← abs_mul]
  have he : ((scale : ℝ) * (x/y) - c) * (scale * scale * y) =
      (scale : ℝ)*scale * (scale*x) - c * (scale*scale*y) := by
    field_simp
  rw [he]
  exact hb.trans hr

end Erdos1045.SecantMatrix.Fixed
