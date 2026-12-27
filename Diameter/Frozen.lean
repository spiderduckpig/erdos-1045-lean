module

public import Diameter.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import Diameter.BuildAfterTailMultiplier

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

/-- The upper quadratic for either the center deficit or the scaled word deficit. -/
def form (A B C P Q R y z : ℝ) : ℝ :=
  -A * y ^ 2 - B * z ^ 2 + C * y * z + P * y + Q * z + R

/-- Four times the determinant of the positive quadratic part. -/
def det (A B C : ℝ) : ℝ := 4 * A * B - C ^ 2

/-- Numerator of the first coordinate at the center of the ellipse. -/
def coord (B C P Q : ℝ) : ℝ := 2 * B * P + C * Q

/-- Numerator of the upper value at the center of the ellipse. -/
def top (A B C P Q R : ℝ) : ℝ :=
  R * det A B C + B * P ^ 2 + C * P * Q + A * Q ^ 2

theorem complete (A B C P Q R y z : ℝ) :
    (det A B C * y - coord B C P Q) ^ 2 +
      det A B C * (2 * B * z - C * y - Q) ^ 2 =
    4 * B * (top A B C P Q R - det A B C * form A B C P Q R y z) := by
  simp only [det, coord, top, form]
  ring

variable {A B C P Q R y z : ℝ}

/-- Simultaneous control of the deficit and both coordinate projections. -/
theorem project (hA : 0 < A) (hB : 0 < B) (hD : 0 < det A B C)
    (h : 0 ≤ form A B C P Q R y z) :
    det A B C * form A B C P Q R y z ≤ top A B C P Q R ∧
    (det A B C * y - coord B C P Q) ^ 2 ≤ 4 * B * top A B C P Q R ∧
    (det A B C * z - coord A C Q P) ^ 2 ≤ 4 * A * top A B C P Q R := by
  have h₁ := complete A B C P Q R y z
  have h₂ := complete B A C Q P R z y
  rw [show det B A C = det A B C by unfold det; ring,
      show form B A C Q P R z y = form A B C P Q R y z by unfold form; ring,
      show top B A C Q P R = top A B C P Q R by unfold top det; ring] at h₂
  have h₃ := mul_nonneg hD.le h
  have h₄ := mul_nonneg hD.le (sq_nonneg (2 * B * z - C * y - Q))
  have h₅ := mul_nonneg hD.le (sq_nonneg (2 * A * y - C * z - P))
  refine ⟨?_, ?_, ?_⟩
  · have h₆ : 0 ≤ 4 * B * (top A B C P Q R - det A B C * form A B C P Q R y z) := by
      rw [← h₁]
      exact add_nonneg (sq_nonneg _) h₄
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h₆ (by positivity))
  · linarith only [h₁, h₄, mul_nonneg hB.le h₃]
  · linarith only [h₂, h₅, mul_nonneg hA.le h₃]

theorem form_lt {r : ℝ} (hB : 0 < B) (hD : 0 < det A B C)
    (hR : top A B C P Q R < det A B C * r) :
    form A B C P Q R y z < r := by
  have hm : 0 ≤ 4 * B * (top A B C P Q R - det A B C * form A B C P Q R y z) := by
    rw [← complete]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hD.le (sq_nonneg _))
  have hle := sub_nonneg.mp (nonneg_of_mul_nonneg_right hm (by positivity))
  exact lt_of_mul_lt_mul_left (hle.trans_lt hR) hD.le

/-- A strict bound on a projection can be checked without extracting a square root. -/
theorem projection_lt {D c m Y : ℝ} (hD : 0 < D) (hc : c < D * Y)
    (h : (D * y - c) ^ 2 ≤ m) (hY : m < (D * Y - c) ^ 2) : y < Y := by
  by_contra! hy
  have h₁ : D * Y - c ≤ D * y - c :=
    sub_le_sub (mul_le_mul_of_nonneg_left hy hD.le) le_rfl
  exact (h.trans_lt hY).not_ge (pow_le_pow_left₀ (sub_nonneg.mpr hc.le) h₁ 2)

/-- Quadratic certificate for the two coordinate bounds. -/
structure Ellipse (A B C P Q R Y Z : ℝ) : Prop where
  a_pos : 0 < A
  b_pos : 0 < B
  det_pos : 0 < det A B C
  y_center : coord B C P Q < det A B C * Y
  z_center : coord A C Q P < det A B C * Z
  y_check : 4 * B * top A B C P Q R < (det A B C * Y - coord B C P Q) ^ 2
  z_check : 4 * A * top A B C P Q R < (det A B C * Z - coord A C Q P) ^ 2

variable {Y Z : ℝ}

theorem Ellipse.bounds (e : Ellipse A B C P Q R Y Z)
    (h : 0 ≤ form A B C P Q R y z) : y < Y ∧ z < Z := by
  obtain ⟨_, hy, hz⟩ := project e.a_pos e.b_pos e.det_pos h
  exact ⟨projection_lt e.det_pos e.y_center hy e.y_check,
    projection_lt e.det_pos e.z_center hz e.z_check⟩

theorem Ellipse.loss_lt {α d r : ℝ} (e : Ellipse A B C P Q R Y Z)
    (hα : 0 < α) (h : α * d ≤ form A B C P Q R y z)
    (he : top A B C P Q R < det A B C * (α * r)) : d < r :=
  lt_of_mul_lt_mul_left
    (h.trans_lt (form_lt e.b_pos e.det_pos he)) hα.le

end Erdos1045.Frozen