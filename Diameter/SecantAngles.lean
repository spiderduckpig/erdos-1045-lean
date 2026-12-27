module

public import Diameter.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import Diameter.BuildAfterWordEdges

/-!
# Secants between two unit directions

The slope of cosine loss against sine is the tangent of the mean angle.
Taking this secant across two sites, first in the trial configuration and
then in the reference, controls the energy of the radial displacement.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant

open Real

variable {a b c d t u v : ℝ}

theorem half_sum_bound (ha : |a| ≤ t) (hb : |b| ≤ u) :
    |(a + b) / 2| ≤ (t + u) / 2 := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ha hb)) (by norm_num)

theorem half_sum_same (ha : |a| ≤ t) (hb : |b| ≤ t) :
    |(a + b) / 2| ≤ t :=
  (half_sum_bound ha hb).trans_eq (by ring)

theorem mem_angle (ht : t < π / 2) (ha : |a| ≤ t) :
    a ∈ Set.Ioo (-(π / 2)) (π / 2) :=
  abs_lt.mp (ha.trans_lt ht)

theorem cos_lower (ht : t < π / 2) (ha : |a| ≤ t) : cos t ≤ cos a := by
  simpa only [cos_abs] using cos_le_cos_of_nonneg_of_le_pi (abs_nonneg a)
    (by linarith only [ht, Real.pi_pos] : t ≤ π) ha

theorem cos_cap_pos (ht : t < π / 2) (ht0 : 0 ≤ t) : 0 < cos t :=
  cos_pos_of_mem_Ioo (mem_angle ht (abs_of_nonneg ht0).le)

theorem tan_bound (ht : t < π / 2) (ha : |a| ≤ t) : |tan a| ≤ tan t := by
  have h0 := (abs_nonneg _).trans ha
  have hh := mem_angle ht (abs_of_nonneg h0).le
  refine abs_le.mpr ⟨?_, strictMonoOn_tan.monotoneOn (mem_angle ht ha) hh (le_of_abs_le ha)⟩
  rw [← tan_neg]
  exact strictMonoOn_tan.monotoneOn (mem_angle ht (by rw [abs_neg]; exact (abs_of_nonneg h0).le))
    (mem_angle ht ha) (abs_le.mp ha).1

theorem cos_loss_eq_mean (ht : t < π / 2) (hm : |(a + b) / 2| ≤ t) :
    cos b - cos a = tan ((a + b) / 2) * (sin a - sin b) := by
  have hp := cos_pos_of_mem_Ioo (mem_angle ht hm)
  rw [← neg_sub (cos a), cos_sub_cos, sin_sub_sin, tan_eq_sin_div_cos]
  field_simp

theorem cos_loss_eq (ht : t < π / 2) (ha : |a| ≤ t) (hb : |b| ≤ t) :
    cos b - cos a = tan ((a + b) / 2) * (sin a - sin b) :=
  cos_loss_eq_mean ht (half_sum_same ha hb)

theorem radial_bound (ht : t < π / 2) (ha : |a| ≤ t) (hb : |b| ≤ u) (hu : u ≤ t) :
    |cos b - cos a| ≤ tan ((t + u) / 2) * |sin a - sin b| := by
  rw [cos_loss_eq ht ha (hb.trans hu), abs_mul]
  exact mul_le_mul_of_nonneg_right
    (tan_bound (by linarith only [ht, hu]) (half_sum_bound ha hb)) (abs_nonneg _)

theorem tan_change (ht : t < π / 2) (ha : |a| ≤ t) (hb : |b| ≤ t) :
    |tan a - tan b| * cos t ^ 2 ≤ |sin (a - b)| := by
  have ha' := cos_pos_of_mem_Ioo (mem_angle ht ha)
  have hb' := cos_pos_of_mem_Ioo (mem_angle ht hb)
  have h0 := cos_cap_pos ht ((abs_nonneg _).trans ha)
  have he : sin (a - b) = (tan a - tan b) * (cos a * cos b) := by
    rw [sin_sub, tan_eq_sin_div_cos, tan_eq_sin_div_cos]
    field_simp
  rw [he, abs_mul, abs_of_pos (mul_pos ha' hb'), sq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (cos_lower ht ha) (cos_lower ht hb) h0.le ha'.le) (abs_nonneg _)

theorem tan_lipschitz (ht : t < π / 2) (ha : |a| ≤ t) (hb : |b| ≤ t) :
    |tan a - tan b| ≤ (1 + tan t ^ 2) * |a - b| := by
  have h0 := cos_cap_pos ht ((abs_nonneg _).trans ha)
  apply le_of_mul_le_mul_right _ (pow_pos h0 2)
  calc
    _ ≤ |sin (a - b)| := tan_change ht ha hb
    _ ≤ |a - b| := Real.abs_sin_le_abs
    _ = _ := by
      rw [mul_right_comm, one_add_tan_sq_mul_cos_sq_eq_one h0.ne', one_mul]

theorem sin_half_bound (ht : t < π / 2) (ha : |a| ≤ t) (hb : |b| ≤ t) :
    2 * |sin ((a - b) / 2)| * cos t ≤ |sin a - sin b| := by
  have h := half_sum_same ha hb
  have hp := cos_pos_of_mem_Ioo (mem_angle ht h)
  rw [sin_sub_sin, abs_mul, abs_mul, abs_of_pos hp, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (cos_lower ht h) (by positivity)

/-- Bound the change in slope across a pair when both sines move by at most `u`. -/
theorem pair_slope (ht : t < π / 2) (ha : |a| ≤ t) (hb : |b| ≤ t)
    (hc : |c| ≤ t) (hd : |d| ≤ t) (hac : |sin a - sin c| ≤ u)
    (hbd : |sin b - sin d| ≤ u) :
    |tan ((a + b) / 2) - tan ((c + d) / 2)| ≤ u / cos t ^ 3 := by
  have hp := cos_cap_pos ht ((abs_nonneg _).trans ha)
  have h := tan_change ht (half_sum_same ha hb) (half_sum_same hc hd)
  rw [show (a + b) / 2 - (c + d) / 2 = (a - c) / 2 + (b - d) / 2 by ring] at h
  have he := h.trans (abs_sin_add_le _ _)
  rw [le_div_iff₀ (pow_pos hp 3)]
  linarith only [mul_le_mul_of_nonneg_right he hp.le,
    (sin_half_bound ht ha hc).trans hac, (sin_half_bound ht hb hd).trans hbd]

/-- Two-site bound for the radial changes versus the tangential changes. -/
theorem pair_radial (ht : t < π / 2) (ha : |a| ≤ t) (hb : |b| ≤ t)
    (hc : |c| ≤ t) (hd : |d| ≤ t) (hac : |sin a - sin c| ≤ u)
    (hbd : |sin b - sin d| ≤ u) :
    |(cos c - cos a) - (cos d - cos b)| ≤
      tan t * |(sin a - sin c) - (sin b - sin d)| + u / cos t ^ 3 * |sin c - sin d| := by
  have he : (cos c - cos a) - (cos d - cos b) =
      tan ((a + b) / 2) * ((sin a - sin c) - (sin b - sin d)) +
      (tan ((a + b) / 2) - tan ((c + d) / 2)) * (sin c - sin d) := by
    linarith only [cos_loss_eq ht ha hb, cos_loss_eq ht hc hd]
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (tan_bound ht (half_sum_same ha hb)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (pair_slope ht ha hb hc hd hac hbd) (abs_nonneg _))

/-- Crossing secants at nearby angles, with an independent smaller reference error. -/
theorem crossing_slope (ht : t < π / 2) (ha : |(a + c) / 2| ≤ t)
    (hb : |(b + d) / 2| ≤ t) (hab : |a - b| ≤ u) (hcd : |c - d| ≤ v) :
    |tan ((a + c) / 2) - tan ((b + d) / 2)| ≤ (1 + tan t ^ 2) * ((u + v) / 2) := by
  apply (tan_lipschitz ht ha hb).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show (a + c) / 2 - (b + d) / 2 = ((a - b) + (c - d)) / 2 by ring]
  exact half_sum_bound hab hcd

end Erdos1045.Secant
