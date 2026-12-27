module

public import Diameter.PerimeterMajorant

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter.Uniform

open Real

variable {x y : ℝ}

theorem corr_pos (x : ℝ) : 0 < corr x := by unfold corr; positivity

theorem sineSq_pos (h₀ : 0 ≤ x) (h₁ : x ≤ 1/4) : 0 < sineSq x := by
  have hs := sineLower_pos h₀ h₁
  unfold sineSq
  positivity

theorem denom_pos (h₀ : 0 ≤ x) (h₁ : x ≤ 1/4) : 0 < denom x :=
  mul_pos (mul_pos (by norm_num) (corr_pos x)) (sineSq_pos h₀ h₁)

theorem amplitude_nonneg (h₀ : 0 ≤ x) (h₁ : x ≤ 1/4) : 0 ≤ amplitude x := by
  have hh := profile_pos h₀ (by linarith)
  have hc := corr_pos x
  have hs := sineSq_pos h₀ h₁
  unfold amplitude numer
  positivity

theorem amplitude_mul (h₀ : 0 ≤ x) (h₁ : x ≤ 1/4) :
    amplitude x * (π * corr x * sineSq x) = numer x := by
  exact div_mul_cancel₀ _ (mul_pos (mul_pos pi_pos (corr_pos x)) (sineSq_pos h₀ h₁)).ne'

theorem amplitude_denom_le (h₀ : 0 ≤ x) (h₁ : x ≤ 1/4) :
    amplitude x * denom x ≤ numer x := by
  rw [← amplitude_mul h₀ h₁]
  apply mul_le_mul_of_nonneg_left _ (amplitude_nonneg h₀ h₁)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith [Real.pi_gt_d6] : (3.14159 : ℝ) ≤ π) (corr_pos x).le) (sineSq_pos h₀ h₁).le

theorem amplitude_le (h₀ : 0 ≤ x) (h₁ : x ≤ 1/4) : amplitude x ≤ 0.215 :=
  le_of_mul_le_mul_right ((amplitude_denom_le h₀ h₁).trans
    (sub_nonneg.mp (floor_gap h₀ h₁))) (denom_pos h₀ h₁)

theorem amplitude_force (h₀ : 0 ≤ x) (h₁ : x ≤ 1/4) :
    π * amplitude x ≤ curvature x + 39.47*x^2*profile x := by
  apply le_of_mul_le_mul_right _ (mul_pos (corr_pos x) (sineSq_pos h₀ h₁))
  linarith only [amplitude_mul h₀ h₁, force_gap h₀ h₁]

theorem majorant_left (h₀ : 0 ≤ y) (h₁ : y ≤ 1/4) :
    numer y * (0.35 + 4.3*y) ≤ majorant 0 y * denom y := by
  unfold majorant
  rcases le_total y 0.202 with ht | ht
  · rw [max_eq_left (sub_nonpos.mpr ht)]
    linarith only [left_medium_gap h₀ (by linarith)]
  · rw [max_eq_right (sub_nonneg.mpr ht)]
    linarith only [left_large_gap (by linarith) h₁]

theorem majorant_right (h₀ : 0 ≤ y) (h₁ : y ≤ 1/4) :
    numer y * 0.35 ≤ majorant y y * denom y := by
  unfold majorant
  rcases le_total y 0.202 with ht | ht
  · rw [max_eq_left (sub_nonpos.mpr ht)]
    linarith only [right_medium_gap h₀ (by linarith)]
  · rw [max_eq_right (sub_nonneg.mpr ht)]
    linarith only [right_large_gap (by linarith) h₁]

/-- The product is affine in the receiving index, so the two endpoints suffice. -/
theorem amplitude_majorant (h₀ : 0 ≤ x) (hxy : x ≤ y) (h₁ : y ≤ 1/4) :
    amplitude y * (0.35 + 4.3*(y-x)) ≤ majorant x y := by
  have hy := h₀.trans hxy
  apply le_of_mul_le_mul_right _ (denom_pos hy h₁)
  calc
    _ = amplitude y * denom y * (0.35 + 4.3*(y-x)) := by ring
    _ ≤ numer y * (0.35 + 4.3*(y-x)) :=
      mul_le_mul_of_nonneg_right (amplitude_denom_le hy h₁) (by linarith)
    _ ≤ majorant x y * denom y := by
      rcases hy.eq_or_lt with he | hpos
      · have hx : x = 0 := by linarith
        rw [hx, sub_zero]
        exact majorant_left hy h₁
      apply le_of_mul_le_mul_left _ hpos
      have hl := mul_le_mul_of_nonneg_left (majorant_left hy h₁) (sub_nonneg.mpr hxy)
      have hr := mul_le_mul_of_nonneg_left (majorant_right hy h₁) h₀
      unfold majorant at hl hr ⊢
      linarith only [hl, hr]

end Erdos1045.Perimeter.Uniform
