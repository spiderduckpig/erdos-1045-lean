module

public import Diameter.FiltersEven

@[expose] public section

noncomputable section

namespace Erdos1045.Filters

open Real Finset

/-- Tangent of half the angle, written with a denominator bounded away from zero. -/
def slope (a : ℝ) := sin a / (1 + cos a)

theorem small_cos {a : ℝ} (ha : |a| ≤ 0.088) : 1.9961 ≤ 1 + cos a := by
  have h := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at h
  linarith only [h, one_sub_sq_div_two_le_cos (x := a)]

theorem slope_mul {a : ℝ} (ha : |a| ≤ 0.088) : slope a * sin a = 1 - cos a := by
  have he : 0 < 1 + cos a := by linarith only [small_cos ha]
  rw [slope, div_mul_eq_mul_div, div_eq_iff he.ne']
  linarith only [sin_sq_add_cos_sq a]

theorem slope_le {a : ℝ} (ha : |a| ≤ 0.088) : |slope a| ≤ 0.501*|a| := by
  have he : 0 < 1 + cos a := by linarith only [small_cos ha]
  rw [slope, abs_div, abs_of_pos he, div_le_iff₀ he]
  linarith only [abs_sin_le_abs (x := a),
    mul_le_mul_of_nonneg_left (small_cos ha) (abs_nonneg a), abs_nonneg a]

theorem cosine_residual {a : ℝ} (ha : |a| ≤ 0.088) :
    (1-cos a)^2 ≤ 0.003*(sin a)^2 := by
  have h₀ : 0 ≤ 1-cos a := sub_nonneg.mpr (cos_le_one _)
  linarith only [mul_nonneg h₀ (sub_nonneg.mpr (small_cos ha)), sin_sq_add_cos_sq a, h₀]

theorem slope_diff {a b : ℝ} (ha : |a| ≤ 0.088) (hb : |b| ≤ 0.088) :
    |slope a - slope b| ≤ 0.503*|a-b| := by
  have hc : |cos a - cos b| ≤ 0.088*|a-b| := by
    rw [← abs_neg, show -(cos a - cos b) = 1-cos a - (1-cos b) by ring]
    exact Spectral.loss_upper ha hb
  have h₁ : |slope b| ≤ 0.045 := by linarith only [slope_le hb, hb]
  have h₂ : slope a * (1+cos a) = sin a := div_mul_cancel₀ _
    (by linarith only [small_cos ha] : 1+cos a ≠ 0)
  have h₃ : slope b * (1+cos b) = sin b := div_mul_cancel₀ _
    (by linarith only [small_cos hb] : 1+cos b ≠ 0)
  have he : (slope a - slope b) * (1+cos a) =
      (sin a - sin b) - slope b * (cos a - cos b) := by linarith only [h₂,h₃]
  apply le_of_mul_le_mul_right _ (show 0 < 1+cos a by linarith only [small_cos ha])
  rw [← abs_of_pos (show 0 < 1+cos a by linarith only [small_cos ha]), ← abs_mul, he,
    abs_of_pos (show 0 < 1+cos a by linarith only [small_cos ha])]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  linarith only [abs_sin_sub_sin_le a b,
    mul_le_mul h₁ hc (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 0.045),
    mul_le_mul_of_nonneg_right (small_cos ha) (abs_nonneg (a-b)), abs_nonneg (a-b)]

/-- The radial error after separating the first angular difference. -/
def residual (a b χ C : ℝ) :=
  C * ((1-cos a)+(1-cos b)) - 2*(1-cos χ)

/-- One crossing diameter, projected onto the midpoint axes. The variable
J includes the radial difference of the two matching diameters. -/
structure Crossing (a b χ C ε J δ e : ℝ) : Prop where
  cosine₀ : 0.995 ≤ C
  cosine : C ≤ 1
  eps : 0 < ε
  left : |a| ≤ 0.088
  right : |b| ≤ 0.088
  middle : |χ| ≤ 0.088
  slope : 0.501*|χ| ≤ e
  near_left : |a-χ| ≤ δ
  near_right : |b-χ| ≤ δ
  height : 2*sin χ = C*(sin a + sin b) + ε*J

namespace Crossing

variable {a b χ C ε J δ e : ℝ} (h : Crossing a b χ C ε J δ e)

include h

theorem linear :
    |residual a b χ C| ≤ 0.503*δ*(|sin a|+|sin b|) + ε*e*|J| := by
  have hc : 0 ≤ C := by linarith only [h.cosine₀]
  have he := h.eps
  have heq : residual a b χ C =
      C*((Filters.slope a - Filters.slope χ)*sin a +
         (Filters.slope b - Filters.slope χ)*sin b) -
      ε*Filters.slope χ*J := by
    unfold residual
    rw [← slope_mul h.left, ← slope_mul h.right, ← slope_mul h.middle]
    linarith only [congrArg (fun t => Filters.slope χ * t) h.height]
  rw [heq]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hc]
    refine (mul_le_of_le_one_left (abs_nonneg _) h.cosine).trans ((abs_add_le _ _).trans ?_)
    rw [abs_mul, abs_mul, mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right ((slope_diff h.left h.middle).trans
        (mul_le_mul_of_nonneg_left h.near_left (by norm_num))) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right ((slope_diff h.right h.middle).trans
        (mul_le_mul_of_nonneg_left h.near_right (by norm_num))) (abs_nonneg _))
  · rw [abs_mul, abs_mul, abs_of_pos he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((slope_le h.middle).trans h.slope) he.le) (abs_nonneg _)

theorem quadratic :
    |residual a b χ C| ≤ ((sin b - sin a)/2)^2 +
      0.011*(((sin a)^2+(sin b)^2)/2) +
      1.003*ε*|((sin a+sin b)/2)*J| + 1.003*ε^2/4*J^2 := by
  let T := (sin a + sin b) / 2
  let H := (sin b - sin a) / 2
  let D := ((sin a)^2+(sin b)^2)/2
  have ht : T^2 + H^2 = D := by unfold T H D; ring
  have hd : 0 ≤ D := by unfold D; positivity
  have hc : 0 ≤ C := by linarith only [h.cosine₀]
  have he := h.eps
  have hs : sin χ = C*T + ε*J/2 := by unfold T; linarith only [h.height]
  have hs' : (sin χ)^2 = C^2*T^2 + C*ε*(T*J) + ε^2/4*J^2 := by rw [hs]; ring
  have h₀ : 0 ≤ C-C^2 := by linarith only [mul_le_mul_of_nonneg_left h.cosine hc]
  have h₁ : C-C^2 ≤ 0.005 := by linarith only [h.cosine₀, sq_nonneg (1-C)]
  have h₂ : |C*ε*(T*J)| ≤ ε*|T*J| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_pos he]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left he.le h.cosine) (abs_nonneg _)
  have h₃ : (sin χ)^2 ≤ D + ε*|T*J| + ε^2/4*J^2 := by
    linarith only [hs', ht, sq_nonneg H, (abs_le.mp h₂).2,
      mul_le_mul_of_nonneg_right (pow_le_one₀ hc h.cosine (n := 2)) (sq_nonneg T)]
  have h₄ : C*((1-cos a)^2+(1-cos b)^2)/2 ≤ 0.003*D := by
    unfold D
    linarith only [cosine_residual h.left, cosine_residual h.right,
      mul_le_mul_of_nonneg_right h.cosine
        (add_nonneg (sq_nonneg (1-cos a)) (sq_nonneg (1-cos b)))]
  have h₅ : residual a b χ C =
      C*H^2 + (C-C^2)*T^2 - C*ε*(T*J) - ε^2/4*J^2 +
        C*((1-cos a)^2+(1-cos b)^2)/2 - (1-cos χ)^2 := by
    unfold residual
    unfold D at ht
    linarith only [hs', sin_sq_add_cos_sq χ, congrArg (fun t => C*t) ht,
      congrArg (fun t => C*t) (sin_sq_add_cos_sq a),
      congrArg (fun t => C*t) (sin_sq_add_cos_sq b)]
  change |residual a b χ C| ≤ H^2 + 0.011 * D + 1.003*ε*|T*J| + 1.003*ε^2/4*J^2
  apply abs_le.mpr
  constructor
  · linarith only [h₅, h₃, hd, (abs_le.mp h₂).2, cosine_residual h.middle, sq_nonneg H,
      mul_nonneg hc (sq_nonneg H), mul_nonneg h₀ (sq_nonneg T),
      mul_nonneg hc (add_nonneg (sq_nonneg (1-cos a)) (sq_nonneg (1-cos b)))]
  · linarith only [h₅, h₄, ht, hd, (abs_le.mp h₂).1, sq_nonneg H, sq_nonneg (1-cos χ),
      mul_le_mul_of_nonneg_right h₁ (sq_nonneg T), mul_le_mul_of_nonneg_right h.cosine (sq_nonneg H),
      mul_nonneg he.le (abs_nonneg (T*J)), mul_nonneg (sq_nonneg ε) (sq_nonneg J)]

end Crossing
end Erdos1045.Filters
