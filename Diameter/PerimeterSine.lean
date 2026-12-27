module

public import Diameter.PerimeterCot
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter

open Real Set

private theorem pos_from_deriv (f f' : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) (h₀ : 0 ≤ f 0)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hn : ∀ t, 0 ≤ t → 0 ≤ f' t) : 0 ≤ f x := by
  obtain ⟨t, ht, he⟩ := mean_value hx (fun t _ => hd t)
  exact h₀.trans (sub_nonneg.mp ((mul_nonneg (hn t ht.1) (sub_nonneg.mpr hx)).trans_eq he.symm))

private theorem cos_four {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  apply sub_nonneg.mp
  refine pos_from_deriv (fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t)
    (fun t => sin t - (t - t ^ 3 / 6)) hx (by norm_num) ?_
    (fun t ht => sub_nonneg.mpr (sin_ge_sub_cube ht))
  intro t
  have hi := hasDerivAt_id' t
  exact (((((hi.pow 2).div_const 2).const_sub 1).add ((hi.pow 4).div_const 24)).sub
    (hasDerivAt_cos t)).congr_deriv (by ring)

private theorem sin_five {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  apply sub_nonneg.mp
  refine pos_from_deriv (fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - sin t)
    (fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t) hx (by norm_num) ?_
    (fun t ht => sub_nonneg.mpr (cos_four ht))
  intro t
  have hi := hasDerivAt_id' t
  exact (((hi.sub ((hi.pow 3).div_const 6)).add ((hi.pow 5).div_const 120)).sub
    (hasDerivAt_sin t)).congr_deriv (by ring)

private theorem cos_six {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  apply sub_nonneg.mp
  refine pos_from_deriv (fun t => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - sin t) hx (by norm_num) ?_
    (fun t ht => sub_nonneg.mpr (sin_five ht))
  intro t
  have hi := hasDerivAt_id' t
  have h := ((((hi.pow 2).div_const 2).const_sub 1).add ((hi.pow 4).div_const 24)).sub
    ((hi.pow 6).div_const 720)
  exact ((hasDerivAt_cos t).sub h).congr_deriv (by ring)

theorem sin_seven {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  apply sub_nonneg.mp
  refine pos_from_deriv (fun t => sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (fun t => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) hx (by norm_num) ?_
    (fun t ht => sub_nonneg.mpr (cos_six ht))
  intro t
  have hi := hasDerivAt_id' t
  have h := ((hi.sub ((hi.pow 3).div_const 6)).add ((hi.pow 5).div_const 120)).sub
    ((hi.pow 7).div_const 5040)
  exact ((hasDerivAt_sin t).sub h).congr_deriv (by ring)

theorem sin_upper {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    sin x ≤ x * (1 - x ^ 2 / 7) := by
  have hh := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hx zero_le_one).mpr hx')
    (pow_nonneg hx 3)
  linarith [sin_five hx, pow_nonneg hx 3]

theorem sin_pi_upper {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/4) :
    sin (π*x) ≤ π*x * (1 - 1.4*x^2) := by
  have hpx : π*x ≤ 1 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hs := sin_upper (mul_nonneg pi_pos.le hx) hpx
  have hp : 1.4 * 7 ≤ π^2 := by nlinarith [Real.pi_gt_d2]
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg pi_pos.le hx))
  linarith [mul_le_mul_of_nonneg_right hp (sq_nonneg x)]

def sineLower (x : ℝ) := 1 - 1.645 * x^2 + 0.77 * x^4

theorem sineLower_pos {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/4) : 0 < sineLower x := by
  unfold sineLower
  nlinarith [sq_nonneg (x^2)]

theorem sin_pi_lower {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/4) :
    x * (3.14159 * sineLower x) ≤ sin (π*x) := by
  have hp := Real.pi_pos
  have h₀ : 3.14159 ≤ π := by linarith [Real.pi_gt_d6]
  have h₁ : π^2 ≤ 1.645 * 6 := by nlinarith [Real.pi_lt_d4]
  have h₂ : 0.77 * 125 ≤ π^4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.14159) h₀ 4
    linarith
  have hz : 0 ≤ π * x := by positivity
  have hz' : π * x ≤ 1 := by nlinarith [Real.pi_lt_d2]
  have h₃ := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hz zero_le_one).mpr hz') (pow_nonneg hz 5)
  calc
    _ ≤ π*x * sineLower x := by
      rw [← mul_assoc, mul_comm x]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ hx) (sineLower_pos hx hx').le
    _ ≤ π*x * (1 - (π*x)^2/6 + (π*x)^4/125) := by
      apply mul_le_mul_of_nonneg_left _ hz
      unfold sineLower
      linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg x),
        mul_le_mul_of_nonneg_right h₂ (pow_nonneg hx 4)]
    _ ≤ _ := by linarith [sin_seven hz, pow_nonneg hz 5]

end Erdos1045.Perimeter
