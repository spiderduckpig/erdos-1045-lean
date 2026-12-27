module

public import Diameter.Defs
public import Diameter.FrozenSpeeds
public import Diameter.BoxChartBounds

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real Box.Chart

theorem abs_both {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    |x + y| ≤ X + Y := (abs_add_le _ _).trans (add_le_add hx hy)

theorem abs_factor {x X : ℝ} (hx : |x| ≤ X) (y : ℝ) :
    |x * y| ≤ X * |y| := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

def speedBound (n e d h p : ℝ) :=
  1.00002 / e * |d| + 38 / 6.28 * |h| + 54 * kappa n / n ^ 2 * |p|

def smallBound (e d h p : ℝ) :=
  0.021 * (|d| + 2 * |h| + 2 * (e * |p|)) + 3.19 * h ^ 2

def accelBound (n e g d h p y : ℝ) :=
  1.00002 / e * |g| + smallBound e d h p + 2.02 * (|h| * |p|) +
  0.501 * e * p ^ 2 + 54 * kappa n / n ^ 2 * |y|

namespace Rates

variable {n e D h r σ d g H p y q : ℝ} (a : Rates n e)
include a

theorem first_partial (hd : Domain n D h r) (hs : |σ| = 1)
    (he : e * q = σ * (GD D h r * d + Gh D h r * H + Gr D h r * (σ * e * p))) :
    |q| ≤ speedBound n e d H p := by
  have hh : |Gh D h r| ≤ 38 / 6.28 * e := by
    refine hd.Gh_le.trans ?_
    rw [div_le_iff₀ (pow_pos a.pos _)]
    linarith only [a.lower]
  have ht := abs_both (abs_both (abs_factor hd.GD_le d) (abs_factor hh H))
    (abs_factor hd.Gr_le (σ * e * p))
  apply le_of_mul_le_mul_left _ a.ep
  rw [← abs_of_pos a.ep, ← abs_mul, abs_of_pos a.ep, he, abs_mul, hs, one_mul]
  refine ht.trans_eq ?_
  have he₀ := a.ep.ne'
  rw [abs_mul, abs_mul, hs, abs_of_pos a.ep, speedBound]
  field_simp

theorem scalar_small (hd : |d| ≤ 13.1 / n ^ 2) : 0.01 * |d| ≤ 0.021 * e := by
  rw [le_div_iff₀ (pow_pos a.pos _)] at hd
  apply le_of_mul_le_mul_right _ (pow_pos a.pos 2)
  linarith only [a.lower, hd]

theorem scalar_mixed {c : ℝ} (hc : |c| ≤ 0.01) (hd : |d| ≤ 13.1 / n ^ 2)
    (z : ℝ) : |2 * c * d * z| ≤ 2 * (0.021 * e) * |z| := by
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right (by
    linarith only [mul_le_mul_of_nonneg_right hc (abs_nonneg d), a.scalar_small hd])
    (abs_nonneg _)

theorem scalar_sq {c : ℝ} (hc : |c| ≤ 0.01) (hd : |d| ≤ 13.1 / n ^ 2) :
    |c * d ^ 2| ≤ 0.021 * e * |d| := by
  rw [abs_mul, abs_pow, pow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hc (abs_nonneg d)).trans
    (a.scalar_small hd)) (abs_nonneg _)

end Rates

end Erdos1045.Frozen
