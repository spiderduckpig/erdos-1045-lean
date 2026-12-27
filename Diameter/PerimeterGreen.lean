module

public import Diameter.BoxGreen
public import Diameter.PerimeterPrice
public import Mathlib.Analysis.Real.Pi.Bounds
import Diameter.BuildGroup0295

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green

open Real

variable {t : ℝ}

def K' (t : ℝ) : ℝ :=
  (sin t * log (2 * sin t) - cos t ^ 2 / sin t + (π / 2 - t) * cos t) / 2

theorem green_sin_pos (ht : 0 < t) (ht' : t ≤ π / 2) : 0 < sin t :=
  sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos])

theorem green_cos_nonneg (ht : 0 < t) (ht' : t ≤ π / 2) : 0 ≤ cos t :=
  cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], ht'⟩

theorem hasDerivAt_K (ht : 0 < t) (ht' : t ≤ π / 2) : HasDerivAt K (K' t) t := by
  have hs := green_sin_pos ht ht'
  have hi := hasDerivAt_id' t
  have hl := ((hasDerivAt_sin t).const_mul 2).log (by positivity)
  have hc := ((hasDerivAt_cos t).const_mul (-(1/2))).mul (hl.const_add 1)
  have hh := ((hi.const_sub (π/2)).const_mul (1/2)).mul (hasDerivAt_sin t)
  refine (hc.add hh).congr_deriv ?_
  unfold K'
  field_simp
  ring

theorem hasDerivAt_K' (ht : 0 < t) (ht' : t ≤ π / 2) :
    HasDerivAt K' (cos t / (2 * sin t ^ 2) - K t) t := by
  have hs := green_sin_pos ht ht'
  have hi := hasDerivAt_id' t
  have hl := ((hasDerivAt_sin t).const_mul 2).log (by positivity)
  have hc := ((hasDerivAt_cos t).pow 2).div (hasDerivAt_sin t) hs.ne'
  have hh := (hi.const_sub (π/2)).mul (hasDerivAt_cos t)
  refine (((((hasDerivAt_sin t).mul hl).sub hc).add hh).div_const 2).congr_deriv ?_
  unfold K
  field_simp
  simp only [Pi.pow_apply]
  linear_combination 2 * cos t * (sin_sq_add_cos_sq t)

def P' (t : ℝ) : ℝ := -3 * sin (3*t) - 2 * K' t

def P'' (t : ℝ) : ℝ := -9 * cos (3*t) - cos t / (sin t)^2 + 2 * K t

theorem hasDerivAt_P (ht : 0 < t) (ht' : t ≤ π / 2) : HasDerivAt P (P' t) t := by
  have hi := (hasDerivAt_id' t).const_mul 3
  refine (hi.cos.sub ((hasDerivAt_K ht ht').const_mul 2)).congr_deriv ?_
  unfold P'
  ring

theorem hasDerivAt_P' (ht : 0 < t) (ht' : t ≤ π / 2) : HasDerivAt P' (P'' t) t := by
  have hi := (hasDerivAt_id' t).const_mul 3
  refine ((hi.sin.const_mul (-3)).sub ((hasDerivAt_K' ht ht').const_mul 2)).congr_deriv ?_
  unfold P''
  ring

end Erdos1045.Box.Green
