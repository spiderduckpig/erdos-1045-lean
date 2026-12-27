module

public import Diameter.GraphCorners
import Diameter.BuildGroup0365

/-! # A quantitative pair of independent closure directions -/

@[expose] public section

noncomputable section

namespace Erdos1045.Stationary

open Sine Real

theorem first_corners {a b : ℝ} (hl : 1/5 ≤ b-a) (hu : b-a ≤ 1/2) :
    1/10 ≤ |planeDet (-ray a) (ray b)| := by
  have he : planeDet (-ray a) (ray b) = -sin (b-a) := by
    simp only [planeDet,Complex.neg_re,Complex.neg_im,ray_re,ray_im,sin_sub]
    ring
  have hn : 0 ≤ b-a := by linarith only [hl]
  have h₃ : (b-a)^3 ≤ (1/2:ℝ)^3 := pow_le_pow_left₀ hn hu 3
  rw [he,abs_neg]
  exact le_trans (by linarith only [hl,h₃,sin_ge_sub_cube hn] : 1/10 ≤ sin (b-a))
    (le_abs_self _)

end Erdos1045.Stationary
