module

public import Diameter.Defs
public import Diameter.FrozenLog
public import Diameter.FrozenCurve
import Diameter.BuildAfterTailCompletionFilter

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real

def logSpeed (z u : ℂ) : ℝ := 2 * (u / (1 + z)).re
def polySpeed (z u : ℂ) : ℝ := 2 * u.re - (u * z + z * u).re
def logAccel (z u w : ℂ) : ℝ := 2 * ((w * (1 + z) - u * u) / (1 + z)^2).re
def polyAccel (z u w : ℂ) : ℝ := 2 * w.re - (w * z + u * u + (u * u + z * w)).re

theorem accel_cost {z : ℂ} (hz : ‖z‖ ≤ 0.104) (u w : ℂ) :
    logAccel z u w - polyAccel z u w ≤
      2 * (1 / (1 - 0.104) ^ 2 - 1) * ‖u‖ ^ 2 +
      (2 * 0.104 / (1 - 0.104)) * (‖w‖ * ‖z‖) := by
  have hn := one_add_ne_zero (hz.trans_lt (by norm_num))
  have hp : 1 - 0.104 ≤ ‖1 + z‖ := (sub_le_sub_left hz 1).trans (norm_add_one_lower _)
  have he : 2 * ((w * (1 + z) - u * u) / (1 + z)^2 - w) +
      (w * z + u * u + (u * u + z * w)) =
      2 * ((z / (1 + z)) * (1 + 1 / (1 + z)) * u ^ 2 + z / (1 + z) * (w * z)) := by
    field_simp
    ring
  have hre := congrArg Complex.re he
  rw [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.mul_re 2] at hre
  simp only [show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num,
    zero_mul, sub_zero] at hre
  have he' : logAccel z u w - polyAccel z u w =
      2 * ((z / (1 + z)) * (1 + 1 / (1 + z)) * u ^ 2 + z / (1 + z) * (w * z)).re := by
    unfold logAccel polyAccel
    linarith only [hre]
  have ha : ‖z / (1 + z)‖ ≤ 0.104 / (1 - 0.104) := by
    rw [norm_div]
    exact div_le_div₀ (by norm_num) hz (by norm_num) hp
  have hb : ‖1 + 1 / (1 + z)‖ ≤ 1 + 1 / (1 - 0.104) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_one]
    exact add_le_add le_rfl (one_div_le_one_div_of_le (by norm_num) hp)
  rw [he']
  apply (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (norm_add_le _ _))
    (show (0 : ℝ) ≤ 2 by norm_num)).trans
  rw [norm_mul, norm_mul _ (1 + 1 / (1 + z)), norm_pow, norm_mul, norm_mul w z]
  calc
    _ ≤ 2 * (0.104 / (1 - 0.104) * (1 + 1 / (1 - 0.104)) * ‖u‖ ^ 2 +
        0.104 / (1 - 0.104) * (‖w‖ * ‖z‖)) := by gcongr
    _ = _ := by ring

end Erdos1045.Frozen
